/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaLinkagePrinciple.FirstPriceLowest

/-!
# Which auctions satisfy the hypotheses of the linkage principle

Krishna, *Auction Theory*, §7.1 (pp. 107-108).

* `isIncreasingEq_of_bounds`: a symmetric and increasing equilibrium of any sealed-bid auction in
  which nobody pays more than his bid has finite expected payments; finiteness of the expected
  revenue is a consequence of the incentive constraints.
* `winPrice_linkage`: the linkage `W(z, x)` nondecreasing in `x`, for every auction in which only
  the winner pays and his payment is nondecreasing in the rivals' bids. This uses affiliation.
* `winPrice_tendsto_zero`: condition (2) of Proposition 7.1, as a limit, for every auction in which
  only the winner pays, if `v(x, x) → 0`.
* `winPrice_firstPrice`, `winPrice_secondPrice`: `W^I(z, x) = β^I(z)` and
  `W^II(z, x) = E[β^II(Y₁) | X₁ = x, Y₁ < z]`.
* `claim_7_secondPrice_firstPrice`: Proposition 6.5 again, from the linkage principle.
-/

namespace Krishna.LinkagePrinciple

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

variable {k : ℕ} {M : SymmetricModel k} {A : Format (Fin (k + 2))} {β : ℝ → ℝ} {v : ℝ → ℝ → ℝ}

/-! ### Finite expected payments -/

/-- The payments are measurable functions of the signals when the others follow `β`. -/
theorem aestronglyMeasurable_payment (hA : A.IsMeasurable) (hβ : MonotoneOn β (closedSupport M.ω))
    {μ : Measure (Fin (k + 2) → ℝ)} (hμ : ∀ᵐ y ∂μ, y ∈ cube (k + 2) M.ω) (i : Fin (k + 2))
    (b : ℝ) :
    AEStronglyMeasurable (fun y => A.payment (Function.update (fun j => β (y j)) i b) i) μ ∧
      AEStronglyMeasurable (fun y => A.payment (fun j => β (y j)) i) μ := by
  have hB := measurable_indicator_of_monotoneOn hβ
  set B := (closedSupport M.ω).indicator β
  have h1 : Measurable fun y : Fin (k + 2) → ℝ => fun j => B (y j) :=
    Measurable.of_eval fun j => hB.comp (measurable_pi_apply j)
  have h2 : Measurable fun y : Fin (k + 2) → ℝ => Function.update (fun j => B (y j)) i b := by
    refine Measurable.of_eval fun j => ?_
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self]; exact measurable_const
    · simp only [Function.update_of_ne hj]; exact hB.comp (measurable_pi_apply j)
  have e : ∀ y ∈ cube (k + 2) M.ω, (fun j => B (y j)) = fun j => β (y j) := fun y hy => by
    funext j; exact Set.indicator_of_mem (mem_cube.1 hy j) β
  constructor
  · refine ((hA.payment i).comp h2).aestronglyMeasurable.congr ?_
    filter_upwards [hμ] with y hy
    simp only [Function.comp_apply, e y hy]
  · refine ((hA.payment i).comp h1).aestronglyMeasurable.congr ?_
    filter_upwards [hμ] with y hy
    simp only [Function.comp_apply, e y hy]

theorem integrable_val_law (M : SymmetricModel k) (i : Fin (k + 2)) :
    Integrable (M.val i) M.law :=
  (M.measurePreserving_ownFirst i).integrable_comp_of_integrable SymmetricModel.integrable_u_law

theorem winValue_bounds (hv : M.IsReducedValue v) {x z : ℝ} (hx : x ∈ M.types) (i : Fin (k + 2)) :
    0 ≤ winValue M v z x ∧ winValue M v z x ≤ ∫ y, M.val i y ∂(M.signals.post i x) := by
  have hxc := M.types_subset hx
  have h0 : ∀ᵐ s ∂(M.highestLaw x), 0 ≤ v x s :=
    (M.ae_highestLaw hx).mono fun s hs => hv.nonneg hxc hs.1
  obtain ⟨hi, he⟩ := SymmetricModel.integrable_v hv hx
  refine ⟨integral_nonneg_of_ae (ae_restrict_of_ae h0), ?_⟩
  rw [show (∫ y, M.val i y ∂(M.signals.post i x)) = _ from M.integral_post hx i M.u, ← he]
  exact setIntegral_le_integral hi h0

/-- **The hypotheses on expected payments hold in general.** Let `β` be a symmetric equilibrium that
is nonnegative and strictly increasing on `[0, ω]`, of an auction in which every bidder pays
between zero and his own bid. Then the expected payments and the expected revenue are finite. -/
theorem isIncreasingEq_of_bounds (hA : A.IsMeasurable)
    (hp : ∀ b : Fin (k + 2) → ℝ, (∀ j, 0 ≤ b j) → ∀ i, 0 ≤ A.payment b i ∧ A.payment b i ≤ b i)
    (hβ : StrictMonoOn β (closedSupport M.ω)) (hβ0 : ∀ s ∈ closedSupport M.ω, 0 ≤ β s)
    (hr : ∀ s ∈ closedSupport M.ω, A.reserve ≤ β s) (hE : M.IsSymmetricEq A β) :
    IsIncreasingEq M A β := by
  have h0c := M.zero_mem_closedSupport
  have hb : ∀ i, ∀ y ∈ cube (k + 2) M.ω, ∀ z ∈ closedSupport M.ω,
      0 ≤ A.payment (Function.update (fun j => β (y j)) i (β z)) i ∧
        A.payment (Function.update (fun j => β (y j)) i (β z)) i ≤ β z := by
    intro i y hy z hz
    have h := hp (Function.update (fun j => β (y j)) i (β z)) (fun j => ?_) i
    · rwa [Function.update_self] at h
    · by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact hβ0 z hz
      · rw [Function.update_of_ne hj]; exact hβ0 _ (mem_cube.1 hy j)
  have hpi : ∀ i, ∀ x ∈ M.types, ∀ z ∈ closedSupport M.ω,
      Integrable (fun y => A.payment (Function.update (fun j => β (y j)) i (β z)) i)
        (M.signals.post i x) := by
    intro i x hx z hz
    have := (M.signals.post_spec i).markov
    refine Integrable.of_bound (aestronglyMeasurable_payment hA hβ.monotoneOn
      (M.ae_post_mem_cube hx i) i (β z)).1 (β z) ?_
    filter_upwards [M.ae_post_mem_cube hx i] with y hy
    obtain ⟨h1, h2⟩ := hb i y hy z hz
    rwa [Real.norm_of_nonneg h1]
  refine ⟨hβ, hr, hE, hpi, fun i => ?_⟩
  -- the expected revenue is bounded by the expected value
  have hv := M.isReducedValue_reducedValue
  have hle : ∀ x ∈ M.types, ∫ y, A.payment (fun j => β (y j)) i ∂(M.signals.post i x) ≤
      (∫ y, M.val i y ∂(M.signals.post i x)) + β 0 := by
    intro x hx
    have hxc := M.types_subset hx
    have h1 := hE i x hx (β 0)
    have h2 : (M.auction A).interim (fun _ => β) i x (β 0) ≤
        (M.auction A).interim (fun _ => β) i x (β x) := h1
    rw [interim_eq hv hβ hr hx h0c i (hpi i x hx 0 h0c),
      interim_eq hv hβ hr hx hxc i (hpi i x hx x hxc)] at h2
    have h3 := (winValue_bounds hv (z := 0) hx i).1
    have h4 := (winValue_bounds hv (z := x) hx i).2
    have h5 : mimicPay M A β i 0 x ≤ β 0 := by
      have := (M.signals.post_spec i).markov
      refine (integral_mono_ae (hpi i x hx 0 h0c) (integrable_const (β 0)) ?_).trans_eq (by simp)
      filter_upwards [M.ae_post_mem_cube hx i] with y hy using (hb i y hy 0 h0c).2
    rw [← IsIncreasingEq.mimicPay_self]
    linarith
  have hm := (aestronglyMeasurable_payment hA hβ.monotoneOn M.ae_law_mem_cube i 0).2
  have h0 : ∀ y ∈ cube (k + 2) M.ω, 0 ≤ A.payment (fun j => β (y j)) i := fun y hy =>
    (hp _ (fun j => hβ0 _ (mem_cube.1 hy j)) i).1
  refine ⟨hm, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (M.ae_law_mem_cube.mono h0)]
  have spec := M.signals.post_spec i
  have hK := spec.markov
  have hav : (M.law.map fun x => x i).bind (M.signals.post i) = M.law := spec.average
  have hval := spec.integral_eq (h := M.val i) (integrable_val_law M i)
  have hmaj : Integrable (fun x => (∫ y, M.val i y ∂(M.signals.post i x)) + β 0)
      (M.law.map fun x => x i) := by
    have := M.isProbabilityMeasure_law
    have : IsProbabilityMeasure (M.law.map fun x => x i) :=
      (M.law.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).2 inferInstance
    exact Integrable.add (μ := M.law.map fun x => x i) hval.1 (integrable_const (β 0))
  calc ∫⁻ y, ENNReal.ofReal (A.payment (fun j => β (y j)) i) ∂M.law
      = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (A.payment (fun j => β (y j)) i) ∂(M.signals.post i x)
          ∂(M.law.map fun x => x i) := by
        conv_lhs => rw [← hav]
        refine Measure.lintegral_bind (M.signals.post i).measurable.aemeasurable ?_
        rw [hav]
        exact hm.aemeasurable.ennreal_ofReal
    _ ≤ ∫⁻ x, ENNReal.ofReal ((∫ y, M.val i y ∂(M.signals.post i x)) + β 0)
          ∂(M.law.map fun x => x i) := by
        refine lintegral_mono_ae ?_
        filter_upwards [M.ae_mem_types i] with x hx
        have hxc := M.types_subset hx
        have hi : Integrable (fun y => A.payment (fun j => β (y j)) i) (M.signals.post i x) := by
          refine (hpi i x hx x hxc).congr ?_
          filter_upwards [spec.own x] with y hy
          rw [show Function.update (fun j => β (y j)) i (β x) = fun j => β (y j) by
            rw [← hy]; exact Function.update_eq_self i fun j => β (y j)]
        rw [← ofReal_integral_eq_lintegral_ofReal hi
          ((M.ae_post_mem_cube hx i).mono h0)]
        exact ENNReal.ofReal_le_ofReal (hle x hx)
    _ < ⊤ := hmaj.lintegral_lt_top

/-! ### Linkage of the expected price -/

/-- The profile in which bidder `i` has the signal `t` and the others have the signals `w`. -/
noncomputable def placeOwn (i : Fin (k + 2)) (t : ℝ) (w : Fin (k + 1) → ℝ) : Fin (k + 2) → ℝ :=
  fun j => (Fin.cons t w : Fin (k + 2) → ℝ) ((ownFirstPerm i).symm j)

theorem ownFirst_placeOwn (i : Fin (k + 2)) (t : ℝ) (w : Fin (k + 1) → ℝ) :
    ownFirst i (placeOwn i t w) = Fin.cons t w := by
  rw [ownFirst_eq_comp]
  funext j
  simp only [placeOwn, Equiv.symm_apply_apply]

theorem highestRival_placeOwn (i : Fin (k + 2)) (t : ℝ) (w : Fin (k + 1) → ℝ) :
    highestRival (placeOwn i t w) i = orderStat 1 w := by
  rw [← SymmetricModel.topOther_ownFirst, ownFirst_placeOwn, SymmetricModel.topOther_cons]

/-- The own signal enters the profile only at the place `i`. -/
theorem placeOwn_ne {i j : Fin (k + 2)} (h : j ≠ i) (t t' : ℝ) (w : Fin (k + 1) → ℝ) :
    placeOwn i t w j = placeOwn i t' w j := by
  unfold placeOwn
  have h0 : (ownFirstPerm i).symm j ≠ 0 := fun h' => h (by
    have h1 : j = ownFirstPerm i 0 := by rw [← h', Equiv.apply_symm_apply]
    rw [h1]; rfl)
  obtain ⟨l, hl⟩ := Fin.exists_succ_eq.2 h0
  rw [← hl, Fin.cons_succ, Fin.cons_succ]

/-- Integrals over the event `Y₁ < z` given `X_i = x`, through the signals of the others. -/
theorem setIntegral_post {x : ℝ} (hx : x ∈ M.types) (i : Fin (k + 2)) (z : ℝ)
    (h : (Fin (k + 2) → ℝ) → ℝ) :
    ∫ y in {y | highestRival y i < z}, h y ∂(M.signals.post i x) =
      ∫ w in {w : Fin (k + 1) → ℝ | orderStat 1 w < z}, h (placeOwn i x w) ∂(M.belief x) := by
  have hS : MeasurableSet {w : Fin (k + 1) → ℝ | orderStat 1 w < z} :=
    measurableSet_lt (measurable_orderStat 1) measurable_const
  rw [← integral_indicator (measurableSet_rival_lt i z), ← integral_indicator hS,
    M.integral_post' hx i]
  refine integral_congr_ae (.of_forall fun w => ?_)
  change Set.indicator _ h (placeOwn i x w) = _
  simp only [Set.indicator, Set.mem_ofPred_eq, highestRival_placeOwn]

/-- Integrals against the belief over a set, through the joint density. -/
theorem setIntegral_belief {x : ℝ} (hx : x ∈ M.types) {S : Set (Fin (k + 1) → ℝ)}
    (hS : MeasurableSet S) (h : (Fin (k + 1) → ℝ) → ℝ) :
    ∫ w in S, h w ∂(M.belief x) = (∫ w in S, h w * M.f (Fin.cons x w)) / M.marg x := by
  rw [← integral_indicator hS, M.integral_belief hx, ← integral_indicator hS, ← integral_div]
  refine integral_congr_ae (.of_forall fun w => ?_)
  simp only [Set.indicator]
  split_ifs <;> ring

/-- **Conditional expectations given `X_i = x` and `Y₁ < z` are nondecreasing in `x`** (Krishna,
p. 107, "affiliation implies that `W^II(z, ·)` is nondecreasing"): for a function `h` of the
others' signals that is nondecreasing on `[0, ω]`. -/
theorem conditional_mono {h : (Fin (k + 1) → ℝ) → ℝ} (hm : MonotoneOn h (cube (k + 1) M.ω))
    (hmm : Measurable h) {x x' z : ℝ} (hx : x ∈ M.types) (hx' : x' ∈ M.types) (hxx : x ≤ x')
    (hG : 0 < M.highestCdf x z) (hG' : 0 < M.highestCdf x' z)
    (hi : IntegrableOn h {w | orderStat 1 w < z} (M.belief x))
    (hi' : IntegrableOn h {w | orderStat 1 w < z} (M.belief x')) :
    (∫ w in {w | orderStat 1 w < z}, h w ∂(M.belief x)) / M.highestCdf x z ≤
      (∫ w in {w | orderStat 1 w < z}, h w ∂(M.belief x')) / M.highestCdf x' z := by
  set S := {w : Fin (k + 1) → ℝ | orderStat 1 w < z} with hSdef
  have hS : MeasurableSet S := measurableSet_lt (measurable_orderStat 1) measurable_const
  have hSl : IsSublattice S := by
    have e : S = Set.univ.pi fun _ => Set.Iio z := by
      ext w
      rw [Set.mem_univ_pi]
      constructor
      · exact fun h j => lt_of_le_of_lt (le_orderStat_one w j) h
      · intro h
        exact (orderStat_one_lt_iff w z).2 h
    rw [e]; exact isSublattice_pi_linearOrder _ _
  have hcdf : ∀ {t : ℝ}, t ∈ M.types → M.highestCdf t z = (∫ w in S, M.f (Fin.cons t w)) /
      M.marg t := fun {t} ht => by
    have e1 : M.highestCdf t z = (M.belief t).real S := by
      rw [← highestLaw_Iio, SymmetricModel.highestLaw,
        map_measureReal_apply (measurable_orderStat 1) measurableSet_Iio]
      rfl
    have := M.isProbabilityMeasure_belief ht
    rw [e1, ← mul_one ((M.belief t).real S), ← smul_eq_mul, ← setIntegral_const,
      setIntegral_belief ht hS]
    simp only [one_mul]
  have hq : ∀ {t : ℝ}, t ∈ M.types → (∫ w in S, h w ∂(M.belief t)) / M.highestCdf t z =
      condMeanOn (fun p : ℝ × (Fin (k + 1) → ℝ) => M.f (Fin.cons p.1 p.2)) (fun p => h p.2) t S :=
    fun {t} ht => by
      have hmp : 0 < M.marg t := ht
      rw [setIntegral_belief ht hS, hcdf ht, div_div_div_cancel_right₀ hmp.ne']
      rfl
  have hint : ∀ {t : ℝ}, t ∈ M.types → IntegrableOn h S (M.belief t) →
      IntegrableOn (fun w => h w * M.f (Fin.cons t w)) S := fun {t} ht hi => by
    rw [← integrable_indicator_iff hS] at hi ⊢
    refine ((M.integrable_belief_iff ht _).1 hi).congr (.of_forall fun w => ?_)
    simp only [Set.indicator]
    split_ifs <;> simp
  have hpos : ∀ {t : ℝ}, t ∈ M.types → 0 < M.highestCdf t z → 0 < ∫ w in S, M.f (Fin.cons t w) :=
    fun {t} ht h => by
      rw [hcdf ht] at h
      exact (div_pos_iff_of_pos_right ht).1 h
  rw [hq hx, hq hx']
  have hD : IsSublattice ((Set.univ : Set ℝ) ×ˢ cube (k + 1) M.ω) :=
    ⟨fun p hp q hq => ⟨trivial, (isSublattice_cube _ _).supClosed hp.2 hq.2⟩,
      fun p hp q hq => ⟨trivial, (isSublattice_cube _ _).infClosed hp.2 hq.2⟩⟩
  exact condMeanOn_mono (affiliatedLaw_volume_pi _) M.f_aff.fin_cons
    (M.f_meas.comp (measurable_fin_cons _)) (fun _ => M.f_nonneg _) hD
    (MeasurableSet.univ.prod (measurableSet_cube _ _))
    (fun p hp => M.f_zero _ fun hc => hp ⟨trivial, (cons_mem_cube.1 hc).2⟩)
    (fun p hp q hq hpq => hm hp.2 hq.2 hpq.2) (hmm.comp measurable_snd) hxx hS hS
    (strongSetLE_self_iff.2 hSl) (hint hx hi) (hint hx' hi') (hpos hx hG) (hpos hx' hG')

/-- **The linkage of the expected price** (Krishna, p. 107). Consider an auction in which only the
winner pays, and pays an amount nondecreasing in the bids of the others. Because the signals are
affiliated, the expected price on winning with a given bid `β(z)` is nondecreasing in the true
signal `x`. This holds for first-price, second-price and third-price auctions. -/
theorem winPrice_linkage (hA : A.IsMeasurable) (pA : ∀ b i, A.payLose b i = 0)
    (hmono : ∀ i, ∀ b b' : Fin (k + 2) → ℝ, b ≤ b' → b i = b' i → A.payWin b i ≤ A.payWin b' i)
    (h : IsIncreasingEq M A β) (i : Fin (k + 2)) {x x' z : ℝ} (hx : x ∈ M.types)
    (hx' : x' ∈ M.types) (hxx : x ≤ x') (hz : z ∈ closedSupport M.ω)
    (hG : 0 < M.highestCdf x z) (hG' : 0 < M.highestCdf x' z) :
    winPrice M A β i z x ≤ winPrice M A β i z x' := by
  have hβ := h.strict.monotoneOn
  have hB := measurable_indicator_of_monotoneOn hβ
  set B := (closedSupport M.ω).indicator β with hBdef
  have hBe : ∀ s ∈ closedSupport M.ω, B s = β s := fun s hs => Set.indicator_of_mem hs β
  set H : (Fin (k + 1) → ℝ) → ℝ := fun w =>
    A.payWin (Function.update (fun j => B (placeOwn i 0 w j)) i (β z)) i with hH
  have hS : MeasurableSet {w : Fin (k + 1) → ℝ | orderStat 1 w < z} :=
    measurableSet_lt (measurable_orderStat 1) measurable_const
  -- the payment on winning does not depend on the own signal
  have e1 : ∀ t ∈ M.types, ∀ᵐ w ∂(M.belief t),
      A.payWin (Function.update (fun j => β (placeOwn i t w j)) i (β z)) i = H w := by
    intro t ht
    filter_upwards [M.ae_belief_mem_cube t] with w hw
    simp only [hH]
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self]
    · simp only [Function.update_of_ne hj]
      have hc : (Fin.cons t w : Fin (k + 2) → ℝ) ∈ cube (k + 2) M.ω :=
        cons_mem_cube.2 ⟨M.types_subset ht, hw⟩
      rw [placeOwn_ne hj 0 t w]
      exact (hBe _ (mem_cube.1 hc _)).symm
  have e2 : ∀ t ∈ M.types, winPrice M A β i z t =
      (∫ w in {w | orderStat 1 w < z}, H w ∂(M.belief t)) / M.highestCdf t z := by
    intro t ht
    rw [winPrice, winning_probability ht i z, setIntegral_post ht i z]
    congr 1
    exact integral_congr_ae (ae_restrict_of_ae (e1 t ht))
  have e3 : ∀ t ∈ M.types, IntegrableOn H {w | orderStat 1 w < z} (M.belief t) := by
    intro t ht
    have h1 := h.pay_int i t ht z hz
    have h2 := (M.integrable_post_iff ht i fun y =>
      A.payment (Function.update (fun j => β (y ((ownFirstPerm i).symm j))) i (β z)) i).1 (by
        refine h1.congr (.of_forall fun y => ?_)
        simp only [ownFirst_eq_comp, Equiv.apply_symm_apply])
    rw [← integrable_indicator_iff hS]
    refine h2.congr ?_
    have h3 : ∀ᵐ w ∂(M.belief t),
        winProb A.reserve (Function.update (fun j => β (placeOwn i t w j)) i (β z)) i =
          {w : Fin (k + 1) → ℝ | orderStat 1 w < z}.indicator (fun _ => 1) w := by
      have h4 : ∀ᵐ w ∂(M.belief t), orderStat 1 w ≠ z := by
        have := M.highestLaw_absolutelyContinuous t (measure_singleton z)
        rw [SymmetricModel.highestLaw, Measure.map_apply (measurable_orderStat 1)
          (measurableSet_singleton z)] at this
        exact measure_eq_zero_iff_ae_notMem.1 this
      filter_upwards [M.ae_belief_mem_cube t, h4] with w hw hne
      have hc : placeOwn i t w ∈ cube (k + 2) M.ω := (ownFirst_mem_cube i).1 (by
        rw [ownFirst_placeOwn]; exact cons_mem_cube.2 ⟨M.types_subset ht, hw⟩)
      by_cases hlt : orderStat 1 w < z
      · rw [Set.indicator_of_mem (show w ∈ {w | orderStat 1 w < z} from hlt)]
        refine winProb_of_forall_lt (by rw [Function.update_self]; exact h.sold z hz) fun j hj => ?_
        rw [Function.update_self, Function.update_of_ne hj]
        refine h.strict (mem_cube.1 hc j) hz ((highestRival_lt_iff _ i z).1 ?_ j hj)
        rwa [highestRival_placeOwn]
      · rw [Set.indicator_of_notMem (show w ∉ {w | orderStat 1 w < z} from hlt)]
        obtain ⟨j, hj, he⟩ := exists_highestRival_eq (placeOwn i t w) i
        rw [highestRival_placeOwn] at he
        refine winProb_of_lt (j := j) ?_
        rw [Function.update_self, Function.update_of_ne hj, ← he]
        exact h.strict hz (he ▸ mem_cube.1 hc j) (lt_of_le_of_ne (not_lt.1 hlt) hne.symm)
    filter_upwards [e1 t ht, h3] with w h5 h6
    change A.payment (Function.update (fun j => β (placeOwn i t w j)) i (β z)) i = _
    rw [Format.payment, h6, pA, h5]
    simp only [Set.indicator]
    split_ifs <;> simp
  rw [e2 x hx, e2 x' hx']
  have hplace : ∀ j, Measurable fun w : Fin (k + 1) → ℝ => placeOwn i 0 w j := fun j =>
    (measurable_pi_apply ((ownFirstPerm i).symm j)).comp
      ((measurable_fin_cons (k + 1)).comp measurable_prodMk_left)
  refine conditional_mono (fun w hw w' hw' hww => ?_) ((hA.win i).comp ?_) hx hx' hxx hG hG'
    (e3 x hx) (e3 x' hx')
  · refine hmono i _ _ (fun j => ?_) (by simp only [Function.update_self])
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self, le_refl]
    · simp only [Function.update_of_ne hj]
      have hc : ∀ w ∈ cube (k + 1) M.ω, placeOwn i 0 w j ∈ closedSupport M.ω := fun w hw =>
        mem_cube.1 (cons_mem_cube.2 ⟨M.zero_mem_closedSupport, hw⟩ :
          (Fin.cons 0 w : Fin (k + 2) → ℝ) ∈ cube (k + 2) M.ω) _
      rw [hBe _ (hc w hw), hBe _ (hc w' hw')]
      refine hβ (hc w hw) (hc w' hw') ?_
      have : (Fin.cons 0 w : Fin (k + 2) → ℝ) ≤ Fin.cons 0 w' :=
        Fin.cons_le_cons.2 ⟨le_rfl, hww⟩
      exact this _
  · refine Measurable.of_eval fun j => ?_
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self]; exact measurable_const
    · simp only [Function.update_of_ne hj]; exact hB.comp (hplace j)

/-! ### Condition (2) of Proposition 7.1 -/

/-- In an auction in which only the winner pays, no type expects to pay more than `v(x, x)` on
winning. The type `x` could act like `0`, win with probability zero, and pay nothing. -/
theorem winPrice_le_value (pA : ∀ b i, A.payLose b i = 0) (h : IsIncreasingEq M A β)
    (hv : M.IsReducedValue v) (i : Fin (k + 2)) {x : ℝ} (hx : x ∈ M.types)
    (hG : 0 < M.highestCdf x x) : winPrice M A β i x x ≤ v x x := by
  have hxc := M.types_subset hx
  have h0 := M.zero_mem_closedSupport
  have h1 := h.incentive hv i hx h0
  rw [mimicPay_eq_mul_winPrice pA h.strict h.sold hx h0 i,
    mimicPay_eq_mul_winPrice pA h.strict h.sold hx hxc i,
    SymmetricModel.highestCdf_of_nonpos hx le_rfl, zero_mul, winValue, Set.Ioc_self,
    Measure.restrict_empty, integral_zero_measure] at h1
  have := M.isProbabilityMeasure_highestLaw hx
  have h2 : winValue M v x x ≤ v x x * M.highestCdf x x := by
    have hv0 := hv.nonneg hxc hxc
    calc winValue M v x x ≤ ∫ _ in Set.Ioc 0 x, v x x ∂(M.highestLaw x) := by
          refine setIntegral_mono_ae_restrict (SymmetricModel.integrable_v hv hx).1.integrableOn
            (integrable_const _).integrableOn ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc,
            ae_restrict_of_ae (M.ae_highestLaw hx)] with s hs hs'
          exact hv.mono x hxc x hxc s hs'.1 x hxc le_rfl hs.2
      _ = (M.highestLaw x).real (Set.Ioc 0 x) * v x x := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ M.highestCdf x x * v x x := by
          refine mul_le_mul_of_nonneg_right (measureReal_mono ?_) hv0
          exact Set.Ioc_subset_Iic_self
      _ = _ := mul_comm _ _
  nlinarith

/-- **Condition (2) of Proposition 7.1** (Krishna, p. 106), `W^A(0, 0) = 0`, holds as a limit in
every auction in which only the winner pays a nonnegative price, if `v(x, x) → 0` as `x → 0`. -/
theorem winPrice_tendsto_zero (pA : ∀ b i, A.payLose b i = 0) (h : IsIncreasingEq M A β)
    (hv : M.IsReducedValue v) (i : Fin (k + 2)) (hty : ∀ x ∈ openSupport M.ω, x ∈ M.types)
    (hG : ∀ x ∈ openSupport M.ω, 0 < M.highestCdf x x)
    (hW0 : ∀ x ∈ openSupport M.ω, 0 ≤ winPrice M A β i x x)
    (hv0 : Tendsto (fun x => v x x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    Tendsto (fun x => winPrice M A β i x x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hev : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0), x ∈ openSupport M.ω := by
    obtain ⟨c, hc0, hc⟩ := EReal.lt_iff_exists_real_btwn.1 M.ω_pos
    have hc0' : (0 : ℝ) < c := by exact_mod_cast hc0
    filter_upwards [Ioo_mem_nhdsGT hc0'] with x hx
    exact ⟨hx.1, lt_trans (by exact_mod_cast hx.2) hc⟩
  refine squeeze_zero' (hev.mono hW0) (hev.mono fun x hx => ?_) hv0
  exact winPrice_le_value pA h hv i (hty x hx) (hG x hx)

/-! ### First-price and second-price auctions -/

theorem firstPrice_bounds (b : Fin (k + 2) → ℝ) (hb : ∀ j, 0 ≤ b j) (i : Fin (k + 2)) :
    0 ≤ (firstPrice _ 0).payment b i ∧ (firstPrice _ 0).payment b i ≤ b i := by
  have h1 := winProb_nonneg (0 : ℝ) b i
  have h2 := winProb_le_one (0 : ℝ) b i
  have h3 := hb i
  simp only [Format.payment, firstPrice, mul_zero, add_zero]
  exact ⟨mul_nonneg h1 h3, mul_le_of_le_one_left h3 h2⟩

theorem secondPrice_bounds (b : Fin (k + 2) → ℝ) (hb : ∀ j, 0 ≤ b j) (i : Fin (k + 2)) :
    0 ≤ (secondPrice _ 0).payment b i ∧ (secondPrice _ 0).payment b i ≤ b i := by
  have h1 := winProb_nonneg (0 : ℝ) b i
  have h2 := winProb_le_one (0 : ℝ) b i
  have h3 := hb i
  simp only [Format.payment, secondPrice, mul_zero, add_zero]
  refine ⟨mul_nonneg h1 (le_max_left _ _), ?_⟩
  by_cases h : highestRival b i ≤ b i
  · exact (mul_le_of_le_one_left (le_max_left _ _) h2).trans (max_le h3 h)
  · obtain ⟨j, hj, he⟩ := exists_highestRival_eq b i
    rw [winProb_of_lt (j := j) (by rw [← he]; exact not_le.1 h), zero_mul]
    exact h3

/-- The first-price auction satisfies the hypotheses of the linkage principle. -/
theorem firstPrice_isIncreasingEq (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular)
    (hd : StrictMonoOn (fun x => v x x) (closedSupport M.ω)) :
    IsIncreasingEq M (firstPrice _ 0) (M.firstPriceBid v) := by
  obtain ⟨-, h1, -, h2⟩ := SymmetricModel.firstPriceBid_properties hv hR
  exact isIncreasingEq_of_bounds (firstPrice_isMeasurable 0) firstPrice_bounds (h2 hd).1
    (fun s hs => (h1 s hs).1) (fun s hs => (h1 s hs).1) (SymmetricModel.proposition_6_3 hv hR hd)

/-- The second-price auction satisfies the hypotheses of the linkage principle. -/
theorem secondPrice_isIncreasingEq (hv : M.IsReducedValue v)
    (hd : StrictMonoOn (fun x => v x x) (closedSupport M.ω)) :
    IsIncreasingEq M (secondPrice _ 0) fun x => v x x :=
  isIncreasingEq_of_bounds (secondPrice_isMeasurable 0) secondPrice_bounds hd
    hv.diag_nonneg hv.diag_nonneg (SymmetricModel.proposition_6_1 hv hd)

/-- **`W^I(z, x) = β^I(z)`** (Krishna, p. 107) for every strategy `β`. Hence `W₂^I = 0`. -/
theorem winPrice_firstPrice (r : ℝ) (β : ℝ → ℝ) (i : Fin (k + 2)) {x z : ℝ} (hx : x ∈ M.types)
    (hG : 0 < M.highestCdf x z) : winPrice M (firstPrice _ r) β i z x = β z := by
  rw [winPrice, winning_probability hx i z]
  simp only [firstPrice, Function.update_self]
  rw [setIntegral_const, winning_probability hx i z, smul_eq_mul, mul_div_cancel_left₀ _ hG.ne']

/-- **`W^II(z, x) = E[β^II(Y₁) | X₁ = x, Y₁ < z]`** (Krishna, p. 107), for every nondecreasing and
nonnegative strategy `β`. -/
theorem winPrice_secondPrice (hβ : MonotoneOn β (closedSupport M.ω))
    (hβ0 : ∀ s ∈ closedSupport M.ω, 0 ≤ β s) (i : Fin (k + 2)) {x : ℝ} (z : ℝ)
    (hx : x ∈ M.types) : winPrice M (secondPrice _ 0) β i z x =
      (∫ s in Set.Iio z, β s ∂(M.highestLaw x)) / M.highestCdf x z := by
  rw [winPrice, winning_probability hx i z]
  congr 1
  have hm := SymmetricModel.aestronglyMeasurable_highestLaw hβ hx
  rw [← map_highestRival_post hx i] at hm ⊢
  rw [setIntegral_map measurableSet_Iio hm (measurable_highestRival i).aemeasurable]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [M.ae_post_mem_cube hx i] with y hy
  simp only [secondPrice]
  rw [highestRival_update, highestRival_comp hβ hy i]
  exact max_eq_right (hβ0 _ (highestRival_mem hy i))

/-- The linkage in the second-price auction: `W^II(z, ·)` is nondecreasing. -/
theorem secondPrice_linkage (hv : M.IsReducedValue v)
    (hd : StrictMonoOn (fun x => v x x) (closedSupport M.ω)) (i : Fin (k + 2)) {x x' z : ℝ}
    (hx : x ∈ M.types) (hx' : x' ∈ M.types) (hxx : x ≤ x') (hz : z ∈ closedSupport M.ω)
    (hG : 0 < M.highestCdf x z) (hG' : 0 < M.highestCdf x' z) :
    winPrice M (secondPrice _ 0) (fun x => v x x) i z x ≤
      winPrice M (secondPrice _ 0) (fun x => v x x) i z x' := by
  refine winPrice_linkage (secondPrice_isMeasurable 0) (fun _ _ => rfl) (fun i b b' hb _ => ?_)
    (secondPrice_isIncreasingEq hv hd) i hx hx' hxx hz hG hG'
  refine max_le_max le_rfl ((highestRival_le_iff b i _).2 fun j hj => (hb j).trans ?_)
  exact (highestRival_le_iff b' i _).1 le_rfl j hj

/-- **Every auction in which only the winner pays, and pays a nonnegative amount nondecreasing in
the bids of the others, yields at least the revenue of the first-price auction** (Krishna,
pp. 107-108). This is the linkage principle combined with affiliation, for actual auctions. -/
theorem claim_7_firstPrice_lowest (hA : A.IsMeasurable) (pA : ∀ b i, A.payLose b i = 0)
    (hmono : ∀ i, ∀ b b' : Fin (k + 2) → ℝ, b ≤ b' → b i = b' i → A.payWin b i ≤ A.payWin b' i)
    (h : IsIncreasingEq M A β) (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular)
    (hd : StrictMonoOn (fun x => v x x) (closedSupport M.ω))
    (hW0 : ∀ i, ∀ x ∈ openSupport M.ω, 0 ≤ winPrice M A β i x x) :
    M.expRevenue (firstPrice _ 0) (M.firstPriceBid v) ≤ M.expRevenue A β ∧
      ∀ i, ∀ x ∈ openSupport M.ω, M.firstPriceBid v x ≤ winPrice M A β i x x :=
  firstPrice_revenue_le h (firstPrice_isIncreasingEq hv hR hd) pA hv hR hW0
    fun i z hz x hx hzx => winPrice_linkage hA pA hmono h i (hR.types z hz) (hR.types x hx) hzx
      (openSupport_subset_closedSupport _ hx)
      ((hR.cdf_pos z hz).trans_le (SymmetricModel.highestCdf_mono (hR.types z hz) hzx))
      (hR.cdf_pos x hx)

/-- **The first application of the linkage principle** (Krishna, pp. 107-108): the revenue ranking
of the second-price and the first-price auction, Proposition 6.5, from the linkage principle. -/
theorem claim_7_secondPrice_firstPrice (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular)
    (hd : StrictMonoOn (fun x => v x x) (closedSupport M.ω)) :
    M.expRevenue (firstPrice _ 0) (M.firstPriceBid v) ≤
      M.expRevenue (secondPrice _ 0) fun x => v x x := by
  refine (claim_7_firstPrice_lowest (secondPrice_isMeasurable 0) (fun _ _ => rfl)
    (fun i b b' hb _ => ?_) (secondPrice_isIncreasingEq hv hd) hv hR hd fun i x hx => ?_).1
  · refine max_le_max le_rfl ((highestRival_le_iff b i _).2 fun j hj => (hb j).trans ?_)
    exact (highestRival_le_iff b' i _).1 le_rfl j hj
  · exact div_nonneg (integral_nonneg fun y => le_max_left _ _) measureReal_nonneg

end Krishna.LinkagePrinciple
