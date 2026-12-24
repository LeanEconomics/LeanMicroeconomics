/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaLinkagePrinciple.PublicModel

/-!
# Public information in second-price and English auctions

Krishna, *Auction Theory*, §7.2 (pp. 108-110). The book states that the release of public
information also raises the revenue in second-price and English auctions, and omits the proofs.

* `PublicModel.publicRevenue R`: the expected revenue `E[R(S)]` if the revenue is `R(s)` given the
  public signal `s`.
* `publicRevenue_eq_joint`: for sealed-bid auctions this is the expectation, under the joint law of
  `(S, X₁, ..., X_N)`, of the sum of the actual payments.
* `revenue_le_public`: a comparison of expected payments type by type gives the ranking.
* `claim_7_public_secondPrice`: the second-price auction. The payment `v(Y₁, Y₁)` of the winner is
  replaced by `v̂(S, Y₁, Y₁)`, and `E[v̂(S, y, y) | X₁ = x, Y₁ = y] ≥ v(y, y)` for `y ≤ x`.
* `claim_7_public_english`: the English auction. The payment `ū(Y₁, Y₁, Y₂, ..., Y_{N-1})` is
  replaced by `u(S, Y₁, Y₁, Y₂, ..., Y_{N-1})`.
-/

namespace Krishna.LinkagePrinciple

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

/-- Integration over the first signal and over the others. -/
theorem lintegral_fin_cons {n : ℕ} {K : (Fin (n + 1) → ℝ) → ENNReal} (hK : Measurable K) :
    ∫⁻ x, K x = ∫⁻ t, ∫⁻ w, K (Fin.cons t w) := by
  have mp : MeasurePreserving (fun y : Fin (n + 1) → ℝ => (y 0, Fin.tail y)) volume volume :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
  have hKc : Measurable fun q : ℝ × (Fin n → ℝ) => K (Fin.cons q.1 q.2) :=
    hK.comp (measurable_fin_cons n)
  have e := mp.lintegral_comp hKc
  simp only [Fin.cons_self_tail] at e
  rw [e, Measure.volume_eq_prod, lintegral_prod _ hKc.aemeasurable]

namespace PublicModel

variable {k : ℕ} {P : PublicModel k} {M : SymmetricModel k}

/-- **The expected revenue when the public signal is always revealed** (Krishna, p. 108):
`E[R(S)]`, where `R(s)` is the expected revenue given `S = s`. -/
noncomputable def publicRevenue (P : PublicModel k) (R : ∀ s, s ∈ P.states → ℝ) : ℝ := by
  classical
  exact ∫ s, if hs : s ∈ P.states then R s hs * P.stateDensity s else 0

/-- For a sealed-bid auction and strategies `β(s, x)`, the expected revenue is the expectation of
the sum of the payments under the joint law of the public signal and the signals. -/
theorem publicRevenue_eq_joint (A : Format (Fin (k + 2))) (β : ℝ → ℝ → ℝ)
    (hi : Integrable fun p : ℝ × (Fin (k + 2) → ℝ) =>
      A.revenueAt (fun j => β p.1 (p.2 j)) * P.f p.1 p.2) :
    P.publicRevenue (fun s hs => (P.given s hs).expRevenue A (β s)) =
      ∫ p : ℝ × (Fin (k + 2) → ℝ), A.revenueAt (fun j => β p.1 (p.2 j)) * P.f p.1 p.2 := by
  rw [Measure.volume_eq_prod, integral_prod _ (by rwa [Measure.volume_eq_prod] at hi)]
  refine integral_congr_ae ?_
  filter_upwards [ae_states (P := P)] with s h0
  by_cases hs : s ∈ P.states
  · simp only [hs, ↓reduceDIte]
    unfold SymmetricModel.expRevenue SymmetricModel.law
    rw [integral_withDensity_ofReal_eq (P.given s hs).f_meas (P.given s hs).f_nonneg,
      ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change A.revenueAt (fun j => β s (x j)) * (P.f s x / P.stateDensity s) * P.stateDensity s = _
    rw [mul_assoc, div_mul_cancel₀ _ hs.1.ne']
  · simp only [hs, ↓reduceDIte]
    refine (integral_eq_zero_of_ae ((h0 hs).mono fun x hx => ?_)).symm
    simp only [hx, mul_zero, Pi.zero_apply]

/-- **From payments type by type to the value of public information.** Suppose that the expected
revenue without public information is `N ∫ g_M` and the revenue given `s` is `N ∫ g(s, ·)` divided
by the density of `s`, that the payments `g(s, ·)` are at most the values on average, and that for
almost every type `t` the expected payment is higher with public information. Then the expected
revenue with public information is finite and at least the revenue without. -/
theorem revenue_le_public {R : ∀ s, s ∈ P.states → ℝ} {RM : ℝ} {gM : (Fin (k + 2) → ℝ) → ℝ}
    {g : ℝ → (Fin (k + 2) → ℝ) → ℝ}
    (hg : Measurable fun p : ℝ × (Fin (k + 2) → ℝ) => g p.1 p.2) (hg0 : ∀ s x, 0 ≤ g s x)
    (hoff : ∀ s, s ∉ P.states → ∀ x, g s x = 0)
    (hgu : ∀ s, ∫⁻ x, ENNReal.ofReal (g s x) ≤ ∫⁻ x, ENNReal.ofReal (P.u s x * P.f s x))
    (hR : ∀ s hs, R s hs * P.stateDensity s = (k + 2) * ∫ x, g s x) (hgM : Measurable gM)
    (hgM0 : ∀ x, 0 ≤ gM x) (hRM : RM = (k + 2) * ∫ x, gM x)
    (key : ∀ᵐ t, ∫⁻ w : Fin (k + 1) → ℝ, ENNReal.ofReal (gM (Fin.cons t w)) ≤
      ∫⁻ w : Fin (k + 1) → ℝ, ∫⁻ s, ENNReal.ofReal (g s (Fin.cons t w))) :
    (Integrable fun s => ∫ x, g s x) ∧ P.publicRevenue R = (k + 2) * ∫ s, ∫ x, g s x ∧
      RM ≤ P.publicRevenue R := by
  have hgE : Measurable fun p : ℝ × (Fin (k + 2) → ℝ) => ENNReal.ofReal (g p.1 p.2) :=
    hg.ennreal_ofReal
  have hufm : Measurable fun p : ℝ × (Fin (k + 2) → ℝ) => P.u p.1 p.2 * P.f p.1 p.2 :=
    P.u_meas.mul P.f_meas
  -- the total payment is finite
  have hT : ∫⁻ p : ℝ × (Fin (k + 2) → ℝ), ENNReal.ofReal (g p.1 p.2) < ⊤ := by
    rw [Measure.volume_eq_prod, lintegral_prod _ hgE.aemeasurable]
    refine (lintegral_mono fun s => hgu s).trans_lt ?_
    have h1 := P.u_int.lintegral_lt_top
    rwa [Measure.volume_eq_prod, lintegral_prod _ hufm.ennreal_ofReal.aemeasurable] at h1
  have hgi : Integrable fun p : ℝ × (Fin (k + 2) → ℝ) => g p.1 p.2 :=
    ⟨hg.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall fun p => hg0 _ _)).2 hT⟩
  have hgi' : Integrable (fun p : ℝ × (Fin (k + 2) → ℝ) => g p.1 p.2) (volume.prod volume) := by
    rwa [Measure.volume_eq_prod] at hgi
  have e1 : P.publicRevenue R = (k + 2) * ∫ s, ∫ x, g s x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun s => ?_)
    by_cases hs : s ∈ P.states
    · simp only [hs, ↓reduceDIte]; exact hR s hs
    · simp only [hs, ↓reduceDIte]
      simp only [hoff s hs, integral_zero, mul_zero]
  refine ⟨hgi'.integral_prod_left, e1, ?_⟩
  rw [e1, hRM]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← integral_prod _ hgi', ← Measure.volume_eq_prod,
    integral_eq_lintegral_of_nonneg_ae (.of_forall hgM0) hgM.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun p => hg0 _ _) hg.aestronglyMeasurable]
  refine ENNReal.toReal_mono hT.ne ?_
  rw [lintegral_fin_cons hgM.ennreal_ofReal]
  refine (lintegral_mono_ae key).trans (le_of_eq ?_)
  have hsw : ∫⁻ p : ℝ × (Fin (k + 2) → ℝ), ENNReal.ofReal (g p.1 p.2) =
      ∫⁻ x, ∫⁻ s, ENNReal.ofReal (g s x) := by
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ hgE.aemeasurable]
  rw [hsw, lintegral_fin_cons (K := fun x => ∫⁻ s, ENNReal.ofReal (g s x))
    (hgE.comp measurable_swap).lintegral_prod_right']

/-- For almost every profile the joint density vanishes at almost all public signals outside of
`states`. -/
theorem ae_states_swap : ∀ᵐ t, ∀ᵐ w : Fin (k + 1) → ℝ, ∀ᵐ s, s ∉ P.states →
    P.f s (Fin.cons t w) = 0 := by
  set K : ℝ × (Fin (k + 2) → ℝ) → ENNReal := fun p =>
    P.statesᶜ.indicator (fun s => ENNReal.ofReal (P.f s p.2)) p.1 with hK
  have hKm : Measurable K :=
    P.f_meas.ennreal_ofReal.indicator (measurable_fst measurableSet_states.compl)
  have hKoff : ∀ s, s ∉ P.states → ∀ x, K (s, x) = ENNReal.ofReal (P.f s x) := fun s hs x =>
    Set.indicator_of_mem (show s ∈ P.statesᶜ from hs) fun s => ENNReal.ofReal (P.f s x)
  have h0 : ∫⁻ s, ∫⁻ x, K (s, x) = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_states (P := P)] with s hs
    by_cases h : s ∈ P.states
    · refine (lintegral_congr fun x => ?_).trans lintegral_zero
      exact Set.indicator_of_notMem (Set.notMem_compl_iff.2 h) _
    · refine (lintegral_congr_ae ((hs h).mono fun x hx => ?_)).trans lintegral_zero
      simp only [hKoff s h x, hx, ENNReal.ofReal_zero]
  rw [lintegral_lintegral_swap hKm.aemeasurable,
    lintegral_fin_cons (K := fun x => ∫⁻ s, K (s, x))
      (hKm.comp measurable_swap).lintegral_prod_right'] at h0
  have hc : Measurable fun a : (ℝ × (Fin (k + 1) → ℝ)) × ℝ =>
      (a.2, (Fin.cons a.1.1 a.1.2 : Fin (k + 2) → ℝ)) :=
    measurable_snd.prodMk ((measurable_fin_cons (k + 1)).comp measurable_fst)
  have m2 : Measurable fun a : ℝ × (Fin (k + 1) → ℝ) => ∫⁻ s, K (s, Fin.cons a.1 a.2) :=
    (hKm.comp hc).lintegral_prod_right'
  rw [lintegral_eq_zero_iff m2.lintegral_prod_right'] at h0
  filter_upwards [h0] with t ht
  have ht' : ∫⁻ w : Fin (k + 1) → ℝ, ∫⁻ s, K (s, Fin.cons t w) = 0 := ht
  have m3 : Measurable fun w : Fin (k + 1) → ℝ => ∫⁻ s, K (s, Fin.cons t w) :=
    m2.comp measurable_prodMk_left
  rw [lintegral_eq_zero_iff m3] at ht'
  filter_upwards [ht'] with w hw
  have hw' : ∫⁻ s, K (s, Fin.cons t w) = 0 := hw
  have m4 : Measurable fun s => K (s, Fin.cons t w) :=
    hKm.comp (measurable_id.prodMk measurable_const)
  rw [lintegral_eq_zero_iff m4] at hw'
  filter_upwards [hw'] with s hs hsS
  have hs' : K (s, Fin.cons t w) = 0 := hs
  rw [hKoff s hsS] at hs'
  exact le_antisymm (ENNReal.ofReal_eq_zero.1 hs') (P.f_nonneg _ _)

/-! ### The English auction -/

/-- The integral under the law of the signals given `S = s`, through the joint density. -/
theorem integral_law_given {s : ℝ} (hs : s ∈ P.states) (h : (Fin (k + 2) → ℝ) → ℝ) :
    (∫ x, h x ∂(P.given s hs).law) * P.stateDensity s = ∫ x, h x * P.f s x := by
  unfold SymmetricModel.law
  rw [integral_withDensity_ofReal_eq (P.given s hs).f_meas (P.given s hs).f_nonneg,
    ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change h x * (P.f s x / P.stateDensity s) * P.stateDensity s = _
  rw [mul_assoc, div_mul_cancel₀ _ hs.1.ne']

theorem integral_law_model (M : SymmetricModel k) (h : (Fin (k + 2) → ℝ) → ℝ) :
    ∫ x, h x ∂M.law = ∫ x, h x * M.f x := by
  unfold SymmetricModel.law
  exact integral_withDensity_ofReal_eq M.f_meas M.f_nonneg _

/-- Almost no profile has a zero signal. -/
theorem ae_ne_zero (n : ℕ) (j : Fin n) : ∀ᵐ x : Fin n → ℝ, x j ≠ 0 := by
  have h := (Measure.quasiMeasurePreserving_eval
    (fun _ : Fin n => (volume : Measure ℝ)) j).preimage_null (measure_singleton (0 : ℝ))
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with x hx using hx

/-- The payment of the first bidder in the English auction with the public signal `s`:
`u(s, Y₁, Y₁, Y₂, ..., Y_{N-1})` if he wins. -/
noncomputable def englishAmount (P : PublicModel k) (s : ℝ) (x : Fin (k + 2) → ℝ) : ℝ :=
  if SymmetricModel.topOther x < x 0 then
    P.u s (Fin.cons (SymmetricModel.topOther x) (Fin.tail x)) else 0

theorem measurable_englishAmount :
    Measurable fun p : ℝ × (Fin (k + 2) → ℝ) => P.englishAmount p.1 p.2 := by
  refine Measurable.ite (measurableSet_lt (SymmetricModel.measurable_topOther.comp measurable_snd)
    ((measurable_pi_apply 0).comp measurable_snd)) ?_ measurable_const
  exact P.u_meas.comp (measurable_fst.prodMk
    (SymmetricModel.measurable_consTop.comp measurable_snd))

theorem consTop_mem {ω : EReal} {x : Fin (k + 2) → ℝ} (hx : x ∈ cube (k + 2) ω) :
    (Fin.cons (SymmetricModel.topOther x) (Fin.tail x) : Fin (k + 2) → ℝ) ∈ cube (k + 2) ω := by
  refine cons_mem_cube.2 ⟨?_, mem_cube.2 fun j => mem_cube.1 hx _⟩
  have : SymmetricModel.topOther x = highestRival x 0 := by
    rw [← SymmetricModel.topOther_ownFirst, ownFirst_first]
  rw [this]
  exact highestRival_mem hx 0

/-- The payment in the English auction is nonnegative and at most the value of the winner. -/
theorem englishAmount_bounds (s : ℝ) (x : Fin (k + 2) → ℝ) :
    0 ≤ P.englishAmount s x * P.f s x ∧ P.englishAmount s x * P.f s x ≤ P.u s x * P.f s x := by
  by_cases h : s ∈ closedSupport P.ωS ∧ x ∈ cube (k + 2) P.ω
  · unfold englishAmount
    split_ifs with hx
    · refine ⟨mul_nonneg (u_nonneg h.1 (consTop_mem h.2)) (P.f_nonneg _ _),
        mul_le_mul_of_nonneg_right ?_ (P.f_nonneg _ _)⟩
      refine P.u_mono s h.1 s h.1 _ (consTop_mem h.2) _ h.2 le_rfl fun j => ?_
      refine Fin.cases ?_ (fun j => ?_) j
      · exact hx.le
      · exact le_rfl
    · rw [zero_mul]; exact ⟨le_rfl, uf_nonneg s x⟩
  · simp only [P.f_zero s x h, mul_zero, le_refl, and_self]

/-- **`E[u(S, y₁, w) | X = (t, w)] ≥ ū(y₁, w)`** for `y₁ = max w < t`: a higher signal of the winner
is good news about the public signal. Here `ū` is the value without public information. -/
theorem IsHidden.english_step (h : P.IsHidden M)
    (hpos : ∀ y ∈ openSupport M.ω, 0 < M.f fun _ => y) {t m : ℝ} {w : Fin (k + 1) → ℝ}
    (hmo : 0 < m) (hw : ∀ j, w j ≤ m) (hmt : m < t) :
    M.u (Fin.cons m w) * M.f (Fin.cons t w) ≤
      ∫ s, P.u s (Fin.cons m w) * P.f s (Fin.cons t w) ∧
    Integrable fun s => P.u s (Fin.cons m w) * P.f s (Fin.cons t w) := by
  have hne : ∀ {a : ℝ}, 0 < a → (Fin.cons a w : Fin (k + 2) → ℝ) ≠ fun _ => 0 := fun ha h' => by
    have := congrFun h' 0
    simp only [Fin.cons_zero] at this
    exact ha.ne' this
  have hXY : (Fin.cons m w : Fin (k + 2) → ℝ) ≤ Fin.cons t w :=
    Fin.cons_le_cons.2 ⟨hmt.le, le_rfl⟩
  rcases (M.f_nonneg (Fin.cons t w)).eq_or_lt with h0 | h0
  · -- the event has density zero for almost every public signal
    have h1 : ∀ᵐ s, P.f s (Fin.cons t w) = 0 := by
      have := h.density (Fin.cons t w)
      rw [← h0] at this
      exact (integral_eq_zero_iff_of_nonneg (fun s => P.f_nonneg s _) (h.int _)).1 this.symm
    have h2 : (fun s => P.u s (Fin.cons m w) * P.f s (Fin.cons t w)) =ᵐ[volume] fun _ => 0 :=
      h1.mono fun s hs => by simp only [hs, mul_zero]
    rw [← h0, mul_zero, integral_congr_ae h2, integral_zero]
    exact ⟨le_rfl, (integrable_zero _ _ _).congr h2.symm⟩
  have hY : (Fin.cons t w : Fin (k + 2) → ℝ) ∈ cube (k + 2) M.ω := by
    by_contra hc; rw [M.f_zero _ hc] at h0; exact lt_irrefl _ h0
  have htc := (cons_mem_cube.1 hY).1
  have hmO := mem_open_of_lt hmo hmt htc
  have hX : (Fin.cons m w : Fin (k + 2) → ℝ) ∈ cube (k + 2) M.ω :=
    cons_mem_cube.2 ⟨openSupport_subset_closedSupport _ hmO, (cons_mem_cube.1 hY).2⟩
  -- the profile `(m, w)` has positive density as well
  have hX0 : 0 < M.f (Fin.cons m w) := by
    have h1 := M.f_aff (Fin.cons t w) fun _ => m
    have h2 : (Fin.cons t w : Fin (k + 2) → ℝ) ⊓ (fun _ => m) = Fin.cons m w := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [hmt.le]
      · simp [hw j]
    rw [h2] at h1
    have h3 := (mul_pos h0 (hpos m hmO)).trans_le h1
    exact (pos_iff_pos_of_mul_pos h3).1 (lt_of_le_of_ne (M.f_nonneg _) fun h4 => by
      rw [← h4, zero_mul] at h3; exact lt_irrefl _ h3)
  rw [h.ω_eq] at hX hY
  have hmeas : Measurable fun q : ℝ × ℝ => (q.2, (Fin.cons q.1 w : Fin (k + 2) → ℝ)) :=
    measurable_snd.prodMk ((measurable_fin_cons (k + 1)).comp
      (measurable_fst.prodMk measurable_const))
  have hum : Measurable fun s => P.u s (Fin.cons m w) :=
    P.u_meas.comp (measurable_id.prodMk measurable_const)
  have hfm : ∀ x, Measurable fun s => P.f s x := fun x =>
    P.f_meas.comp (measurable_id.prodMk measurable_const)
  have i2 : Integrable fun s => P.u s (Fin.cons m w) * P.f s (Fin.cons t w) := by
    refine (h.int_u _ (hne (hmo.trans hmt))).mono' (hum.mul (hfm _)).aestronglyMeasurable
      (.of_forall fun s => ?_)
    by_cases hs : s ∈ closedSupport P.ωS
    · rw [Real.norm_of_nonneg (mul_nonneg (u_nonneg hs hX) (P.f_nonneg _ _))]
      exact mul_le_mul_of_nonneg_right (P.u_mono s hs s hs _ hX _ hY le_rfl hXY)
        (P.f_nonneg _ _)
    · simp only [P.f_zero s _ fun hc => hs hc.1, mul_zero, norm_zero, le_refl]
  refine ⟨?_, i2⟩
  have hD : IsSublattice ((Set.univ : Set ℝ) ×ˢ closedSupport P.ωS) :=
    ⟨fun p hp q hq => ⟨trivial, LinearOrder.supClosed _ hp.2 hq.2⟩,
      fun p hp q hq => ⟨trivial, LinearOrder.infClosed _ hp.2 hq.2⟩⟩
  have key := condMeanOn_mono (α := ℝ) (β := ℝ)
    (f := fun q => P.f q.2 (Fin.cons q.1 w : Fin (k + 2) → ℝ))
    (γ := fun q => P.u q.2 (Fin.cons m w : Fin (k + 2) → ℝ)) (D := Set.univ ×ˢ closedSupport P.ωS)
    (affiliatedLaw_of_linearOrder volume)
    (P.f_aff.comp (φ := fun q : ℝ × ℝ => (q.2, (Fin.cons q.1 w : Fin (k + 2) → ℝ)))
      (fun p q => by
        refine Prod.ext rfl ?_
        funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp)
      (fun p q => by
        refine Prod.ext rfl ?_
        funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp))
    (P.f_meas.comp hmeas) (fun _ => P.f_nonneg _ _) hD
    (MeasurableSet.univ.prod (measurableSet_closedSupport _))
    (fun p hp => P.f_zero _ _ fun hc => hp ⟨trivial, hc.1⟩)
    (fun p hp q hq hpq => P.u_mono _ hp.2 _ hq.2 _ hX _ hX hpq.2 le_rfl)
    (P.u_meas.comp (measurable_snd.prodMk measurable_const)) hmt.le MeasurableSet.univ
    MeasurableSet.univ (strongSetLE_self_iff.2 ⟨supClosed_univ, infClosed_univ⟩)
    (h.int_u _ (hne hmo)).integrableOn i2.integrableOn
    (by rw [setIntegral_univ]; exact hX0.trans_eq (h.density _))
    (by rw [setIntegral_univ]; exact h0.trans_eq (h.density _))
  unfold condMeanOn at key
  simp only [setIntegral_univ] at key
  rw [← h.density, ← h.density, ← h.value _ (hne hmo), mul_div_cancel_right₀ _ hX0.ne',
    le_div_iff₀ h0] at key
  exact key

/-- **Public information raises the revenue of the English auction** (Krishna, p. 110; the proof is
omitted in the book). The revenues are those of the equilibria of Proposition 6.2, without public
information and given each public signal. The hypothesis is that the density of the signals is
positive on the diagonal. -/
theorem claim_7_public_english (h : P.IsHidden M) (hu : M.StrictTogether)
    (huS : ∀ s hs, (P.given s hs).StrictTogether)
    (hpos : ∀ y ∈ openSupport M.ω, 0 < M.f fun _ => y) :
    M.englishRevenue ≤ P.publicRevenue fun s hs => (P.given s hs).englishRevenue := by
  set g : ℝ → (Fin (k + 2) → ℝ) → ℝ := fun s x =>
    P.states.indicator (fun s => P.englishAmount s x * P.f s x) s with hgdef
  have hgon : ∀ s ∈ P.states, ∀ x, g s x = P.englishAmount s x * P.f s x := fun s hs x =>
    Set.indicator_of_mem hs _
  have hgoff : ∀ s, s ∉ P.states → ∀ x, g s x = 0 := fun s hs x => Set.indicator_of_notMem hs _
  have hg : Measurable fun p : ℝ × (Fin (k + 2) → ℝ) => g p.1 p.2 := by
    have h1 := (measurable_englishAmount (P := P)).mul P.f_meas
    exact h1.indicator (measurable_fst measurableSet_states)
  have hbd : ∀ s x, 0 ≤ g s x ∧ g s x ≤ P.u s x * P.f s x := fun s x => by
    by_cases hs : s ∈ P.states
    · rw [hgon s hs x]; exact englishAmount_bounds s x
    · rw [hgoff s hs x]; exact ⟨le_rfl, uf_nonneg s x⟩
  have hbM : ∀ x, 0 ≤ M.englishPay x * M.f x := fun x => by
    by_cases hx : x ∈ cube (k + 2) M.ω
    · exact mul_nonneg (SymmetricModel.englishPay_le hx).1 (M.f_nonneg x)
    · rw [M.f_zero x hx, mul_zero]
  refine (revenue_le_public (gM := fun x => M.englishPay x * M.f x) hg (fun s x => (hbd s x).1)
    hgoff (fun s => lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hbd s x).2) (fun s hs => ?_)
    (SymmetricModel.measurable_englishPay.mul M.f_meas) hbM ?_ ?_).2.2
  · rw [SymmetricModel.englishRevenue_eq (huS s hs), mul_assoc, integral_law_given]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero (k + 2) 1] with x hx
    rw [hgon s hs]
    congr 1
    unfold SymmetricModel.englishPay englishAmount
    split_ifs with h1
    · refine givenValue_of_ne fun h' => hx ?_
      exact congrFun h' 1
    · rfl
  · rw [SymmetricModel.englishRevenue_eq hu, integral_law_model]
  · filter_upwards [ae_states_swap (P := P)] with t hst
    refine lintegral_mono_ae ?_
    filter_upwards [ae_ne_zero (k + 1) 0, hst] with w hw0 hws
    by_cases hc : (Fin.cons t w : Fin (k + 2) → ℝ) ∈ cube (k + 2) M.ω
    swap
    · rw [M.f_zero _ hc, mul_zero, ENNReal.ofReal_zero]; exact bot_le
    by_cases hlt : orderStat 1 w < t
    swap
    · have : M.englishPay (Fin.cons t w) = 0 := by
        unfold SymmetricModel.englishPay
        simp only [SymmetricModel.topOther_cons, Fin.cons_zero, hlt, ↓reduceIte]
      rw [this, zero_mul, ENNReal.ofReal_zero]; exact bot_le
    have hwc := (cons_mem_cube.1 hc).2
    have hm0 : 0 < orderStat 1 w := lt_of_lt_of_le
      (lt_of_le_of_ne (mem_cube.1 hwc 0).1 (Ne.symm hw0)) (le_orderStat_one w 0)
    obtain ⟨h1, h2⟩ := h.english_step hpos hm0 (le_orderStat_one w) hlt
    have e1 : M.englishPay (Fin.cons t w) = M.u (Fin.cons (orderStat 1 w) w) := by
      unfold SymmetricModel.englishPay
      simp only [SymmetricModel.topOther_cons, Fin.cons_zero, hlt, ↓reduceIte, Fin.tail_cons]
    have e2 : ∀ s, P.englishAmount s (Fin.cons t w) = P.u s (Fin.cons (orderStat 1 w) w) :=
      fun s => by
        unfold englishAmount
        simp only [SymmetricModel.topOther_cons, Fin.cons_zero, hlt, ↓reduceIte, Fin.tail_cons]
    have h3 : ∀ s, 0 ≤ P.u s (Fin.cons (orderStat 1 w) w) * P.f s (Fin.cons t w) := fun s => by
      rw [← e2]; exact (englishAmount_bounds s _).1
    rw [e1]
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal h2 (.of_forall h3)]
    refine lintegral_mono_ae ?_
    filter_upwards [hws] with s hs
    by_cases hsS : s ∈ P.states
    · rw [hgon s hsS, e2]
    · rw [hs hsS, mul_zero, ENNReal.ofReal_zero]; exact bot_le

end PublicModel

end Krishna.LinkagePrinciple
