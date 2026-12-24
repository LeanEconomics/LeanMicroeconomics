/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaLinkagePrinciple.ModelComparison
import KrishnaLinkagePrinciple.PublicSecondPrice
import KrishnaLinkagePrinciple.AllPayAuction

/-!
# Public information in first-price auctions: the equilibrium and its linkage

Krishna, *Auction Theory*, §7.2 (pp. 108-109). Given the public signal `s` the bidders use the
equilibrium `β̂^I(s, x)` of Proposition 6.3 for the model given `S = s`.

* `publicBid V s x`: the bid `β̂^I(s, x)`; `V s` is the function `v̂(s, ·, ·)`.
* `claim_7_publicBid`: it is an equilibrium for every public signal, increasing in the own signal
  and nondecreasing in the public signal.
* `claim_7_publicBid_formula`: the formula for `β̂^I(s, x)`.
* `publicPrice M V z x`: `Ŵ^I(z, x) = E[β̂^I(S, z) | X₁ = x, Y₁ < z]`, the expected price on winning
  before the public signal is known. The book conditions on `X₁ = x` only.
* `average_mono`: the average of a function of `S`, given `X₁ = x` and `Y₁ < z`, is nondecreasing
  in `x`, finiteness included; `claim_7_publicPrice_mono`: `Ŵ^I(z, ·)` is nondecreasing.
* `claim_7_publicPrice_ge`: `β^I(x) ≤ Ŵ^I(x, x)`: without public information the winner pays less.
-/

namespace Krishna.LinkagePrinciple

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

/-- A function that is nondecreasing on a measurable set of reals, set to zero elsewhere, is
measurable. -/
theorem measurable_indicator_of_monotoneOn_set {D : Set ℝ} (hD : MeasurableSet D) {γ : ℝ → ℝ}
    (hγ : MonotoneOn γ D) : Measurable (D.indicator γ) := by
  refine measurable_of_Iic fun c => ?_
  have h1 : MeasurableSet {s | s ∈ D ∧ γ s ≤ c} := by
    have e : {s | s ∈ D ∧ γ s ≤ c} = D ∩ {s | ∃ s' ∈ D, γ s' ≤ c ∧ s ≤ s'} := by
      ext s
      constructor
      · exact fun h => ⟨h.1, s, h.1, h.2, le_rfl⟩
      · rintro ⟨h, s', hs', h1, h2⟩
        exact ⟨h, (hγ h hs' h2).trans h1⟩
    rw [e]
    refine hD.inter (Set.OrdConnected.measurableSet ⟨fun x _ y hy z hz => ?_⟩)
    obtain ⟨s', h1, h2, h3⟩ := hy
    exact ⟨s', h1, h2, hz.2.trans h3⟩
  by_cases hc : 0 ≤ c
  · have e : D.indicator γ ⁻¹' Set.Iic c = {s | s ∈ D ∧ γ s ≤ c} ∪ Dᶜ := by
      ext s
      by_cases hs : s ∈ D <;> simp [hs, hc]
    rw [e]; exact h1.union hD.compl
  · have e : D.indicator γ ⁻¹' Set.Iic c = {s | s ∈ D ∧ γ s ≤ c} := by
      ext s
      by_cases hs : s ∈ D
      · simp [hs]
      · simp only [Set.mem_preimage, Set.indicator_of_notMem hs, Set.mem_Iic, hc,
          Set.mem_ofPred_eq, hs, false_and]
    rw [e]; exact h1

/-! ### Winning as an event in the signals of the others -/

/-- The event `Y₁ < z` in terms of the signals of the others. -/
def rivalsBelow (k : ℕ) (z : ℝ) : Set (Fin (k + 1) → ℝ) := {w | orderStat 1 w < z}

theorem measurableSet_rivalsBelow (k : ℕ) (z : ℝ) : MeasurableSet (rivalsBelow k z) :=
  measurableSet_lt (measurable_orderStat 1) measurable_const

theorem isSublattice_rivalsBelow (k : ℕ) (z : ℝ) : IsSublattice (rivalsBelow k z) := by
  have e : rivalsBelow k z = Set.univ.pi fun _ => Set.Iio z := by
    ext w
    rw [Set.mem_univ_pi]
    exact ⟨fun h j => lt_of_le_of_lt (le_orderStat_one w j) h,
      fun h => (orderStat_one_lt_iff w z).2 h⟩
  rw [e]; exact isSublattice_pi_linearOrder _ _

/-- `G(z | x)` times the density of `X₁` is the mass of `Y₁ < z`. -/
theorem highestCdf_mul_marg {k : ℕ} {M : SymmetricModel k} {x : ℝ} (hx : x ∈ M.types) (z : ℝ) :
    M.highestCdf x z * M.marg x = ∫ w in rivalsBelow k z, M.f (Fin.cons x w) := by
  have hm : 0 < M.marg x := hx
  have e1 : M.highestCdf x z = (M.belief x).real (rivalsBelow k z) := by
    rw [← highestLaw_Iio, SymmetricModel.highestLaw,
      map_measureReal_apply (measurable_orderStat 1) measurableSet_Iio]
    rfl
  have := M.isProbabilityMeasure_belief hx
  have e2 := setIntegral_belief hx (measurableSet_rivalsBelow k z) fun _ => 1
  simp only [setIntegral_const, smul_eq_mul, mul_one, one_mul] at e2
  rw [e1, e2, div_mul_cancel₀ _ hm.ne']

/-- The expected value of winning, before the signals of the others are averaged to `Y₁`. -/
theorem winValue_mul_marg {k : ℕ} {M : SymmetricModel k} {v : ℝ → ℝ → ℝ} (hv : M.IsReducedValue v)
    {x : ℝ} (hx : x ∈ M.types) {z : ℝ} (hz : z ∈ closedSupport M.ω) :
    winValue M v z x * M.marg x =
      ∫ w in rivalsBelow k z, M.u (Fin.cons x w) * M.f (Fin.cons x w) := by
  have hm : 0 < M.marg x := hx
  have h1 := (M.integral_mul_highest hx M.u_meas (fun _ hx => M.u_nonneg hx) M.u_symm
    (M.integrable_u_belief hx) (φ := (Set.Iio z).indicator fun _ => (1 : ℝ))
    (measurable_const.indicator measurableSet_Iio).aestronglyMeasurable).1
  have e1 : ∫ w, (Set.Iio z).indicator (fun _ => (1 : ℝ)) (orderStat 1 w) * M.u (Fin.cons x w)
      ∂(M.belief x) = ∫ w in rivalsBelow k z, M.u (Fin.cons x w) ∂(M.belief x) := by
    rw [← integral_indicator (measurableSet_rivalsBelow k z)]
    refine integral_congr_ae (.of_forall fun w => ?_)
    by_cases h : orderStat 1 w < z <;> simp [rivalsBelow, h]
  have e2 : ∫ s, (Set.Iio z).indicator (fun _ => (1 : ℝ)) s * M.condVal M.u x s
      ∂(M.highestLaw x) = winValue M v z x := by
    rw [winValue, ← setIntegral_congr_set (SymmetricModel.closed_ae_eq_Ioc hz x),
      ← integral_indicator (s := {s | s ∈ closedSupport M.ω ∧ s < z})
        ((measurableSet_closedSupport _).inter measurableSet_Iio)]
    refine integral_congr_ae ((M.ae_highestLaw hx).mono fun s hs => ?_)
    by_cases h : s < z
    · simp [h, hs.1, hv.eq_condVal x s hs.2]
    · simp [h]
  rw [← e2, ← h1, e1, setIntegral_belief hx (measurableSet_rivalsBelow k z),
    div_mul_cancel₀ _ hm.ne']

namespace PublicModel

variable {k : ℕ} {P : PublicModel k} {M : SymmetricModel k} {V : ℝ → ℝ → ℝ → ℝ}

/-! ### The equilibrium given the public signal -/

/-- **The first-price bid `β̂^I(s, x)` with the public signal `s`** (Krishna, p. 109): the
equilibrium bid of Proposition 6.3 in the model given `S = s`. -/
noncomputable def publicBid (P : PublicModel k) (V : ℝ → ℝ → ℝ → ℝ) (s x : ℝ) : ℝ := by
  classical
  exact if hs : s ∈ P.states then (P.given s hs).firstPriceBid (V s) x else 0

theorem publicBid_of_mem {s : ℝ} (hs : s ∈ P.states) (x : ℝ) :
    P.publicBid V s x = (P.given s hs).firstPriceBid (V s) x := by
  unfold publicBid; simp only [hs, ↓reduceDIte]

theorem publicBid_of_notMem {s : ℝ} (hs : s ∉ P.states) (x : ℝ) : P.publicBid V s x = 0 := by
  unfold publicBid; simp only [hs, ↓reduceDIte]

/-- Two public signals `s ≤ s'` order the models given `s` and `s'` by likelihood ratio. -/
theorem likelihood_given {s s' : ℝ} (hs : s ∈ P.states) (hs' : s' ∈ P.states) (hss : s ≤ s')
    (x x' : Fin (k + 2) → ℝ) : (P.given s hs).f x * (P.given s' hs').f x' ≤
      (P.given s' hs').f (x ⊔ x') * (P.given s hs).f (x ⊓ x') := by
  have h := P.f_aff (s, x) (s', x')
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 hss, inf_eq_left.2 hss] at h
  change P.f s x / P.stateDensity s * (P.f s' x' / P.stateDensity s') ≤
    P.f s' (x ⊔ x') / P.stateDensity s' * (P.f s (x ⊓ x') / P.stateDensity s)
  rw [div_mul_div_comm, div_mul_div_comm, mul_comm (P.stateDensity s') (P.stateDensity s)]
  exact div_le_div_of_nonneg_right h (mul_pos hs.1 hs'.1).le

/-- **The equilibrium with public information** (Krishna, p. 109): given every public signal `s`,
bidding `β̂^I(s, x)` is a symmetric equilibrium, optimal against all bids; it is increasing in the
own signal `x` and nondecreasing in the public signal `s`. -/
theorem claim_7_publicBid (hV : ∀ s hs, (P.given s hs).IsReducedValue (V s))
    (hR : ∀ s hs, (P.given s hs).FirstPriceRegular)
    (hst : ∀ s ∈ P.states, StrictMonoOn (fun x => V s x x) (closedSupport P.ω)) :
    (∀ s hs, (P.given s hs).IsSymmetricEq (firstPrice _ 0) (P.publicBid V s)) ∧
    (∀ s ∈ P.states, StrictMonoOn (P.publicBid V s) (closedSupport P.ω)) ∧
    ∀ x ∈ openSupport P.ω, MonotoneOn (fun s => P.publicBid V s x) P.states := by
  have e : ∀ s hs, P.publicBid V s = (P.given s hs).firstPriceBid (V s) := fun s hs =>
    funext (publicBid_of_mem hs)
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun x hx s hs s' hs' hss => ?_⟩
  · rw [e s hs]; exact SymmetricModel.proposition_6_3 (hV s hs) (hR s hs) (hst s hs)
  · rw [e s hs]
    exact ((SymmetricModel.firstPriceBid_properties (hV s hs) (hR s hs)).2.2.2 (hst s hs)).1
  · change P.publicBid V s x ≤ P.publicBid V s' x
    rw [e s hs, e s' hs']
    refine firstPriceBid_le_of_likelihood (M := P.given s hs) (M' := P.given s' hs') rfl
      (likelihood_given hs hs' hss) (hV s hs) (hV s' hs') (hR s hs) (hR s' hs') (fun y hy => ?_) hx
    have h1 := (mem_pairs_given hs).1 ((hR s hs).hasPosDiag y hy)
    have h2 := (mem_pairs_given hs').1 ((hR s' hs').hasPosDiag y hy)
    have h0 : ¬ (y = 0 ∧ y = 0) := fun h => hy.1.ne' h.1
    rw [equation_7_5 hs (hV s hs) h1 h0, equation_7_5 hs' (hV s' hs') h2 h0]
    exact claim_7_publicValue_mono h1 h2 hss le_rfl le_rfl

/-- **The formula for the equilibrium** (Krishna, p. 109):
`β̂^I(s, x) = ∫₀ˣ v̂(s, y, y) dL̂(y | s, x)` where
`L̂(y | s, x) = exp (-∫_y^x ĝ(t | s, t) / Ĝ(t | s, t) dt)`; `ĝ` and `Ĝ` are the conditional density
and distribution function of `Y₁` given `X₁` and `S = s`. -/
theorem claim_7_publicBid_formula (hV : ∀ s hs, (P.given s hs).IsReducedValue (V s))
    (hR : ∀ s hs, (P.given s hs).FirstPriceRegular) {s : ℝ} (hs : s ∈ P.states) {x : ℝ}
    (hx : x ∈ openSupport P.ω) :
    P.publicBid V s x = ∫ y, P.publicValue s y y ∂((P.given s hs).lossLaw x) ∧
      ∀ y, 0 < y → y ≤ x → ((P.given s hs).lossLaw x).real (Set.Iic y) = Real.exp
        (-∫ t in y..x, (P.given s hs).highestDensity t t / (P.given s hs).highestCdf t t) := by
  have hxd := SymmetricModel.mem_bidDomain_of_types (hR s hs) ((hR s hs).types x hx)
  obtain ⟨-, h2, h3, -⟩ := SymmetricModel.lossCdf_isDistribution (hR s hs) hx.1 hxd
  refine ⟨?_, fun y hy hyx => by rw [h3, SymmetricModel.equation_6_7 hy hyx]⟩
  rw [publicBid_of_mem hs, SymmetricModel.firstPriceBid_eq hxd]
  refine integral_congr_ae (h2.mono fun y hy => ?_)
  have hyo : y ∈ openSupport P.ω := ⟨hy.1, (EReal.coe_le_coe_iff.2 hy.2).trans_lt hx.2⟩
  exact equation_7_5 hs (hV s hs) ((mem_pairs_given hs).1 ((hR s hs).hasPosDiag y hyo))
    fun h => hy.1.ne' h.1

theorem publicBid_nonneg (hV : ∀ s hs, (P.given s hs).IsReducedValue (V s))
    (hR : ∀ s hs, (P.given s hs).FirstPriceRegular) (s : ℝ) {x : ℝ} (hx : x ∈ closedSupport P.ω) :
    0 ≤ P.publicBid V s x := by
  by_cases hs : s ∈ P.states
  · rw [publicBid_of_mem hs]
    exact ((SymmetricModel.firstPriceBid_properties (hV s hs) (hR s hs)).2.1 x hx).1
  · rw [publicBid_of_notMem hs]

theorem measurable_publicBid_state (hV : ∀ s hs, (P.given s hs).IsReducedValue (V s))
    (hR : ∀ s hs, (P.given s hs).FirstPriceRegular)
    (hst : ∀ s ∈ P.states, StrictMonoOn (fun x => V s x x) (closedSupport P.ω)) {x : ℝ}
    (hx : x ∈ openSupport P.ω) : Measurable fun s => P.publicBid V s x := by
  have h := measurable_indicator_of_monotoneOn_set (P.measurableSet_states)
    ((claim_7_publicBid hV hR hst).2.2 x hx)
  refine (congrArg Measurable (funext fun s => ?_)).mp h
  by_cases hs : s ∈ P.states
  · exact Set.indicator_of_mem hs _
  · rw [Set.indicator_of_notMem hs, publicBid_of_notMem hs]

/-! ### Masses and values of winning for each public signal -/

/-- The density of `S = s`, `X₁ = x` and the event `Y₁ < z`. -/
noncomputable def wonMass (P : PublicModel k) (s z x : ℝ) : ℝ :=
  ∫ w in rivalsBelow k z, P.f s (Fin.cons x w)

/-- The expected value of the object on the event `Y₁ < z`, for `S = s` and `X₁ = x`. -/
noncomputable def wonValue (P : PublicModel k) (s z x : ℝ) : ℝ :=
  ∫ w in rivalsBelow k z, P.u s (Fin.cons x w) * P.f s (Fin.cons x w)

theorem wonMass_nonneg (s z x : ℝ) : 0 ≤ P.wonMass s z x :=
  integral_nonneg fun _ => P.f_nonneg _ _

theorem measurable_state_cons (x : ℝ) : Measurable fun q : ℝ × (Fin (k + 1) → ℝ) =>
    (q.1, (Fin.cons x q.2 : Fin (k + 2) → ℝ)) :=
  measurable_fst.prodMk ((measurable_fin_cons (k + 1)).comp
    (measurable_const.prodMk measurable_snd))

/-- **The incentive constraints given the public signal**, multiplied by the density of `(S, X₁)`:
the type `x` does not gain by acting like `z`. -/
theorem won_incentive (hV : ∀ s hs, (P.given s hs).IsReducedValue (V s))
    (hR : ∀ s hs, (P.given s hs).FirstPriceRegular)
    (hst : ∀ s ∈ P.states, StrictMonoOn (fun x => V s x x) (closedSupport P.ω)) {s : ℝ}
    (hs : s ∈ P.states) {x : ℝ} (hx : x ∈ openSupport P.ω) {z : ℝ}
    (hz : z ∈ closedSupport P.ω) :
    P.wonValue s z x - P.publicBid V s z * P.wonMass s z x ≤
      P.wonValue s x x - P.publicBid V s x * P.wonMass s x x := by
  have hxc := openSupport_subset_closedSupport _ hx
  have hxt := (hR s hs).types x hx
  have hm : 0 < (P.given s hs).marg x := hxt
  have hI := firstPrice_isIncreasingEq (hV s hs) (hR s hs) (hst s hs)
  have h1 := hI.isIncentive (hV s hs) 0 x hxt z hz
  have eG : ∀ y, (P.given s hs).highestCdf x y * (P.given s hs).marg x * P.stateDensity s =
      P.wonMass s y x := fun y => by
    rw [highestCdf_mul_marg hxt, wonMass, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun w => ?_)
    exact div_mul_cancel₀ _ hs.1.ne'
  have eV : ∀ y ∈ closedSupport P.ω, winValue (P.given s hs) (V s) y x *
      (P.given s hs).marg x * P.stateDensity s = P.wonValue s y x := fun y hy => by
    rw [winValue_mul_marg (hV s hs) hxt hy, wonValue, ← integral_mul_const]
    refine integral_congr_ae (ae_restrict_of_ae ((cons_ne_zero_ae x).mono fun w hw => ?_))
    change P.givenValue s (Fin.cons x w) * (P.f s (Fin.cons x w) / P.stateDensity s) *
      P.stateDensity s = _
    rw [givenValue_of_ne hw, mul_assoc, div_mul_cancel₀ _ hs.1.ne']
  rw [mimicPay_firstPrice hI 0 hxt hz, mimicPay_firstPrice hI 0 hxt hxc] at h1
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hm.le) hs.1.le
  rw [publicBid_of_mem hs, publicBid_of_mem hs, ← eG, ← eG, ← eV z hz, ← eV x hxc]
  linarith

/-- The winner does not pay more than the value on average. -/
theorem won_nonneg (hV : ∀ s hs, (P.given s hs).IsReducedValue (V s))
    (hR : ∀ s hs, (P.given s hs).FirstPriceRegular)
    (hst : ∀ s ∈ P.states, StrictMonoOn (fun x => V s x x) (closedSupport P.ω)) {s : ℝ}
    (hs : s ∈ P.states) {x : ℝ} (hx : x ∈ openSupport P.ω) :
    P.publicBid V s x * P.wonMass s x x ≤ P.wonValue s x x := by
  have h0 : ∀ᵐ w : Fin (k + 1) → ℝ, w ∈ rivalsBelow k 0 → P.f s (Fin.cons x w) = 0 := by
    refine .of_forall fun w hw => P.f_zero _ _ fun hc => ?_
    exact absurd ((mem_cube.1 (cons_mem_cube.1 hc.2).2 0).1.trans (le_orderStat_one w 0))
      (not_le.2 hw)
  have h1 := won_incentive hV hR hst hs hx (P.given s hs).zero_mem_closedSupport
  have e1 : P.wonMass s 0 x = 0 := by
    refine integral_eq_zero_of_ae ?_
    exact (ae_restrict_iff' (measurableSet_rivalsBelow k 0)).2 h0
  have e2 : P.wonValue s 0 x = 0 := by
    refine integral_eq_zero_of_ae ?_
    refine (ae_restrict_iff' (measurableSet_rivalsBelow k 0)).2 (h0.mono fun w hw hh => ?_)
    simp only [hw hh, mul_zero, Pi.zero_apply]
  rw [e1, e2, mul_zero, sub_zero] at h1
  linarith

/-! ### Averages over the public signal -/

/-- The joint density of `(S, X₋₁)` at a type `X₁ = x` is integrable, and so is the value. -/
theorem IsHidden.integrable_slice (h : P.IsHidden M) {x : ℝ} (hx : x ∈ M.types) :
    Integrable (fun q : ℝ × (Fin (k + 1) → ℝ) => P.f q.1 (Fin.cons x q.2))
      (volume.prod volume) ∧
    Integrable (fun q : ℝ × (Fin (k + 1) → ℝ) => P.u q.1 (Fin.cons x q.2) *
      P.f q.1 (Fin.cons x q.2)) (volume.prod volume) := by
  constructor
  · refine (integrable_prod_iff' (P.f_meas.comp (measurable_state_cons x)).aestronglyMeasurable).2
      ⟨.of_forall fun w => h.int (Fin.cons x w), ?_⟩
    refine (M.integrable_cons_f hx).congr (.of_forall fun w => ?_)
    simp only [Function.comp_apply, Real.norm_of_nonneg (P.f_nonneg _ _)]
    exact h.density _
  · refine (integrable_prod_iff'
      ((P.u_meas.mul P.f_meas).comp (measurable_state_cons x)).aestronglyMeasurable).2
      ⟨(cons_ne_zero_ae x).mono fun w hw => h.int_u (Fin.cons x w) hw, ?_⟩
    refine (M.u_int_slice x hx).congr ((cons_ne_zero_ae x).mono fun w hw => ?_)
    simp only [Function.comp_apply, Pi.mul_apply, Real.norm_of_nonneg (uf_nonneg _ _)]
    exact h.value _ hw

theorem IsHidden.average_mass (h : P.IsHidden M) {x : ℝ} (hx : x ∈ M.types) (z : ℝ) :
    Integrable (fun s => P.wonMass s z x) ∧
      ∫ s, P.wonMass s z x = ∫ w in rivalsBelow k z, M.f (Fin.cons x w) := by
  have h1 := (h.integrable_slice hx).1
  have h2 : Integrable (fun q : ℝ × (Fin (k + 1) → ℝ) => P.f q.1 (Fin.cons x q.2))
      (volume.prod (volume.restrict (rivalsBelow k z))) :=
    h1.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  refine ⟨h2.integral_prod_left, ?_⟩
  unfold wonMass
  rw [integral_integral_swap h2]
  exact integral_congr_ae (.of_forall fun w => (h.density _).symm)

theorem IsHidden.average_value (h : P.IsHidden M) {x : ℝ} (hx : x ∈ M.types) (z : ℝ) :
    Integrable (fun s => P.wonValue s z x) ∧ ∫ s, P.wonValue s z x =
      ∫ w in rivalsBelow k z, M.u (Fin.cons x w) * M.f (Fin.cons x w) := by
  have h1 := (h.integrable_slice hx).2
  have h2 : Integrable (fun q : ℝ × (Fin (k + 1) → ℝ) => P.u q.1 (Fin.cons x q.2) *
      P.f q.1 (Fin.cons x q.2)) (volume.prod (volume.restrict (rivalsBelow k z))) :=
    h1.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  refine ⟨h2.integral_prod_left, ?_⟩
  unfold wonValue
  rw [integral_integral_swap h2]
  exact integral_congr_ae (ae_restrict_of_ae
    ((cons_ne_zero_ae x).mono fun w hw => (h.value _ hw).symm))

theorem IsHidden.won_off (h : P.IsHidden M) : ∀ᵐ s, s ∉ P.states →
    ∀ z x, P.wonMass s z x = 0 ∧ P.wonValue s z x = 0 := by
  filter_upwards [h.off] with s hs hsS z x
  unfold wonMass wonValue
  simp only [hs hsS, mul_zero, integral_zero, and_self]

/-- Averages of bounded functions of `S` given `X₁ = x` and `Y₁ < z` are nondecreasing in `x`. -/
theorem IsHidden.average_mono_bounded (h : P.IsHidden M) {γ : ℝ → ℝ} (hγ : MonotoneOn γ P.states)
    (hγm : Measurable γ) {C : ℝ} (hC : ∀ s, |γ s| ≤ C) {x x' z : ℝ} (hx : x ∈ M.types)
    (hx' : x' ∈ M.types) (hxx : x ≤ x') (hG : 0 < M.highestCdf x z)
    (hG' : 0 < M.highestCdf x' z) :
    (∫ s, γ s * P.wonMass s z x) / (∫ w in rivalsBelow k z, M.f (Fin.cons x w)) ≤
      (∫ s, γ s * P.wonMass s z x') / ∫ w in rivalsBelow k z, M.f (Fin.cons x' w) := by
  set c : ℝ × (ℝ × (Fin (k + 1) → ℝ)) → ℝ × (Fin (k + 2) → ℝ) :=
    fun q => (q.2.1, Fin.cons q.1 q.2.2) with hcdef
  have hc : Measurable c := (measurable_fst.comp measurable_snd).prodMk
    ((measurable_fin_cons (k + 1)).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hsup : ∀ p q, c (p ⊔ q) = c p ⊔ c q := fun p q => by
    refine Prod.ext rfl ?_
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [c]
  have hinf : ∀ p q, c (p ⊓ q) = c p ⊓ c q := fun p q => by
    refine Prod.ext rfl ?_
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [c]
  set D : Set (ℝ × (ℝ × (Fin (k + 1) → ℝ))) := {q | q.2.1 ∈ P.states} with hDdef
  have hD : IsSublattice D :=
    ⟨fun p hp q hq => LinearOrder.supClosed P.states hp hq,
      fun p hp q hq => LinearOrder.infClosed P.states hp hq⟩
  have hDm : MeasurableSet D := (measurable_fst.comp measurable_snd) P.measurableSet_states
  set F : ℝ × (ℝ × (Fin (k + 1) → ℝ)) → ℝ := D.indicator fun q => P.f (c q).1 (c q).2 with hFdef
  have hF : ∀ (t s : ℝ) (w : Fin (k + 1) → ℝ), F (t, (s, w)) =
      P.states.indicator (fun s => P.f s (Fin.cons t w)) s := fun t s w => rfl
  have hFa : Affiliated F := ((P.f_aff.comp hsup hinf).affiliatedOn D).indicator hD
    fun _ _ => P.f_nonneg _ _
  have hvol : (volume : Measure (ℝ × (Fin (k + 1) → ℝ))).restrict
      (Set.univ ×ˢ rivalsBelow k z) = volume.prod (volume.restrict (rivalsBelow k z)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hFi : ∀ t ∈ M.types, Integrable (fun q : ℝ × (Fin (k + 1) → ℝ) => F (t, q))
      (volume.prod (volume.restrict (rivalsBelow k z))) := fun t ht =>
    ((h.integrable_slice ht).1.mono_measure
      (Measure.prod_mono le_rfl Measure.restrict_le_self)).indicator
      (measurable_fst (P.measurableSet_states))
  have hgF : ∀ g : ℝ → ℝ, Measurable g → (∃ C, ∀ s, |g s| ≤ C) → ∀ t ∈ M.types,
      Integrable (fun q : ℝ × (Fin (k + 1) → ℝ) => g q.1 * F (t, q))
        (volume.prod (volume.restrict (rivalsBelow k z))) ∧
      ∫ q : ℝ × (Fin (k + 1) → ℝ), g q.1 * F (t, q)
        ∂(volume.prod (volume.restrict (rivalsBelow k z))) = ∫ s, g s * P.wonMass s z t := by
    rintro g hg ⟨C, hC⟩ t ht
    have hi : Integrable (fun q : ℝ × (Fin (k + 1) → ℝ) => g q.1 * F (t, q))
        (volume.prod (volume.restrict (rivalsBelow k z))) :=
      (hFi t ht).bdd_mul (c := C) (hg.comp measurable_fst).aestronglyMeasurable
        (.of_forall fun q => hC q.1)
    refine ⟨hi, (integral_prod _ hi).trans ?_⟩
    refine integral_congr_ae ?_
    filter_upwards [h.won_off] with s hs
    by_cases hsS : s ∈ P.states
    · simp only [hF, Set.indicator_of_mem hsS, integral_const_mul]; rfl
    · simp only [hF, Set.indicator_of_notMem hsS, mul_zero, integral_zero, (hs hsS z t).1]
  have hone : ∀ t ∈ M.types, ∫ q in Set.univ ×ˢ rivalsBelow k z, F (t, q) =
      ∫ w in rivalsBelow k z, M.f (Fin.cons t w) := fun t ht => by
    have h1 := (hgF (fun _ => 1) measurable_const ⟨1, fun _ => by simp⟩ t ht).2
    simp only [one_mul] at h1
    rw [hvol, h1, (h.average_mass ht z).2]
  have hpos : ∀ t ∈ M.types, 0 < M.highestCdf t z →
      0 < ∫ w in rivalsBelow k z, M.f (Fin.cons t w) := fun t ht hG => by
    rw [← highestCdf_mul_marg ht]; exact mul_pos hG ht
  have hSl : IsSublattice ((Set.univ : Set ℝ) ×ˢ rivalsBelow k z) :=
    isSublattice_prod_set ⟨supClosed_univ, infClosed_univ⟩ (isSublattice_rivalsBelow k z)
  have hSm : MeasurableSet ((Set.univ : Set ℝ) ×ˢ rivalsBelow k z) :=
    MeasurableSet.univ.prod (measurableSet_rivalsBelow k z)
  have key := condMeanOn_mono (α := ℝ) (β := ℝ × (Fin (k + 1) → ℝ)) (f := F)
    (γ := fun q => γ q.2.1)
    ((affiliatedLaw_of_linearOrder volume).prod (affiliatedLaw_volume_pi (Fin (k + 1)))) hFa
    ((P.f_meas.comp hc).indicator hDm) (fun q => Set.indicator_nonneg (fun _ _ => P.f_nonneg _ _) q)
    hD hDm (fun q hq => Set.indicator_of_notMem hq _) (fun p hp q hq hpq => hγ hp hq hpq.2.1)
    (hγm.comp (measurable_fst.comp measurable_snd)) hxx hSm hSm (strongSetLE_self_iff.2 hSl)
    (by rw [IntegrableOn, hvol]; exact (hgF γ hγm ⟨C, hC⟩ x hx).1)
    (by rw [IntegrableOn, hvol]; exact (hgF γ hγm ⟨C, hC⟩ x' hx').1)
    (by rw [hone x hx]; exact hpos x hx hG) (by rw [hone x' hx']; exact hpos x' hx' hG')
  unfold condMeanOn at key
  rw [hone x hx, hone x' hx', hvol] at key
  rw [← (hgF γ hγm ⟨C, hC⟩ x hx).2, ← (hgF γ hγm ⟨C, hC⟩ x' hx').2]
  exact key

/-- **Averages of functions of the public signal are nondecreasing in the own signal** (Krishna,
p. 109, "since `S` and `X₁` are affiliated"): for a nonnegative `γ` that is nondecreasing on the
possible public signals, `E[γ(S) | X₁ = x, Y₁ < z]` is nondecreasing in `x`; and if it is finite for
`x'`, it is finite for all lower types. -/
theorem IsHidden.average_mono (h : P.IsHidden M) {γ : ℝ → ℝ} (hγ : MonotoneOn γ P.states)
    (hγm : Measurable γ) (hγ0 : ∀ s, 0 ≤ γ s) {x x' z : ℝ} (hx : x ∈ M.types) (hx' : x' ∈ M.types)
    (hxx : x ≤ x') (hG : 0 < M.highestCdf x z) (hG' : 0 < M.highestCdf x' z)
    (hi : Integrable fun s => γ s * P.wonMass s z x') :
    (Integrable fun s => γ s * P.wonMass s z x) ∧
      (∫ s, γ s * P.wonMass s z x) / (∫ w in rivalsBelow k z, M.f (Fin.cons x w)) ≤
        (∫ s, γ s * P.wonMass s z x') / ∫ w in rivalsBelow k z, M.f (Fin.cons x' w) := by
  have hm : 0 < ∫ w in rivalsBelow k z, M.f (Fin.cons x w) := by
    rw [← highestCdf_mul_marg hx]; exact mul_pos hG hx
  have hm' : 0 < ∫ w in rivalsBelow k z, M.f (Fin.cons x' w) := by
    rw [← highestCdf_mul_marg hx']; exact mul_pos hG' hx'
  set m := ∫ w in rivalsBelow k z, M.f (Fin.cons x w)
  set m' := ∫ w in rivalsBelow k z, M.f (Fin.cons x' w)
  set I' := ∫ s, γ s * P.wonMass s z x'
  have hw := (h.average_mass hx z).1
  have hw' := (h.average_mass hx' z).1
  have hγn : ∀ n : ℕ, Measurable fun s => min (γ s) n := fun n => hγm.min measurable_const
  have hbd : ∀ n : ℕ, ∀ s, |min (γ s) (n : ℝ)| ≤ n := fun n s => by
    rw [abs_of_nonneg (le_min (hγ0 s) n.cast_nonneg)]; exact min_le_right _ _
  -- the bound for the truncated functions
  have hstep : ∀ n : ℕ, ∫⁻ s, ENNReal.ofReal (min (γ s) n * P.wonMass s z x) ≤
      ENNReal.ofReal (I' / m' * m) := fun n => by
    have hin : ∀ y ∈ M.types, Integrable fun s => min (γ s) n * P.wonMass s z y := fun y hy =>
      (h.average_mass hy z).1.bdd_mul (c := n) (hγn n).aestronglyMeasurable
        (.of_forall (hbd n))
    rw [← ofReal_integral_eq_lintegral_ofReal (hin x hx) (.of_forall fun s =>
      mul_nonneg (le_min (hγ0 s) n.cast_nonneg) (wonMass_nonneg _ _ _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := h.average_mono_bounded (γ := fun s => min (γ s) n)
      (fun s hs s' hs' hss => min_le_min_right _ (hγ hs hs' hss)) (hγn n) (hbd n) hx hx' hxx hG hG'
    rw [div_le_iff₀ hm] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hm'.le) hm.le)
    exact integral_mono (hin x' hx') hi fun s =>
      mul_le_mul_of_nonneg_right (min_le_left _ _) (wonMass_nonneg _ _ _)
  have hlim : Tendsto (fun n : ℕ => ∫⁻ s, ENNReal.ofReal (min (γ s) n * P.wonMass s z x)) atTop
      (nhds (∫⁻ s, ENNReal.ofReal (γ s * P.wonMass s z x))) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun n => ((hγn n).aemeasurable.mul hw.1.aemeasurable).ennreal_ofReal)
      (.of_forall fun s a b hab => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (min_le_min_left _ (Nat.cast_le.2 hab)) (wonMass_nonneg _ _ _)))
      (.of_forall fun s => ?_)
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (γ s)
    filter_upwards [eventually_ge_atTop n] with j hj
    rw [min_eq_left (hn.trans (Nat.cast_le.2 hj))]
  have hle := le_of_tendsto' hlim hstep
  have hnn : ∀ s, 0 ≤ γ s * P.wonMass s z x := fun s => mul_nonneg (hγ0 s) (wonMass_nonneg _ _ _)
  have hI : Integrable fun s => γ s * P.wonMass s z x :=
    ⟨hγm.aestronglyMeasurable.mul hw.1, (hasFiniteIntegral_iff_ofReal (.of_forall hnn)).2
      (hle.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hI, ?_⟩
  rw [div_le_iff₀ hm]
  rw [← ofReal_integral_eq_lintegral_ofReal hI (.of_forall hnn)] at hle
  refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (div_nonneg (integral_nonneg fun s =>
    mul_nonneg (hγ0 s) (wonMass_nonneg _ _ _)) hm'.le) hm.le)).1 hle

/-! ### The expected price before the public signal is known -/

/-- **`Ŵ^I(z, x) = E[β̂^I(S, z) | X₁ = x, Y₁ < z]`** (Krishna, p. 109): the expected price of a
bidder with signal `x` who acts like `z` and wins, before the public signal is known. -/
noncomputable def publicPrice (P : PublicModel k) (M : SymmetricModel k) (V : ℝ → ℝ → ℝ → ℝ)
    (z x : ℝ) : ℝ :=
  (∫ s, P.publicBid V s z * P.wonMass s z x) / ∫ w in rivalsBelow k z, M.f (Fin.cons x w)

/-- The expected price is finite for all types up to the type whose bid is used. -/
theorem IsHidden.integrable_publicBid (h : P.IsHidden M)
    (hV : ∀ s hs, (P.given s hs).IsReducedValue (V s))
    (hR : ∀ s hs, (P.given s hs).FirstPriceRegular)
    (hst : ∀ s ∈ P.states, StrictMonoOn (fun x => V s x x) (closedSupport P.ω))
    (hRM : M.FirstPriceRegular) {x : ℝ} (hx : x ∈ openSupport P.ω) :
    Integrable fun s => P.publicBid V s x * P.wonMass s x x := by
  have hxM : x ∈ M.types := hRM.types x (h.ω_eq ▸ hx)
  have hxc := openSupport_subset_closedSupport _ hx
  refine (h.average_value hxM x).1.mono' ((measurable_publicBid_state hV hR hst
    hx).aestronglyMeasurable.mul (h.average_mass hxM x).1.1) ?_
  filter_upwards [h.won_off] with s hs
  rw [Real.norm_of_nonneg (mul_nonneg (publicBid_nonneg hV hR s hxc) (wonMass_nonneg _ _ _))]
  by_cases hsS : s ∈ P.states
  · exact won_nonneg hV hR hst hsS hx
  · rw [(hs hsS x x).1, (hs hsS x x).2, mul_zero]

/-- **`Ŵ^I(z, ·)` is nondecreasing** (Krishna, p. 109), for types `x ≤ x' ≤ z`; for higher types the
expected price need not be finite, unless the bids are bounded. -/
theorem claim_7_publicPrice_mono (h : P.IsHidden M)
    (hV : ∀ s hs, (P.given s hs).IsReducedValue (V s))
    (hR : ∀ s hs, (P.given s hs).FirstPriceRegular)
    (hst : ∀ s ∈ P.states, StrictMonoOn (fun x => V s x x) (closedSupport P.ω))
    (hRM : M.FirstPriceRegular) {x x' z : ℝ} (hx : x ∈ openSupport P.ω)
    (hx' : x' ∈ openSupport P.ω) (hz : z ∈ openSupport P.ω) (hxx : x ≤ x') (hxz : x' ≤ z) :
    P.publicPrice M V z x ≤ P.publicPrice M V z x' := by
  have ht : ∀ {y : ℝ}, y ∈ openSupport P.ω → y ∈ M.types := fun hy => hRM.types _ (h.ω_eq ▸ hy)
  have hG : ∀ {y : ℝ}, y ∈ openSupport P.ω → y ≤ z → 0 < M.highestCdf y z := fun hy hyz =>
    (hRM.cdf_pos _ (h.ω_eq ▸ hy)).trans_le (SymmetricModel.highestCdf_mono (ht hy) hyz)
  have hmono := (claim_7_publicBid hV hR hst).2.2 z hz
  have hm := measurable_publicBid_state hV hR hst hz
  have h0 := fun s => publicBid_nonneg hV hR s (openSupport_subset_closedSupport _ hz)
  have h1 := (h.average_mono hmono hm h0 (ht hx') (ht hz) hxz (hG hx' hxz) (hG hz le_rfl)
    (h.integrable_publicBid hV hR hst hRM hz)).1
  exact (h.average_mono hmono hm h0 (ht hx) (ht hx') hxx (hG hx (hxx.trans hxz)) (hG hx' hxz) h1).2

/-- **Without public information the winner pays less** (Krishna, p. 109): `β^I(x) ≤ Ŵ^I(x, x)`,
type by type. -/
theorem claim_7_publicPrice_ge (h : P.IsHidden M) {v : ℝ → ℝ → ℝ} (hv : M.IsReducedValue v)
    (hV : ∀ s hs, (P.given s hs).IsReducedValue (V s))
    (hR : ∀ s hs, (P.given s hs).FirstPriceRegular)
    (hst : ∀ s ∈ P.states, StrictMonoOn (fun x => V s x x) (closedSupport P.ω))
    (hRM : M.FirstPriceRegular) {x : ℝ} (hx : x ∈ openSupport P.ω) :
    M.firstPriceBid v x ≤ P.publicPrice M V x x := by
  have hω := h.ω_eq
  have hoc := openSupport_subset_closedSupport P.ω
  refine firstPriceBid_le_price (W := P.publicPrice M V) (fun z hz y hy hzy => ?_) hv hRM
    (fun y hy => ?_) (fun z hz y hy hzy => ?_) x (hω ▸ hx)
  · rw [hω] at hz hy
    have hzt : z ∈ M.types := hRM.types z (hω ▸ hz)
    have hm : 0 < M.marg z := hzt
    have hGz : 0 < M.highestCdf z z := hRM.cdf_pos z (hω ▸ hz)
    have hGy := hGz.trans_le (SymmetricModel.highestCdf_mono hzt hzy)
    have hyt : y ∈ M.types := hRM.types y (hω ▸ hy)
    have i1 := (h.average_mono ((claim_7_publicBid hV hR hst).2.2 y hy)
      (measurable_publicBid_state hV hR hst hy) (fun s => publicBid_nonneg hV hR s (hoc hy)) hzt
      hyt hzy hGy (hRM.cdf_pos y (hω ▸ hy)) (h.integrable_publicBid hV hR hst hRM hy)).1
    have i2 := h.integrable_publicBid hV hR hst hRM hz
    have e : ∀ c ∈ closedSupport P.ω, 0 < M.highestCdf z c → Integrable
        (fun s => P.publicBid V s c * P.wonMass s c z) →
        ∫ s, (P.wonValue s c z - P.publicBid V s c * P.wonMass s c z) =
          (winValue M v c z - M.highestCdf z c * P.publicPrice M V c z) * M.marg z := by
      intro c hc hG hi
      have hm' : 0 < ∫ w in rivalsBelow k c, M.f (Fin.cons z w) := by
        rw [← highestCdf_mul_marg hzt]; exact mul_pos hG hm
      rw [integral_sub (h.average_value hzt c).1 hi, (h.average_value hzt c).2,
        ← winValue_mul_marg hv hzt (hω ▸ hc), sub_mul, mul_right_comm, highestCdf_mul_marg hzt,
        publicPrice, mul_div_cancel₀ _ hm'.ne']
    refine le_of_mul_le_mul_right ?_ hm
    rw [← e y (hoc hy) hGy i1, ← e z (hoc hz) hGz i2]
    refine integral_mono_ae ((h.average_value hzt y).1.sub i1)
      ((h.average_value hzt z).1.sub i2) ?_
    filter_upwards [h.won_off] with s hs
    by_cases hsS : s ∈ P.states
    · exact won_incentive hV hR hst hsS hz (hoc hy)
    · simp only [(hs hsS _ _).1, (hs hsS _ _).2, mul_zero, sub_zero, le_refl]
  · rw [hω] at hy
    exact div_nonneg (integral_nonneg fun s =>
      mul_nonneg (publicBid_nonneg hV hR s (hoc hy)) (wonMass_nonneg _ _ _))
      (integral_nonneg fun _ => M.f_nonneg _)
  · rw [hω] at hz hy
    exact claim_7_publicPrice_mono h hV hR hst hRM hz hy hy hzy le_rfl

end PublicModel

end Krishna.LinkagePrinciple
