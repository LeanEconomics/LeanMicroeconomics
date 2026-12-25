/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersDynamicDesign.SeqAuctionSignal
import BorgersDynamicDesign.InformationQuantile

/-!
# The handicap auction

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 11.2.3 (p. 227).

The book considers the special case that `(∂F_i(θ_i|τ_i)/∂τ_i)/f_i(θ_i|τ_i) = φ_i(τ_i)` does not
depend on `θ_i`. With a common bounded support this is impossible
(`claim_11_2_handicap_printed_false`). It holds if the distribution of the valuation moves with the
ex ante type, `θ_i = a_i(τ_i) + ω_i` with `ω_i` independent of `τ_i`; then `φ_i = -a_i'`
(`claim_11_2_handicap_location`). This module proves the book's claims for this model.

* `HandicapBuyer`, `HandicapBuyer.premium`: the model, and the premium
  `p_i(τ_i) = -(1 - G_i(τ_i))/g_i(τ_i) φ_i(τ_i)`.
* `claim_11_2_handicap_dominant`: in the second round it is weakly dominant to bid the valuation
  minus the premium.
* `claim_11_2_handicap_equilibrium`: with the fee `handicapFee` it is optimal for every type `τ_i`
  to buy the premium `p_i(τ_i)`, also in combination with any bids in the second round.
* `claim_11_2_handicap_optimal`: the outcome is the optimal allocation rule, and no mechanism that
  is incentive compatible and individually rational has a higher expected revenue.

The second round has the reserve price zero for the bids: a buyer whose valuation is below her
premium does not buy. The book says "without reserve price", but if negative bids could win, then
the good would be sold although all virtual valuations are negative.
-/

namespace Borgers.DynamicDesign

open MeasureTheory Function MWG.MechanismDesign

/-! ### The second round -/

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The price in the second-price auction with the bids `b` for buyer `i`, if she wins: the highest
bid of the others, or zero if this is negative. -/
noncomputable def rivalBid (b : ι → ℝ) (i : ι) : ℝ :=
  ((Finset.univ.erase i).sup fun j => (b j).toNNReal : NNReal)

theorem rivalBid_nonneg (b : ι → ℝ) (i : ι) : 0 ≤ rivalBid b i := NNReal.coe_nonneg _

theorem le_rivalBid (b : ι → ℝ) {i j : ι} (h : j ≠ i) : b j ≤ rivalBid b i := by
  refine (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.2 ?_)
  exact Finset.le_sup (f := fun j => (b j).toNNReal)
    (Finset.mem_erase.2 ⟨h, Finset.mem_univ j⟩)

theorem rivalBid_le {b : ι → ℝ} {i : ι} {x : ℝ} (hx : 0 ≤ x) (h : ∀ j, j ≠ i → b j ≤ x) :
    rivalBid b i ≤ x := by
  rw [rivalBid, ← Real.coe_toNNReal x hx, NNReal.coe_le_coe]
  exact Finset.sup_le fun j hj => Real.toNNReal_le_toNNReal (h j (Finset.ne_of_mem_erase hj))

theorem rivalBid_update (b : ι → ℝ) (i : ι) (x : ℝ) : rivalBid (update b i x) i = rivalBid b i := by
  unfold rivalBid
  congr 1
  refine Finset.sup_congr rfl fun j hj => ?_
  rw [update_of_ne (Finset.ne_of_mem_erase hj)]

theorem measurable_rivalBid (i : ι) : Measurable fun b : ι → ℝ => rivalBid b i := by
  have h : ∀ s : Finset ι, Measurable fun b : ι → ℝ => s.sup fun j => (b j).toNNReal := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sup_empty]; exact measurable_const
    | insert a s _ ih =>
      simp only [Finset.sup_insert]
      exact (measurable_pi_apply a).real_toNNReal.sup ih
  exact (h _).coe_nnreal_real

theorem topAlloc_mem (b : ι → ℝ) (i : ι) : topAlloc b i ∈ Set.Icc (0 : ℝ) 1 :=
  SeqAuction.unit_of_feas (topAlloc_optimal b).1 i

/-- **Bidding the valuation is weakly dominant** (Börgers, p. 227). A buyer who has acquired the
premium `p` and wins pays the second highest bid and `p`. Her effective valuation is `θ - p`.
Whatever the bids `b` of the others are, no bid `x` gives her more than the bid `θ - p`, which
gives her `max(θ - p - r, 0)`, where `r` is the price. -/
theorem claim_11_2_handicap_dominant (b : ι → ℝ) (i : ι) (θ p : ℝ) :
    topAlloc (update b i (θ - p)) i * (θ - p - rivalBid b i) = max (θ - p - rivalBid b i) 0 ∧
      ∀ x, topAlloc (update b i x) i * (θ - p - rivalBid b i) ≤
        topAlloc (update b i (θ - p)) i * (θ - p - rivalBid b i) := by
  have h1 : topAlloc (update b i (θ - p)) i * (θ - p - rivalBid b i) =
      max (θ - p - rivalBid b i) 0 := by
    have hr := rivalBid_nonneg b i
    unfold topAlloc
    simp only [update_self]
    split_ifs with h
    · rw [one_mul, max_eq_left]
      refine sub_nonneg.2 (rivalBid_le h.1.le fun j hj => ?_)
      have := h.2 j hj
      rw [update_of_ne hj] at this
      rcases this with h2 | h2
      · exact h2.le
      · exact h2.1.le
    · rw [zero_mul, max_eq_right]
      by_contra hc
      push Not at hc
      refine h ⟨by linarith, fun j hj => Or.inl ?_⟩
      rw [update_of_ne hj]
      linarith [le_rivalBid b hj]
  refine ⟨h1, fun x => h1 ▸ ?_⟩
  have h2 := topAlloc_mem (update b i x) i
  rcases le_total (θ - p - rivalBid b i) 0 with h | h
  · rw [max_eq_right h]
    exact mul_nonpos_of_nonneg_of_nonpos h2.1 h
  · rw [max_eq_left h]
    exact mul_le_of_le_one_left h h2.2

/-! ### The model -/

/-- **A buyer whose valuation is `θ = a(τ) + ω`** (Börgers, p. 227). The ex ante type `τ` has the
distribution `ante`; the shock `ω` is independent of `τ`, bounded, and has the distribution
`noise`; `loc = a` is increasing with the bounded derivative `dloc = a'`. -/
structure HandicapBuyer where
  ante : TypeDensity
  noise : Measure ℝ
  prob : IsProbabilityMeasure noise
  bound : ℝ
  noise_bound : ∀ᵐ ω ∂noise, |ω| ≤ bound
  loc : ℝ → ℝ
  dloc : ℝ → ℝ
  lip : ℝ
  measurable_loc : Measurable loc
  measurable_dloc : Measurable dloc
  hasDerivAt_loc : ∀ τ ∈ Set.Icc ante.lo ante.hi, HasDerivAt loc (dloc τ) τ
  dloc_mem : ∀ τ ∈ Set.Icc ante.lo ante.hi, dloc τ ∈ Set.Icc 0 lip

namespace HandicapBuyer

/-- **The premium** `p(τ) = -(1 - G(τ))/g(τ) φ(τ)` with `φ = -a'` (Börgers, p. 227). -/
noncomputable def premium (B : HandicapBuyer) (τ : ℝ) : ℝ :=
  (1 - B.ante.cdf τ) / B.ante.dens τ * B.dloc τ

/-- Assumption 11.2 for this model: the virtual valuation `θ - p(τ)` is increasing in `τ` for given
`θ`, that is, the premium is decreasing. -/
def IsRegular (B : HandicapBuyer) : Prop :=
  AntitoneOn B.premium (Set.Icc B.ante.lo B.ante.hi)

/-- The buyer as a buyer with an additional signal `ω`. -/
def signal (B : HandicapBuyer) : SignalModel where
  ante := B.ante
  noise := B.noise
  prob := B.prob
  supp := {ω | |ω| ≤ B.bound}
  supp_ae := B.noise_bound
  val τ ω := B.loc τ + ω
  slope τ _ := B.dloc τ

variable (B : HandicapBuyer)

/-- **The virtual valuation** is `θ + (1 - G(τ))/g(τ) φ(τ) = θ - p(τ)` (Börgers, p. 227). -/
theorem claim_11_2_handicap_virtual (τ ω : ℝ) :
    B.signal.virt τ ω = B.loc τ + ω - B.premium τ := rfl

theorem monotoneOn_loc : MonotoneOn B.loc (Set.Icc B.ante.lo B.ante.hi) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun x hx => (B.hasDerivAt_loc x hx).continuousAt.continuousWithinAt)
    (fun x hx => (B.hasDerivAt_loc x (interior_subset hx)).hasDerivWithinAt)
    fun x hx => (B.dloc_mem x (interior_subset hx)).1

theorem abs_loc_sub_le {τ τ' : ℝ} (hτ : τ ∈ Set.Icc B.ante.lo B.ante.hi)
    (hτ' : τ' ∈ Set.Icc B.ante.lo B.ante.hi) : |B.loc τ - B.loc τ'| ≤ B.lip * |τ - τ'| := by
  refine (convex_Icc B.ante.lo B.ante.hi).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := B.dloc) (fun x hx => (B.hasDerivAt_loc x hx).hasDerivWithinAt) (fun x hx => ?_) hτ' hτ
  rw [Real.norm_eq_abs, abs_of_nonneg (B.dloc_mem x hx).1]
  exact (B.dloc_mem x hx).2

theorem integrable_noise : Integrable (fun ω : ℝ => ω) B.noise := by
  have := B.prob
  exact Integrable.of_bound measurable_id.aestronglyMeasurable B.bound B.noise_bound

theorem premium_nonneg {τ : ℝ} (hτ : τ ∈ Set.Icc B.ante.lo B.ante.hi) : 0 ≤ B.premium τ :=
  mul_nonneg (SignalModel.hazard_nonneg (S := B.signal) hτ) (B.dloc_mem τ hτ).1

/-- The model has the smoothness of `SignalModel.IsSmooth`. -/
theorem signal_isSmooth : B.signal.IsSmooth B.lip := by
  have := B.prob
  have : IsProbabilityMeasure B.signal.noise := B.prob
  have hc : ∀ c : ℝ, ∫ _ω, c ∂B.noise = c := fun c => by
    rw [integral_const, probReal_univ, one_smul]
  refine ⟨fun τ _ => (integrable_const _).add B.integrable_noise, fun τ hτ τ' hτ' => ?_,
    fun τ _ => integrable_const _, fun τ hτ => ?_, fun τ hτ p hp hp1 => ?_, ?_, ?_⟩
  · have e : ∀ ω, |B.signal.val τ ω - B.signal.val τ' ω| = |B.loc τ - B.loc τ'| := fun ω => by
      change |B.loc τ + ω - (B.loc τ' + ω)| = _
      rw [add_sub_add_right_eq_sub]
    simp only [e]
    exact (hc _).le.trans (B.abs_loc_sub_le hτ hτ')
  · refine (hc |B.dloc τ|).le.trans ?_
    rw [abs_of_nonneg (B.dloc_mem τ hτ).1]
    exact (B.dloc_mem τ hτ).2
  · have ip : Integrable p B.noise := Integrable.of_bound hp 1 hp1
    have iω : Integrable (fun ω => ω * p ω) B.noise :=
      B.integrable_noise.mul_bdd (c := 1) hp hp1
    have e : (fun s => ∫ ω, B.signal.val s ω * p ω ∂B.signal.noise) = fun s =>
        B.loc s * (∫ ω, p ω ∂B.noise) + ∫ ω, ω * p ω ∂B.noise := by
      funext s
      rw [← integral_const_mul, ← integral_add (ip.const_mul _) iω]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      change (B.loc s + ω) * p ω = _
      ring
    rw [e]
    have h1 := ((B.hasDerivAt_loc τ (Set.Ioo_subset_Icc_self hτ)).mul_const
      (∫ ω, p ω ∂B.noise)).add_const (∫ ω, ω * p ω ∂B.noise)
    refine h1.congr_deriv ?_
    exact (integral_const_mul _ _).symm
  · exact ((B.measurable_loc.comp measurable_fst).add measurable_snd).aestronglyMeasurable
  · exact (B.measurable_dloc.comp measurable_fst).aestronglyMeasurable

end HandicapBuyer

/-- **The special case of p. 227 with moving supports** (Börgers, p. 227). If `θ = a(τ) + ω` and the
distribution function `H` of `ω` has the derivative `h`, then
`∂F(θ|τ)/∂τ = -a'(τ) f(θ|τ)`: the quotient `(∂F/∂τ)/f` is `φ(τ) = -a'(τ)` for all `θ`. -/
theorem claim_11_2_handicap_location (B : HandicapBuyer) {h : ℝ → ℝ} {τ θ : ℝ}
    (hτ : τ ∈ Set.Icc B.ante.lo B.ante.hi)
    (hH : HasDerivAt (fun x => B.noise.real (Set.Iic x)) (h (θ - B.loc τ)) (θ - B.loc τ)) :
    (∀ s, B.noise.real {ω | B.loc s + ω ≤ θ} = B.noise.real (Set.Iic (θ - B.loc s))) ∧
    HasDerivAt (fun x => B.noise.real {ω | B.loc τ + ω ≤ x}) (h (θ - B.loc τ)) θ ∧
    HasDerivAt (fun s => B.noise.real {ω | B.loc s + ω ≤ θ}) (-B.dloc τ * h (θ - B.loc τ)) τ := by
  have e : ∀ s x, {ω | B.loc s + ω ≤ x} = Set.Iic (x - B.loc s) := fun s x => by
    ext ω
    exact ⟨fun h => by simp only [Set.mem_ofPred_eq] at h; exact Set.mem_Iic.2 (by linarith),
      fun h => by have := Set.mem_Iic.1 h; simp only [Set.mem_ofPred_eq]; linarith⟩
  refine ⟨fun s => by rw [e], ?_, ?_⟩
  · simp only [e]
    exact (hH.comp θ ((hasDerivAt_id' θ).sub_const (B.loc τ))).congr_deriv (mul_one _)
  · simp only [e]
    refine (hH.comp τ ((B.hasDerivAt_loc τ hτ).const_sub θ)).congr_deriv ?_
    ring

/-! ### The first round -/

/-- The signal models of all buyers. -/
def handicapSignals (B : ι → HandicapBuyer) (j : ι) : SignalModel := (B j).signal

/-- The bids `θ_j - p_j(τ_j)` of the buyers if they buy the premia designed for them. They are the
virtual valuations. -/
noncomputable def handicapBids (B : ι → HandicapBuyer) : (ι → ℝ × ℝ) → ι → ℝ :=
  SeqAuction.signalVirtual (handicapSignals B)

/-- The distribution of the own shock and, independently, of the types of all buyers. -/
noncomputable def handicapLaw (B : ι → HandicapBuyer) (i : ι) : Measure (ℝ × (ι → ℝ × ℝ)) :=
  (B i).noise.prod (signalLaw (handicapSignals B))

/-- The probability of winning if the effective valuation is `x + ω`. -/
noncomputable def handicapWin (B : ι → HandicapBuyer) (i : ι) (x : ℝ) : ℝ :=
  ∫ p, topAlloc (update (handicapBids B p.2) i (x + p.1)) i ∂handicapLaw B i

/-- The expected surplus `E[max(x + ω - r, 0)]` in the second round if the effective valuation is
`x + ω`. -/
noncomputable def handicapValue (B : ι → HandicapBuyer) (i : ι) (x : ℝ) : ℝ :=
  ∫ p, max (x + p.1 - rivalBid (handicapBids B p.2) i) 0 ∂handicapLaw B i

/-- The information rent `∫_{τ̲}^{τ} a_i'(s) Pr(i wins | s) ds`. -/
noncomputable def handicapRent (B : ι → HandicapBuyer) (i : ι) (τ : ℝ) : ℝ :=
  ∫ s in (B i).ante.lo..τ, (B i).dloc s * handicapWin B i ((B i).loc s - (B i).premium s)

/-- **The fee** `t_i0(τ_i)` for the premium `p_i(τ_i)` (Börgers, p. 227): the expected surplus in
the second round minus the information rent. -/
noncomputable def handicapFee (B : ι → HandicapBuyer) (i : ι) (τ : ℝ) : ℝ :=
  handicapValue B i ((B i).loc τ - (B i).premium τ) - handicapRent B i τ

/-- The expected payoff of buyer `i` with the ex ante type `τ` who buys the premium designed for
`τ'` and then bids `β ω`, if the others buy the premia designed for them and bid their valuations
minus the premia. -/
noncomputable def handicapPayoff (B : ι → HandicapBuyer) (i : ι) (τ τ' : ℝ) (β : ℝ → ℝ) : ℝ :=
  -handicapFee B i τ' + ∫ p, topAlloc (update (handicapBids B p.2) i (β p.1)) i *
    ((B i).loc τ + p.1 - (B i).premium τ' - rivalBid (handicapBids B p.2) i) ∂handicapLaw B i

variable (B : ι → HandicapBuyer) (i : ι)

omit [LinearOrder ι] in
theorem isProbabilityMeasure_handicapLaw : IsProbabilityMeasure (handicapLaw B i) := by
  have := (B i).prob
  have := isProbabilityMeasure_signalLaw (handicapSignals B)
  unfold handicapLaw
  infer_instance

omit [Fintype ι] [LinearOrder ι] in
theorem handicapSignals_smooth (j : ι) : (handicapSignals B j).IsSmooth (B j).lip :=
  (B j).signal_isSmooth

theorem integrable_rivalBid :
    Integrable (fun z => rivalBid (handicapBids B z) i) (signalLaw (handicapSignals B)) := by
  have hS := handicapSignals_smooth B
  have h1 : Integrable (fun z => ∑ j, |handicapBids B z j|) (signalLaw (handicapSignals B)) :=
    integrable_finsetSum _ fun j _ => (SeqAuction.integrable_signalVirtual hS j).abs
  refine h1.mono' ((measurable_rivalBid i).comp_aemeasurable
    (SeqAuction.aemeasurable_signalVirtual hS)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (rivalBid_nonneg _ _)]
  refine rivalBid_le (Finset.sum_nonneg fun j _ => abs_nonneg _) fun j _ => (le_abs_self _).trans ?_
  exact Finset.single_le_sum (f := fun j => |handicapBids B z j|) (fun j _ => abs_nonneg _)
    (Finset.mem_univ j)

omit [LinearOrder ι] in
theorem aemeasurable_handicapBids :
    AEMeasurable (fun p : ℝ × (ι → ℝ × ℝ) => handicapBids B p.2) (handicapLaw B i) := by
  have := isProbabilityMeasure_signalLaw (handicapSignals B)
  exact (SeqAuction.aemeasurable_signalVirtual (handicapSignals_smooth B)).comp_snd

theorem aestronglyMeasurable_win {β : ℝ → ℝ} (hβ : Measurable β) :
    AEStronglyMeasurable (fun p : ℝ × (ι → ℝ × ℝ) =>
      topAlloc (update (handicapBids B p.2) i (β p.1)) i) (handicapLaw B i) := by
  have h1 : Measurable fun y : (ι → ℝ) × ℝ => topAlloc (update y.1 i y.2) i :=
    (topAlloc_isRule.meas i).comp measurable_update'
  exact (h1.comp_aemeasurable ((aemeasurable_handicapBids B i).prodMk
    (hβ.comp measurable_fst).aemeasurable)).aestronglyMeasurable

/-- `x + ω - r` is integrable. -/
theorem integrable_margin (x : ℝ) : Integrable (fun p : ℝ × (ι → ℝ × ℝ) =>
    x + p.1 - rivalBid (handicapBids B p.2) i) (handicapLaw B i) := by
  have := (B i).prob
  have := isProbabilityMeasure_signalLaw (handicapSignals B)
  have := isProbabilityMeasure_handicapLaw B i
  have h1 : Integrable (fun p : ℝ × (ι → ℝ × ℝ) => p.1) (handicapLaw B i) :=
    (B i).integrable_noise.comp_fst _
  have h2 : Integrable (fun p : ℝ × (ι → ℝ × ℝ) => rivalBid (handicapBids B p.2) i)
      (handicapLaw B i) := (integrable_rivalBid B i).comp_snd _
  exact ((integrable_const x).add h1).sub h2

theorem integrable_win_mul {β : ℝ → ℝ} (hβ : Measurable β) {f : ℝ × (ι → ℝ × ℝ) → ℝ}
    (hf : Integrable f (handicapLaw B i)) : Integrable (fun p =>
      topAlloc (update (handicapBids B p.2) i (β p.1)) i * f p) (handicapLaw B i) := by
  refine hf.bdd_mul (c := 1) (aestronglyMeasurable_win B i hβ)
    (Filter.Eventually.of_forall fun p => ?_)
  have := topAlloc_mem (update (handicapBids B p.2) i (β p.1)) i
  rw [Real.norm_eq_abs, abs_of_nonneg this.1]
  exact this.2

theorem integrable_win {β : ℝ → ℝ} (hβ : Measurable β) : Integrable (fun p =>
    topAlloc (update (handicapBids B p.2) i (β p.1)) i) (handicapLaw B i) := by
  have := isProbabilityMeasure_handicapLaw B i
  simpa using integrable_win_mul B i hβ (integrable_const (1 : ℝ))

theorem handicapWin_mem (x : ℝ) : handicapWin B i x ∈ Set.Icc (0 : ℝ) 1 := by
  have := isProbabilityMeasure_handicapLaw B i
  refine ⟨integral_nonneg fun p => (topAlloc_mem _ _).1, ?_⟩
  have h := integral_mono (integrable_win B i (β := fun ω => x + ω) (by fun_prop))
    (integrable_const (1 : ℝ)) fun p => (topAlloc_mem _ _).2
  rwa [integral_const, probReal_univ, one_smul] at h

theorem handicapWin_mono : Monotone (handicapWin B i) := fun x y h =>
  integral_mono (integrable_win B i (β := fun ω => x + ω) (by fun_prop))
    (integrable_win B i (β := fun ω => y + ω) (by fun_prop)) fun p =>
      topAlloc_isRule.mono _ i _ _ (by linarith)

/-- The value of the second round lies above its tangents: with the effective valuation `y + ω` the
buyer can bid as if it were `x + ω`. -/
theorem handicapValue_ge (x y : ℝ) :
    handicapValue B i x + handicapWin B i x * (y - x) ≤ handicapValue B i y := by
  have i1 := (integrable_margin B i x).pos_part
  have i2 := (integrable_win B i (β := fun ω => x + ω) (by fun_prop)).mul_const (y - x)
  rw [handicapValue, handicapWin, ← integral_mul_const, ← integral_add i1 i2]
  refine integral_mono (i1.add i2) (integrable_margin B i y).pos_part fun p => ?_
  obtain ⟨h1, -⟩ := claim_11_2_handicap_dominant (handicapBids B p.2) i (x + p.1) 0
  obtain ⟨h2, h3⟩ := claim_11_2_handicap_dominant (handicapBids B p.2) i (y + p.1) 0
  have h4 := h3 (x + p.1)
  rw [h2] at h4
  simp only [sub_zero] at h1 h4
  change max (x + p.1 - rivalBid (handicapBids B p.2) i) 0 +
    topAlloc (update (handicapBids B p.2) i (x + p.1)) i * (y - x) ≤
      max (y + p.1 - rivalBid (handicapBids B p.2) i) 0
  rw [← h1]
  linarith

theorem abs_handicapValue_sub_le (x y : ℝ) :
    |handicapValue B i x - handicapValue B i y| ≤ |x - y| := by
  have h1 := handicapValue_ge B i x y
  have h2 := handicapValue_ge B i y x
  have h3 := handicapWin_mem B i x
  have h4 := handicapWin_mem B i y
  rw [abs_le]
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (by linarith)]
    constructor <;> nlinarith [h3.1, h3.2, h4.1, h4.2]
  · rw [abs_of_nonneg (by linarith)]
    constructor <;> nlinarith [h3.1, h3.2, h4.1, h4.2]

/-- With a fixed premium `p₀`, the value of the second round, as a function of the ex ante type, is
the integral of `a'(s) Pr(win)`. -/
theorem handicapValue_ftc (p₀ : ℝ) :
    IntervalIntegrable (fun s => (B i).dloc s * handicapWin B i ((B i).loc s - p₀)) volume
      (B i).ante.lo (B i).ante.hi ∧
    ∀ τ ∈ Set.Icc (B i).ante.lo (B i).ante.hi, ∀ τ' ∈ Set.Icc (B i).ante.lo (B i).ante.hi,
      ∫ s in τ..τ', (B i).dloc s * handicapWin B i ((B i).loc s - p₀) =
        handicapValue B i ((B i).loc τ' - p₀) - handicapValue B i ((B i).loc τ - p₀) := by
  refine (envelope_lipschitz_ftc (W := fun s => handicapValue B i ((B i).loc s - p₀))
    (L := (B i).lip) (B i).ante.lo_lt_hi.le (fun x hx y hy => ?_) fun x hx hd => ?_).2
  · refine (abs_handicapValue_sub_le B i _ _).trans ?_
    rw [sub_sub_sub_cancel_right]
    exact (B i).abs_loc_sub_le hx hy
  · have h1 := ((B i).hasDerivAt_loc x (Set.Ioo_subset_Icc_self hx)).const_mul
      (handicapWin B i ((B i).loc x - p₀))
    have h2 := hd.hasDerivAt.sub h1
    have hmin : IsLocalMin ((fun s => handicapValue B i ((B i).loc s - p₀)) - fun s =>
        handicapWin B i ((B i).loc x - p₀) * (B i).loc s) x := by
      refine Filter.Eventually.of_forall fun s => ?_
      have := handicapValue_ge B i ((B i).loc x - p₀) ((B i).loc s - p₀)
      change handicapValue B i ((B i).loc x - p₀) - _ * _ ≤
        handicapValue B i ((B i).loc s - p₀) - _ * _
      linarith
    rw [mul_comm]
    exact sub_eq_zero.1 (hmin.hasDerivAt_eq_zero h2)

variable {B i}

theorem intervalIntegrable_rent (hr : (B i).IsRegular) :
    IntervalIntegrable (fun s => (B i).dloc s *
      handicapWin B i ((B i).loc s - (B i).premium s)) volume (B i).ante.lo (B i).ante.hi := by
  have hmono : MonotoneOn (fun s => handicapWin B i ((B i).loc s - (B i).premium s))
      (Set.Icc (B i).ante.lo (B i).ante.hi) := fun x hx y hy h =>
    handicapWin_mono B i (sub_le_sub ((B i).monotoneOn_loc hx hy h) (hr hx hy h))
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (B i).ante.lo_lt_hi.le]
  refine Integrable.of_bound ((B i).measurable_dloc.aestronglyMeasurable.mul
    (aemeasurable_restrict_of_monotoneOn measurableSet_Icc hmono).aestronglyMeasurable)
    (B i).lip ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have h1 := (B i).dloc_mem s hs
  have h2 := handicapWin_mem B i ((B i).loc s - (B i).premium s)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1.1 h2.1)]
  exact (mul_le_of_le_one_right h1.1 h2.2).trans h1.2

/-- No ex ante type gains by buying the premium designed for another type. -/
theorem handicapValue_sub_fee_le (hr : (B i).IsRegular) {τ τ' : ℝ}
    (hτ : τ ∈ Set.Icc (B i).ante.lo (B i).ante.hi)
    (hτ' : τ' ∈ Set.Icc (B i).ante.lo (B i).ante.hi) :
    handicapValue B i ((B i).loc τ - (B i).premium τ') - handicapFee B i τ' ≤
      handicapRent B i τ := by
  have hI := intervalIntegrable_rent hr
  obtain ⟨hJ, hF⟩ := handicapValue_ftc B i ((B i).premium τ')
  have hlo : (B i).ante.lo ∈ Set.Icc (B i).ante.lo (B i).ante.hi :=
    ⟨le_rfl, (B i).ante.lo_lt_hi.le⟩
  have hsub : ∀ {f : ℝ → ℝ}, IntervalIntegrable f volume (B i).ante.lo (B i).ante.hi →
      ∀ x ∈ Set.Icc (B i).ante.lo (B i).ante.hi, ∀ y ∈ Set.Icc (B i).ante.lo (B i).ante.hi,
        IntervalIntegrable f volume x y := fun hf x hx y hy => hf.mono_set (by
      rw [Set.uIcc_of_le (B i).ante.lo_lt_hi.le]
      exact Set.uIcc_subset_Icc hx hy)
  have e1 : handicapRent B i τ - handicapRent B i τ' = ∫ s in τ'..τ, (B i).dloc s *
      handicapWin B i ((B i).loc s - (B i).premium s) :=
    intervalIntegral.integral_interval_sub_left (hsub hI _ hlo _ hτ) (hsub hI _ hlo _ hτ')
  have e2 := hF τ' hτ' τ hτ
  have key : ∫ s in τ'..τ, (B i).dloc s * handicapWin B i ((B i).loc s - (B i).premium τ') ≤
      ∫ s in τ'..τ, (B i).dloc s * handicapWin B i ((B i).loc s - (B i).premium s) := by
    rcases le_total τ' τ with h | h
    · refine intervalIntegral.integral_mono_on h (hsub hJ _ hτ' _ hτ) (hsub hI _ hτ' _ hτ)
        fun s hs => ?_
      have hs' : s ∈ Set.Icc (B i).ante.lo (B i).ante.hi := ⟨hτ'.1.trans hs.1, hs.2.trans hτ.2⟩
      exact mul_le_mul_of_nonneg_left (handicapWin_mono B i
        (sub_le_sub_left (hr hτ' hs' hs.1) _)) ((B i).dloc_mem s hs').1
    · rw [intervalIntegral.integral_symm τ τ', intervalIntegral.integral_symm τ τ']
      refine neg_le_neg (intervalIntegral.integral_mono_on h (hsub hI _ hτ _ hτ')
        (hsub hJ _ hτ _ hτ') fun s hs => ?_)
      have hs' : s ∈ Set.Icc (B i).ante.lo (B i).ante.hi := ⟨hτ.1.trans hs.1, hs.2.trans hτ'.2⟩
      exact mul_le_mul_of_nonneg_left (handicapWin_mono B i
        (sub_le_sub_left (hr hs' hτ' hs.2) _)) ((B i).dloc_mem s hs').1
  unfold handicapFee
  linarith

variable (B i)

theorem handicapPayoff_le (τ τ' : ℝ) {β : ℝ → ℝ} (hβ : Measurable β) :
    handicapPayoff B i τ τ' β ≤
      handicapValue B i ((B i).loc τ - (B i).premium τ') - handicapFee B i τ' ∧
    handicapPayoff B i τ τ' (fun ω => (B i).loc τ + ω - (B i).premium τ') =
      handicapValue B i ((B i).loc τ - (B i).premium τ') - handicapFee B i τ' := by
  have hm : ∀ p : ℝ × (ι → ℝ × ℝ), (B i).loc τ + p.1 - (B i).premium τ' -
      rivalBid (handicapBids B p.2) i = (B i).loc τ - (B i).premium τ' + p.1 -
        rivalBid (handicapBids B p.2) i := fun p => by ring
  have i1 := integrable_margin B i ((B i).loc τ - (B i).premium τ')
  unfold handicapPayoff handicapValue
  constructor
  · rw [neg_add_eq_sub]
    refine sub_le_sub_right ?_ _
    refine integral_mono ?_ i1.pos_part fun p => ?_
    · simp only [hm]
      exact integrable_win_mul B i hβ i1
    · obtain ⟨h1, h2⟩ := claim_11_2_handicap_dominant (handicapBids B p.2) i
        ((B i).loc τ + p.1) ((B i).premium τ')
      have h3 := h2 (β p.1)
      rw [h1] at h3
      change _ ≤ max ((B i).loc τ - (B i).premium τ' + p.1 - rivalBid (handicapBids B p.2) i) 0
      rw [← hm]
      exact h3
  · rw [neg_add_eq_sub]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    beta_reduce
    rw [(claim_11_2_handicap_dominant (handicapBids B p.2) i
      ((B i).loc τ + p.1) ((B i).premium τ')).1, hm]

variable {B i}

/-- **The handicap auction has the equilibrium of p. 227** (Börgers). Let the premium be decreasing
(Assumption 11.2) and let the fee for the premium `p_i(τ_i)` be `handicapFee`. Suppose that the
others buy the premia designed for them and bid their valuations minus the premia. Then it is
optimal for each ex ante type `τ` of buyer `i` to buy the premium `p_i(τ)` and to bid `θ - p_i(τ)`:
no other premium, combined with any bids in the second round, gives her more. Her expected payoff
is the information rent, so she is willing to participate; it is zero for the lowest type. -/
theorem claim_11_2_handicap_equilibrium (hr : (B i).IsRegular) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (B i).ante.lo (B i).ante.hi) :
    (∀ τ' ∈ Set.Icc (B i).ante.lo (B i).ante.hi, ∀ β : ℝ → ℝ, Measurable β →
      handicapPayoff B i τ τ' β ≤
        handicapPayoff B i τ τ fun ω => (B i).loc τ + ω - (B i).premium τ) ∧
    (handicapPayoff B i τ τ fun ω => (B i).loc τ + ω - (B i).premium τ) = handicapRent B i τ ∧
    0 ≤ handicapRent B i τ ∧ handicapRent B i (B i).ante.lo = 0 := by
  have h1 : (handicapPayoff B i τ τ fun ω => (B i).loc τ + ω - (B i).premium τ) =
      handicapRent B i τ := by
    rw [(handicapPayoff_le B i τ τ measurable_id).2, handicapFee]
    ring
  refine ⟨fun τ' hτ' β hβ => ?_, h1, ?_, intervalIntegral.integral_same⟩
  · rw [h1]
    exact (handicapPayoff_le B i τ τ' hβ).1.trans (handicapValue_sub_fee_le hr hτ hτ')
  · exact intervalIntegral.integral_nonneg hτ.1 fun s hs =>
      mul_nonneg ((B i).dloc_mem s ⟨hs.1, hs.2.trans hτ.2⟩).1 (handicapWin_mem B i _).1

/-! ### The outcome is optimal -/

/-- The outcome of the handicap auction as a direct mechanism: the winner is the buyer with the
highest bid `θ_i - p_i(τ_i)`, if it is positive; buyer `i` pays the fee, and if she wins the second
highest bid and her premium. -/
noncomputable def handicapOutcome (B : ι → HandicapBuyer) : SeqAuction ι where
  q z := topAlloc (handicapBids B z)
  t z i := handicapFee B i (z i).1 + topAlloc (handicapBids B z) i *
    (rivalBid (handicapBids B z) i + (B i).premium (z i).1)

omit [Fintype ι] in
theorem handicapBids_update (B : ι → HandicapBuyer) (z : ι → ℝ × ℝ) (i : ι) (τ ω : ℝ) :
    handicapBids B (update z i (τ, ω)) =
      update (handicapBids B z) i ((B i).loc τ + ω - (B i).premium τ) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [handicapBids, SeqAuction.signalVirtual, update_self]
    rfl
  · simp only [handicapBids, SeqAuction.signalVirtual, update_of_ne hj]

theorem handicapOutcome_update (B : ι → HandicapBuyer) (z : ι → ℝ × ℝ) (i : ι) (τ ω : ℝ) :
    (handicapOutcome B).q (update z i (τ, ω)) i =
      topAlloc (update (handicapBids B z) i ((B i).loc τ + ω - (B i).premium τ)) i ∧
    (handicapOutcome B).t (update z i (τ, ω)) i = handicapFee B i τ +
      topAlloc (update (handicapBids B z) i ((B i).loc τ + ω - (B i).premium τ)) i *
        (rivalBid (handicapBids B z) i + (B i).premium τ) := by
  unfold handicapOutcome
  simp only [handicapBids_update, rivalBid_update, update_self, and_self]

/-- What buyer `i` gets from the report `τ'` and the reporting function `r` for the shock is what
she gets in the auction from the premium for `τ'` and the corresponding bids. -/
theorem handicapOutcome_payoff (B : ι → HandicapBuyer) (i : ι) (τ τ' : ℝ) {r : ℝ → ℝ}
    (hr : Measurable r) :
    Integrable (fun ω => ((handicapOutcome B).signalInterim (handicapSignals B) i).q τ' (r ω))
      (B i).noise ∧
    Integrable (fun ω => ((handicapOutcome B).signalInterim (handicapSignals B) i).t τ' (r ω))
      (B i).noise ∧
    ∫ ω, (((B i).loc τ + ω) *
        ((handicapOutcome B).signalInterim (handicapSignals B) i).q τ' (r ω) -
      ((handicapOutcome B).signalInterim (handicapSignals B) i).t τ' (r ω)) ∂(B i).noise =
      handicapPayoff B i τ τ' fun ω => (B i).loc τ' + r ω - (B i).premium τ' := by
  have := (B i).prob
  have := isProbabilityMeasure_signalLaw (handicapSignals B)
  have := isProbabilityMeasure_handicapLaw B i
  set β : ℝ → ℝ := fun ω => (B i).loc τ' + r ω - (B i).premium τ' with hβdef
  have hβ : Measurable β := (hr.const_add _).sub_const _
  set Q : ℝ → ℝ := fun ω => ∫ z, topAlloc (update (handicapBids B z) i (β ω)) i
    ∂signalLaw (handicapSignals B) with hQ
  have eq : ∀ ω, ((handicapOutcome B).signalInterim (handicapSignals B) i).q τ' (r ω) = Q ω :=
    fun ω => integral_congr_ae (Filter.Eventually.of_forall fun z =>
      (handicapOutcome_update B z i τ' (r ω)).1)
  have iq := integrable_win B i hβ
  have ir : Integrable (fun p : ℝ × (ι → ℝ × ℝ) => rivalBid (handicapBids B p.2) i +
      (B i).premium τ') (handicapLaw B i) :=
    ((integrable_rivalBid B i).comp_snd _).add (integrable_const _)
  have it : Integrable (fun p : ℝ × (ι → ℝ × ℝ) => handicapFee B i τ' +
      topAlloc (update (handicapBids B p.2) i (β p.1)) i *
        (rivalBid (handicapBids B p.2) i + (B i).premium τ')) (handicapLaw B i) :=
    (integrable_const _).add (integrable_win_mul B i hβ ir)
  have et : ∀ ω, ((handicapOutcome B).signalInterim (handicapSignals B) i).t τ' (r ω) =
      ∫ z, (handicapFee B i τ' + topAlloc (update (handicapBids B z) i (β ω)) i *
        (rivalBid (handicapBids B z) i + (B i).premium τ')) ∂signalLaw (handicapSignals B) :=
    fun ω => integral_congr_ae (Filter.Eventually.of_forall fun z =>
      (handicapOutcome_update B z i τ' (r ω)).2)
  simp only [eq, et]
  have jq : Integrable Q (B i).noise := iq.integral_prod_left
  have jt := it.integral_prod_left
  refine ⟨jq, jt, ?_⟩
  have iω : Integrable (fun p : ℝ × (ι → ℝ × ℝ) => topAlloc (update (handicapBids B p.2) i
      (β p.1)) i * ((B i).loc τ + p.1)) (handicapLaw B i) := integrable_win_mul B i hβ
    ((integrable_const _).add ((B i).integrable_noise.comp_fst _))
  have jω : Integrable (fun ω => ((B i).loc τ + ω) * Q ω) (B i).noise := by
    refine iω.integral_prod_left.congr (Filter.Eventually.of_forall fun ω => ?_)
    change ∫ z, topAlloc (update (handicapBids B z) i (β ω)) i * ((B i).loc τ + ω)
      ∂signalLaw (handicapSignals B) = _
    rw [integral_mul_const, mul_comm]
  have e1 : ∫ ω, ((B i).loc τ + ω) * Q ω ∂(B i).noise = ∫ p, topAlloc (update
      (handicapBids B p.2) i (β p.1)) i * ((B i).loc τ + p.1) ∂handicapLaw B i := by
    refine Eq.trans ?_ (integral_prod _ iω).symm
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    change _ = ∫ z, topAlloc (update (handicapBids B z) i (β ω)) i * ((B i).loc τ + ω)
      ∂signalLaw (handicapSignals B)
    rw [integral_mul_const, mul_comm]
  have e3 : ∫ ω, ∫ z, (handicapFee B i τ' + topAlloc (update (handicapBids B z) i (β ω)) i *
      (rivalBid (handicapBids B z) i + (B i).premium τ')) ∂signalLaw (handicapSignals B)
        ∂(B i).noise = ∫ p, (handicapFee B i τ' +
          topAlloc (update (handicapBids B p.2) i (β p.1)) i *
            (rivalBid (handicapBids B p.2) i + (B i).premium τ')) ∂handicapLaw B i :=
    (integral_prod _ it).symm
  rw [integral_sub jω jt, e1, e3, ← integral_sub iω it, handicapPayoff]
  have i3 : Integrable (fun p : ℝ × (ι → ℝ × ℝ) => topAlloc (update (handicapBids B p.2) i
      (β p.1)) i * ((B i).loc τ + p.1 - (B i).premium τ' - rivalBid (handicapBids B p.2) i))
      (handicapLaw B i) := by
    refine integrable_win_mul B i hβ ((integrable_margin B i
      ((B i).loc τ - (B i).premium τ')).congr (Filter.Eventually.of_forall fun p => ?_))
    beta_reduce
    ring
  have e2 : ∫ _p, -handicapFee B i τ' ∂handicapLaw B i = -handicapFee B i τ' := by
    rw [integral_const, probReal_univ, one_smul]
  rw [← e2, ← integral_add (integrable_const _) i3]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  beta_reduce
  ring

theorem integrable_handicapFee (hr : (B i).IsRegular) :
    Integrable (handicapFee B i) (B i).ante.measure := by
  have := (B i).ante.isProbabilityMeasure
  have hI := intervalIntegrable_rent hr
  have hac : (B i).ante.measure ≪ volume.restrict (Set.Icc (B i).ante.lo (B i).ante.hi) := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    rw [Measure.restrict_apply hs] at h0
    have h1 : (B i).ante.measure (s ∩ Set.Icc (B i).ante.lo (B i).ante.hi) = 0 :=
      withDensity_absolutelyContinuous _ _ h0
    refine measure_mono_null (t := s ∩ Set.Icc (B i).ante.lo (B i).ante.hi ∪
      (Set.Icc (B i).ante.lo (B i).ante.hi)ᶜ) (fun x hx => ?_)
      (measure_union_null h1 (B i).ante.measure_compl_Icc)
    by_cases h : x ∈ Set.Icc (B i).ante.lo (B i).ante.hi
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr h
  have hRc : ContinuousOn (handicapRent B i) (Set.Icc (B i).ante.lo (B i).ante.hi) := by
    have := intervalIntegral.continuousOn_primitive_interval' hI Set.left_mem_uIcc
    rwa [Set.uIcc_of_le (B i).ante.lo_lt_hi.le] at this
  have hRm := (hRc.aestronglyMeasurable measurableSet_Icc).mono_ac hac
  have hVc : Continuous (handicapValue B i) := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    exact abs_handicapValue_sub_le B i x y
  have hcdf : Measurable (B i).ante.cdf := (intervalIntegral.continuous_primitive
    (fun a b => (B i).ante.integrable_dens.intervalIntegrable) _).measurable
  have hpm : Measurable (B i).premium :=
    ((hcdf.const_sub 1).div (B i).ante.measurable_dens).mul (B i).measurable_dloc
  have hVm : Measurable fun τ => handicapValue B i ((B i).loc τ - (B i).premium τ) :=
    hVc.measurable.comp ((B i).measurable_loc.sub hpm)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hRc
  have hV0 : ∀ x, 0 ≤ handicapValue B i x := fun x => integral_nonneg fun p => le_max_right _ _
  have hVmono : Monotone (handicapValue B i) := fun x y h => by
    have h1 := handicapValue_ge B i x y
    have h2 := mul_nonneg (handicapWin_mem B i x).1 (sub_nonneg.2 h)
    linarith
  refine Integrable.of_bound (hVm.aestronglyMeasurable.sub hRm)
    (handicapValue B i ((B i).loc (B i).ante.hi) + C) ?_
  have hsupp : ∀ᵐ τ ∂(B i).ante.measure, τ ∈ Set.Icc (B i).ante.lo (B i).ante.hi :=
    mem_ae_iff.2 (B i).ante.measure_compl_Icc
  filter_upwards [hsupp] with τ hτ
  have h1 := hVmono (sub_le_self ((B i).loc τ) ((B i).premium_nonneg hτ))
  have h2 := hVmono ((B i).monotoneOn_loc hτ ⟨(B i).ante.lo_lt_hi.le, le_rfl⟩ hτ.2)
  have h3 := hC τ hτ
  refine (norm_sub_le _ _).trans (add_le_add ?_ h3)
  rw [Real.norm_eq_abs, abs_of_nonneg (hV0 _)]
  exact h1.trans h2

/-- **The handicap auction is optimal** (Börgers, p. 227). Let all premia be decreasing. The outcome
of the handicap auction gives the good to the buyer with the largest virtual valuation
`ψ_i = θ_i - p_i(τ_i)`, if it is positive. It is incentive compatible and individually rational,
also if the buyers can misreport the shocks. Its expected revenue is the expected value of the
largest positive virtual valuation, and no mechanism that is incentive compatible and
individually rational has a larger one, even if the shocks `ω_i` are public. -/
theorem claim_11_2_handicap_optimal (hr : ∀ i, (B i).IsRegular) :
    (∀ z i, (handicapOutcome B).q z i =
      topAlloc (fun j => (B j).loc (z j).1 + (z j).2 - (B j).premium (z j).1) i) ∧
    (handicapOutcome B).IsFeasibleSignal (handicapSignals B) ∧
    (∀ i, (handicapSignals B i).IsICPrivate
      ((handicapOutcome B).signalInterim (handicapSignals B) i)) ∧
    (handicapOutcome B).signalRevenue (handicapSignals B) =
      SeqAuction.signalMaxRevenue (handicapSignals B) ∧
    ∀ A : SeqAuction ι, A.IsFeasibleSignal (handicapSignals B) →
      A.signalRevenue (handicapSignals B) ≤
        (handicapOutcome B).signalRevenue (handicapSignals B) := by
  have hS := handicapSignals_smooth B
  have hprob := fun j => (B j).prob
  have hp := isProbabilityMeasure_signalLaw (handicapSignals B)
  have hpj := fun j => isProbabilityMeasure_law_signal (handicapSignals B j)
  have hante := fun j => (B j).ante.isProbabilityMeasure
  have hqm : ∀ i, AEStronglyMeasurable (fun z => (handicapOutcome B).q z i)
      (signalLaw (handicapSignals B)) := fun i => ((topAlloc_isRule.meas i).comp_aemeasurable
    (SeqAuction.aemeasurable_signalVirtual hS)).aestronglyMeasurable
  have hqb : ∀ i z, ‖(handicapOutcome B).q z i‖ ≤ 1 := fun i z => by
    have : (handicapOutcome B).q z i ∈ Set.Icc (0 : ℝ) 1 := topAlloc_mem (handicapBids B z) i
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]
    exact this.2
  have hqi : ∀ i, Integrable (fun z => (handicapOutcome B).q z i)
      (signalLaw (handicapSignals B)) := fun i =>
    Integrable.of_bound (hqm i) 1 (Filter.Eventually.of_forall (hqb i))
  have hslice : ∀ i x, AEStronglyMeasurable (fun z => topAlloc (update (handicapBids B z) i x) i)
      (signalLaw (handicapSignals B)) := fun i x => by
    have h1 : Measurable fun b : ι → ℝ => update b i x :=
      measurable_update'.comp (measurable_id.prodMk measurable_const)
    exact (((topAlloc_isRule.meas i).comp h1).comp_aemeasurable
      (SeqAuction.aemeasurable_signalVirtual hS)).aestronglyMeasurable
  have hprem : ∀ i, Integrable (fun z : ι → ℝ × ℝ => (B i).premium (z i).1)
      (signalLaw (handicapSignals B)) := fun i =>
    (measurePreserving_eval (fun j => (handicapSignals B j).law) i).integrable_comp_of_integrable
      (hS i).integrable_hazard_slope
  have hfee : ∀ i, Integrable (fun z : ι → ℝ × ℝ => handicapFee B i (z i).1)
      (signalLaw (handicapSignals B)) := fun i => by
    have : IsProbabilityMeasure (handicapSignals B i).noise := (B i).prob
    have h1 : Integrable (fun x : ℝ × ℝ => handicapFee B i x.1) (handicapSignals B i).law :=
      (integrable_handicapFee (hr i)).comp_fst _
    exact (measurePreserving_eval (fun j =>
      (handicapSignals B j).law) i).integrable_comp_of_integrable h1
  have hU : ∀ i τ, (handicapSignals B i).U
      ((handicapOutcome B).signalInterim (handicapSignals B) i) τ =
        handicapPayoff B i τ τ fun ω => (B i).loc τ + ω - (B i).premium τ := fun i τ =>
    (handicapOutcome_payoff B i τ τ measurable_id).2.2
  have hadm : ∀ i, (handicapSignals B i).IsAdmissible
      ((handicapOutcome B).signalInterim (handicapSignals B) i) := fun i => by
    refine ⟨fun τ _ ω _ => ⟨integral_nonneg fun z => (topAlloc_mem _ _).1, ?_⟩, fun τ _ =>
      (handicapOutcome_payoff B i τ τ measurable_id).1.aestronglyMeasurable, fun τ _ =>
      (handicapOutcome_payoff B i τ τ measurable_id).2.1⟩
    have h4 := integral_mono_of_nonneg (μ := signalLaw (handicapSignals B))
      (f := fun z => (handicapOutcome B).q (update z i (τ, ω)) i) (g := fun _ => (1 : ℝ))
      (Filter.Eventually.of_forall fun z => (topAlloc_mem _ _).1) (integrable_const _)
      (Filter.Eventually.of_forall fun z => (topAlloc_mem _ _).2)
    rwa [integral_const, probReal_univ, one_smul] at h4
  have hpriv : ∀ i, (handicapSignals B i).IsICPrivate
      ((handicapOutcome B).signalInterim (handicapSignals B) i) := by
    intro i τ hτ τ' hτ' r hrm _ _
    rw [hU]
    refine (handicapOutcome_payoff B i τ τ' hrm).2.2.le.trans ?_
    exact (claim_11_2_handicap_equilibrium (hr i) hτ).1 τ' hτ' _ ((hrm.const_add _).sub_const _)
  have hF : (handicapOutcome B).IsFeasibleSignal (handicapSignals B) := by
    refine ⟨fun z _ => (topAlloc_optimal _).1, hqm, fun i => ?_, fun i τ _ ω _ => ?_,
      fun i τ _ ω _ => ?_, fun i => ⟨hadm i, ?_, (hpriv i).isICObs (hadm i) (hS i),
        fun τ hτ => ?_⟩⟩
    · exact (hfee i).add (((integrable_rivalBid B i).add (hprem i)).bdd_mul (c := 1) (hqm i)
        (Filter.Eventually.of_forall (hqb i)))
    · simp only [(handicapOutcome_update B _ i τ ω).1]
      exact hslice i _
    · simp only [(handicapOutcome_update B _ i τ ω).2]
      refine (integrable_const _).add (((integrable_rivalBid B i).add
        (integrable_const _)).bdd_mul (c := 1) (hslice i _)
          (Filter.Eventually.of_forall fun z => ?_))
      have := topAlloc_mem (update (handicapBids B z) i ((B i).loc τ + ω - (B i).premium τ)) i
      rw [Real.norm_eq_abs, abs_of_nonneg this.1]
      exact this.2
    · exact (integral_update_pi (fun j => (handicapSignals B j).law) i
        (hqi i)).1.aestronglyMeasurable
    · obtain ⟨-, h2, h3, -⟩ := claim_11_2_handicap_equilibrium (hr i) hτ
      rw [hU, h2]
      exact h3
  have hrev := (hF.revenue_le hS).2 (fun i => ?_)
    (Filter.Eventually.of_forall fun z => topAlloc_optimal _)
  · exact ⟨fun z i => rfl, hF, hpriv, hrev, fun A hA => hrev ▸ (hA.revenue_le hS).1⟩
  · have hlo : (B i).ante.lo ∈ Set.Icc (B i).ante.lo (B i).ante.hi :=
      ⟨le_rfl, (B i).ante.lo_lt_hi.le⟩
    obtain ⟨-, h2, -, h4⟩ := claim_11_2_handicap_equilibrium (hr i) hlo
    exact (hU i _).trans (h2.trans h4)

/-- **An instance**: `τ` and `ω` are independent and uniform on `[0, 1]` and `θ = τ + ω`. -/
noncomputable def uniformHandicap : HandicapBuyer where
  ante := uniform01
  noise := unitLaw
  prob := isProbabilityMeasure_unitLaw
  bound := 1
  noise_bound := by
    filter_upwards [ae_unitLaw_mem] with ω hω
    rw [abs_of_nonneg hω.1]
    exact hω.2
  loc τ := τ
  dloc _ := 1
  lip := 1
  measurable_loc := measurable_id
  measurable_dloc := measurable_const
  hasDerivAt_loc := fun τ _ => hasDerivAt_id' τ
  dloc_mem := fun _ _ => ⟨zero_le_one, le_rfl⟩

/-- In the instance the premium is `p(τ) = 1 - τ`, which is decreasing, and the virtual valuation is
`θ - (1 - τ) = 2 τ + ω - 1`. -/
theorem claim_11_2_handicap_instance : uniformHandicap.IsRegular ∧
    ∀ τ ∈ Set.Icc (0 : ℝ) 1, uniformHandicap.premium τ = 1 - τ := by
  have h : ∀ τ ∈ Set.Icc (0 : ℝ) 1, uniformHandicap.premium τ = 1 - τ := fun τ hτ => by
    change (1 - uniform01.cdf τ) / uniform01.dens τ * 1 = _
    have hd : uniform01.dens τ = 1 := by
      change (Set.Icc (0 : ℝ) 1).indicator (fun _ => ((1 : ℝ) - 0)⁻¹) τ = 1
      rw [Set.indicator_of_mem hτ]
      norm_num
    rw [uniform01_cdf hτ, hd, div_one, mul_one]
  refine ⟨fun x hx y hy hxy => ?_, h⟩
  rw [h x hx, h y hy]
  linarith

end Borgers.DynamicDesign
