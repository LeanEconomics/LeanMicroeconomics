/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.Distributions
import KrishnaFoundations.IncompleteInformation
import KrishnaPrivateValues.Auctions

/-!
# Private values and symmetric equilibria

Krishna, *Auction Theory*, §2.1 (pp. 11-12), and the winning probabilities used in §2.3 (p. 14).

* `Format.game A S`: the game of incomplete information in which bidder `i`'s signal is his own
  value, for any joint distribution of the values. The strategies are functions from values to
  bids.
* `Format.interimPayoff A μ β i x b`: with independent values `X_j ∼ μ_j`, the expected profit of
  bidder `i` with value `x` who bids `b` against rivals who follow `β_j`. It is an integral over the
  rivals' values, with ties resolved as in the auction. `interim_eq_interimPayoff` shows that it is
  the interim payoff of the game. `interimPayment` and `winChance` are the corresponding expected
  payment and probability of winning.
* `Format.IsSymmetricEq A D β`: values are independent draws from `D`, and bidding `β(x)` is optimal
  at every `x ∈ [0, ω]` against all other bids when the others follow `β`.
* `winChance_eq_prod`: if ties have probability zero, a bid `b` wins with probability
  `∏_{j ≠ i} Prob[β_j(X_j) < b]`. For a symmetric increasing `β` this gives
  `G(z) = F(z)^{N-1}` at the bid `β(z)` (`winChance_symmetric`).
* `Format.expRevenue`, `Format.IsEfficient`: expected revenue and ex post efficiency.
-/

namespace Krishna.PrivateValues

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Independent draws -/

omit [DecidableEq ι] in
/-- With independent signals, an event of probability one for bidder `j` has probability one. -/
theorem ae_pi_of_ae {μ : ι → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)] {j : ι} {p : ℝ → Prop}
    (h : ∀ᵐ t ∂(μ j), p t) : ∀ᵐ y ∂(Measure.pi μ), p (y j) :=
  (measurePreserving_eval μ j).quasiMeasurePreserving.ae h

/-- The bids of the others when bidder `i` bids `b` are measurable functions of the values. -/
theorem aemeasurable_bids {μ : ι → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    {β : ι → ℝ → ℝ} (hβ : ∀ j, AEMeasurable (β j) (μ j)) (i : ι) (b : ℝ) :
    AEMeasurable (fun y : ι → ℝ => Function.update (fun j => β j (y j)) i b) (Measure.pi μ) := by
  refine measurable_update_left.comp_aemeasurable (aemeasurable_pi_iff.2 fun j => ?_)
  exact (hβ j).comp_quasiMeasurePreserving (measurePreserving_eval μ j).quasiMeasurePreserving

/-- An increasing function on the support is measurable with respect to the law of a value. -/
theorem aemeasurable_of_monotoneOn {D : ValueDist} {β : ℝ → ℝ}
    (hβ : MonotoneOn β (closedSupport D.ω)) : AEMeasurable β D.law := by
  have h := aemeasurable_restrict_of_monotoneOn (μ := D.law) (measurableSet_openSupport D.ω)
    (hβ.mono (openSupport_subset_closedSupport D.ω))
  rwa [Measure.restrict_eq_self_of_ae_mem D.ae_mem_openSupport] at h

/-- For a strictly increasing strategy no bid is made with positive probability. -/
theorem law_eq_zero_of_strictMonoOn {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (closedSupport D.ω)) (b : ℝ) : D.law {y | β y = b} = 0 := by
  have := D.noAtoms_law
  have hs : ({y | β y = b} ∩ openSupport D.ω).Subsingleton := fun y hy z hz =>
    hβ.injOn (openSupport_subset_closedSupport _ hy.2) (openSupport_subset_closedSupport _ hz.2)
      (hy.1.trans hz.1.symm)
  refine measure_mono_null (t := ({y | β y = b} ∩ openSupport D.ω) ∪ (openSupport D.ω)ᶜ)
    (fun y hy => ?_) (measure_union_null (hs.measure_zero D.law) D.ae_mem_openSupport)
  by_cases h : y ∈ openSupport D.ω
  · exact Or.inl ⟨hy, h⟩
  · exact Or.inr h

/-- `Prob[β(X) < β(z)] = F(z)` for a strictly increasing strategy. -/
theorem law_lt_of_strictMonoOn {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (closedSupport D.ω)) {z : ℝ} (hz : z ∈ closedSupport D.ω) :
    D.law.real {y | β y < β z} = D.F z := by
  rw [← D.law_real_Iio z]
  refine measureReal_congr ?_
  filter_upwards [D.ae_mem_openSupport] with y hy
  exact propext (hβ.lt_iff_lt (openSupport_subset_closedSupport _ hy) hz)

/-! ### The probability of winning -/

/-- The probability that bidder `i` wins with the bid `b` if the reserve price is `r`, the values
are independent with laws `μ_j`, and the others follow `β_j`. -/
noncomputable def winChance (r : ℝ) (μ : ι → Measure ℝ) (β : ι → ℝ → ℝ) (i : ι) (b : ℝ) : ℝ :=
  ∫ y, winProb r (Function.update (fun j => β j (y j)) i b) i ∂(Measure.pi μ)

/-- A bid below the reserve price never wins. -/
theorem winChance_of_lt_reserve {r : ℝ} (μ : ι → Measure ℝ) (β : ι → ℝ → ℝ) (i : ι) {b : ℝ}
    (hb : b < r) : winChance r μ β i b = 0 := by
  have h : ∀ y : ι → ℝ, winProb r (Function.update (fun j => β j (y j)) i b) i = 0 := fun y =>
    winProb_of_lt_reserve (by rwa [Function.update_self])
  simp only [winChance, h, integral_zero]

/-- If the bids of the others equal `b` with probability zero, then almost surely bidder `i` wins
with the bid `b ≥ r` iff everybody else bids less. -/
theorem winProb_ae_eq_indicator {r : ℝ} {μ : ι → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    {β : ι → ℝ → ℝ} {i : ι} {b : ℝ} (hb : r ≤ b) (h0 : ∀ j, j ≠ i → μ j {y | β j y = b} = 0) :
    (fun y : ι → ℝ => winProb r (Function.update (fun j => β j (y j)) i b) i) =ᵐ[Measure.pi μ]
      {y | ∀ j, j ≠ i → β j (y j) < b}.indicator fun _ => 1 := by
  have hne : ∀ᵐ y ∂(Measure.pi μ), ∀ j, j ≠ i → β j (y j) ≠ b := by
    rw [ae_all_iff]
    intro j
    by_cases hj : j = i
    · exact Filter.Eventually.of_forall fun y h => absurd hj h
    · exact (ae_pi_of_ae (measure_eq_zero_iff_ae_notMem.1 (h0 j hj))).mono fun y hy _ => hy
  filter_upwards [hne] with y hy
  by_cases h : ∀ j, j ≠ i → β j (y j) < b
  · rw [Set.indicator_of_mem (show y ∈ {y | ∀ j, j ≠ i → β j (y j) < b} from h)]
    refine winProb_of_forall_lt (by rwa [Function.update_self]) fun j hj => ?_
    rw [Function.update_self, Function.update_of_ne hj]
    exact h j hj
  · rw [Set.indicator_of_notMem (show y ∉ {y | ∀ j, j ≠ i → β j (y j) < b} from h)]
    push Not at h
    obtain ⟨j, hj, hle⟩ := h
    refine winProb_of_lt (j := j) ?_
    rw [Function.update_self, Function.update_of_ne hj]
    exact lt_of_le_of_ne hle (hy j hj).symm

/-- If ties have probability zero, a bid `b ≥ r` wins with probability
`∏_{j ≠ i} Prob[β_j(X_j) < b]`. -/
theorem winChance_eq_prod {r : ℝ} {μ : ι → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    {β : ι → ℝ → ℝ} (hβ : ∀ j, AEMeasurable (β j) (μ j)) {i : ι} {b : ℝ} (hb : r ≤ b)
    (h0 : ∀ j, j ≠ i → μ j {y | β j y = b} = 0) :
    winChance r μ β i b = ∏ j ∈ Finset.univ.erase i, (μ j).real {y | β j y < b} := by
  have hset : {y : ι → ℝ | ∀ j, j ≠ i → β j (y j) < b} =
      Set.univ.pi fun j => if j = i then Set.univ else {y | β j y < b} := by
    ext y
    simp only [Set.mem_univ_pi]
    refine forall_congr' fun j => ?_
    by_cases hj : j = i <;> simp [hj]
  have hm : NullMeasurableSet {y : ι → ℝ | ∀ j, j ≠ i → β j (y j) < b} (Measure.pi μ) := by
    have : {y : ι → ℝ | ∀ j, j ≠ i → β j (y j) < b} =
        ⋂ j, ⋂ _ : j ≠ i, (fun y : ι → ℝ => β j (y j)) ⁻¹' Set.Iio b := by ext y; simp
    rw [this]
    exact NullMeasurableSet.iInter fun j => NullMeasurableSet.iInter fun _ =>
      ((hβ j).comp_quasiMeasurePreserving
        (measurePreserving_eval μ j).quasiMeasurePreserving).nullMeasurableSet_preimage
        measurableSet_Iio
  unfold winChance
  rw [integral_congr_ae (winProb_ae_eq_indicator hb h0), integral_indicator₀ hm,
    setIntegral_const, smul_eq_mul, mul_one, hset, measureReal_def, Measure.pi_pi,
    ENNReal.toReal_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [↓reduceIte, measure_univ, ENNReal.toReal_one, one_mul]
  refine Finset.prod_congr rfl fun j hj => ?_
  simp only [Finset.ne_of_mem_erase hj, ↓reduceIte]
  rfl

/-- **p. 14** (Krishna): if the others follow the increasing strategy `β`, the bid `β(z)` wins with
probability `G(z) = F(z)^{N-1}`, the probability that all other values are below `z`. -/
theorem winChance_symmetric {r : ℝ} {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (closedSupport D.ω)) (i : ι) {z : ℝ} (hz : z ∈ closedSupport D.ω)
    (hr : r ≤ β z) :
    winChance r (fun _ => D.law) (fun _ => β) i (β z) = D.F z ^ (Fintype.card ι - 1) := by
  have := D.isProbabilityMeasure_law
  rw [winChance_eq_prod (fun _ => aemeasurable_of_monotoneOn hβ.monotoneOn) hr
    fun _ _ => law_eq_zero_of_strictMonoOn hβ _]
  simp only [law_lt_of_strictMonoOn hβ hz, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]

/-- If the others follow a strictly increasing strategy, any bid `b ≥ r` wins with probability
`Prob[β(X) < b]^{N-1}`. -/
theorem winChance_symmetric' {r : ℝ} {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (closedSupport D.ω)) (i : ι) {b : ℝ} (hr : r ≤ b) :
    winChance r (fun _ => D.law) (fun _ => β) i b =
      D.law.real {y | β y < b} ^ (Fintype.card ι - 1) := by
  have := D.isProbabilityMeasure_law
  rw [winChance_eq_prod (fun _ => aemeasurable_of_monotoneOn hβ.monotoneOn) hr
    fun _ _ => law_eq_zero_of_strictMonoOn hβ _]
  simp only [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]

/-- A bid above all bids `β(y)` wins for sure. -/
theorem winChance_of_forall_lt {r : ℝ} {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (closedSupport D.ω)) (i : ι) {b : ℝ} (hr : r ≤ b)
    (hb : ∀ y ∈ openSupport D.ω, β y < b) :
    winChance r (fun _ => D.law) (fun _ => β) i b = 1 := by
  have := D.isProbabilityMeasure_law
  have h : D.law.real {y | β y < b} = 1 := by
    rw [← probReal_univ (μ := D.law)]
    refine measureReal_congr ?_
    filter_upwards [D.ae_mem_openSupport] with y hy
    exact propext ⟨fun _ => trivial, fun _ => hb y hy⟩
  rw [winChance_symmetric' hβ i hr, h, one_pow]

/-- **p. 14** (Krishna): a higher bid wins with a higher probability. -/
theorem winChance_mono {r : ℝ} {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (closedSupport D.ω)) (i : ι) :
    Monotone (winChance r (fun _ => D.law) (fun _ => β) i) := by
  have := D.isProbabilityMeasure_law
  intro a b hab
  rcases lt_or_ge a r with ha | ha
  · rw [winChance_of_lt_reserve _ _ i ha]
    exact integral_nonneg fun y => winProb_nonneg _ _ _
  · rw [winChance_symmetric' hβ i ha, winChance_symmetric' hβ i (ha.trans hab)]
    exact pow_le_pow_left₀ measureReal_nonneg
      (measureReal_mono fun y (hy : β y < a) => hy.trans_le hab) _

/-! ### Interim payoffs -/

namespace Format

variable (A : Format ι)

/-- **The private values model** (Krishna, pp. 3, 12): the game of incomplete information in which
each bidder knows his own value `x_i` only, and gets the payoff of the auction `A`. The values can
have any joint distribution. -/
noncomputable def game (S : SignalStructure fun _ : ι => ℝ) :
    IncompleteGame (fun _ : ι => ℝ) (fun _ : ι => ℝ) where
  signals := S
  payoff i b x := A.payoff b i (x i)

/-- The expected profit of bidder `i` with value `x` from the bid `b`, if the values are independent
with laws `μ_j` and the others follow `β_j`. The integrand does not depend on `y_i`. -/
noncomputable def interimPayoff (μ : ι → Measure ℝ) (β : ι → ℝ → ℝ) (i : ι) (x b : ℝ) : ℝ :=
  ∫ y, A.payoff (Function.update (fun j => β j (y j)) i b) i x ∂(Measure.pi μ)

/-- The expected payment of bidder `i` from the bid `b`, if the values are independent with laws
`μ_j` and the others follow `β_j`. -/
noncomputable def interimPayment (μ : ι → Measure ℝ) (β : ι → ℝ → ℝ) (i : ι) (b : ℝ) : ℝ :=
  ∫ y, A.payment (Function.update (fun j => β j (y j)) i b) i ∂(Measure.pi μ)

variable {A}

/-- Given his own value, a bidder believes that the others' values have their prior laws. -/
theorem measurePreserving_indepPost_ne {μ : ι → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    {i j : ι} (hj : j ≠ i) (x : ℝ) :
    MeasurePreserving (fun y : ι → ℝ => y j) (indepPost μ i x) (μ j) := by
  refine ⟨measurable_pi_apply j, ?_⟩
  rw [indepPost_apply, Measure.map_map (measurable_pi_apply j) measurable_update_left]
  have : ((fun y : ι → ℝ => y j) ∘ fun y => Function.update y i x) = fun y => y j := by
    funext y; exact Function.update_of_ne hj _ _
  rw [this]
  exact (measurePreserving_eval μ j).map_eq

/-- The interim payoff does not change if the others' strategies change with probability zero. -/
theorem interim_congr {μ : ι → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    {β β' : ι → ℝ → ℝ} (hae : ∀ j, ∀ᵐ t ∂(μ j), β j t = β' j t) (i : ι) (x b : ℝ) :
    (A.game (SignalStructure.indep μ)).interim β i x b =
      (A.game (SignalStructure.indep μ)).interim β' i x b := by
  have hall : ∀ᵐ y ∂(indepPost μ i x), ∀ j, j ≠ i → β j (y j) = β' j (y j) := by
    rw [ae_all_iff]
    intro j
    by_cases h : j = i
    · exact Filter.Eventually.of_forall fun y h' => absurd h h'
    · exact ((measurePreserving_indepPost_ne h x).quasiMeasurePreserving.ae (hae j)).mono
        fun y hy _ => hy
  refine integral_congr_ae ?_
  filter_upwards [hall] with y hy
  have : Function.update (playAt β y) i b = Function.update (playAt β' y) i b := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · rw [Function.update_of_ne h, Function.update_of_ne h]
      exact hy j h
  simp only [IncompleteGame.devPayoff, this]

/-- With independent values, the interim payoff in the game is an integral over the others'
values. -/
theorem interim_eq_interimPayoff (hA : A.IsMeasurable) {μ : ι → Measure ℝ}
    [∀ j, IsProbabilityMeasure (μ j)] {β : ι → ℝ → ℝ} (hβ : ∀ j, AEMeasurable (β j) (μ j))
    (i : ι) (x b : ℝ) :
    (A.game (SignalStructure.indep μ)).interim β i x b = A.interimPayoff μ β i x b := by
  obtain ⟨β', hm', hae⟩ : ∃ β' : ι → ℝ → ℝ, (∀ j, Measurable (β' j)) ∧
      ∀ j, ∀ᵐ t ∂(μ j), β j t = β' j t :=
    ⟨fun j => (hβ j).mk (β j), fun j => (hβ j).measurable_mk, fun j => (hβ j).ae_eq_mk⟩
  have h0 : Measurable fun y : ι → ℝ => (fun j => β' j (y j) : ι → ℝ) :=
    measurable_pi_iff.2 fun j => (hm' j).comp (measurable_pi_apply j)
  have hplay : Measurable fun y : ι → ℝ => Function.update (fun j => β' j (y j)) i b :=
    measurable_update_left.comp h0
  have hi : Measurable fun y : ι → ℝ => y i := measurable_pi_apply i
  have hu := (hA.payoff i).comp (hplay.prodMk hi)
  have h2 := IncompleteGame.interim_indep μ (fun i b x => A.payoff b i (x i)) β' i x b hu
  rw [interim_congr hae]
  refine h2.trans (integral_congr_ae ?_)
  have hall : ∀ᵐ y ∂(Measure.pi μ), ∀ j, β j (y j) = β' j (y j) :=
    ae_all_iff.2 fun j => ae_pi_of_ae (hae j)
  filter_upwards [hall] with y hy
  have : playAt β' y = fun j => β j (y j) := funext fun j => (hy j).symm
  rw [Function.update_self, this]

/-- Expected payments that are bounded by a constant, whatever the rivals bid, are integrable. -/
theorem integrable_payment (hA : A.IsMeasurable) {μ : ι → Measure ℝ}
    [∀ j, IsProbabilityMeasure (μ j)] {β : ι → ℝ → ℝ} (hβ : ∀ j, AEMeasurable (β j) (μ j))
    (i : ι) (b : ℝ) {C : ℝ} (hC : ∀ a, a i = b → |A.payment a i| ≤ C) :
    Integrable (fun y => A.payment (Function.update (fun j => β j (y j)) i b) i)
      (Measure.pi μ) :=
  Integrable.of_bound
    ((hA.payment i).comp_aemeasurable (aemeasurable_bids hβ i b)).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun _ => hC _ (Function.update_self _ _ _))

/-- **Expected profit** is value times the probability of winning less the expected payment. -/
theorem interimPayoff_eq {μ : ι → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    {β : ι → ℝ → ℝ} (hβ : ∀ j, AEMeasurable (β j) (μ j)) {i : ι} {b : ℝ}
    (hp : Integrable (fun y => A.payment (Function.update (fun j => β j (y j)) i b) i)
      (Measure.pi μ)) (x : ℝ) :
    A.interimPayoff μ β i x b =
      winChance A.reserve μ β i b * x - A.interimPayment μ β i b := by
  have hw : Integrable (fun y : ι → ℝ =>
      winProb A.reserve (Function.update (fun j => β j (y j)) i b) i) (Measure.pi μ) :=
    Integrable.of_bound ((measurable_winProb _ i).comp_aemeasurable
      (aemeasurable_bids hβ i b)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (winProb_nonneg _ _ _)]
        exact winProb_le_one _ _ _)
  unfold interimPayoff interimPayment winChance
  simp only [payoff_eq]
  rw [integral_sub (hw.mul_const x) hp, integral_mul_const]

/-! ### Symmetric equilibrium -/

variable (A) in
/-- **Symmetric equilibrium** (Krishna, p. 12): the values are independent draws from the
distribution `D`, and all bidders following `β : [0, ω] → ℝ` is a Bayesian-Nash equilibrium. At
every value `x ∈ [0, ω]` the bid `β(x)` is optimal against *all* alternative bids. -/
def IsSymmetricEq (D : ValueDist) (β : ℝ → ℝ) : Prop :=
  (A.game (iidSignals ι D)).IsBNEOn (fun _ => closedSupport D.ω) fun _ => β

/-- A strategy is a symmetric equilibrium iff `β(x)` maximizes the expected profit, as an integral
over the others' values, over all bids `b`. -/
theorem isSymmetricEq_iff (hA : A.IsMeasurable) {D : ValueDist} {β : ℝ → ℝ}
    (hβ : AEMeasurable β D.law) :
    A.IsSymmetricEq D β ↔ ∀ i, ∀ x ∈ closedSupport D.ω, ∀ b,
      A.interimPayoff (fun _ => D.law) (fun _ => β) i x b ≤
        A.interimPayoff (fun _ => D.law) (fun _ => β) i x (β x) := by
  have := D.isProbabilityMeasure_law
  have h : ∀ i x b, (A.game (iidSignals ι D)).interim (fun _ => β) i x b =
      A.interimPayoff (fun _ => D.law) (fun _ => β) i x b := fun i x b =>
    interim_eq_interimPayoff hA (fun _ => hβ) i x b
  simp only [IsSymmetricEq, IncompleteGame.IsBNEOn, h]

/-- Being a symmetric equilibrium depends only on the strategy on `[0, ω]`. -/
theorem IsSymmetricEq.congr (hA : A.IsMeasurable) {D : ValueDist} {β β' : ℝ → ℝ}
    (h : A.IsSymmetricEq D β) (hβ : AEMeasurable β D.law)
    (heq : Set.EqOn β β' (closedSupport D.ω)) : A.IsSymmetricEq D β' := by
  have := D.isProbabilityMeasure_law
  have hae : β =ᵐ[D.law] β' :=
    D.ae_mem_openSupport.mono fun x hx => heq (openSupport_subset_closedSupport _ hx)
  have hpay : ∀ (i : ι) x b, A.interimPayoff (fun _ => D.law) (fun _ => β') i x b =
      A.interimPayoff (fun _ => D.law) (fun _ => β) i x b := by
    intro i x b
    have hall : ∀ᵐ y ∂(Measure.pi fun _ : ι => D.law), ∀ j, β (y j) = β' (y j) :=
      ae_all_iff.2 fun j => ae_pi_of_ae (μ := fun _ => D.law) hae
    refine integral_congr_ae (hall.mono fun y hy => ?_)
    simp only [hy]
  rw [isSymmetricEq_iff hA (hβ.congr hae)]
  rw [isSymmetricEq_iff hA hβ] at h
  intro i x hx b
  rw [hpay, hpay, ← heq hx]
  exact h i x hx b

/-! ### Revenue and efficiency -/

variable (A) in
/-- **Revenue** (Krishna, §1.4, p. 5): the expected selling price, or more generally the expected
sum of the bidders' payments, if the values are independent with laws `μ_j` and the bidders follow
`β_j`. -/
noncomputable def expRevenue (μ : ι → Measure ℝ) (β : ι → ℝ → ℝ) : ℝ :=
  ∫ y, A.revenueAt (fun j => β j (y j)) ∂(Measure.pi μ)

/-- The ex ante expected payment of bidder `i` is the expectation of his interim expected payment
over his own value. -/
theorem integral_payment_eq (hA : A.IsMeasurable) {μ : ι → Measure ℝ}
    [∀ j, IsProbabilityMeasure (μ j)] {β : ι → ℝ → ℝ} (hβ : ∀ j, AEMeasurable (β j) (μ j)) (i : ι)
    (hp : Integrable (fun y => A.payment (fun j => β j (y j)) i) (Measure.pi μ)) :
    Integrable (fun x => A.interimPayment μ β i (β i x)) (μ i) ∧
      ∫ y, A.payment (fun j => β j (y j)) i ∂(Measure.pi μ) =
        ∫ x, A.interimPayment μ β i (β i x) ∂(μ i) := by
  set β' : ι → ℝ → ℝ := fun j => (hβ j).mk (β j)
  have hm' : ∀ j, Measurable (β' j) := fun j => (hβ j).measurable_mk
  have hae : ∀ j, ∀ᵐ t ∂(μ j), β j t = β' j t := fun j => (hβ j).ae_eq_mk
  have hall : ∀ᵐ y ∂(Measure.pi μ), ∀ j, β j (y j) = β' j (y j) :=
    ae_all_iff.2 fun j => ae_pi_of_ae (hae j)
  have hh : Measurable fun y : ι → ℝ => A.payment (fun j => β' j (y j)) i :=
    (hA.payment i).comp (measurable_pi_iff.2 fun j => (hm' j).comp (measurable_pi_apply j))
  have h1 : (fun y : ι → ℝ => A.payment (fun j => β j (y j)) i) =ᵐ[Measure.pi μ]
      fun y => A.payment (fun j => β' j (y j)) i := by
    filter_upwards [hall] with y hy
    simp only [hy]
  have h2 := (isPosterior_indepPost μ i).integral_eq (hp.congr h1)
  rw [(measurePreserving_eval μ i).map_eq] at h2
  have h3 : (fun t => ∫ y, A.payment (fun j => β' j (y j)) i ∂(indepPost μ i t)) =ᵐ[μ i]
      fun x => A.interimPayment μ β i (β i x) := by
    filter_upwards [hae i] with t ht
    rw [indepPost_apply, integral_map measurable_update_left.aemeasurable hh.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [hall] with y hy
    have : (fun j => β' j (Function.update y i t j)) =
        Function.update (fun j => β j (y j)) i (β i t) := by
      funext j
      by_cases h : j = i
      · subst h; simp [ht]
      · rw [Function.update_of_ne h, Function.update_of_ne h, hy j]
    rw [this]
  exact ⟨h2.1.congr h3, by rw [integral_congr_ae h1, h2.2, integral_congr_ae h3]⟩

/-- The expected revenue is the sum over the bidders of their ex ante expected payments. -/
theorem expRevenue_eq_sum (hA : A.IsMeasurable) {μ : ι → Measure ℝ}
    [∀ j, IsProbabilityMeasure (μ j)] {β : ι → ℝ → ℝ} (hβ : ∀ j, AEMeasurable (β j) (μ j))
    (hp : ∀ i, Integrable (fun y => A.payment (fun j => β j (y j)) i) (Measure.pi μ)) :
    A.expRevenue μ β = ∑ i, ∫ x, A.interimPayment μ β i (β i x) ∂(μ i) := by
  unfold expRevenue revenueAt
  rw [integral_finsetSum _ fun i _ => hp i]
  exact Finset.sum_congr rfl fun i _ => (integral_payment_eq hA hβ i (hp i)).2

omit [DecidableEq ι] in
variable (A) in
/-- **Efficiency** (Krishna, §1.4, p. 5): almost surely the object ends up in the hands of a bidder
who values it the most ex post. -/
def IsEfficient (μ : ι → Measure ℝ) (β : ι → ℝ → ℝ) : Prop :=
  ∀ᵐ x ∂(Measure.pi μ), IsEfficientAt A.reserve (fun j => β j (x j)) x

omit [DecidableEq ι] in
/-- A symmetric strategy that is strictly increasing on the support and always reaches the reserve
price allocates the object efficiently. -/
theorem isEfficient_of_strictMonoOn [Nonempty ι] {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (closedSupport D.ω)) (hr : ∀ x ∈ openSupport D.ω, A.reserve ≤ β x) :
    A.IsEfficient (fun _ => D.law) fun _ => β := by
  have := D.isProbabilityMeasure_law
  have hall : ∀ᵐ x ∂(Measure.pi fun _ : ι => D.law), ∀ i, x i ∈ openSupport D.ω :=
    ae_all_iff.2 fun i => ae_pi_of_ae (μ := fun _ => D.law) D.ae_mem_openSupport
  filter_upwards [hall] with x hx
  refine ⟨⟨Classical.arbitrary ι, hr _ (hx _)⟩, fun i hi j => ?_⟩
  have := (mem_winners.1 (winProb_pos_iff.1 hi)).2 j
  exact (hβ.le_iff_le (openSupport_subset_closedSupport _ (hx j))
    (openSupport_subset_closedSupport _ (hx i))).1 this

end Format

end Krishna.PrivateValues
