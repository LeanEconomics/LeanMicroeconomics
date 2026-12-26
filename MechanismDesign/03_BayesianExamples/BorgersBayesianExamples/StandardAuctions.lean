/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianExamples.WelfareMaximization
import KrishnaMechanismDesign.RevelationPrinciple

/-!
# Standard auctions as indirect mechanisms; the second-price auction

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 3.2 (pp. 37-38, 41-43).

* The auctions are the `Format`s of the project on Krishna, Chapter 2: the highest bid wins if it
  reaches the reserve price `r`, ties are broken with equal probabilities.
  `auctionMechanism A β` is the direct mechanism that bids `β_i(θ_i)` for the buyers.
  `isIC_of_isEquilibrium`: if the bids form a Bayesian Nash equilibrium, it is incentive compatible.
* `rivalsCdf D i z = ∏_{j ≠ i} F_j(z)`: the probability that all rivals of buyer `i` have types
  below `z`; it is the interim probability of winning if the highest type wins
  (`interimAlloc_welfareRule`).
* `reserveRule s`: the highest type wins if it is at least `s`. `winProb_eq_reserveRule`: increasing
  bids lead to this rule.
* `IsReserveType D₀ r`: the virtual valuation is negative below `r` and positive above `r`, so that
  `r` is the book's `ψ⁻¹(0)` (`isReserveType_of_zero`); it always exists when `ψ` is strictly
  increasing (`exists_isReserveType`).
* `secondPrice_isEquilibrium`, `secondPrice_isFeasible`, `claim_3_2_second_price_revenue` (optimal
  for symmetric buyers with the reserve price `ψ⁻¹(0)`), `claim_3_2_second_price_welfare` (without a
  reserve price it maximises welfare, for all distributions).
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity)
open Krishna.MechanismDesign (saleAlloc ofFormat)
open Krishna.PrivateValues (Format winProb secondPrice firstPrice highestRival)

variable {ι : Type*} [Fintype ι]

/-! ### Direct mechanisms from auctions -/

/-- The direct mechanism that makes the bids `β_i(θ_i)` in the auction `A` for the buyers. -/
noncomputable def auctionMechanism (A : Format ι) (β : ι → ℝ → ℝ) : DirectMechanism ι where
  q θ i := winProb A.reserve (fun j => β j (θ j)) i
  t θ i := A.payment (fun j => β j (θ j)) i

theorem winProb_mem_saleAlloc (r : ℝ) (b : ι → ℝ) : winProb r b ∈ saleAlloc ι := by
  refine ⟨Krishna.PrivateValues.winProb_nonneg r b, ?_⟩
  by_cases h : ∃ i, r ≤ b i
  · exact (Krishna.PrivateValues.sum_winProb h).le
  · push Not at h
    rw [Finset.sum_eq_zero fun i _ => Krishna.PrivateValues.winProb_eq_zero_of_forall_lt h i]
    exact zero_le_one

theorem auctionMechanism_isSaleRule (D : ι → TypeDensity) (A : Format ι) {β : ι → ℝ → ℝ}
    (hβ : ∀ i, Measurable (β i)) : IsSaleRule D (auctionMechanism A β).q :=
  ⟨fun i => (Krishna.PrivateValues.measurable_winProb _ i).comp
    (measurable_pi_iff.2 fun j => (hβ j).comp (measurable_pi_apply j)),
    fun _ _ => winProb_mem_saleAlloc _ _⟩

variable [DecidableEq ι]

/-- The direct mechanism of an auction is admissible if the payment of a buyer of a possible type
is bounded, whatever the others do. -/
theorem auctionMechanism_isAdmissible {D : ι → TypeDensity} {A : Format ι} (hA : A.IsMeasurable)
    {β : ι → ℝ → ℝ} (hβ : ∀ i, Measurable (β i)) {B : ℝ}
    (hB : ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, ∀ b : ι → ℝ, b i = β i x → |A.payment b i| ≤ B) :
    (auctionMechanism A β).IsAdmissible D := by
  have := isProbabilityMeasure_prior D
  have hm : ∀ i, Measurable fun θ => (auctionMechanism A β).t θ i := fun i =>
    (hA.payment i).comp (measurable_pi_iff.2 fun j => (hβ j).comp (measurable_pi_apply j))
  refine ⟨(auctionMechanism_isSaleRule D A hβ).admissible, hm, fun i => ?_, fun i z hz => ?_⟩
  · refine Integrable.of_bound (hm i).aestronglyMeasurable B ?_
    filter_upwards [ae_isProfile D] with θ hθ using hB i _ (hθ i) _ rfl
  · refine Integrable.of_bound ((hm i).comp ((measurable_replace i).comp
      measurable_prodMk_left)).aestronglyMeasurable B (Eventually.of_forall fun y => ?_)
    exact hB i z hz _ (by simp)

/-- The expected payoff of the bid `β_i(z)` in the auction is that of the report `z` in the direct
mechanism. -/
theorem auctionMechanism_expectedUtility (D : ι → TypeDensity) (A : Format ι) (β : ι → ℝ → ℝ)
    (i : ι) (x z : ℝ) : (auctionMechanism A β).expectedUtility D i x z =
      (ofFormat A).interimPayoff (env D) β i x (β i z) := by
  rw [← Krishna.MechanismDesign.Mechanism.direct_interimPayoff]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [mul_comm x]
  rfl

/-- If the bids `β` form a Bayesian Nash equilibrium of the auction, the direct mechanism that makes
these bids is incentive compatible. -/
theorem isIC_of_isEquilibrium {D : ι → TypeDensity} {A : Format ι} {β : ι → ℝ → ℝ}
    (hA : (auctionMechanism A β).IsAdmissible D)
    (h : (ofFormat A).IsEquilibrium (env D) β) : (auctionMechanism A β).IsIC D := by
  refine (DirectMechanism.isIC_iff_equilibrium hA).2 fun i x hx z _ => ?_
  rw [auctionMechanism_expectedUtility, auctionMechanism_expectedUtility]
  exact h i x hx _

/-- The interim utilities in the direct mechanism are the equilibrium payoffs. -/
theorem auctionMechanism_U {D : ι → TypeDensity} {A : Format ι} {β : ι → ℝ → ℝ}
    (hA : (auctionMechanism A β).IsAdmissible D) (i : ι) {x : ℝ}
    (hx : x ∈ Set.Icc (D i).lo (D i).hi) : (auctionMechanism A β).U D i x =
      (ofFormat A).interimPayoff (env D) β i x (β i x) := by
  rw [← auctionMechanism_expectedUtility, DirectMechanism.expectedUtility_eq hA x hx]
  rfl

/-! ### The probability that the highest type wins -/

omit [Fintype ι] [DecidableEq ι] in
theorem measureReal_Iio (D : TypeDensity) (z : ℝ) : D.measure.real (Set.Iio z) = D.cdf z := by
  have := D.isProbabilityMeasure
  rcases lt_or_ge z D.lo with h | h
  · have h1 : Set.Iio z ⊆ (Set.Icc D.lo D.hi)ᶜ := fun x hx hx' =>
      absurd hx'.1 (lt_trans hx h).not_ge
    rw [MWG.MechanismDesign.mss_cdf_of_le D h.le, measureReal_def,
      measure_mono_null h1 D.measure_compl_Icc]
    rfl
  rcases le_or_gt z D.hi with h' | h'
  · rw [measureReal_congr (Iio_ae_eq_Iic' (D.measure_singleton z)), D.measureReal_Iic ⟨h, h'⟩]
  · have h1 : (Set.Iio z)ᶜ ⊆ (Set.Icc D.lo D.hi)ᶜ := fun x hx hx' =>
      hx (lt_of_le_of_lt hx'.2 h')
    rw [MWG.MechanismDesign.mss_cdf_of_ge D h'.le, measureReal_def,
      (prob_compl_eq_zero_iff measurableSet_Iio).1 (measure_mono_null h1 D.measure_compl_Icc)]
    rfl

/-- The product of the distribution functions of the rivals of buyer `i`. -/
noncomputable def rivalsCdf (D : ι → TypeDensity) (i : ι) (z : ℝ) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, (D j).cdf z

theorem rivalsCdf_symmetric (D₀ : TypeDensity) (i : ι) (z : ℝ) :
    rivalsCdf (fun _ => D₀) i z = D₀.cdf z ^ (Fintype.card ι - 1) := by
  simp [rivalsCdf]

omit [Fintype ι] [DecidableEq ι] in
theorem measurableSet_rivals [Finite ι] (i : ι) (z : ℝ) :
    MeasurableSet {y : ι → ℝ | ∀ j, j ≠ i → y j < z} := by
  have : {y : ι → ℝ | ∀ j, j ≠ i → y j < z} = ⋂ j, ⋂ (_ : j ≠ i), {y : ι → ℝ | y j < z} := by
    ext; simp
  rw [this]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt (measurable_pi_apply j) measurable_const

/-- The probability that all rivals of buyer `i` have types below `z` is `∏_{j ≠ i} F_j(z)`. -/
theorem prior_rivals (D : ι → TypeDensity) (i : ι) (z : ℝ) :
    (prior D).real {y | ∀ j, j ≠ i → y j < z} = rivalsCdf D i z := by
  have := fun j => (D j).isProbabilityMeasure
  have h1 : {y : ι → ℝ | ∀ j, j ≠ i → y j < z} =
      Set.univ.pi fun j => if j = i then Set.univ else Set.Iio z := by
    ext y
    simp only [Set.mem_univ_pi]
    refine forall_congr' fun j => ?_
    by_cases h : j = i <;> simp [h]
  rw [h1, measureReal_def, prior, Measure.pi_pi, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [↓reduceIte, measure_univ, ENNReal.toReal_one, one_mul]
  refine Finset.prod_congr rfl fun j hj => ?_
  simp only [Finset.ne_of_mem_erase hj, ↓reduceIte]
  exact measureReal_Iio (D j) z

omit [Fintype ι] in
theorem welfareRule_update (y : ι → ℝ) (i : ι) (z : ℝ) :
    welfareRule (Function.update y i z) i =
      {y : ι → ℝ | ∀ j, j ≠ i → y j < z}.indicator (fun _ => (1 : ℝ)) y := by
  by_cases h : ∀ j, j ≠ i → y j < z
  · rw [Set.indicator_of_mem (show y ∈ {y : ι → ℝ | ∀ j, j ≠ i → y j < z} from h),
      welfareRule_eq_one fun j hj => by
        rw [Function.update_of_ne hj, Function.update_self]; exact h j hj]
  · rw [Set.indicator_of_notMem (show y ∉ {y : ι → ℝ | ∀ j, j ≠ i → y j < z} from h),
      welfareRule_eq_zero fun h' => h fun j hj => by
        have := h' j hj
        rwa [Function.update_of_ne hj, Function.update_self] at this]

/-- If the highest type wins, type `z` of buyer `i` wins with probability `∏_{j ≠ i} F_j(z)`. -/
theorem interimAlloc_welfareRule (D : ι → TypeDensity) (i : ι) (z : ℝ) :
    interimAlloc D welfareRule i z = rivalsCdf D i z := by
  simp only [interimAlloc, welfareRule_update]
  rw [integral_indicator_const _ (measurableSet_rivals i z), prior_rivals, smul_eq_mul, mul_one]

theorem rivalsCdf_mem (D : ι → TypeDensity) (i : ι) (z : ℝ) :
    rivalsCdf D i z ∈ Set.Icc (0 : ℝ) 1 := by
  have := isProbabilityMeasure_prior D
  rw [← prior_rivals]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

theorem rivalsCdf_mono (D : ι → TypeDensity) (i : ι) : Monotone (rivalsCdf D i) := by
  have := isProbabilityMeasure_prior D
  intro a b hab
  rw [← prior_rivals, ← prior_rivals]
  exact measureReal_mono fun y hy j hj => (hy j hj).trans_le hab

theorem rivalsCdf_continuous (D : ι → TypeDensity) (i : ι) : Continuous (rivalsCdf D i) :=
  continuous_finsetProd _ fun j _ => (D j).continuous_cdf

/-- With at least two buyers the lowest type never has the highest value. -/
theorem rivalsCdf_lowest [Nontrivial ι] (D₀ : TypeDensity) (i : ι) :
    rivalsCdf (fun _ => D₀) i D₀.lo = 0 := by
  obtain ⟨j, hj⟩ := exists_ne i
  exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
    (MWG.MechanismDesign.mss_cdf_of_le D₀ le_rfl)

/-! ### Increasing bids -/

omit [Fintype ι] [DecidableEq ι] in
/-- The highest type wins, provided that it is at least `s`. -/
noncomputable def reserveRule (s : ℝ) (θ : ι → ℝ) (i : ι) : ℝ :=
  if s ≤ θ i then welfareRule θ i else 0

omit [Fintype ι] [DecidableEq ι] in
/-- The bids `β` separate the types in `S`: a type bids at least the reserve price `r` iff it is at
least `s`, and among these types higher types bid more. -/
structure Separates (β : ℝ → ℝ) (S : Set ℝ) (r s : ℝ) : Prop where
  enter : ∀ x ∈ S, r ≤ β x ↔ s ≤ x
  mono : ∀ x ∈ S, ∀ y ∈ S, s ≤ x → x < y → β x < β y

omit [DecidableEq ι] in
/-- With bids that separate the types the highest type wins, if it is at least `s`. -/
theorem winProb_eq_reserveRule {β : ℝ → ℝ} {S : Set ℝ} {r s : ℝ} (hβ : Separates β S r s)
    {θ : ι → ℝ} (hθ : ∀ i, θ i ∈ S) (hne : ∀ i j, i ≠ j → θ i ≠ θ j) (i : ι) :
    winProb r (fun j => β (θ j)) i = reserveRule s θ i := by
  by_cases hs : s ≤ θ i
  · simp only [reserveRule, hs, ↓reduceIte]
    by_cases h : ∀ j, j ≠ i → θ j < θ i
    · rw [welfareRule_eq_one h]
      refine Krishna.PrivateValues.winProb_of_forall_lt ((hβ.enter _ (hθ i)).2 hs) fun j hj => ?_
      rcases le_or_gt s (θ j) with h' | h'
      · exact hβ.mono _ (hθ j) _ (hθ i) h' (h j hj)
      · have h1 : β (θ j) < r := not_le.1 fun h2 => h'.not_ge ((hβ.enter _ (hθ j)).1 h2)
        exact h1.trans_le ((hβ.enter _ (hθ i)).2 hs)
    · rw [welfareRule_eq_zero h]
      push Not at h
      obtain ⟨j, hj, hle⟩ := h
      exact Krishna.PrivateValues.winProb_of_lt (j := j)
        (hβ.mono _ (hθ i) _ (hθ j) hs (lt_of_le_of_ne hle (hne i j hj.symm)))
  · simp only [reserveRule, hs, ↓reduceIte]
    exact Krishna.PrivateValues.winProb_of_lt_reserve
      (not_le.1 fun h2 => hs ((hβ.enter _ (hθ i)).1 h2))

omit [DecidableEq ι] in
theorem ae_types_ne (D : ι → TypeDensity) : ∀ᵐ θ ∂prior D, ∀ i j, i ≠ j → θ i ≠ θ j :=
  (noTie_ae D (v := fun _ x => x) (fun _ => measurable_id) fun i c => by
    simpa using (D i).measure_singleton c).mono fun _ h => h.2

/-- For a given type of buyer `i` ties have probability zero. -/
theorem ae_update_ne (D : ι → TypeDensity) (i : ι) (z : ℝ) : ∀ᵐ y ∂prior D,
    ∀ j k, j ≠ k → Function.update y i z j ≠ Function.update y i z k := by
  have h1 : ∀ᵐ y ∂prior D, ∀ j, y j ≠ z := ae_all_iff.2 fun j =>
    ae_type_ne D j measurable_const fun _ _ => rfl
  filter_upwards [h1, ae_types_ne D] with y hy hy' j k hjk
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self, Function.update_of_ne hjk.symm]
    exact (hy k).symm
  · by_cases hk : k = i
    · subst hk
      rw [Function.update_self, Function.update_of_ne hj]
      exact hy j
    · rw [Function.update_of_ne hj, Function.update_of_ne hk]
      exact hy' j k hjk

/-- The probability of winning with the bid `β(z)` against rivals who bid `β`. -/
theorem interim_winProb {D₀ : TypeDensity} {β : ℝ → ℝ} {r s : ℝ}
    (hβ : Separates β (Set.Icc D₀.lo D₀.hi) r s) (i : ι) {z : ℝ}
    (hz : z ∈ Set.Icc D₀.lo D₀.hi) :
    ∫ y, winProb r (Function.update (fun j => β (y j)) i (β z)) i ∂prior (fun _ : ι => D₀) =
      if s ≤ z then rivalsCdf (fun _ => D₀) i z else 0 := by
  have h1 : ∀ᵐ y ∂prior (fun _ : ι => D₀),
      winProb r (Function.update (fun j => β (y j)) i (β z)) i =
        if s ≤ z then welfareRule (Function.update y i z) i else 0 := by
    filter_upwards [ae_update_ne (fun _ : ι => D₀) i z,
      ae_isProfile_update (fun _ : ι => D₀) (i := i) hz] with y h2 h3
    rw [← Krishna.MechanismDesign.Mechanism.play_update (fun _ => β) y i z,
      winProb_eq_reserveRule hβ h3 h2 i, reserveRule, Function.update_self]
  rw [integral_congr_ae h1]
  split_ifs
  · exact interimAlloc_welfareRule _ i z
  · simp

/-- `Q_i(z)` in the direct mechanism of an auction in which symmetric buyers use bids that separate
the types. -/
theorem auctionMechanism_Q {D₀ : TypeDensity} {A : Format ι} {β : ℝ → ℝ} {s : ℝ}
    (hβ : Separates β (Set.Icc D₀.lo D₀.hi) A.reserve s) (i : ι) {z : ℝ}
    (hz : z ∈ Set.Icc D₀.lo D₀.hi) : (auctionMechanism A fun _ => β).Q (fun _ => D₀) i z =
      if s ≤ z then D₀.cdf z ^ (Fintype.card ι - 1) else 0 := by
  rw [← rivalsCdf_symmetric D₀ i z, ← interim_winProb hβ i hz]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  exact congrArg (fun b => winProb A.reserve b i)
    (Krishna.MechanismDesign.Mechanism.play_update (fun _ => β) y i z)

/-- If a direct mechanism with increasing `Q_i` gives the good to the highest type almost surely,
then `Q_i = ∏_{j ≠ i} F_j` inside the interval of types, with `≤` at the lowest type and `≥` at the
highest type. -/
theorem Q_eq_rivalsCdf {D : ι → TypeDensity} {K : DirectMechanism ι} (hK : K.IsAdmissible D)
    (hm : ∀ i, MonotoneOn (K.Q D i) (Set.Icc (D i).lo (D i).hi))
    (hq : ∀ᵐ θ ∂prior D, K.q θ = welfareRule θ) (i : ι) {x : ℝ}
    (hx : x ∈ Set.Icc (D i).lo (D i).hi) :
    (x < (D i).hi → K.Q D i x ≤ rivalsCdf D i x) ∧
      ((D i).lo < x → rivalsCdf D i x ≤ K.Q D i x) := by
  have hw : Measurable fun θ : ι → ℝ => welfareRule θ i := by
    have h1 : (fun θ : ι → ℝ => welfareRule θ i) = {θ : ι → ℝ | ∀ j, j ≠ i → θ j < θ i}.indicator
        fun _ => (1 : ℝ) := by
      funext θ
      by_cases h : ∀ j, j ≠ i → θ j < θ i
      · rw [welfareRule_eq_one h, Set.indicator_of_mem (by exact h)]
      · rw [welfareRule_eq_zero h, Set.indicator_of_notMem (by exact h)]
    have h2 : {θ : ι → ℝ | ∀ j, j ≠ i → θ j < θ i} =
        ⋂ j, ⋂ (_ : j ≠ i), {θ : ι → ℝ | θ j < θ i} := by ext; simp
    rw [h1, h2]
    exact measurable_const.indicator (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i))
  have hae : ∀ᵐ z ∂(D i).measure, K.Q D i z = rivalsCdf D i z := by
    filter_upwards [interimAlloc_ae_eq (hK.rule.measurable i) hw
      (hq.mono fun θ h => congrFun h i)] with z hz
    exact hz.trans (interimAlloc_welfareRule D i z)
  -- in every interval of types there is a type at which the two functions agree
  have hex : ∀ a b, (D i).lo ≤ a → a < b → b ≤ (D i).hi → ∃ z ∈ Set.Ioo a b,
      K.Q D i z = rivalsCdf D i z := fun a b h1 h2 h3 => by
    by_contra hc
    push Not at hc
    exact ((D i).measure_Ioo_pos h1 h2 h3).ne' (measure_mono_null (fun z hz => hc z hz) hae)
  have hc := (rivalsCdf_continuous D i).tendsto x
  constructor
  · intro h
    by_contra hlt
    obtain ⟨b, hb, hb'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' h).1
      (mem_nhdsWithin_of_mem_nhds (hc.eventually (gt_mem_nhds (not_le.1 hlt))))
    obtain ⟨z, hz, he⟩ := hex x (min b (D i).hi) hx.1 (lt_min hb h) (min_le_right _ _)
    have h1 : rivalsCdf D i z < K.Q D i x := hb' ⟨hz.1, hz.2.trans_le (min_le_left _ _)⟩
    have h2 := hm i hx ⟨hx.1.trans hz.1.le, hz.2.le.trans (min_le_right _ _)⟩ hz.1.le
    exact absurd (he ▸ h2) h1.not_ge
  · intro h
    by_contra hlt
    obtain ⟨b, hb, hb'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' h).1
      (mem_nhdsWithin_of_mem_nhds (hc.eventually (lt_mem_nhds (not_le.1 hlt))))
    obtain ⟨z, hz, he⟩ := hex (max b (D i).lo) x (le_max_right _ _) (max_lt hb h) hx.2
    have h1 : K.Q D i x < rivalsCdf D i z := hb' ⟨(le_max_left _ _).trans_lt hz.1, hz.2⟩
    have h2 := hm i ⟨(le_max_right _ _).trans hz.1.le, hz.2.le.trans hx.2⟩ hx hz.2.le
    exact absurd (he ▸ h2) h1.not_ge

/-- In a feasible auction in which the highest type wins almost surely, `Q_i = ∏_{j ≠ i} F_j` at all
types of buyer `i`, if his lowest type never and his highest type always has the highest value. -/
theorem Q_eq_rivalsCdf_all {D : ι → TypeDensity} {K : DirectMechanism ι}
    (hK : IsFeasibleAuction D K) (hq : ∀ᵐ θ ∂prior D, K.q θ = welfareRule θ) {i : ι}
    (hlo : rivalsCdf D i (D i).lo = 0) (hhi : rivalsCdf D i (D i).hi = 1) {x : ℝ}
    (hx : x ∈ Set.Icc (D i).lo (D i).hi) : K.Q D i x = rivalsCdf D i x := by
  have h := Q_eq_rivalsCdf hK.admissible (DirectMechanism.lemma_3_1 hK.ic) hq i hx
  have h1 := hK.Q_mem i hx
  refine le_antisymm ?_ ?_
  · rcases hx.2.eq_or_lt with h2 | h2
    · rw [h2] at h1 ⊢; rw [hhi]; exact h1.2
    · exact h.1 h2
  · rcases hx.1.eq_or_lt with h2 | h2
    · rw [← h2] at h1 ⊢; rw [hlo]; exact h1.1
    · exact h.2 h2

omit [DecidableEq ι] in
/-- An auction in which symmetric buyers use bids that separate the types gives the good to the
highest type that is at least `s`, almost surely. -/
theorem auctionMechanism_ae_eq {D₀ : TypeDensity} {A : Format ι} {β : ℝ → ℝ} {s : ℝ}
    (hβ : Separates β (Set.Icc D₀.lo D₀.hi) A.reserve s) :
    ∀ᵐ θ ∂prior (fun _ : ι => D₀), (auctionMechanism A fun _ => β).q θ = reserveRule s θ := by
  filter_upwards [ae_types_ne (fun _ : ι => D₀), ae_isProfile (fun _ : ι => D₀)] with θ h1 h2
  funext i
  exact winProb_eq_reserveRule hβ h2 h1 i

/-! ### The reserve price `ψ⁻¹(0)` -/

omit [Fintype ι] [DecidableEq ι] in
/-- `r` separates the types with a negative from those with a positive virtual valuation. If `ψ` has
a zero, `r` is the book's `ψ⁻¹(0)`. The density need not be continuous, and then `ψ` may jump over
zero. -/
structure IsReserveType (D₀ : TypeDensity) (r : ℝ) : Prop where
  mem : r ∈ Set.Icc D₀.lo D₀.hi
  below : ∀ x ∈ Set.Icc D₀.lo D₀.hi, x < r → D₀.virtualValue x < 0
  above : ∀ x ∈ Set.Icc D₀.lo D₀.hi, r < x → 0 < D₀.virtualValue x

omit [Fintype ι] [DecidableEq ι] in
/-- With a strictly increasing virtual valuation `ψ⁻¹(0)` is a reserve type. -/
theorem isReserveType_of_zero {D₀ : TypeDensity}
    (hD : StrictMonoOn D₀.virtualValue (Set.Icc D₀.lo D₀.hi)) {r : ℝ}
    (hr : r ∈ Set.Icc D₀.lo D₀.hi) (h0 : D₀.virtualValue r = 0) : IsReserveType D₀ r :=
  ⟨hr, fun _ hx h => h0 ▸ hD hx hr h, fun _ hx h => h0 ▸ hD hr hx h⟩

omit [Fintype ι] [DecidableEq ι] in
/-- A reserve type exists whenever `ψ` is strictly increasing and the highest type is positive. -/
theorem exists_isReserveType {D₀ : TypeDensity}
    (hD : StrictMonoOn D₀.virtualValue (Set.Icc D₀.lo D₀.hi)) (h0 : 0 < D₀.hi) :
    ∃ r, IsReserveType D₀ r := by
  set A := {x | x ∈ Set.Icc D₀.lo D₀.hi ∧ 0 ≤ D₀.virtualValue x}
  have hhi : D₀.hi ∈ A := by
    refine ⟨hi_mem D₀, ?_⟩
    rw [TypeDensity.virtualValue, MWG.MechanismDesign.mss_cdf_of_ge D₀ le_rfl]
    simpa using h0.le
  have hb : BddBelow A := ⟨D₀.lo, fun x hx => hx.1.1⟩
  have hmem : sInf A ∈ Set.Icc D₀.lo D₀.hi :=
    ⟨le_csInf ⟨_, hhi⟩ fun x hx => hx.1.1, csInf_le hb hhi⟩
  refine ⟨sInf A, hmem, fun x hx h => ?_, fun x hx h => ?_⟩
  · by_contra hc
    exact absurd (csInf_le hb ⟨hx, not_lt.1 hc⟩) h.not_ge
  · obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt ⟨_, hhi⟩ h
    exact hy.2.trans_lt (hD hy.1 hx hyx)

omit [DecidableEq ι] in
/-- With symmetric buyers and a reserve type `r` the rule (3.7) is `reserveRule r` almost surely. -/
theorem reserveRule_ae_eq {D₀ : TypeDensity}
    (hD : StrictMonoOn D₀.virtualValue (Set.Icc D₀.lo D₀.hi)) {r : ℝ} (hr : IsReserveType D₀ r) :
    ∀ᵐ θ ∂prior (fun _ : ι => D₀), reserveRule r θ = revenueRule (fun _ => D₀) θ := by
  classical
  have h1 : ∀ᵐ θ ∂prior (fun _ : ι => D₀), ∀ i, θ i ≠ r := ae_all_iff.2 fun i =>
    ae_type_ne _ i measurable_const fun _ _ => rfl
  filter_upwards [h1, ae_isProfile (fun _ : ι => D₀)] with θ h2 h3
  funext i
  have h4 := (claim_3_2_symmetric hD h3 i i).2
  by_cases h : 0 < D₀.virtualValue (θ i) ∧ ∀ k, k ≠ i → θ k < θ i
  · have h5 : r ≤ θ i := by
      by_contra hc
      exact absurd h.1 (hr.below _ (h3 i) (not_le.1 hc)).not_gt
    rw [h4.2 h, reserveRule, welfareRule_eq_one h.2]
    simp [h5]
  · have h6 : revenueRule (fun _ : ι => D₀) θ i = 0 := winnerRule_eq_zero fun h' =>
      h (h4.1 (winnerRule_eq_one h'.1 h'.2))
    rw [h6, reserveRule]
    split_ifs with h7
    · refine welfareRule_eq_zero fun h8 => h ⟨hr.above _ (h3 i) ?_, h8⟩
      exact lt_of_le_of_ne h7 (h2 i).symm
    · rfl

/-- An auction for symmetric buyers whose direct mechanism is feasible, gives the good to the
highest type if it is at least the reserve type `r`, and leaves the lowest types utility zero
maximises expected revenue. -/
theorem isRevenueOptimal_of_reserveRule {D₀ : TypeDensity}
    (hD : StrictMonoOn D₀.virtualValue (Set.Icc D₀.lo D₀.hi)) {r : ℝ} (hr : IsReserveType D₀ r)
    {K : DirectMechanism ι} (hK : IsFeasibleAuction (fun _ => D₀) K)
    (hq : ∀ᵐ θ ∂prior (fun _ : ι => D₀), K.q θ = reserveRule r θ)
    (h0 : ∀ i, K.U (fun _ => D₀) i D₀.lo = 0) : IsRevenueOptimal (fun _ => D₀) K := by
  have hA : Assumption31 fun _ : ι => D₀ := fun _ => hD
  refine (proposition_3_4_iff hA.isRegular hK).2 ⟨?_, fun i x hx => ?_⟩
  · filter_upwards [hq, reserveRule_ae_eq hD hr] with θ a b using a.trans b
  · rw [hK.payment_le i hx, h0 i, sub_zero]

/-! ### The second-price auction -/

omit [Fintype ι] [DecidableEq ι] in
theorem separates_id (S : Set ℝ) (r : ℝ) : Separates (fun x => x) S r r :=
  ⟨fun _ _ => Iff.rfl, fun _ _ _ _ _ h => h⟩

theorem secondPrice_payment_bound [Nontrivial ι] (r : ℝ) (b : ι → ℝ) (i : ι) :
    |(secondPrice ι r).payment b i| ≤ |r| + |b i| := by
  rw [Krishna.PrivateValues.secondPrice_payment]
  by_cases h : i ∈ Krishna.PrivateValues.winners r b
  · have h1 := Krishna.PrivateValues.reserve_le_of_mem_winners h
    have h2 := Krishna.PrivateValues.highestRival_le_of_mem_winners h
    have h3 : |max r (highestRival b i)| ≤ |r| + |b i| := by
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le r, le_max_left r (highestRival b i), abs_nonneg (b i)],
        (max_le h1 h2).trans (by linarith [le_abs_self (b i), abs_nonneg r])⟩
    rw [abs_mul, abs_of_nonneg (Krishna.PrivateValues.winProb_nonneg r b i)]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (Krishna.PrivateValues.winProb_le_one r b i)).trans h3
  · rw [Krishna.PrivateValues.winProb_of_notMem h, zero_mul, abs_zero]
    positivity

/-- The truthful second-price auction, seen as a direct mechanism, is admissible. -/
theorem secondPrice_isAdmissible [Nontrivial ι] (D : ι → TypeDensity) (r : ℝ) :
    (auctionMechanism (secondPrice ι r) fun _ x => x).IsAdmissible D := by
  refine auctionMechanism_isAdmissible (Krishna.PrivateValues.secondPrice_isMeasurable r)
    (fun _ => measurable_id) (B := |r| + ∑ j, (|(D j).lo| + |(D j).hi|)) fun i x hx b hb => ?_
  refine (secondPrice_payment_bound r b i).trans (add_le_add le_rfl ?_)
  rw [hb]
  refine (MWG.MechanismDesign.re_abs_le_of_mem hx).trans ?_
  exact Finset.single_le_sum (f := fun j => |(D j).lo| + |(D j).hi|)
    (fun j _ => by positivity) (Finset.mem_univ i)

/-- Börgers, p. 38: in the second-price auction bidding the true value is a weakly dominant
strategy: whatever the others bid, no bid `z` gives a buyer with value `v` a higher payoff than the
bid `v`. -/
theorem claim_3_2_second_price_dominant [Nontrivial ι] (r : ℝ) (b : ι → ℝ) (i : ι) (v z : ℝ) :
    (secondPrice ι r).payoff (Function.update b i z) i v ≤
      (secondPrice ι r).payoff (Function.update b i v) i v :=
  Krishna.PrivateValues.secondPrice_payoff_le_self r b i v z

/-- Börgers, p. 38: hence truthful bidding is a Bayesian Nash equilibrium of the second-price
auction, for all distributions and all reserve prices. -/
theorem secondPrice_isEquilibrium [Nontrivial ι] (D : ι → TypeDensity) (r : ℝ) :
    (ofFormat (secondPrice ι r)).IsEquilibrium (env D) fun _ x => x := by
  have := isProbabilityMeasure_prior D
  intro i x hx b
  have hint : ∀ c : ℝ, Integrable (fun y : ι → ℝ =>
      (secondPrice ι r).payoff (Function.update y i c) i x) (prior D) := fun c => by
    have hm : Measurable fun y : ι → ℝ => Function.update y i c :=
      (measurable_replace i).comp measurable_prodMk_left
    refine Integrable.of_bound (C := |x| + (|r| + |c|))
      (((Krishna.PrivateValues.secondPrice_isMeasurable r).payoff i).comp
        (hm.prodMk measurable_const)).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    have := Krishna.PrivateValues.abs_secondPrice_payoff_le r (Function.update y i c) i x
    rwa [Function.update_self] at this
  have h1 : ∀ c, (ofFormat (secondPrice ι r)).interimPayoff (env D) (fun _ x => x) i x c =
      ∫ y, (secondPrice ι r).payoff (Function.update y i c) i x ∂prior D := fun c => by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [Format.payoff_eq]
    rfl
  rw [h1, h1]
  exact integral_mono (hint b) (hint x) fun y =>
    claim_3_2_second_price_dominant r y i x b

/-- The second-price auction with truthful bids is incentive compatible and individually rational,
for all distributions and all reserve prices. -/
theorem secondPrice_isFeasible [Nontrivial ι] (D : ι → TypeDensity) (r : ℝ) :
    IsFeasibleAuction D (auctionMechanism (secondPrice ι r) fun _ x => x) := by
  have hA := secondPrice_isAdmissible D r
  refine ⟨hA, fun θ _ => winProb_mem_saleAlloc _ _,
    isIC_of_isEquilibrium hA (secondPrice_isEquilibrium D r), fun i x hx => ?_⟩
  change 0 ≤ (auctionMechanism (secondPrice ι r) fun _ x => x).U D i x
  rw [auctionMechanism_U hA i hx]
  refine integral_nonneg fun y => ?_
  have h1 := Krishna.PrivateValues.secondPrice_payoff_self r y i x
  rw [Format.payoff_eq] at h1
  change 0 ≤ winProb r (Function.update y i x) i * x -
    (secondPrice ι r).payment (Function.update y i x) i
  have h2 : winProb (secondPrice ι r).reserve (Function.update y i x) i * x -
    (secondPrice ι r).payment (Function.update y i x) i = _ := h1
  exact (le_max_right _ _).trans_eq h2.symm

/-- If symmetric buyers use bids that separate the types, the lowest type wins with probability
zero. -/
theorem Q_lowest_eq_zero [Nontrivial ι] {D₀ : TypeDensity} {A : Format ι} {β : ℝ → ℝ} {s : ℝ}
    (hβ : Separates β (Set.Icc D₀.lo D₀.hi) A.reserve s) (i : ι) :
    (auctionMechanism A fun _ => β).Q (fun _ => D₀) i D₀.lo = 0 ∧
      ∀ᵐ y ∂prior (fun _ : ι => D₀),
        winProb A.reserve (fun j => β (Function.update y i D₀.lo j)) i = 0 := by
  have h1 : (auctionMechanism A fun _ => β).Q (fun _ => D₀) i D₀.lo = 0 := by
    have h2 := interim_winProb (ι := ι) hβ i (lo_mem D₀)
    rw [rivalsCdf_lowest, ite_self] at h2
    rw [← h2]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    exact congrArg (fun b => winProb A.reserve b i)
      (Krishna.MechanismDesign.Mechanism.play_update (fun _ => β) y i D₀.lo)
  refine ⟨h1, ?_⟩
  filter_upwards [ae_update_ne (fun _ : ι => D₀) i D₀.lo, ae_isProfile (fun _ : ι => D₀),
    ae_isProfile_update (fun _ : ι => D₀) (i := i) (lo_mem D₀)] with y h4 h5 h6
  rw [winProb_eq_reserveRule hβ h6 h4 i, reserveRule]
  split_ifs
  · obtain ⟨j, hj⟩ := exists_ne i
    refine welfareRule_eq_zero fun h => absurd (h j hj) ?_
    rw [Function.update_self, Function.update_of_ne hj]
    exact (h5 j).1.not_gt
  · rfl

/-- Börgers, p. 41: with symmetric buyers and a strictly increasing virtual valuation, the
second-price auction with the minimum bid `ψ⁻¹(0)` maximises expected revenue. -/
theorem claim_3_2_second_price_revenue [Nontrivial ι] {D₀ : TypeDensity}
    (hD : StrictMonoOn D₀.virtualValue (Set.Icc D₀.lo D₀.hi)) {r : ℝ}
    (hr : IsReserveType D₀ r) :
    IsRevenueOptimal (fun _ => D₀) (auctionMechanism (secondPrice ι r) fun _ x => x) := by
  have hs : Separates (fun x => x) (Set.Icc D₀.lo D₀.hi) (secondPrice ι r).reserve r :=
    separates_id _ r
  refine isRevenueOptimal_of_reserveRule hD hr (secondPrice_isFeasible _ r)
    (auctionMechanism_ae_eq hs) fun i => ?_
  have h1 := Q_lowest_eq_zero hs i
  rw [DirectMechanism.U, h1.1, mul_zero, zero_sub, neg_eq_zero]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h1.2] with y hy
  change (secondPrice ι r).payment _ i = 0
  rw [Krishna.PrivateValues.secondPrice_payment]
  exact mul_eq_zero_of_left hy _

/-- Börgers, p. 43: the second-price auction with reserve price zero is a feasible auction that
maximises expected welfare. The buyers need not be symmetric. -/
theorem claim_3_2_second_price_welfare [Nontrivial ι] {D : ι → TypeDensity}
    (h0 : ∀ i, 0 ≤ (D i).lo) :
    IsWelfareOptimal D (auctionMechanism (secondPrice ι 0) fun _ x => x) := by
  refine (proposition_3_5 h0 (secondPrice_isFeasible D 0)).1.2 ?_
  filter_upwards [ae_types_ne D, ae_isProfile D] with θ h1 h2
  funext i
  have h3 := winProb_eq_reserveRule (separates_id Set.univ 0) (fun _ => Set.mem_univ _) h1 i
  refine h3.trans ?_
  simp [reserveRule, (h0 i).trans (h2 i).1]

end Borgers.BayesianExamples
