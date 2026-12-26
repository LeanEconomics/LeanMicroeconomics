/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersDynamicDesign.Repeated
import BorgersDynamicDesign.SeqAuctionHandicap
import MWGMechanismDesign.EnvelopeCompletion

/-!
# Dynamic allocations with several buyers

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 11.3, the last paragraph
(p. 231). The book says that the arguments of the section apply unchanged to several buyers whose
valuations do not change over time, and that the optimal mechanism then repeats the optimal static
auction, a second-price auction with an optimally chosen reserve price.

* `claim_11_3_many_repeat`: the averaging argument with several buyers. If a static auction is
  optimal, then repeating it in every period is optimal among all dynamic mechanisms.
* `premiumAlloc`, `premiumPay`: the second-price auction in which buyer `i` pays the premium `c i`
  on top of the price. With equal premia `r` this is the second-price auction with reserve price
  `r`.
* `claim_11_3_many_second_price`: the claim of the book for identically distributed types with an
  increasing virtual valuation, `claim_11_3_many_uniform` an instance.
* `claim_11_3_many_printed_false`: without identical distributions the claim is false.

The static auctions are those of MWG, Section 23.F: `y θ i` is the probability that buyer `i` gets
the good, and `t θ i` is the transfer *to* buyer `i`, so buyer `i` pays `-t θ i`.
-/

namespace Borgers.DynamicDesign

open MeasureTheory MWG.MechanismDesign Function

variable {ι : Type*} [Fintype ι]

/-- A dynamic direct mechanism with several buyers (Börgers, p. 231): the allocations and the
transfers to the buyers in the periods, as functions of the reported types. -/
structure RepeatedAuction (T : ℕ) (ι : Type*) where
  y : Fin T → (ι → ℝ) → ι → ℝ
  t : Fin T → (ι → ℝ) → ι → ℝ

namespace RepeatedAuction

variable {T : ℕ} (K : RepeatedAuction T ι) (δ : ℝ) (D : ι → TypeDensity)

/-- Buyer `i`'s expected discounted utility from the report `r` if the type is `x`. -/
noncomputable def report [DecidableEq ι] (i : ι) (x r : ℝ) : ℝ :=
  ∑ τ : Fin T, δ ^ (τ : ℕ) * ∫ θ, linU allocV i (K.y τ (update θ i r), K.t τ (update θ i r)) x
    ∂Measure.pi (fun j => (D j).measure)

/-- Feasible dynamic mechanisms: at most one buyer gets the good in each period, the expectations
exist, and the mechanism is Bayesian incentive compatible and interim individually rational for
the discounted sums of the utilities. -/
def IsFeasible [DecidableEq ι] : Prop :=
  (∀ τ, ∀ θ, (∀ i, θ i ∈ Set.Icc (D i).lo (D i).hi) → FeasAlloc (K.y τ θ)) ∧
    (∀ τ, InterimIntegrable (Measure.pi fun j => (D j).measure) allocV (K.y τ) (K.t τ)
      (fun i => (D i).lo) (fun i => (D i).hi)) ∧
    (∀ τ i, Integrable (fun θ => K.t τ θ i) (Measure.pi fun j => (D j).measure)) ∧
    (∀ τ i, Integrable (fun θ => K.y τ θ i * (D i).virtualValue (θ i))
      (Measure.pi fun j => (D j).measure)) ∧
    (∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, ∀ r ∈ Set.Icc (D i).lo (D i).hi,
      K.report δ D i x r ≤ K.report δ D i x x) ∧
    ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, 0 ≤ K.report δ D i x x

/-- The seller's expected discounted revenue. -/
noncomputable def revenue : ℝ :=
  ∑ i, ∫ θ, ∑ τ : Fin T, δ ^ (τ : ℕ) * -K.t τ θ i ∂Measure.pi (fun j => (D j).measure)

/-- The mechanism maximises the seller's revenue among all feasible dynamic mechanisms. -/
def IsOptimal [DecidableEq ι] : Prop :=
  K.IsFeasible δ D ∧ ∀ K' : RepeatedAuction T ι, K'.IsFeasible δ D →
    K'.revenue δ D ≤ K.revenue δ D

/-- The averages over the periods of the allocations. -/
noncomputable def avgY (θ : ι → ℝ) (i : ι) : ℝ :=
  (∑ τ : Fin T, δ ^ (τ : ℕ) * K.y τ θ i) / discountSum δ T

/-- The averages over the periods of the transfers. -/
noncomputable def avgT (θ : ι → ℝ) (i : ι) : ℝ :=
  (∑ τ : Fin T, δ ^ (τ : ℕ) * K.t τ θ i) / discountSum δ T

variable {K δ D}

theorem integral_avg [DecidableEq ι] (hK : K.IsFeasible δ D) {i : ι} (x : ℝ) {r : ℝ}
    (hr : r ∈ Set.Icc (D i).lo (D i).hi) :
    ∫ θ, linU allocV i (K.avgY δ (update θ i r), K.avgT δ (update θ i r)) x
      ∂Measure.pi (fun j => (D j).measure) = K.report δ D i x r / discountSum δ T := by
  have h1 : ∀ θ : ι → ℝ, linU allocV i (K.avgY δ (update θ i r), K.avgT δ (update θ i r)) x =
      (∑ τ : Fin T, δ ^ (τ : ℕ) *
        linU allocV i (K.y τ (update θ i r), K.t τ (update θ i r)) x) / discountSum δ T := by
    intro θ
    simp only [linU, allocV, avgY, avgT]
    rw [← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun τ _ => by ring
  simp_rw [h1]
  rw [integral_div, integral_finsetSum _ fun τ _ => ?_, report]
  · simp_rw [integral_const_mul]
  · exact (((hK.2.1 τ i r hr).1.const_mul x).add (hK.2.1 τ i r hr).2).const_mul _

/-- The static mechanism of the averages is feasible (Börgers, pp. 230-231). -/
theorem avg_isFeasible [DecidableEq ι] (hδ : 0 ≤ δ) (hT : 0 < T) (hK : K.IsFeasible δ D) :
    OptAuctionFeasible D (K.avgY δ) (K.avgT δ) := by
  have hβ := discountSum_pos hδ hT
  have hII : InterimIntegrable (Measure.pi fun j => (D j).measure) allocV (K.avgY δ) (K.avgT δ)
      (fun i => (D i).lo) (fun i => (D i).hi) := fun i a ha =>
    ⟨(integrable_finsetSum _ fun τ _ => (hK.2.1 τ i a ha).1.const_mul _).div_const _,
      (integrable_finsetSum _ fun τ _ => (hK.2.1 τ i a ha).2.const_mul _).div_const _⟩
  refine ⟨fun θ hθ => ⟨fun i => div_nonneg (Finset.sum_nonneg fun τ _ =>
    mul_nonneg (pow_nonneg hδ _) ((hK.1 τ θ hθ).1 i)) hβ.le, ?_⟩, hII, fun i x hx r hr => ?_,
    fun i => (integrable_finsetSum _ fun τ _ => (hK.2.2.1 τ i).const_mul _).div_const _,
    fun i => ?_, fun i x hx => ?_⟩
  · change ∑ i, (∑ τ : Fin T, δ ^ (τ : ℕ) * K.y τ θ i) / discountSum δ T ≤ 1
    rw [← Finset.sum_div, div_le_one hβ, Finset.sum_comm]
    refine Finset.sum_le_sum fun τ _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (pow_nonneg hδ _) (hK.1 τ θ hθ).2
  · rw [integral_avg hK x hr, integral_avg hK x hx]
    exact div_le_div_of_nonneg_right (hK.2.2.2.2.1 i x hx r hr) hβ.le
  · have e : (fun θ => K.avgY δ θ i * (D i).virtualValue (θ i)) = fun θ =>
        (∑ τ : Fin T, δ ^ (τ : ℕ) * (K.y τ θ i * (D i).virtualValue (θ i))) /
          discountSum δ T := by
      funext θ
      rw [avgY, div_mul_eq_mul_div, Finset.sum_mul]
      simp only [mul_assoc]
    rw [e]
    exact (integrable_finsetSum _ fun τ _ => (hK.2.2.2.1 τ i).const_mul _).div_const _
  · have h := integral_avg hK x hx
    rw [eq_23_D_10 (hII i x hx).1 (hII i x hx).2] at h
    rw [interimU, h]
    exact div_nonneg (hK.2.2.2.2.2 i x hx) hβ.le

theorem revenue_eq (hβ : discountSum δ T ≠ 0) :
    K.revenue δ D = discountSum δ T * auctionRevenue D (K.avgT δ) := by
  rw [revenue, auctionRevenue, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext θ
  rw [avgT, mul_neg, mul_div_cancel₀ _ hβ, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun τ _ => mul_neg _ _

theorem repeat_isFeasible [DecidableEq ι] (hδ : 0 ≤ δ) {y t : (ι → ℝ) → ι → ℝ}
    (h : OptAuctionFeasible D y t) :
    (⟨fun _ => y, fun _ => t⟩ : RepeatedAuction T ι).IsFeasible δ D := by
  have e : ∀ i x r, (⟨fun _ => y, fun _ => t⟩ : RepeatedAuction T ι).report δ D i x r =
      discountSum δ T * ∫ θ, linU allocV i (y (update θ i r), t (update θ i r)) x
        ∂Measure.pi (fun j => (D j).measure) := fun i x r => by
    rw [discountSum, Finset.sum_mul]
    rfl
  have hβ : 0 ≤ discountSum δ T := Finset.sum_nonneg fun τ _ => pow_nonneg hδ _
  refine ⟨fun _ => h.1, fun _ => h.2.1, fun _ => h.2.2.2.1, fun _ => h.2.2.2.2.1,
    fun i x hx r hr => ?_, fun i x hx => ?_⟩
  · rw [e, e]
    exact mul_le_mul_of_nonneg_left (h.2.2.1 i x hx r hr) hβ
  · rw [e, eq_23_D_10 (h.2.1 i x hx).1 (h.2.1 i x hx).2]
    exact mul_nonneg hβ (h.2.2.2.2.2 i x hx)

theorem repeat_revenue (hβ : discountSum δ T ≠ 0) (y t : (ι → ℝ) → ι → ℝ) :
    (⟨fun _ => y, fun _ => t⟩ : RepeatedAuction T ι).revenue δ D =
      discountSum δ T * auctionRevenue D t := by
  rw [revenue_eq hβ]
  congr 2
  funext θ i
  simp only [avgT, ← Finset.sum_mul]
  exact mul_div_cancel_left₀ _ hβ

end RepeatedAuction

/-- **Several buyers, the averaging argument** (Börgers, p. 231). If the static auction `(y, t)` is
optimal among all Bayesian incentive compatible and individually rational auctions, then repeating
it in every period is optimal among all dynamic mechanisms, and a dynamic mechanism is
optimal iff its average is an optimal static auction. -/
theorem claim_11_3_many_repeat [DecidableEq ι] {T : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hT : 0 < T)
    {D : ι → TypeDensity} {y t : (ι → ℝ) → ι → ℝ} (h : OptAuctionFeasible D y t)
    (hopt : ∀ y' t', OptAuctionFeasible D y' t' → auctionRevenue D t' ≤ auctionRevenue D t) :
    (⟨fun _ => y, fun _ => t⟩ : RepeatedAuction T ι).IsOptimal δ D ∧
      (⟨fun _ => y, fun _ => t⟩ : RepeatedAuction T ι).revenue δ D =
        discountSum δ T * auctionRevenue D t ∧
      ∀ K : RepeatedAuction T ι, K.IsFeasible δ D → (K.IsOptimal δ D ↔
        auctionRevenue D (K.avgT δ) = auctionRevenue D t) := by
  have hβ := discountSum_pos hδ hT
  have h1 := RepeatedAuction.repeat_revenue (T := T) (D := D) hβ.ne' y t
  have h2 : ∀ K : RepeatedAuction T ι, K.IsFeasible δ D →
      K.revenue δ D ≤ discountSum δ T * auctionRevenue D t := fun K hK => by
    rw [RepeatedAuction.revenue_eq hβ.ne']
    exact mul_le_mul_of_nonneg_left (hopt _ _ (RepeatedAuction.avg_isFeasible hδ hT hK)) hβ.le
  have h3 := RepeatedAuction.repeat_isFeasible (T := T) hδ h
  refine ⟨⟨h3, fun K hK => (h2 K hK).trans h1.ge⟩, h1, fun K hK => ⟨fun h4 => ?_, fun h4 => ?_⟩⟩
  · refine le_antisymm (hopt _ _ (RepeatedAuction.avg_isFeasible hδ hT hK)) ?_
    have h5 := h4.2 _ h3
    rw [h1, RepeatedAuction.revenue_eq hβ.ne'] at h5
    exact le_of_mul_le_mul_left h5 hβ
  · refine ⟨hK, fun K' hK' => (h2 K' hK').trans ?_⟩
    rw [RepeatedAuction.revenue_eq hβ.ne', h4]

/-! ### Second-price auctions -/

variable [LinearOrder ι]

/-- The allocation of the second-price auction in which buyer `i` pays the premium `c i` on top of
the price: the highest positive `θ i - c i` wins. With `c i = r` for all `i`: the highest type wins
if it exceeds the reserve price `r`. Ties are broken by the number of the buyer. -/
noncomputable def premiumAlloc (c θ : ι → ℝ) (i : ι) : ℝ := topAlloc (fun j => θ j - c j) i

/-- The payment: the winner pays `c i` plus the highest positive `θ j - c j` of the others. With
`c i = r` this is the maximum of `r` and the second-highest type (`premiumPay_reserve`). -/
noncomputable def premiumPay (c θ : ι → ℝ) (i : ι) : ℝ :=
  premiumAlloc c θ i * (c i + rivalBid (fun j => θ j - c j) i)

/-- With equal premia the price is the maximum of the reserve price `r` and the other buyers'
types. -/
theorem premiumPay_reserve (r : ℝ) (θ : ι → ℝ) (i : ι) :
    r ≤ r + rivalBid (fun j => θ j - r) i ∧
      (∀ j, j ≠ i → θ j ≤ r + rivalBid (fun j => θ j - r) i) ∧
      ∀ x, r ≤ x → (∀ j, j ≠ i → θ j ≤ x) → r + rivalBid (fun j => θ j - r) i ≤ x := by
  refine ⟨le_add_of_nonneg_right (rivalBid_nonneg _ _), fun j hj => ?_, fun x hx h => ?_⟩
  · linarith [le_rivalBid (fun j => θ j - r) hj]
  · linarith [rivalBid_le (b := fun j => θ j - r) (i := i) (sub_nonneg.2 hx)
      fun j hj => sub_le_sub_right (h j hj) r]

omit [Fintype ι] in
theorem premium_update (c θ : ι → ℝ) (i : ι) (a : ℝ) :
    (fun j => update θ i a j - c j) = update (fun j => θ j - c j) i (a - c i) := by
  funext j
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [update_of_ne h]

/-- The utility of type `x` who reports `a`, against the types `θ` of the others. -/
theorem premium_utility (c θ : ι → ℝ) (i : ι) (x a : ℝ) :
    linU allocV i (premiumAlloc c (update θ i a), fun j => -premiumPay c (update θ i a) j) x =
      topAlloc (update (fun j => θ j - c j) i (a - c i)) i *
        (x - c i - rivalBid (fun j => θ j - c j) i) := by
  simp only [linU, allocV, premiumPay, premiumAlloc, premium_update, rivalBid_update]
  ring

omit [Fintype ι] [LinearOrder ι] in
theorem measurable_sub_premium (c : ι → ℝ) : Measurable fun (θ : ι → ℝ) j => θ j - c j :=
  measurable_id.sub_const c

theorem measurable_premiumAlloc (c : ι → ℝ) (i : ι) :
    Measurable fun θ : ι → ℝ => premiumAlloc c θ i :=
  (topAlloc_isRule.meas i).comp (measurable_sub_premium c)

theorem premiumAlloc_mem (c θ : ι → ℝ) (i : ι) : premiumAlloc c θ i ∈ Set.Icc (0 : ℝ) 1 := by
  have h := (topAlloc_optimal fun j => θ j - c j).1
  exact ⟨h.1 i, (Finset.single_le_sum (fun j _ => h.1 j) (Finset.mem_univ i)).trans h.2⟩

theorem premiumPay_bound (D : ι → TypeDensity) (c θ : ι → ℝ) (i : ι)
    (hθ : ∀ j, θ j ∈ Set.Icc (D j).lo (D j).hi) :
    |premiumPay c θ i| ≤ |c i| + ∑ j, (|(D j).hi| + |c j|) := by
  have h1 := premiumAlloc_mem c θ i
  have h2 : rivalBid (fun j => θ j - c j) i ≤ ∑ j, (|(D j).hi| + |c j|) := by
    refine rivalBid_le (Finset.sum_nonneg fun j _ => by positivity) fun j _ => ?_
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => |(D j).hi| + |c j|)
      (fun j _ => by positivity) (Finset.mem_univ j))
    linarith [(hθ j).2, le_abs_self (D j).hi, neg_abs_le (c j)]
  have h3 := rivalBid_nonneg (fun j => θ j - c j) i
  rw [premiumPay, abs_mul, abs_of_nonneg h1.1]
  refine (mul_le_of_le_one_left (abs_nonneg _) h1.2).trans ((abs_add_le _ _).trans ?_)
  rw [abs_of_nonneg h3]
  linarith

theorem measurable_premiumPay (c : ι → ℝ) (i : ι) :
    Measurable fun θ : ι → ℝ => premiumPay c θ i := by
  have h : Measurable fun θ : ι → ℝ => rivalBid (fun j => θ j - c j) i :=
    (measurable_rivalBid i).comp (measurable_sub_premium c)
  exact (measurable_premiumAlloc c i).mul (h.const_add (c i))

omit [LinearOrder ι] in
theorem ae_pi_mem_support (D : ι → TypeDensity) :
    ∀ᵐ θ ∂Measure.pi (fun j => (D j).measure), ∀ j, θ j ∈ Set.Icc (D j).lo (D j).hi := by
  have : ∀ j, IsProbabilityMeasure (D j).measure := fun j => (D j).isProbabilityMeasure
  refine ae_all_iff.2 fun j => ?_
  have h : ∀ᵐ x ∂(D j).measure, x ∈ Set.Icc (D j).lo (D j).hi := (D j).measure_compl_Icc
  exact (measurePreserving_eval (fun j => (D j).measure) j).quasiMeasurePreserving.ae h

/-- These auctions are Bayesian incentive compatible and individually rational for all
distributions of the types; if `c i ≥ θ̲_i`, then the lowest type of buyer `i` gets zero. -/
theorem premium_isFeasible (D : ι → TypeDensity) (c : ι → ℝ) :
    OptAuctionFeasible D (premiumAlloc c) (fun θ i => -premiumPay c θ i) ∧
      ∀ i, (D i).lo ≤ c i → interimU (Measure.pi fun j => (D j).measure) allocV (premiumAlloc c)
        (fun θ i => -premiumPay c θ i) i (D i).lo = 0 := by
  have : ∀ j, IsProbabilityMeasure (D j).measure := fun j => (D j).isProbabilityMeasure
  have hae := ae_pi_mem_support D
  have hII : InterimIntegrable (Measure.pi fun j => (D j).measure) allocV (premiumAlloc c)
      (fun θ i => -premiumPay c θ i) (fun i => (D i).lo) (fun i => (D i).hi) := by
    intro i a ha
    have hm : Measurable fun θ : ι → ℝ => update θ i a := measurable_update_left
    refine ⟨Integrable.of_bound ((measurable_premiumAlloc c i).comp hm).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun θ => ?_), Integrable.of_bound
      ((measurable_premiumPay c i).comp hm).neg.aestronglyMeasurable
      (|c i| + ∑ j, (|(D j).hi| + |c j|)) (hae.mono fun θ hθ => ?_)⟩
    · have h := premiumAlloc_mem c (update θ i a) i
      exact (abs_of_nonneg h.1).trans_le h.2
    · refine (abs_neg _).trans_le (premiumPay_bound D c _ i fun j => ?_)
      rcases eq_or_ne j i with rfl | hj
      · simpa using ha
      · simpa [update_of_ne hj] using hθ j
  have hU : ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi,
      interimU (Measure.pi fun j => (D j).measure) allocV (premiumAlloc c)
        (fun θ i => -premiumPay c θ i) i x =
      ∫ θ, max (x - c i - rivalBid (fun j => θ j - c j) i) 0
        ∂Measure.pi (fun j => (D j).measure) := by
    intro i x hx
    rw [interimU, ← eq_23_D_10 (hII i x hx).1 (hII i x hx).2]
    congr 1
    funext θ
    rw [premium_utility]
    exact (claim_11_2_handicap_dominant _ i x (c i)).1
  refine ⟨⟨fun θ _ => (topAlloc_optimal _).1, hII, fun i x hx r hr => ?_, fun i => ?_, fun i => ?_,
    fun i x hx => ?_⟩, fun i hc => ?_⟩
  · refine integral_mono (((hII i r hr).1.const_mul x).add (hII i r hr).2)
      (((hII i x hx).1.const_mul x).add (hII i x hx).2) fun θ => ?_
    change linU allocV i (premiumAlloc c (update θ i r),
        fun j => -premiumPay c (update θ i r) j) x ≤
      linU allocV i (premiumAlloc c (update θ i x), fun j => -premiumPay c (update θ i x) j) x
    rw [premium_utility, premium_utility]
    exact (claim_11_2_handicap_dominant _ i x (c i)).2 _
  · refine Integrable.of_bound (measurable_premiumPay c i).neg.aestronglyMeasurable
      (|c i| + ∑ j, (|(D j).hi| + |c j|)) (hae.mono fun θ hθ => ?_)
    exact (abs_neg _).trans_le (premiumPay_bound D c _ i hθ)
  · have hv : Integrable (fun θ : ι → ℝ => (D i).virtualValue (θ i))
        (Measure.pi fun j => (D j).measure) :=
      (measurePreserving_eval (fun j => (D j).measure) i).integrable_comp_of_integrable
        (oa_integrable_virtualValue (D i))
    refine hv.bdd_mul (c := 1)
      (measurable_premiumAlloc c i).aestronglyMeasurable (Filter.Eventually.of_forall fun θ => ?_)
    have h := premiumAlloc_mem c θ i
    exact (abs_of_nonneg h.1).trans_le h.2
  · rw [hU i x hx]
    exact integral_nonneg fun θ => le_max_right _ _
  · rw [hU i _ ⟨le_rfl, (D i).lo_lt_hi.le⟩]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun θ => max_eq_right ?_)
    linarith [rivalBid_nonneg (fun j => θ j - c j) i]

/-- The revenue of a feasible auction is at most the expected virtual valuation of the winner,
with equality for the premium auctions with `c i ≥ θ̲_i`. -/
theorem premium_revenue (D : ι → TypeDensity) (c : ι → ℝ) :
    auctionRevenue D (fun θ i => -premiumPay c θ i) ≤ ∑ i, ∫ θ, premiumAlloc c θ i *
        (D i).virtualValue (θ i) ∂Measure.pi (fun j => (D j).measure) ∧
      ((∀ i, (D i).lo ≤ c i) → auctionRevenue D (fun θ i => -premiumPay c θ i) =
        ∑ i, ∫ θ, premiumAlloc c θ i * (D i).virtualValue (θ i)
          ∂Measure.pi (fun j => (D j).measure)) := by
  obtain ⟨h1, h2⟩ := premium_isFeasible D c
  have h3 := eq_23_D_16 D h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1
  constructor
  · rw [auctionRevenue, h3]
    exact sub_le_self _ (Finset.sum_nonneg fun i _ =>
      h1.2.2.2.2.2 i _ ⟨le_rfl, (D i).lo_lt_hi.le⟩)
  · intro hc
    rw [auctionRevenue, h3, Finset.sum_eq_zero fun i _ => h2 i (hc i), sub_zero]

/-- **The second-price auction with the optimal reserve price in each period** (Börgers, p. 231).
Let the types of the buyers be independent with the same distribution, let the virtual valuation
`J(θ) = θ - (1 - F(θ))/f(θ)` be increasing, and let `J(r) = 0`. Then the second-price auction with
the reserve price `r`, held in each of the `T` periods, is optimal among all dynamic mechanisms. -/
theorem claim_11_3_many_second_price {T : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hT : 0 < T) (D : TypeDensity)
    (hJ : MonotoneOn D.virtualValue (Set.Icc D.lo D.hi)) {r : ℝ} (hr : r ∈ Set.Icc D.lo D.hi)
    (hJr : D.virtualValue r = 0) :
    (⟨fun _ => premiumAlloc fun _ => r, fun _ θ i => -premiumPay (fun _ => r) θ i⟩ :
      RepeatedAuction T ι).IsOptimal δ fun _ => D := by
  obtain ⟨h1, h2⟩ := premium_isFeasible (fun _ : ι => D) fun _ => r
  refine (claim_11_3_many_repeat hδ hT h1 fun y' t' h => ?_).1
  refine example_23_F_2 (fun _ => D) h1 (fun i => h2 i hr.1) (fun θ hθ => ?_) h
  refine ⟨(topAlloc_optimal _).1, fun w hw => ?_⟩
  rcases topAlloc_cases fun j => θ j - r with ⟨i, hi, hmax, htop⟩ | ⟨hneg, htop⟩
  · have e : ∑ j, premiumAlloc (fun _ => r) θ j * D.virtualValue (θ j) =
        D.virtualValue (θ i) := by
      simp [premiumAlloc, htop]
    have h0 : 0 ≤ D.virtualValue (θ i) := by
      rw [← hJr]
      exact hJ hr (hθ i) (sub_pos.1 hi).le
    rw [e]
    calc ∑ j, w j * D.virtualValue (θ j) ≤ ∑ j, w j * D.virtualValue (θ i) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (hJ (hθ j) (hθ i) (by simpa using hmax j)) (hw.1 j)
      _ = (∑ j, w j) * D.virtualValue (θ i) := (Finset.sum_mul _ _ _).symm
      _ ≤ D.virtualValue (θ i) := mul_le_of_le_one_left h0 hw.2
  · have e : ∑ j, premiumAlloc (fun _ => r) θ j * D.virtualValue (θ j) = 0 := by
      simp [premiumAlloc, htop]
    rw [e]
    refine Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hw.1 j) ?_
    rw [← hJr]
    exact hJ (hθ j) hr (sub_nonpos.1 (hneg j))

/-- **An instance**: with any number of buyers whose types are uniform on `[0, 1]`, the second-price
auction with the reserve price `1/2` in each period is optimal. -/
theorem claim_11_3_many_uniform {T : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hT : 0 < T) :
    (⟨fun _ => premiumAlloc fun _ => 1 / 2, fun _ θ i => -premiumPay (fun _ => 1 / 2) θ i⟩ :
      RepeatedAuction T ι).IsOptimal δ fun _ => uniformDensity 0 1 zero_lt_one := by
  have h : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  refine claim_11_3_many_second_price hδ hT _ (fun x hx y hy hxy => ?_) h ?_
  · rw [oa_uniform_virtualValue zero_lt_one hx, oa_uniform_virtualValue zero_lt_one hy]
    linarith
  · rw [oa_uniform_virtualValue zero_lt_one h]
    norm_num

/-- **The claim of p. 231 is false for buyers with different distributions.** Let the types of two
buyers be uniform on `[0, 1]` and on `[0, 2]`. Then repeating the second-price auction with a common
reserve price `r` is not optimal, whatever `r` is. (Better: the first buyer pays the premium `1/2`,
the second the premium `1`.) -/
theorem claim_11_3_many_printed_false {T : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hT : 0 < T) (r : ℝ) :
    ¬(⟨fun _ => premiumAlloc fun _ => r, fun _ θ i => -premiumPay (fun _ => r) θ i⟩ :
      RepeatedAuction T (Fin 2)).IsOptimal δ
        ![uniformDensity 0 1 zero_lt_one, uniformDensity 0 2 zero_lt_two] := by
  set D : Fin 2 → TypeDensity :=
    ![uniformDensity 0 1 zero_lt_one, uniformDensity 0 2 zero_lt_two] with hD
  have : ∀ j, IsProbabilityMeasure (D j).measure := fun j => (D j).isProbabilityMeasure
  set P := Measure.pi fun j => (D j).measure with hP
  set c : Fin 2 → ℝ := ![1 / 2, 1] with hc
  intro h
  have hβ := discountSum_pos hδ hT
  obtain ⟨g1, -⟩ := premium_isFeasible D c
  obtain ⟨g2, -⟩ := premium_isFeasible D fun _ => r
  have h1 := h.2 _ (RepeatedAuction.repeat_isFeasible (T := T) hδ g1)
  rw [RepeatedAuction.repeat_revenue hβ.ne', RepeatedAuction.repeat_revenue hβ.ne'] at h1
  have h2 := le_of_mul_le_mul_left h1 hβ
  have hlo : ∀ i, (D i).lo ≤ c i := by
    intro i
    fin_cases i
    · change (0 : ℝ) ≤ 1 / 2
      norm_num
    · change (0 : ℝ) ≤ 1
      norm_num
  rw [(premium_revenue D c).2 hlo] at h2
  have h3 := h2.trans (premium_revenue D fun _ => r).1
  rw [← integral_finsetSum _ fun i _ => g1.2.2.2.2.1 i,
    ← integral_finsetSum _ fun i _ => g2.2.2.2.2.1 i] at h3
  have hv0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, (D 0).virtualValue x = 2 * x - 1 := fun x hx =>
    oa_uniform_virtualValue zero_lt_one hx
  have hv1 : ∀ x ∈ Set.Icc (0 : ℝ) 2, (D 1).virtualValue x = 2 * x - 2 := fun x hx =>
    oa_uniform_virtualValue zero_lt_two hx
  set B : Set (Fin 2 → ℝ) :=
    Set.pi Set.univ ![Set.Ioo (9 / 10 : ℝ) (19 / 20), Set.Ioo (1 : ℝ) (21 / 20)] with hB
  have hBm : MeasurableSet B := by
    refine MeasurableSet.univ_pi fun i => ?_
    fin_cases i
    · exact measurableSet_Ioo
    · exact measurableSet_Ioo
  have hBpos : 0 < P.real B := by
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    rw [hP, hB, Measure.pi_pi, Fin.prod_univ_two]
    refine mul_ne_zero ?_ ?_
    · exact ((D 0).measure_Ioo_pos (show (0 : ℝ) ≤ 9 / 10 by norm_num) (by norm_num)
        (show (19 / 20 : ℝ) ≤ 1 by norm_num)).ne'
    · exact ((D 1).measure_Ioo_pos (show (0 : ℝ) ≤ 1 by norm_num) (by norm_num)
        (show (21 / 20 : ℝ) ≤ 2 by norm_num)).ne'
  have h4 : ∫ θ, (∑ i, premiumAlloc (fun _ => r) θ i * (D i).virtualValue (θ i)) +
      B.indicator (fun _ => 7 / 10) θ ∂P ≤
      ∫ θ, ∑ i, premiumAlloc c θ i * (D i).virtualValue (θ i) ∂P := by
    refine integral_mono_ae ((integrable_finsetSum _ fun i _ => g2.2.2.2.2.1 i).add
      ((integrable_const _).indicator hBm)) (integrable_finsetSum _ fun i _ => g1.2.2.2.2.1 i)
      ((ae_pi_mem_support D).mono fun θ hθ => ?_)
    have hθ0 : θ 0 ∈ Set.Icc (0 : ℝ) 1 := hθ 0
    have hθ1 : θ 1 ∈ Set.Icc (0 : ℝ) 2 := hθ 1
    -- the auction with premia maximises the virtual valuation of the winner
    have hmax := (topAlloc_optimal fun j => θ j - c j).2 (premiumAlloc (fun _ => r) θ)
      (topAlloc_optimal _).1
    have hw0 := premiumAlloc_mem (fun _ => r) θ 1
    simp only [Fin.sum_univ_two] at hmax ⊢
    rw [hv0 _ hθ0, hv1 _ hθ1]
    have c0 : c 0 = 1 / 2 := rfl
    have c1 : c 1 = 1 := rfl
    rw [c0, c1] at hmax
    by_cases hθB : θ ∈ B
    · have b0 : θ 0 ∈ Set.Ioo (9 / 10 : ℝ) (19 / 20) := hθB 0 (Set.mem_univ _)
      have b1 : θ 1 ∈ Set.Ioo (1 : ℝ) (21 / 20) := hθB 1 (Set.mem_univ _)
      rw [Set.indicator_of_mem hθB]
      have e0 : premiumAlloc (fun _ => r) θ 0 = 0 := by
        refine ite_eq_right fun h => ?_
        have h5 := h.2 1 (by decide)
        rcases h5 with h5 | h5
        · have h5' : θ 1 - r < θ 0 - r := h5
          linarith [b0.2, b1.1]
        · have h5' : θ 1 - r = θ 0 - r := h5.1
          linarith [b0.2, b1.1]
      have e1 : premiumAlloc c θ 0 = 1 := by
        refine ite_eq_left ⟨show 0 < θ 0 - c 0 by rw [c0]; linarith [b0.1], fun j hj => ?_⟩
        fin_cases j
        · exact absurd rfl hj
        · refine Or.inl (show θ 1 - c 1 < θ 0 - c 0 from ?_)
          rw [c0, c1]
          linarith [b0.1, b1.2]
      have e2 : premiumAlloc c θ 1 = 0 := by
        have h6 := (topAlloc_optimal fun j => θ j - c j).1.2
        have h7 := (premiumAlloc_mem c θ 1).1
        rw [Fin.sum_univ_two] at h6
        have h8 : premiumAlloc c θ 0 + premiumAlloc c θ 1 ≤ 1 := h6
        linarith
      rw [e0, e1, e2]
      nlinarith [hw0.1, hw0.2, b0.1, b1.1, b1.2]
    · rw [Set.indicator_of_notMem hθB]
      have hmax' : premiumAlloc (fun _ => r) θ 0 * (θ 0 - 1 / 2) +
        premiumAlloc (fun _ => r) θ 1 * (θ 1 - 1) ≤
        premiumAlloc c θ 0 * (θ 0 - 1 / 2) + premiumAlloc c θ 1 * (θ 1 - 1) := hmax
      linarith
  rw [integral_add (integrable_finsetSum _ fun i _ => g2.2.2.2.2.1 i)
    ((integrable_const _).indicator hBm), integral_indicator_const _ hBm, smul_eq_mul] at h4
  linarith

end Borgers.DynamicDesign
