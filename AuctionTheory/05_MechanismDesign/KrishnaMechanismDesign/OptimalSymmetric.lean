/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMechanismDesign.OptimalMechanism
import KrishnaPrivateValues.OptimalReserve

/-!
# The symmetric case: a second-price auction with a reserve price

Krishna, *Auction Theory*, §5.2.2, "The symmetric case" (pp. 70-71).

* `claim_5_symmetric_threshold`: `y_i(x_{-i}) = max {ψ⁻¹(0), max_{j ≠ i} x_j}`.
* `secondPriceDirect_isMyerson`, `proposition_5_4`: in the regular symmetric case the second-price
  auction with the reserve price `r* = ψ⁻¹(0)` is an optimal mechanism.
* `proposition_5_4_auction`: the auction of Chapter 2 with this reserve price, where bidding the
  value is an equilibrium, has the highest expected revenue.
* `optimalReserve_iff_reservePrice`: `ψ⁻¹(0)` is the optimal reserve price of Chapter 2.

There may be a single buyer, who then faces the reserve price only.
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The second-price auction as a direct mechanism -/

/-- The highest competing bid is at most `y ≥ 0` iff all competing bids are, also for a single
buyer. -/
theorem highestRival_le_iff_of_nonneg {b : ι → ℝ} {i : ι} {y : ℝ} (hy : 0 ≤ y) :
    highestRival b i ≤ y ↔ ∀ j, j ≠ i → b j ≤ y := by
  rcases subsingleton_or_nontrivial ι with h | h
  · have : IsEmpty {j // j ≠ i} := ⟨fun j => j.2 (Subsingleton.elim _ _)⟩
    have h0 : highestRival b i = 0 := by unfold highestRival orderStat; simp
    exact ⟨fun _ j hj => absurd (Subsingleton.elim j i) hj, fun _ => h0.trans_le hy⟩
  · exact highestRival_le_iff b i y

/-- The price in the second-price auction is at most the winner's bid. -/
theorem secondPriceDirect_M_mem {r : ℝ} (hr : 0 ≤ r) (x : ι → ℝ) (i : ι) :
    0 ≤ (secondPriceDirect ι r).M x i ∧
      (secondPriceDirect ι r).M x i ≤ winProb r x i * x i := by
  rw [secondPriceDirect_M]
  refine ⟨mul_nonneg (winProb_nonneg r x i) (hr.trans (le_max_left _ _)), ?_⟩
  by_cases h : i ∈ winners r x
  · obtain ⟨h1, h2⟩ := mem_winners.1 h
    exact mul_le_mul_of_nonneg_left (max_le h1 ((highestRival_le_iff_of_nonneg (hr.trans h1)).2
      fun j _ => h2 j)) (winProb_nonneg r x i)
  · rw [winProb_of_notMem h, zero_mul, zero_mul]

theorem measurable_secondPriceDirect_M (r : ℝ) (i : ι) :
    Measurable fun x => (secondPriceDirect ι r).M x i := by
  simp only [secondPriceDirect_M]
  exact (measurable_winProb r i).mul (measurable_const.max (measurable_highestRival i))

omit [DecidableEq ι] in
theorem winProb_mem_saleAlloc (r : ℝ) (x : ι → ℝ) : (fun i => winProb r x i) ∈ saleAlloc ι := by
  refine ⟨fun i => winProb_nonneg _ _ _, ?_⟩
  by_cases h : ∃ i, r ≤ x i
  · exact (sum_winProb h).le
  · push Not at h
    exact (Finset.sum_eq_zero fun i _ => winProb_eq_zero_of_forall_lt h i).le.trans zero_le_one

/-- The second-price auction with a reserve price is an admissible direct mechanism, for asymmetric
buyers and without regularity. -/
theorem secondPriceDirect_admissible (D : ι → ValueDist) {r : ℝ} (hr : 0 ≤ r) :
    Admissible D (secondPriceDirect ι r) := by
  have := (Env.ofDists D).isProbabilityMeasure_prior
  have hreg : (secondPriceDirect ι r).IsRegular (Env.ofDists D) := by
    refine ⟨fun i z _ => ?_, fun i z _ => ?_⟩
    · refine Integrable.of_bound (C := 1)
        ((measurable_winProb r i).comp measurable_update_left).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => ?_)
      change ‖winProb r _ i‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (winProb_nonneg _ _ _)]
      exact winProb_le_one _ _ _
    · refine Integrable.of_bound (C := |z|)
        ((measurable_secondPriceDirect_M r i).comp measurable_update_left).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => ?_)
      have h := secondPriceDirect_M_mem hr (Function.update y i z) i
      rw [Function.update_self] at h
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]
      refine h.2.trans ((le_abs_self _).trans ?_)
      rw [abs_mul, abs_of_nonneg (winProb_nonneg _ _ _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (winProb_le_one _ _ _)
  refine ⟨hreg, fun i => (measurable_winProb r i).aestronglyMeasurable,
    fun x _ => winProb_mem_saleAlloc r x, fun i x hx z hz => ?_, fun i x hx => ?_⟩
  · exact integral_mono_ae (((hreg.allocInt i z hz).mul_const x).sub (hreg.payInt i z hz))
      (((hreg.allocInt i x hx).mul_const x).sub (hreg.payInt i x hx))
      (Filter.Eventually.of_forall fun y => secondPriceDirect_dominant hr y i x z)
  · refine integral_nonneg fun y => sub_nonneg.2 ?_
    have h := (secondPriceDirect_M_mem hr (Function.update y i x) i).2
    rwa [Function.update_self] at h

/-- The expected revenue of the direct mechanism is that of the auction of Chapter 2 when the
buyers bid their values. -/
theorem secondPriceDirect_revenue {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) {r : ℝ} (hr : 0 ≤ r) :
    (secondPriceDirect ι r).revenue (Env.ofDists D) =
      (secondPrice ι r).expRevenue (fun i => (D i).law) fun _ x => x := by
  refine DirectMechanism.revenue_eq_integral_sum fun i => ?_
  refine Integrable.mono' (Env.integrable_eval (E := Env.ofDists D) hD i).abs
    (measurable_secondPriceDirect_M r i).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  have h := secondPriceDirect_M_mem hr x i
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  refine h.2.trans ((le_abs_self _).trans ?_)
  rw [abs_mul, abs_of_nonneg (winProb_nonneg _ _ _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (winProb_le_one _ _ _)

/-! ### Proposition 5.4 -/

variable {D : ValueDist}

/-- **p. 70** (Krishna): in the regular symmetric case the smallest winning value is
`y_i(x_{-i}) = max {ψ⁻¹(0), max_{j ≠ i} x_j}`. -/
theorem claim_5_symmetric_threshold (hD : Integrable (fun x => x) D.law) (hR : Regular D)
    {x : ι → ℝ} (hx : ∀ i, x i ∈ posSupport D.ω) (i : ι) :
    threshold (fun _ => D) x i = max (reservePrice D) (highestRival x i) := by
  have hr := openSupport_subset_posSupport _ (reservePrice_spec D hD).1
  have hset : winSet (fun _ => D) x i =
      {z | z ∈ posSupport D.ω ∧ max (reservePrice D) (highestRival x i) ≤ z} := by
    ext z
    refine and_congr_right fun hz => ?_
    rw [virtualValue_nonneg_iff hD hR hz, max_le_iff, highestRival_le_iff_of_nonneg hz.1.le]
    exact and_congr_right fun _ => forall₂_congr fun j _ => hR.strictMonoOn.le_iff_le (hx j) hz
  have hmem : max (reservePrice D) (highestRival x i) ∈ posSupport D.ω := by
    refine ⟨hr.1.trans_le (le_max_left _ _), ?_⟩
    rcases max_choice (reservePrice D) (highestRival x i) with h | h
    · rw [h]; exact hr.2
    · rw [h]
      by_contra hlt
      push Not at hlt
      obtain ⟨t, ht1, ht2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
      have ht0 : 0 ≤ t := EReal.coe_nonneg.1 (D.ω_pos.le.trans ht1.le)
      refine absurd ((highestRival_le_iff_of_nonneg ht0).2 fun j _ => ?_)
        (not_le.2 (EReal.coe_lt_coe_iff.1 ht2))
      exact EReal.coe_le_coe_iff.1 ((hx j).2.trans ht1.le)
  have hleast : IsLeast (winSet (fun _ => D) x i) (max (reservePrice D) (highestRival x i)) := by
    rw [hset]; exact ⟨⟨hmem, le_rfl⟩, fun z hz => hz.2⟩
  exact hleast.csInf_eq

/-- In the regular symmetric case the second-price auction with the reserve price `ψ⁻¹(0)` is the
mechanism of Proposition 5.3. -/
theorem secondPriceDirect_isMyerson (hD : Integrable (fun x => x) D.law) (hR : Regular D) :
    IsMyerson (fun _ : ι => D) (secondPriceDirect ι (reservePrice D)) := by
  have hr := (reservePrice_spec D hD).1
  have hz : ∀ x : ι → ℝ, ∀ i, x i = 0 → winProb (reservePrice D) x i = 0 := fun x i h =>
    winProb_of_lt_reserve (by rw [h]; exact hr.1)
  refine ⟨⟨fun i => measurable_winProb _ i, fun x _ => winProb_mem_saleAlloc _ x,
    fun x hx i h => ?_, fun x hx h => ?_, fun x _ i h => hz x i h⟩, fun x hx i => ?_,
    fun x _ i h => ?_⟩
  · obtain ⟨h1, h2⟩ := mem_winners.1 (winProb_pos_iff.1 h)
    exact ⟨(virtualValue_nonneg_iff hD hR (hx i)).2 h1,
      fun j => (hR.strictMonoOn.le_iff_le (hx j) (hx i)).2 (h2 j)⟩
  · obtain ⟨i, hi⟩ := h
    exact sum_winProb ⟨i, (virtualValue_nonneg_iff hD hR (hx i)).1 hi.le⟩
  · rw [secondPriceDirect_M, secondPriceDirect_Q, claim_5_symmetric_threshold hD hR hx]
  · rw [secondPriceDirect_M, hz x i h, zero_mul]

/-- **Proposition 5.4** (Krishna, p. 71): in the regular symmetric case a second-price auction with
the reserve price `r* = ψ⁻¹(0)` is an optimal mechanism. Its expected revenue is
`E[max {ψ(X₁), …, ψ(X_N), 0}]`. -/
theorem proposition_5_4 (hD : Integrable (fun x => x) D.law) (hR : Regular D) :
    IsOptimal (fun _ : ι => D) (secondPriceDirect ι (reservePrice D)) ∧
      (secondPriceDirect ι (reservePrice D)).revenue (Env.ofDists fun _ => D) =
        ∫ x, maxVirtual (fun _ : ι => D) x ∂(Env.ofDists fun _ => D).prior :=
  have h := proposition_5_3 (fun _ => hD) (fun _ => hR) (secondPriceDirect_isMyerson hD hR)
  ⟨h.1, h.2.1⟩

/-- **Proposition 5.4** (Krishna, p. 71) for the auctions of Chapter 2. Bidding the value is a
symmetric equilibrium of the second-price auction with the reserve price `r* = ψ⁻¹(0)`, and no
equilibrium of any mechanism in which the buyers do not lose by participating has a higher expected
revenue. -/
theorem proposition_5_4_auction [Nontrivial ι] (hD : Integrable (fun x => x) D.law)
    (hR : Regular D) :
    (secondPrice ι (reservePrice D)).IsSymmetricEq D (fun x => x) ∧
      ∀ (B : ι → Type) (Γ : Mechanism B) (β : ∀ i, ℝ → B i),
        Γ.IsEquilibrium (Env.ofDists fun _ => D) β →
        (∀ i, ∀ x ∈ closedSupport D.ω,
          0 ≤ Γ.interimPayoff (Env.ofDists fun _ => D) β i x (β i x)) →
        (Γ.direct β).IsRegular (Env.ofDists fun _ => D) →
        (Γ.direct β).IsMeasurable (Env.ofDists fun _ => D) →
        (∀ b, Γ.alloc b ∈ saleAlloc ι) →
        (Γ.direct β).revenue (Env.ofDists fun _ => D) ≤
          (secondPrice ι (reservePrice D)).expRevenue (fun _ => D.law) fun _ x => x := by
  refine ⟨proposition_2_1_symmetricEq _ D, fun B Γ β h1 h2 h3 h4 h5 => ?_⟩
  rw [← secondPriceDirect_revenue (fun _ => hD) (reservePrice_spec D hD).1.1.le]
  exact proposition_5_3_mechanisms (fun _ => hD) (fun _ => hR) (secondPriceDirect_isMyerson hD hR)
    h1 h2 h3 h4 h5

/-- **p. 71** (Krishna): `ψ⁻¹(0)` is the optimal reserve price of Chapter 2, given by (2.12), when
the seller's own value is `0`. In the regular case it is the only one. -/
theorem optimalReserve_iff_reservePrice {N : ℕ} (hN : 2 ≤ N)
    (hD : Integrable (fun x => x) D.law) (hR : Regular D) {r : ℝ} :
    IsOptimalReserve D N 0 r ↔ r = reservePrice D := by
  have hω : ((0 : ℝ) : EReal) < D.ω := by simpa using D.ω_pos
  have key : ∀ {s}, IsOptimalReserve D N 0 s → s = reservePrice D := fun hs => by
    obtain ⟨h1, h2, -, h4⟩ := equation_2_12 hN (hasFiniteRevenue_of_mean hD hN) le_rfl hω hs
    exact reservePrice_unique hD hR ⟨h1, h2⟩ ((equation_2_12_iff D _).2 h4)
  refine ⟨key, fun h => ?_⟩
  obtain ⟨s, hs⟩ := exists_optimal_reserve hD hN le_rfl hω
  rw [h, ← key hs]
  exact hs

end Krishna.MechanismDesign
