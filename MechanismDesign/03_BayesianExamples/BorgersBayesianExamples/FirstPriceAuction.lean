/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianExamples.StandardAuctions

/-!
# The first-price auction with symmetric buyers

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 3.2 (pp. 37-38, 41-42).

The buyers' types have the same distribution function `F` with a positive density on `[lo, hi]`;
`G(x) = F(x)^(N-1)` is the distribution function of the highest of `N - 1` types (`rivalPower`).

* `firstPriceBid D₀ N s x = x - (∫_s^x G) / G(x)` for `x > s`, and `x` for `x ≤ s`.
* `firstPrice_isEquilibrium`: it is a Bayesian Nash equilibrium of the first-price auction with
  reserve price `r`, where `s = max r lo` is the lowest type that takes part; every bid is allowed
  as a deviation.
* `firstPrice_equilibrium_isFeasible`: every equilibrium without a reserve price, also with
  asymmetric buyers, leads to a feasible auction.
* `claim_3_2_revenue_equivalence`: the equilibria of the first- and the second-price auction with
  minimum bid `0` give the same interim payments and the same expected revenue.
* `claim_3_2_first_price_revenue`: with the minimum bid `ψ⁻¹(0)` the first-price auction maximises
  expected revenue; `claim_3_2_first_price_welfare`: with minimum bid `0` it maximises welfare.

The project on Krishna, Chapter 2, has the same equilibrium for values in `[0, ω]` with a continuous
density. Here the lowest type may be positive and the density need only be measurable.
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity)
open Krishna.MechanismDesign (saleAlloc ofFormat)
open Krishna.PrivateValues (Format winProb secondPrice firstPrice highestRival)

/-! ### The distribution of the highest rival type -/

theorem cdf_strictMonoOn (D₀ : TypeDensity) : StrictMonoOn D₀.cdf (Set.Icc D₀.lo D₀.hi) := by
  intro a ha b hb hab
  have h1 : D₀.cdf b - D₀.cdf a = ∫ x in a..b, D₀.dens x := by
    rw [TypeDensity.cdf, TypeDensity.cdf]
    exact intervalIntegral.integral_interval_sub_left
      D₀.integrable_dens.intervalIntegrable D₀.integrable_dens.intervalIntegrable
  have h2 : 0 < ∫ x in a..b, D₀.dens x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on D₀.integrable_dens.intervalIntegrable
      (fun x hx => D₀.dens_pos x ⟨ha.1.trans hx.1.le, hx.2.le.trans hb.2⟩) hab
  linarith

/-- `G(x) = F(x)^(N-1)`: the probability that `N - 1` rivals have types below `x`. -/
noncomputable def rivalPower (D₀ : TypeDensity) (N : ℕ) (x : ℝ) : ℝ := D₀.cdf x ^ (N - 1)

variable {D₀ : TypeDensity} {N : ℕ}

theorem rivalPower_continuous (D₀ : TypeDensity) (N : ℕ) : Continuous (rivalPower D₀ N) :=
  D₀.continuous_cdf.pow _

theorem rivalPower_nonneg (D₀ : TypeDensity) (N : ℕ) (x : ℝ) : 0 ≤ rivalPower D₀ N x :=
  pow_nonneg (MWG.MechanismDesign.mss_cdf_mem D₀ x).1 _

theorem rivalPower_pos {x : ℝ} (hx : D₀.lo < x) : 0 < rivalPower D₀ N x :=
  pow_pos (MWG.MechanismDesign.mss_cdf_pos D₀ hx) _

theorem rivalPower_hi (D₀ : TypeDensity) (N : ℕ) : rivalPower D₀ N D₀.hi = 1 := by
  rw [rivalPower, MWG.MechanismDesign.mss_cdf_of_ge D₀ le_rfl, one_pow]

theorem rivalPower_lo (hN : 2 ≤ N) : rivalPower D₀ N D₀.lo = 0 := by
  rw [rivalPower, MWG.MechanismDesign.mss_cdf_of_le D₀ le_rfl, zero_pow (by omega)]

theorem rivalPower_strictMonoOn (hN : 2 ≤ N) :
    StrictMonoOn (rivalPower D₀ N) (Set.Icc D₀.lo D₀.hi) := fun a ha _ hb hab =>
  pow_lt_pow_left₀ (cdf_strictMonoOn D₀ ha hb hab) (MWG.MechanismDesign.mss_cdf_mem D₀ a).1
    (by omega)

theorem rivalPower_intervalIntegrable (D₀ : TypeDensity) (N : ℕ) (a b : ℝ) :
    IntervalIntegrable (rivalPower D₀ N) volume a b :=
  (rivalPower_continuous D₀ N).intervalIntegrable a b

/-- `(b - a) G(a) ≤ ∫_a^b G < (b - a) G(b)` for types `a < b`. -/
theorem rivalPower_integral_bounds (hN : 2 ≤ N) {a b : ℝ} (ha : a ∈ Set.Icc D₀.lo D₀.hi)
    (hb : b ∈ Set.Icc D₀.lo D₀.hi) (hab : a < b) :
    (b - a) * rivalPower D₀ N a ≤ ∫ x in a..b, rivalPower D₀ N x ∧
      ∫ x in a..b, rivalPower D₀ N x < (b - a) * rivalPower D₀ N b := by
  have hm := rivalPower_strictMonoOn (D₀ := D₀) hN
  have hmem : ∀ x ∈ Set.Icc a b, x ∈ Set.Icc D₀.lo D₀.hi := fun x hx =>
    ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
  constructor
  · have := intervalIntegral.integral_mono_on hab.le
      (intervalIntegrable_const (c := rivalPower D₀ N a)) (rivalPower_intervalIntegrable D₀ N a b)
      fun x hx => hm.monotoneOn ha (hmem x hx) hx.1
    simpa using this
  · have := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
      (rivalPower_continuous D₀ N).continuousOn (continuousOn_const (c := rivalPower D₀ N b))
      (fun x hx => hm.monotoneOn (hmem x ⟨hx.1.le, hx.2⟩) hb hx.2)
      ⟨a, ⟨le_rfl, hab.le⟩, hm ha hb hab⟩
    simpa using this

theorem rivalPower_integral_sub (D₀ : TypeDensity) (N : ℕ) (s a b : ℝ) :
    (∫ x in s..b, rivalPower D₀ N x) - (∫ x in s..a, rivalPower D₀ N x) =
      ∫ x in a..b, rivalPower D₀ N x :=
  intervalIntegral.integral_interval_sub_left (rivalPower_intervalIntegrable D₀ N s b)
    (rivalPower_intervalIntegrable D₀ N s a)

/-- The incentive constraint behind the first-price and the all-pay auction: type `x` does not gain
by behaving like type `z`. -/
theorem rivalPower_ic (hN : 2 ≤ N) (s : ℝ) {x z : ℝ} (hx : x ∈ Set.Icc D₀.lo D₀.hi)
    (hz : z ∈ Set.Icc D₀.lo D₀.hi) :
    rivalPower D₀ N z * (x - z) + ∫ t in s..z, rivalPower D₀ N t ≤
      ∫ t in s..x, rivalPower D₀ N t := by
  rcases lt_trichotomy x z with h | h | h
  · have h1 := (rivalPower_integral_bounds hN hx hz h).2
    rw [← rivalPower_integral_sub D₀ N s] at h1
    linarith
  · rw [h]; simp
  · have h1 := (rivalPower_integral_bounds hN hz hx h).1
    rw [← rivalPower_integral_sub D₀ N s] at h1
    linarith

/-! ### The equilibrium bid -/

/-- The equilibrium bid in the first-price auction when `s` is the lowest type that takes part:
`β(x) = x - (∫_s^x G) / G(x)` for `x > s`. Types below `s` bid their value, which is less than the
reserve price. -/
noncomputable def firstPriceBid (D₀ : TypeDensity) (N : ℕ) (s x : ℝ) : ℝ :=
  if x ≤ s then x else x - (∫ t in s..x, rivalPower D₀ N t) / rivalPower D₀ N x

theorem firstPriceBid_of_le {s x : ℝ} (h : x ≤ s) : firstPriceBid D₀ N s x = x := by
  simp [firstPriceBid, h]

theorem firstPriceBid_measurable (D₀ : TypeDensity) (N : ℕ) (s : ℝ) :
    Measurable (firstPriceBid D₀ N s) := by
  refine Measurable.ite measurableSet_Iic measurable_id (measurable_id.sub (Measurable.div ?_
    (rivalPower_continuous D₀ N).measurable))
  exact (intervalIntegral.continuous_primitive (rivalPower_intervalIntegrable D₀ N) s).measurable

/-- `G(x) β(x) = x G(x) - ∫_s^x G` for `x ≥ s`. -/
theorem firstPriceBid_mul {s x : ℝ} (hs : D₀.lo ≤ s) (hx : s ≤ x) :
    rivalPower D₀ N x * firstPriceBid D₀ N s x =
      x * rivalPower D₀ N x - ∫ t in s..x, rivalPower D₀ N t := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, firstPriceBid_of_le le_rfl]; simp [mul_comm]
  · have h1 : 0 < rivalPower D₀ N x := rivalPower_pos (hs.trans_lt h)
    simp only [firstPriceBid, h.not_ge, ↓reduceIte]
    field_simp

/-- The bid lies between `s` and the value. -/
theorem firstPriceBid_mem (hN : 2 ≤ N) {s x : ℝ} (hs : s ∈ Set.Icc D₀.lo D₀.hi)
    (hx : x ∈ Set.Icc D₀.lo D₀.hi) (hsx : s ≤ x) : firstPriceBid D₀ N s x ∈ Set.Icc s x := by
  rcases hsx.eq_or_lt with h | h
  · rw [← h, firstPriceBid_of_le le_rfl]; exact ⟨le_rfl, le_rfl⟩
  · have h1 : 0 < rivalPower D₀ N x := rivalPower_pos (hs.1.trans_lt h)
    have h2 := firstPriceBid_mul (N := N) hs.1 hsx
    have h3 := rivalPower_integral_bounds hN hs hx h
    have h4 : 0 ≤ (x - s) * rivalPower D₀ N s :=
      mul_nonneg (sub_nonneg.2 hsx) (rivalPower_nonneg D₀ N s)
    constructor
    · refine le_of_mul_le_mul_left ?_ h1
      linarith [h3.2]
    · refine le_of_mul_le_mul_left ?_ h1
      linarith [h3.1]

theorem firstPriceBid_strictMono (hN : 2 ≤ N) {s a b : ℝ} (hs : s ∈ Set.Icc D₀.lo D₀.hi)
    (ha : a ∈ Set.Icc D₀.lo D₀.hi) (hb : b ∈ Set.Icc D₀.lo D₀.hi) (hsa : s ≤ a) (hab : a < b) :
    firstPriceBid D₀ N s a < firstPriceBid D₀ N s b := by
  have h1 : 0 < rivalPower D₀ N b := rivalPower_pos (ha.1.trans_lt hab)
  have h2 := firstPriceBid_mul (N := N) hs.1 hsa
  have h3 := firstPriceBid_mul (N := N) hs.1 (hsa.trans hab.le)
  have h4 := (rivalPower_integral_bounds hN ha hb hab).2
  rw [← rivalPower_integral_sub D₀ N s] at h4
  have h5 := (rivalPower_strictMonoOn (D₀ := D₀) hN).monotoneOn ha hb hab.le
  have h6 := mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 (firstPriceBid_mem hN hs ha hsa).2)
  refine lt_of_mul_lt_mul_left ?_ h1.le
  nlinarith

/-- Every bid between `s` and the highest equilibrium bid is the bid of some type. -/
theorem firstPriceBid_surj (hN : 2 ≤ N) {s b : ℝ} (hs : s ∈ Set.Icc D₀.lo D₀.hi) (hb : s ≤ b)
    (hb' : b ≤ firstPriceBid D₀ N s D₀.hi) :
    ∃ z ∈ Set.Icc D₀.lo D₀.hi, s ≤ z ∧ firstPriceBid D₀ N s z = b := by
  rcases hb.eq_or_lt with h | h
  · exact ⟨s, hs, le_rfl, by rw [firstPriceBid_of_le le_rfl, h]⟩
  have hbh : b ≤ D₀.hi := hb'.trans (firstPriceBid_mem hN hs (hi_mem D₀) hs.2).2
  have hbm : b ∈ Set.Icc D₀.lo D₀.hi := ⟨hs.1.trans hb, hbh⟩
  set φ : ℝ → ℝ := fun z => z * rivalPower D₀ N z - (∫ t in s..z, rivalPower D₀ N t) -
    b * rivalPower D₀ N z
  have hφ : ∀ z, s ≤ z → φ z = rivalPower D₀ N z * (firstPriceBid D₀ N s z - b) := fun z hz => by
    simp only [φ]; rw [mul_sub, firstPriceBid_mul hs.1 hz]; ring
  have hc : Continuous φ := ((continuous_id.mul (rivalPower_continuous D₀ N)).sub
    (intervalIntegral.continuous_primitive (rivalPower_intervalIntegrable D₀ N) s)).sub
      (continuous_const.mul (rivalPower_continuous D₀ N))
  have h1 : φ b ≤ 0 := by
    rw [hφ b hb]
    exact mul_nonpos_of_nonneg_of_nonpos (rivalPower_nonneg _ _ _)
      (sub_nonpos.2 (firstPriceBid_mem hN hs hbm hb).2)
  have h2 : 0 ≤ φ D₀.hi := by
    rw [hφ _ hs.2]
    exact mul_nonneg (rivalPower_nonneg _ _ _) (sub_nonneg.2 hb')
  obtain ⟨z, hz, h0⟩ := intermediate_value_Icc hbh hc.continuousOn ⟨h1, h2⟩
  have hsz := hb.trans hz.1
  refine ⟨z, ⟨hs.1.trans hsz, hz.2⟩, hsz, ?_⟩
  rw [hφ z hsz] at h0
  have h3 : rivalPower D₀ N z ≠ 0 := (rivalPower_pos (hs.1.trans_lt (h.trans_le hz.1))).ne'
  linarith [(mul_eq_zero.1 h0).resolve_left h3]

/-- The equilibrium bids separate the types: with reserve price `r` the types above
`s = max r lo` take part, and higher types bid more. -/
theorem firstPriceBid_separates (hN : 2 ≤ N) {r : ℝ} (hr : r ≤ D₀.hi) :
    Separates (firstPriceBid D₀ N (max r D₀.lo)) (Set.Icc D₀.lo D₀.hi) r (max r D₀.lo) := by
  have hs : max r D₀.lo ∈ Set.Icc D₀.lo D₀.hi := ⟨le_max_right _ _, max_le hr D₀.lo_lt_hi.le⟩
  refine ⟨fun x hx => ⟨fun h => ?_, fun h => ?_⟩, fun x hx y hy h h' =>
    firstPriceBid_strictMono hN hs hx hy h h'⟩
  · by_contra hc
    rw [firstPriceBid_of_le (not_le.1 hc).le] at h
    exact hc (max_le h hx.1)
  · exact (le_max_left _ _).trans (firstPriceBid_mem hN hs hx h).1

/-! ### Equilibrium -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

omit [Nontrivial ι] in
theorem rivalsCdf_eq_rivalPower (D₀ : TypeDensity) (i : ι) :
    rivalsCdf (fun _ => D₀) i = rivalPower D₀ (Fintype.card ι) :=
  funext fun z => rivalsCdf_symmetric D₀ i z

omit [Nontrivial ι] in
/-- The payoff of a bid in the first-price auction: the probability of winning times the profit. -/
theorem firstPrice_interimPayoff (D : ι → TypeDensity) (r : ℝ) (β : ι → ℝ → ℝ) (i : ι) (x b : ℝ) :
    (ofFormat (firstPrice ι r)).interimPayoff (env D) β i x b =
      (∫ y, winProb r (Function.update (fun j => β j (y j)) i b) i ∂prior D) * (x - b) := by
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change winProb r _ i * x - (firstPrice ι r).payment _ i = _
  rw [Krishna.PrivateValues.firstPrice_payment, Function.update_self]
  ring

omit [Nontrivial ι] in
theorem winChance_mem (D : ι → TypeDensity) (r : ℝ) {β : ι → ℝ → ℝ} (hβ : ∀ i, Measurable (β i))
    (i : ι) (b : ℝ) :
    ∫ y, winProb r (Function.update (fun j => β j (y j)) i b) i ∂prior D ∈ Set.Icc (0 : ℝ) 1 := by
  have := isProbabilityMeasure_prior D
  have hm : Measurable fun y : ι → ℝ => winProb r (Function.update (fun j => β j (y j)) i b) i :=
    (Krishna.PrivateValues.measurable_winProb r i).comp (((measurable_replace i).comp
      measurable_prodMk_left).comp (measurable_pi_iff.2 fun j =>
        (hβ j).comp (measurable_pi_apply j)))
  refine ⟨integral_nonneg fun y => Krishna.PrivateValues.winProb_nonneg _ _ _, ?_⟩
  have h1 : Integrable (fun y : ι → ℝ => winProb r (Function.update (fun j => β j (y j)) i b) i)
      (prior D) := Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Krishna.PrivateValues.winProb_nonneg _ _ _)]
    exact Krishna.PrivateValues.winProb_le_one _ _ _)
  have := integral_mono h1 (integrable_const 1) fun y =>
    Krishna.PrivateValues.winProb_le_one r (Function.update (fun j => β j (y j)) i b) i
  simpa using this

/-- The equilibrium payoff in the first-price auction: `∫_s^x G` for the types that take part, zero
for the others. -/
theorem firstPrice_equilibrium_payoff {r : ℝ} (hr : r ≤ D₀.hi) (i : ι) {x : ℝ}
    (hx : x ∈ Set.Icc D₀.lo D₀.hi) :
    (ofFormat (firstPrice ι r)).interimPayoff (env fun _ => D₀)
      (fun _ => firstPriceBid D₀ (Fintype.card ι) (max r D₀.lo)) i x
      (firstPriceBid D₀ (Fintype.card ι) (max r D₀.lo) x) =
      if max r D₀.lo ≤ x then ∫ t in (max r D₀.lo)..x, rivalPower D₀ (Fintype.card ι) t else 0 := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  rw [firstPrice_interimPayoff, interim_winProb (firstPriceBid_separates hN hr) i hx,
    rivalsCdf_eq_rivalPower]
  split_ifs with h
  · rw [mul_sub, firstPriceBid_mul (le_max_right _ _) h]; ring
  · rw [zero_mul]

/-- The bids `firstPriceBid` form a Bayesian Nash equilibrium of the first-price auction with
reserve price `r ≤ hi` and `N ≥ 2` symmetric buyers: no type gains by any other bid. Börgers, p. 38,
refers to Krishna's book for this equilibrium. -/
theorem firstPrice_isEquilibrium {r : ℝ} (hr : r ≤ D₀.hi) :
    (ofFormat (firstPrice ι r)).IsEquilibrium (env fun _ => D₀)
      (fun _ => firstPriceBid D₀ (Fintype.card ι) (max r D₀.lo)) := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  intro i x hx b
  rw [firstPrice_equilibrium_payoff hr i hx]
  set s := max r D₀.lo with hsdef
  have hs : s ∈ Set.Icc D₀.lo D₀.hi := ⟨le_max_right _ _, max_le hr D₀.lo_lt_hi.le⟩
  have hsep := firstPriceBid_separates (D₀ := D₀) hN hr
  rw [← hsdef] at hsep
  set β := firstPriceBid D₀ (Fintype.card ι) s with hβdef
  have hW := winChance_mem (fun _ : ι => D₀) r (β := fun _ => β)
    (fun _ => firstPriceBid_measurable D₀ _ s) i b
  rw [firstPrice_interimPayoff]
  have hU : 0 ≤ if s ≤ x then ∫ t in s..x, rivalPower D₀ (Fintype.card ι) t else 0 := by
    split_ifs with h
    · exact intervalIntegral.integral_nonneg h fun t _ => rivalPower_nonneg _ _ _
    · exact le_rfl
  rcases lt_or_ge b s with hb | hb
  · -- such a bid never wins
    have h0 : ∫ y, winProb r (Function.update (fun j => β (y j)) i b) i ∂prior (fun _ => D₀) =
        0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_isProfile (fun _ : ι => D₀)] with y hy
      rcases lt_or_ge b r with h | h
      · exact Krishna.PrivateValues.winProb_of_lt_reserve (by rwa [Function.update_self])
      · obtain ⟨j, hj⟩ := exists_ne i
        have h1 : s = D₀.lo := by
          rcases max_cases r D₀.lo with h2 | h2
          · exact absurd (hsdef.trans h2.1 ▸ hb) h.not_gt
          · exact hsdef.trans h2.1
        refine Krishna.PrivateValues.winProb_of_lt (j := j) ?_
        rw [Function.update_self, Function.update_of_ne hj]
        exact hb.trans_le (firstPriceBid_mem hN hs (hy j) (h1 ▸ (hy j).1)).1
    rw [h0, zero_mul]
    exact hU
  rcases lt_or_ge x b with hxb | hxb
  · exact (mul_nonpos_of_nonneg_of_nonpos hW.1 (by linarith)).trans hU
  have hsx := hb.trans hxb
  simp only [hsx, ↓reduceIte]
  have key : ∀ z ∈ Set.Icc D₀.lo D₀.hi, s ≤ z →
      rivalPower D₀ (Fintype.card ι) z * (x - β z) ≤
        ∫ t in s..x, rivalPower D₀ (Fintype.card ι) t := fun z hz hsz => by
    rw [mul_sub, hβdef, firstPriceBid_mul hs.1 hsz]
    linarith [rivalPower_ic (D₀ := D₀) hN s hx hz]
  rcases le_or_gt b (β D₀.hi) with hbh | hbh
  · obtain ⟨z, hz, hsz, rfl⟩ := firstPriceBid_surj hN hs hb hbh
    rw [interim_winProb hsep i hz, rivalsCdf_eq_rivalPower]
    simp only [hsz, ↓reduceIte]
    exact key z hz hsz
  · have h1 := key D₀.hi (hi_mem D₀) hs.2
    rw [rivalPower_hi, one_mul] at h1
    calc _ ≤ 1 * (x - b) := mul_le_mul_of_nonneg_right hW.2 (sub_nonneg.2 hxb)
      _ ≤ x - β D₀.hi := by linarith
      _ ≤ _ := h1

/-- The first-price auction with the equilibrium bids is a feasible auction: the direct mechanism is
incentive compatible and individually rational, and the lowest type has utility zero. -/
theorem firstPrice_isFeasible {r : ℝ} (hr : r ≤ D₀.hi) :
    IsFeasibleAuction (fun _ : ι => D₀) (auctionMechanism (firstPrice ι r)
      fun _ => firstPriceBid D₀ (Fintype.card ι) (max r D₀.lo)) ∧
    ∀ i, (auctionMechanism (firstPrice ι r)
      fun _ => firstPriceBid D₀ (Fintype.card ι) (max r D₀.lo)).U (fun _ => D₀) i D₀.lo = 0 := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hs : max r D₀.lo ∈ Set.Icc D₀.lo D₀.hi := ⟨le_max_right _ _, max_le hr D₀.lo_lt_hi.le⟩
  have hA : (auctionMechanism (firstPrice ι r)
      fun _ => firstPriceBid D₀ (Fintype.card ι) (max r D₀.lo)).IsAdmissible fun _ => D₀ := by
    refine auctionMechanism_isAdmissible (Krishna.PrivateValues.firstPrice_isMeasurable r)
      (fun _ => firstPriceBid_measurable D₀ _ _) (B := |D₀.lo| + |D₀.hi|) fun i x hx b hb => ?_
    rw [Krishna.PrivateValues.firstPrice_payment, abs_mul,
      abs_of_nonneg (Krishna.PrivateValues.winProb_nonneg _ _ _)]
    refine (mul_le_of_le_one_left (abs_nonneg _)
      (Krishna.PrivateValues.winProb_le_one _ _ _)).trans ?_
    rw [hb]
    refine MWG.MechanismDesign.re_abs_le_of_mem ?_
    rcases le_or_gt x (max r D₀.lo) with h | h
    · rwa [firstPriceBid_of_le h]
    · have := firstPriceBid_mem hN hs hx h.le
      exact ⟨hs.1.trans this.1, this.2.trans hx.2⟩
  have hU : ∀ i, ∀ x ∈ Set.Icc D₀.lo D₀.hi, (auctionMechanism (firstPrice ι r)
      fun _ => firstPriceBid D₀ (Fintype.card ι) (max r D₀.lo)).U (fun _ => D₀) i x =
      if max r D₀.lo ≤ x then ∫ t in (max r D₀.lo)..x, rivalPower D₀ (Fintype.card ι) t
      else 0 := fun i x hx => by
    rw [auctionMechanism_U hA i hx, firstPrice_equilibrium_payoff hr i hx]
  refine ⟨⟨hA, fun θ _ => winProb_mem_saleAlloc _ _,
    isIC_of_isEquilibrium hA (firstPrice_isEquilibrium hr), fun i x hx => ?_⟩, fun i => ?_⟩
  · change 0 ≤ (auctionMechanism (firstPrice ι r)
      fun _ => firstPriceBid D₀ (Fintype.card ι) (max r D₀.lo)).U (fun _ => D₀) i x
    rw [hU i x hx]
    split_ifs with h
    · exact intervalIntegral.integral_nonneg h fun t _ => rivalPower_nonneg _ _ _
    · exact le_rfl
  · rw [hU i _ (lo_mem D₀)]
    split_ifs with h
    · rw [le_antisymm h (le_max_right _ _), intervalIntegral.integral_same]
    · rfl

omit [Nontrivial ι] in
/-- Every Bayesian Nash equilibrium of the first-price auction without a reserve price leads to a
feasible auction. The buyers have nonnegative values and need not be symmetric. -/
theorem firstPrice_equilibrium_isFeasible {D : ι → TypeDensity} (h0 : ∀ i, 0 ≤ (D i).lo)
    {β : ι → ℝ → ℝ} (hβ : ∀ i, Measurable (β i))
    (h : (ofFormat (firstPrice ι 0)).IsEquilibrium (env D) β) :
    IsFeasibleAuction D (auctionMechanism (firstPrice ι 0) β) := by
  have := isProbabilityMeasure_prior D
  have := fun i => (D i).isProbabilityMeasure
  set W : ι → ℝ → ℝ := fun i b =>
    ∫ y, winProb 0 (Function.update (fun j => β j (y j)) i b) i ∂prior D
  have hW : ∀ i b, W i b ∈ Set.Icc (0 : ℝ) 1 := fun i b => winChance_mem D 0 hβ i b
  have hpos : ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, 0 ≤ W i (β i x) * (x - β i x) :=
    fun i x hx => by
      have h1 := h i x hx 0
      rw [firstPrice_interimPayoff, firstPrice_interimPayoff, sub_zero] at h1
      exact (mul_nonneg (hW i 0).1 ((h0 i).trans hx.1)).trans h1
  have hbd : ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, W i (β i x) * |β i x| ≤ (D i).hi :=
    fun i x hx => by
      have hx0 := (h0 i).trans hx.1
      rcases lt_or_ge (β i x) 0 with hb | hb
      · have h1 : W i (β i x) = 0 := integral_eq_zero_of_ae (Eventually.of_forall fun y =>
          Krishna.PrivateValues.winProb_of_lt_reserve (by rwa [Function.update_self]))
        rw [h1, zero_mul]; exact hx0.trans hx.2
      · rw [abs_of_nonneg hb]
        have h1 := hpos i x hx
        have h2 := mul_le_of_le_one_left hx0 (hW i (β i x)).2
        linarith [hx.2]
  have hmt : ∀ i, Measurable fun θ => (auctionMechanism (firstPrice ι 0) β).t θ i := fun i =>
    ((Krishna.PrivateValues.firstPrice_isMeasurable 0).payment i).comp
      (measurable_pi_iff.2 fun j => (hβ j).comp (measurable_pi_apply j))
  have hsec : ∀ i x (y : ι → ℝ),
      (auctionMechanism (firstPrice ι 0) β).t (Function.update y i x) i =
        winProb 0 (Function.update (fun j => β j (y j)) i (β i x)) i * β i x := fun i x y => by
    change (firstPrice ι 0).payment (fun j => β j (Function.update y i x j)) i = _
    rw [Krishna.MechanismDesign.Mechanism.play_update β y i x,
      Krishna.PrivateValues.firstPrice_payment, Function.update_self]
  have hint : ∀ i x, Integrable (fun y =>
      (auctionMechanism (firstPrice ι 0) β).t (Function.update y i x) i) (prior D) := fun i x => by
    refine Integrable.of_bound ((hmt i).comp ((measurable_replace i).comp
      measurable_prodMk_left)).aestronglyMeasurable |β i x| (Eventually.of_forall fun y => ?_)
    rw [hsec, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Krishna.PrivateValues.winProb_nonneg _ _ _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (Krishna.PrivateValues.winProb_le_one _ _ _)
  have hA : (auctionMechanism (firstPrice ι 0) β).IsAdmissible D := by
    refine ⟨(auctionMechanism_isSaleRule D _ hβ).admissible, hmt, fun i => ?_,
      fun i z _ => hint i z⟩
    have hp := measurePreserving_replace D i
    rw [← hp.integrable_comp (hmt i).aestronglyMeasurable]
    have hm := ((hmt i).comp hp.measurable).aestronglyMeasurable
      (μ := (D i).measure.prod (prior D))
    refine (integrable_prod_iff hm).2 ⟨Eventually.of_forall fun x => hint i x, ?_⟩
    refine Integrable.of_bound hm.norm.integral_prod_right' (D i).hi ?_
    filter_upwards [ae_type_mem (D i)] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
    refine le_trans (le_of_eq ?_) (hbd i x hx)
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change ‖(auctionMechanism (firstPrice ι 0) β).t (Function.update y i x) i‖ = _
    rw [hsec, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Krishna.PrivateValues.winProb_nonneg _ _ _)]
  refine ⟨hA, fun θ _ => winProb_mem_saleAlloc _ _, isIC_of_isEquilibrium hA h,
    DirectMechanism.isIR_iff_forall.2 fun i x hx => ?_⟩
  rw [auctionMechanism_U hA i hx, firstPrice_interimPayoff]
  exact hpos i x hx

/-- Börgers, pp. 41-42: with symmetric buyers and a strictly increasing virtual valuation, the
first-price auction with the minimum bid `ψ⁻¹(0)` maximises expected revenue. -/
theorem claim_3_2_first_price_revenue
    (hD : StrictMonoOn D₀.virtualValue (Set.Icc D₀.lo D₀.hi)) {r : ℝ}
    (hr : IsReserveType D₀ r) :
    IsRevenueOptimal (fun _ => D₀) (auctionMechanism (firstPrice ι r)
      fun _ => firstPriceBid D₀ (Fintype.card ι) r) := by
  have hm : max r D₀.lo = r := max_eq_left hr.mem.1
  have h1 := firstPrice_isFeasible (ι := ι) hr.mem.2
  have h2 := firstPriceBid_separates (N := Fintype.card ι) Fintype.one_lt_card hr.mem.2
  rw [hm] at h1 h2
  exact isRevenueOptimal_of_reserveRule hD hr h1.1
    (auctionMechanism_ae_eq (A := firstPrice ι r) h2) h1.2

/-- Börgers, p. 44, for all symmetric buyers with nonnegative values: the first-price auction with
minimum bid zero maximises expected welfare. -/
theorem claim_3_2_first_price_welfare (h0 : 0 ≤ D₀.lo) :
    IsWelfareOptimal (fun _ => D₀) (auctionMechanism (firstPrice ι 0)
      fun _ => firstPriceBid D₀ (Fintype.card ι) D₀.lo) := by
  have hm : max 0 D₀.lo = D₀.lo := max_eq_right h0
  have h1 := firstPrice_isFeasible (ι := ι) (D₀ := D₀) (r := 0) (h0.trans D₀.lo_lt_hi.le)
  have h2 := firstPriceBid_separates (D₀ := D₀) (N := Fintype.card ι) (r := 0)
    Fintype.one_lt_card (h0.trans D₀.lo_lt_hi.le)
  rw [hm] at h1 h2
  refine (proposition_3_5 (fun _ => h0) h1.1).1.2 ?_
  filter_upwards [auctionMechanism_ae_eq (ι := ι) (A := firstPrice ι 0) h2,
    ae_isProfile (fun _ : ι => D₀)] with θ h3 h4
  rw [h3]
  funext i
  simp [reserveRule, (h4 i).1]

/-- **The revenue equivalence theorem applied to auctions** (Börgers, pp. 37-38). With symmetric
buyers with nonnegative values, the first-price and the second-price auction with minimum bid `0`
have equilibria (the bids `x - (∫ G) / G(x)`, and the true values) with the same interim
probabilities of winning, the same interim expected payments, zero for the lowest type, and the same
expected revenue. -/
theorem claim_3_2_revenue_equivalence (h0 : 0 ≤ D₀.lo) :
    let K₁ := auctionMechanism (firstPrice ι 0) fun _ => firstPriceBid D₀ (Fintype.card ι) D₀.lo
    let K₂ := auctionMechanism (secondPrice ι 0) fun _ x => x
    ((ofFormat (firstPrice ι 0)).IsEquilibrium (env fun _ => D₀)
        fun _ => firstPriceBid D₀ (Fintype.card ι) D₀.lo) ∧
      ((ofFormat (secondPrice ι 0)).IsEquilibrium (env fun _ => D₀) fun _ x => x) ∧
      (∀ i, ∀ x ∈ Set.Icc D₀.lo D₀.hi,
        K₁.Q (fun _ => D₀) i x = D₀.cdf x ^ (Fintype.card ι - 1) ∧
        K₂.Q (fun _ => D₀) i x = D₀.cdf x ^ (Fintype.card ι - 1)) ∧
      (∀ i, K₁.T (fun _ => D₀) i D₀.lo = 0 ∧ K₂.T (fun _ => D₀) i D₀.lo = 0) ∧
      (∀ i, ∀ x ∈ Set.Icc D₀.lo D₀.hi, K₁.T (fun _ => D₀) i x = K₂.T (fun _ => D₀) i x) ∧
      K₁.revenue (fun _ => D₀) = K₂.revenue (fun _ => D₀) := by
  intro K₁ K₂
  have hm : max 0 D₀.lo = D₀.lo := max_eq_right h0
  have hhi : (0 : ℝ) ≤ D₀.hi := h0.trans D₀.lo_lt_hi.le
  have e1 := firstPrice_isEquilibrium (ι := ι) hhi
  have h1 := firstPrice_isFeasible (ι := ι) hhi
  have h2 := firstPriceBid_separates (D₀ := D₀) (N := Fintype.card ι) Fintype.one_lt_card hhi
  rw [hm] at e1 h1 h2
  have h3 := secondPrice_isFeasible (fun _ : ι => D₀) 0
  have h4 : Separates (fun x => x) (Set.Icc D₀.lo D₀.hi) 0 D₀.lo :=
    ⟨fun x hx => ⟨fun _ => hx.1, fun h => h0.trans h⟩, fun _ _ _ _ _ h => h⟩
  have hQ : ∀ (A : Format ι) (β : ℝ → ℝ), Separates β (Set.Icc D₀.lo D₀.hi) A.reserve D₀.lo →
      ∀ i, ∀ x ∈ Set.Icc D₀.lo D₀.hi, (auctionMechanism A fun _ => β).Q (fun _ => D₀) i x =
        D₀.cdf x ^ (Fintype.card ι - 1) := fun A β hβ i x hx => by
    rw [auctionMechanism_Q hβ i hx, ite_eq_left hx.1]
  have hQ₁ := hQ (firstPrice ι 0) _ h2
  have hQ₂ := hQ (secondPrice ι 0) _ h4
  have hT₁ : ∀ i, K₁.T (fun _ => D₀) i D₀.lo = 0 := fun i => by
    have h5 := h1.2 i
    rw [DirectMechanism.U, (Q_lowest_eq_zero (A := firstPrice ι 0) h2 i).1] at h5
    linarith
  have hT₂ : ∀ i, K₂.T (fun _ => D₀) i D₀.lo = 0 := fun i => by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [(Q_lowest_eq_zero (A := secondPrice ι 0) h4 i).2] with y hy
    change (secondPrice ι 0).payment _ i = 0
    rw [Krishna.PrivateValues.secondPrice_payment]
    exact mul_eq_zero_of_left hy _
  have hR := DirectMechanism.revenue_equivalence h1.1.ic h3.ic
    (fun i x hx => (hQ₁ i x hx).trans (hQ₂ i x hx).symm) fun i => (hT₁ i).trans (hT₂ i).symm
  exact ⟨e1, secondPrice_isEquilibrium _ 0, fun i x hx => ⟨hQ₁ i x hx, hQ₂ i x hx⟩,
    fun i => ⟨hT₁ i, hT₂ i⟩, hR.1, hR.2 h1.1.admissible h3.admissible⟩

end Borgers.BayesianExamples
