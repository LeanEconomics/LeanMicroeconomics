/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaBiddingRings.ReserveRing

/-!
# A larger ring raises the optimal reserve price

Krishna, *Auction Theory*, §11.1.2 (pp. 164-166).

* `claim_11_exclusion`: the optimal reserve price of a seller who faces a ring is positive, for
  asymmetric bidders and every ring, and `exists_ringOptimal`: there is one. The book assumes both.
* `claim_11_dominance`: `H^I ≤ H^J` if `I ⊆ J`, with strict inequality on `(0, ω)` if `I ⊂ J`.
* `proposition_11_2`: if the values have the same support, every optimal reserve price in the face
  of the larger ring exceeds every optimal reserve price in the face of the smaller ring. The proof
  in the text only shows that the expected selling price does not fall at `r*`. The argument here is
  global: the difference of the two expected revenues is increasing in the reserve price.
* `claim_11_x`: with different supports the inequality is weak, and
  `proposition_11_2_different_supports`: it need not be strict.
* `example_11_1`: two bidders with uniform values.
-/

namespace Krishna.BiddingRings

open MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.MechanismDesign

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Finset ι} {r : ℝ}

/-! ### The distributions -/

/-- **p. 165** (Krishna): since `Z^J ≤ Z^I`, the distribution `H^I` stochastically dominates `H^J`
for `I ⊆ J`. If `t > 0` can be exceeded by the value of some member of `I` and by that of some new
member, then `H^I(t) < H^J(t)`. -/
theorem claim_11_dominance (D : ι → ValueDist) (hC : C.Nonempty) {C' : Finset ι} (h : C ⊆ C')
    {t : ℝ} (ht : 0 ≤ t) :
    ringPriceCdf D C t ≤ ringPriceCdf D C' t ∧
      (0 < t → (∃ i ∈ C, (t : EReal) < (D i).ω) → (∃ j ∈ C' \ C, (t : EReal) < (D j).ω) →
        ringPriceCdf D C t < ringPriceCdf D C' t) := by
  have := (Env.ofDists D).isProbabilityMeasure_prior
  have h0 : ∀ᵐ x ∂(Env.ofDists D).prior, ringPrice C x ≤ t → ringPrice C' x ≤ t := by
    filter_upwards [ae_open_values D] with x hx hle
    exact (ringPrice_anti hC h fun i => (hx i).1.le).trans hle
  rw [← ringPriceCdf_eq D C ht, ← ringPriceCdf_eq D C' ht]
  refine ⟨?_, fun h1 ⟨i, hi, hiω⟩ ⟨j, hj, hjω⟩ => ?_⟩
  · exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h0)
  -- the values of `i` and `j` exceed `t` and the others do not
  let s : ι → Set ℝ := fun k => if k = i ∨ k = j then Set.Ioi t else Set.Iic t
  have hs : (Env.ofDists D).prior.real (Set.univ.pi s) ≠ 0 := by
    rw [prior_real_box]
    refine Finset.prod_ne_zero_iff.2 fun k _ => ?_
    by_cases hk : k = i ∨ k = j
    · simp only [s, hk, ↓reduceIte, (D k).law_real_Ioi]
      rcases hk with rfl | rfl
      · exact ((D _).one_sub_F_pos hiω).ne'
      · exact ((D _).one_sub_F_pos hjω).ne'
    · simp only [s, hk, ↓reduceIte, ← (D k).F_eq_measureReal]
      exact ((D k).F_pos h1).ne'
  have hjC : j ∉ C := (Finset.mem_sdiff.1 hj).2
  have hjC' : j ∈ C' := (Finset.mem_sdiff.1 hj).1
  have hij : i ≠ j := fun e => hjC (e ▸ hi)
  have hsm : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi fun k => by
    by_cases hk : k = i ∨ k = j
    · simp only [s, hk, ↓reduceIte, measurableSet_Ioi]
    · simp only [s, hk, ↓reduceIte, measurableSet_Iic]
  have hmem : ∀ x ∈ Set.univ.pi s, t < x i ∧ t < x j ∧ ∀ k, k ≠ i → k ≠ j → x k ≤ t :=
    fun x hx => by
      refine ⟨?_, ?_, fun k hki hkj => ?_⟩
      · simpa [s] using hx i (Set.mem_univ i)
      · simpa [s] using hx j (Set.mem_univ j)
      · simpa [s, hki, hkj] using hx k (Set.mem_univ k)
  have hdis : Disjoint {x : ι → ℝ | ringPrice C x ≤ t} (Set.univ.pi s) := by
    rw [Set.disjoint_left]
    intro x hx hxs
    obtain ⟨h2, h3, -⟩ := hmem x hxs
    rcases (ringPrice_le_iff ht).1 hx with h4 | ⟨k, hk, h4⟩
    · exact absurd (h4 j hjC) (not_le.2 h3)
    · exact absurd (h4 i fun e => hk (e ▸ hi)) (not_le.2 h2)
  have hsub : ∀ᵐ x ∂(Env.ofDists D).prior,
      x ∈ {x : ι → ℝ | ringPrice C x ≤ t} ∪ Set.univ.pi s → x ∈ {x | ringPrice C' x ≤ t} := by
    filter_upwards [h0] with x hx hxu
    rcases hxu with h2 | h2
    · exact hx h2
    · refine (ringPrice_le_iff ht).2 (Or.inl fun k hk => (hmem x h2).2.2 k ?_ ?_)
      · exact fun e => hk (e ▸ h hi)
      · exact fun e => hk (e ▸ hjC')
  have h5 := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  have h6 : (Env.ofDists D).prior.real ({x : ι → ℝ | ringPrice C x ≤ t} ∪ Set.univ.pi s) =
      (Env.ofDists D).prior.real {x | ringPrice C x ≤ t} +
        (Env.ofDists D).prior.real (Set.univ.pi s) := measureReal_union hdis hsm
  have h7 : 0 < (Env.ofDists D).prior.real (Set.univ.pi s) :=
    lt_of_le_of_ne measureReal_nonneg hs.symm
  change (Env.ofDists D).prior.real _ ≤ (Env.ofDists D).prior.real _ at h5
  linarith

/-- The change of the distribution when the bidder `i` joins the ring `I`, so that `J = I ∪ {i}`:
`H^J - H^I = (1 - F_i) (∏_{j ∉ J} F_j) (1 - ∏_{k ∈ I} F_k)`. -/
theorem ringPriceCdf_insert (D : ι → ValueDist) {i : ι} (hi : i ∉ C) (t : ℝ) :
    ringPriceCdf D (insert i C) t - ringPriceCdf D C t =
      (1 - (D i).F t) * (∏ j ∈ Finset.univ \ insert i C, (D j).F t) *
        (1 - ∏ k ∈ C, (D k).F t) := by
  have h1 : Finset.univ \ C = insert i (Finset.univ \ insert i C) := by
    ext k; by_cases hk : k = i <;> simp [hk, hi]
  have h2 : i ∉ Finset.univ \ insert i C := by simp
  have h3 : ∏ k ∈ Finset.univ.erase i, (D k).F t =
      (∏ j ∈ Finset.univ \ insert i C, (D j).F t) * ∏ k ∈ C, (D k).F t := by
    have h4 : C ⊆ Finset.univ.erase i := fun k hk =>
      Finset.mem_erase.2 ⟨fun e => hi (e ▸ hk), Finset.mem_univ k⟩
    rw [← Finset.prod_sdiff h4]
    congr 1
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext k; simp
  simp only [ringPriceCdf]
  rw [h1, Finset.prod_insert h2, Finset.sum_insert h2, h3]
  ring

/-! ### The seller's problem -/

/-- With a larger ring the seller loses less from collusion when the reserve price is higher: the
difference of the expected revenues with `J` and with `I` is the integral of `H^J - H^I`. -/
theorem ringRevenue_diff [Nontrivial ι] {C' : Finset ι} (hC : C.Nonempty) (hC' : C'.Nonempty)
    {D : ι → ValueDist} (hD : ∀ i, Integrable (fun x => x) (D i).law) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) :
    (ringRevenue D C' t - ringRevenue D C t) - (ringRevenue D C' s - ringRevenue D C s) =
      ∫ u in s..t, (ringPriceCdf D C' u - ringPriceCdf D C u) := by
  have h1 := ringRevenue_eq hC hs hD
  have h2 := ringRevenue_eq hC (hs.trans hst) hD
  have h3 := ringRevenue_eq hC' hs hD
  have h4 := ringRevenue_eq hC' (hs.trans hst) hD
  have h5 := intervalIntegral.integral_Ioi_sub_Ioi
    (h1.2.mono_set (Set.Ioi_subset_Ioi hs)) hst
  have h6 := intervalIntegral.integral_Ioi_sub_Ioi
    (h3.2.mono_set (Set.Ioi_subset_Ioi hs)) hst
  have hc : ∀ C, Continuous fun u => 1 - ringPriceCdf D C u := fun C =>
    continuous_const.sub (ringPriceCdf_continuous D C)
  have h7 := intervalIntegral.integral_sub ((hc C).intervalIntegrable (μ := volume) s t)
    ((hc C').intervalIntegrable (μ := volume) s t)
  have h8 : ∫ u in s..t, (ringPriceCdf D C' u - ringPriceCdf D C u) =
      ∫ u in s..t, ((1 - ringPriceCdf D C u) - (1 - ringPriceCdf D C' u)) :=
    intervalIntegral.integral_congr fun u _ => by ring
  rw [h8, h7, ← h5, ← h6, h1.1, h2.1, h3.1, h4.1]
  ring

/-- The change of the expected revenue when the seller introduces the reserve price `r`:
`∫_0^r H^I - r G(r)`. -/
theorem ringRevenue_sub_zero [Nontrivial ι] (hC : C.Nonempty) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) (hr : 0 ≤ r) :
    ringRevenue D C r - ringRevenue D C 0 =
      (∫ t in (0 : ℝ)..r, ringPriceCdf D C t) - r * topCdf D r := by
  have h1 := ringRevenue_eq hC le_rfl hD
  have h2 := ringRevenue_eq hC hr hD
  have h3 := intervalIntegral.integral_Ioi_sub_Ioi h1.2 hr
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((ringPriceCdf_continuous D C).intervalIntegrable _ _), intervalIntegral.integral_const,
    smul_eq_mul, mul_one, sub_zero] at h3
  rw [h1.1, h2.1]
  linarith

theorem ringRevenue_continuousOn [Nontrivial ι] (hC : C.Nonempty) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) :
    ContinuousOn (ringRevenue D C) (Set.Ici 0) := by
  have h1 : Continuous fun r => ringRevenue D C 0 +
      ((∫ t in (0 : ℝ)..r, ringPriceCdf D C t) - r * topCdf D r) :=
    continuous_const.add ((intervalIntegral.continuous_primitive
      (fun a b => (ringPriceCdf_continuous D C).intervalIntegrable a b) 0).sub
        (continuous_id.mul (topCdf_continuous D)))
  refine h1.continuousOn.congr fun r hr => ?_
  linarith [ringRevenue_sub_zero hC hD hr]

/-- If the object is sold, it is sold at a price of at least `r`. -/
theorem ringRevenue_ge [Nontrivial ι] (hC : C.Nonempty) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) (hr : 0 ≤ r) :
    r * (1 - topCdf D r) ≤ ringRevenue D C r := by
  rw [(ringRevenue_eq hC hr hD).1]
  have : 0 ≤ ∫ t in Set.Ioi r, (1 - ringPriceCdf D C t) :=
    setIntegral_nonneg measurableSet_Ioi fun t ht =>
      sub_nonneg.2 (ringPriceCdf_le_one D C (hr.trans (le_of_lt ht)))
  linarith

omit [DecidableEq ι] in
theorem topCdf_pos (D : ι → ValueDist) (hr : 0 < r) : 0 < topCdf D r :=
  Finset.prod_pos fun i _ => (D i).F_pos hr

omit [DecidableEq ι] in
theorem topCdf_lt_one (D : ι → ValueDist) {i : ι} (hi : (r : EReal) < (D i).ω) :
    topCdf D r < 1 := by
  classical
  rw [topCdf, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact (mul_le_of_le_one_right ((D i).F_nonneg r) (Finset.prod_le_one₀
    (fun k _ => (D k).F_nonneg r) fun k _ => (D k).F_le_one r)).trans_lt ((D i).F_lt_one hi)

/-- `H^I ≥ G^{(N-1)/N}`: a second-highest value below `t` is much more likely than a highest value
below `t` if `t` is small. -/
theorem topCdf_rpow_le (D : ι → ValueDist) (hC : C.Nonempty) {t : ℝ} (ht : 0 ≤ t) :
    topCdf D t ^ (1 - 1 / (Fintype.card ι : ℝ)) ≤ ringPriceCdf D C t := by
  have := (Env.ofDists D).isProbabilityMeasure_prior
  obtain ⟨k₀, -⟩ := hC
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun k => (D k).F t)
    ⟨k₀, Finset.mem_univ k₀⟩
  set Q := ∏ k ∈ Finset.univ.erase i, (D k).F t with hQ
  have hN : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨k₀⟩
  have hQ0 : 0 ≤ Q := Finset.prod_nonneg fun k _ => (D k).F_nonneg t
  have h1 : Q ≤ ringPriceCdf D C t := by
    have h2 : Q = (Env.ofDists D).prior.real
        (Set.univ.pi fun k => if k = i then Set.univ else Set.Iic t) := by
      rw [prior_real_box, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hQ]
      have := (D i).isProbabilityMeasure_law
      simp only [↓reduceIte, probReal_univ, one_mul]
      refine Finset.prod_congr rfl fun k hk => ?_
      simp only [(Finset.mem_erase.1 hk).1, ↓reduceIte, (D k).F_eq_measureReal]
    rw [h2, ← ringPriceCdf_eq D C ht]
    refine measureReal_mono fun x hx => (ringPrice_le_iff ht).2 ?_
    have h3 : ∀ k, k ≠ i → x k ≤ t := fun k hk => by
      simpa [hk] using hx k (Set.mem_univ k)
    by_cases hiC : i ∈ C
    · exact Or.inl fun j hj => h3 j fun e => hj (e ▸ hiC)
    · exact Or.inr ⟨i, hiC, h3⟩
  refine le_trans ?_ h1
  have h2 : (D i).F t ^ (Fintype.card ι - 1) ≤ Q := by
    have h3 : ∏ _k ∈ Finset.univ.erase i, (D i).F t ≤ Q :=
      Finset.prod_le_prod₀ (fun _ _ => (D i).F_nonneg t) fun k _ => hi k (Finset.mem_univ k)
    rwa [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at h3
  have hG : topCdf D t = (D i).F t * Q := by
    rw [topCdf, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hN0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  have h4 : topCdf D t ^ (Fintype.card ι - 1) ≤ Q ^ Fintype.card ι := by
    rw [hG, mul_pow]
    calc (D i).F t ^ (Fintype.card ι - 1) * Q ^ (Fintype.card ι - 1)
        ≤ Q * Q ^ (Fintype.card ι - 1) := mul_le_mul_of_nonneg_right h2 (pow_nonneg hQ0 _)
      _ = Q ^ Fintype.card ι := by rw [← pow_succ', Nat.sub_add_cancel hN]
  have h5 : (1 - 1 / (Fintype.card ι : ℝ)) =
      ((Fintype.card ι - 1 : ℕ) : ℝ) * (Fintype.card ι : ℝ)⁻¹ := by
    rw [Nat.cast_sub hN]; field_simp; simp
  rw [h5, Real.rpow_mul (topCdf_nonneg D t), Real.rpow_natCast]
  calc (topCdf D t ^ (Fintype.card ι - 1)) ^ (Fintype.card ι : ℝ)⁻¹
      ≤ (Q ^ Fintype.card ι) ^ (Fintype.card ι : ℝ)⁻¹ :=
        Real.rpow_le_rpow (pow_nonneg (topCdf_nonneg D t) _) h4 (inv_nonneg.2 hN0.le)
    _ = Q := Real.pow_rpow_inv_natCast hQ0 (by omega)

/-- The exclusion principle with a ring and asymmetric bidders: some positive reserve price yields
the seller more than no reserve price. No assumption on the hazard rates is needed. So the optimal
reserve price is positive, which the text assumes before (11.4). -/
theorem claim_11_exclusion [Nontrivial ι] (hC : C.Nonempty) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) :
    ∃ r, 0 < r ∧ ringRevenue D C 0 < ringRevenue D C r := by
  by_contra hcon
  push Not at hcon
  set p : ℝ := 1 - 1 / (Fintype.card ι : ℝ) with hp
  have hN : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.one_lt_card (α := ι)
  have hq : 0 < 1 / (Fintype.card ι : ℝ) := by positivity
  have hq1 : 1 / (Fintype.card ι : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hN
  have hp0 : 0 < p := by rw [hp]; linarith
  have hp1 : 0 < 1 - p := by rw [hp]; linarith
  have hc : Continuous fun t => topCdf D t ^ p :=
    (topCdf_continuous D).rpow_const fun _ => Or.inr hp0.le
  set J : ℝ → ℝ := fun r => ∫ t in (0 : ℝ)..r, topCdf D t ^ p with hJ
  -- without a gain, `∫_0^r G^p ≤ r G(r)`
  have h1 : ∀ r, 0 < r → J r ≤ r * topCdf D r := fun r hr => by
    have h2 := ringRevenue_sub_zero hC hD hr.le
    have h3 := hcon r hr
    have h4 : J r ≤ ∫ t in (0 : ℝ)..r, ringPriceCdf D C t :=
      intervalIntegral.integral_mono_on hr.le (hc.intervalIntegrable _ _)
        ((ringPriceCdf_continuous D C).intervalIntegrable _ _) fun t ht =>
          topCdf_rpow_le D hC ht.1
    linarith
  have hJpos : ∀ r, 0 < r → 0 < J r := fun r hr =>
    intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable _ _)
      (fun t ht => Real.rpow_pos_of_pos (topCdf_pos D ht.1) _) hr
  have hJ0 : J 0 = 0 := intervalIntegral.integral_same
  have hJd : ∀ r, HasDerivAt J (topCdf D r ^ p) r := fun r =>
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hJc : Continuous J := continuous_iff_continuousAt.2 fun r => (hJd r).continuousAt
  -- `J^{1-p} - r^{1-p}` is nondecreasing
  have hmono : MonotoneOn (fun r => J r ^ (1 - p) - r ^ (1 - p)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ((hJc.rpow_const fun _ => Or.inr hp1.le).sub
      (continuous_id.rpow_const fun _ => Or.inr hp1.le)).continuousOn ?_ ?_
    · rw [interior_Ici]
      exact fun r hr => (((hJd r).rpow_const (Or.inl (hJpos r hr).ne')).sub
        ((hasDerivAt_id r).rpow_const
          (Or.inl (ne_of_gt hr)))).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro r hr
      have hr' : 0 < r := hr
      have h2 := ((hJd r).rpow_const (p := 1 - p) (Or.inl (hJpos r hr).ne')).sub
        ((hasDerivAt_id r).rpow_const (p := 1 - p) (Or.inl hr'.ne'))
      have h3 : deriv (fun r => J r ^ (1 - p) - r ^ (1 - p)) r = _ := h2.deriv
      rw [h3]
      have h4 : 1 - p - 1 = -p := by ring
      simp only [id_eq, h4, one_mul]
      have h5 : r ^ (-p) ≤ topCdf D r ^ p * J r ^ (-p) := by
        rw [Real.rpow_neg hr'.le, Real.rpow_neg (hJpos r hr).le, ← div_eq_mul_inv,
          ← Real.div_rpow (topCdf_nonneg D r) (hJpos r hr).le, ← Real.inv_rpow hr'.le]
        refine Real.rpow_le_rpow (inv_nonneg.2 hr'.le) ?_ hp0.le
        rw [inv_eq_one_div, div_le_div_iff₀ hr' (hJpos r hr)]
        linarith [h1 r hr]
      have h6 := mul_le_mul_of_nonneg_left h5 hp1.le
      nlinarith [h6]
  -- hence `J r ≥ r`, which is impossible where `G < 1`
  obtain ⟨i⟩ : Nonempty ι := inferInstance
  obtain ⟨r, hr0, hrω⟩ := openSupport_nonempty (D i).ω_pos
  have h2 := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (le_of_lt hr0)) (le_of_lt hr0)
  simp only [hJ0, Real.zero_rpow hp1.ne', sub_self] at h2
  have h3 : r ≤ J r := (Real.rpow_le_rpow_iff (le_of_lt hr0) (hJpos r hr0).le hp1).1 (by linarith)
  have h4 := h1 r hr0
  have h5 := topCdf_lt_one D hrω
  have hr0' : 0 < r := hr0
  nlinarith

/-- The expected revenue vanishes as the reserve price grows. -/
theorem ringRevenue_tendsto [Nontrivial ι] (hC : C.Nonempty) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) :
    Filter.Tendsto (ringRevenue D C) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun r : ℝ => ∑ i, ∫ x in Set.Ioi r, x ∂(D i).law) Filter.atTop
      (nhds 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset ι) fun i _ =>
      tendsto_integral_Ioi_zero (f := fun x => x) (μ := (D i).law)
        (Filter.tendsto_id (x := Filter.atTop))
    simpa using this
  have h2 : Filter.Tendsto (fun r : ℝ => ∫ t in Set.Ioi r, (1 - ringPriceCdf D C t)) Filter.atTop
      (nhds 0) := tendsto_integral_Ioi_zero Filter.tendsto_id
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine squeeze_zero' ?_ ?_ h3
  · filter_upwards [Filter.eventually_ge_atTop 0] with r hr
    exact (mul_nonneg hr (sub_nonneg.2 (topCdf_le_one D r))).trans (ringRevenue_ge hC hD hr)
  · filter_upwards [Filter.eventually_ge_atTop 0] with r hr
    rw [(ringRevenue_eq hC hr hD).1]
    refine add_le_add ?_ le_rfl
    have h4 : ∀ s : Finset ι, 1 - ∏ i ∈ s, (D i).F r ≤ ∑ i ∈ s, (1 - (D i).F r) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have h5 := (D a).F_le_one r
        have h6 : ∏ i ∈ s, (D i).F r ≤ 1 :=
          Finset.prod_le_one₀ (fun k _ => (D k).F_nonneg r) fun k _ => (D k).F_le_one r
        nlinarith [mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h6)]
    refine (mul_le_mul_of_nonneg_left (h4 Finset.univ) hr).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := (D i).isProbabilityMeasure_law
    have h7 : ∫ _x in Set.Ioi r, r ∂(D i).law ≤ ∫ x in Set.Ioi r, x ∂(D i).law :=
      setIntegral_mono_on (integrable_const r).integrableOn (hD i).integrableOn measurableSet_Ioi
        fun x hx => le_of_lt hx
    rwa [setIntegral_const, smul_eq_mul, (D i).law_real_Ioi, mul_comm] at h7

/-- For every ring there is an optimal reserve price if the values have finite means. -/
theorem exists_ringOptimal [Nontrivial ι] (hC : C.Nonempty) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) : ∃ r, IsRingOptimal D C r := by
  obtain ⟨s, hs, h1⟩ := claim_11_exclusion hC hD
  have h0 : 0 < ringRevenue D C s := by
    have := ringRevenue_ge hC hD le_rfl
    rw [zero_mul] at this
    linarith
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 ((ringRevenue_tendsto hC hD).eventually_lt_const h0)
  obtain ⟨r, hr, hmax⟩ := isCompact_Icc.exists_isMaxOn (s := Set.Icc 0 (max M s))
    ⟨0, le_rfl, hs.le.trans (le_max_right _ _)⟩
    ((ringRevenue_continuousOn hC hD).mono fun x hx => hx.1)
  refine ⟨r, hr.1, fun t ht => ?_⟩
  have h2 : ringRevenue D C s ≤ ringRevenue D C r := hmax ⟨hs.le, le_max_right _ _⟩
  by_cases h3 : t ≤ max M s
  · exact hmax ⟨ht, h3⟩
  · exact (hM t ((le_max_left _ _).trans (not_le.1 h3).le)).le.trans h2

/-! ### Proposition 11.2 -/

/-- **p. 165** (Krishna): the comparison of the optimal reserve prices when the supports may differ.
Let `r*` be optimal when the ring is `I` and `r**` when it is `J ⊇ I`. Then either `r* ≤ r**`, or
both are optimal in both cases. In particular `max {r*, r**}` is optimal for `J`, and `min {r*,
r**}` is optimal for `I`. -/
theorem claim_11_x [Nontrivial ι] (hC : C.Nonempty) {C' : Finset ι} (h : C ⊆ C')
    {D : ι → ValueDist} (hD : ∀ i, Integrable (fun x => x) (D i).law) {r₁ r₂ : ℝ}
    (h1 : IsRingOptimal D C r₁) (h2 : IsRingOptimal D C' r₂) (hlt : r₂ < r₁) :
    IsRingOptimal D C r₂ ∧ IsRingOptimal D C' r₁ ∧
      ∫ t in r₂..r₁, (ringPriceCdf D C' t - ringPriceCdf D C t) = 0 := by
  have h3 := ringRevenue_diff hC (hC.mono h) hD h2.1 hlt.le
  have h4 : 0 ≤ ∫ t in r₂..r₁, (ringPriceCdf D C' t - ringPriceCdf D C t) :=
    intervalIntegral.integral_nonneg hlt.le fun t ht =>
      sub_nonneg.2 (claim_11_dominance D hC h (h2.1.trans ht.1)).1
  have h5 := h1.2 r₂ h2.1
  have h6 := h2.2 r₁ h1.1
  refine ⟨⟨h2.1, fun s hs => (h1.2 s hs).trans (by linarith)⟩,
    ⟨h1.1, fun s hs => (h2.2 s hs).trans (by linarith)⟩, by linarith⟩

/-- If all values have the support `[0, ω]`, an optimal reserve price lies in `(0, ω)`. -/
theorem ringOptimal_mem [Nontrivial ι] (hC : C.Nonempty) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) {w : EReal} (hw : ∀ i, (D i).ω = w)
    (h : IsRingOptimal D C r) : r ∈ openSupport w := by
  obtain ⟨s, hs, h1⟩ := claim_11_exclusion hC hD
  have h0 : 0 ≤ ringRevenue D C 0 := by
    have := ringRevenue_ge hC hD le_rfl
    rwa [zero_mul] at this
  have h2 := h.2 s hs.le
  constructor
  · refine lt_of_le_of_ne h.1 fun e => ?_
    rw [← e] at h2
    linarith
  · by_contra hle
    have hle' : ∀ t, r ≤ t → topCdf D t = 1 := fun t ht => Finset.prod_eq_one fun i _ =>
      (D i).F_eq_one ((hw i).le.trans ((not_lt.1 hle).trans (EReal.coe_le_coe_iff.2 ht)))
    have h3 : ringRevenue D C r = 0 := by
      rw [(ringRevenue_eq hC h.1 hD).1, hle' r le_rfl, sub_self, mul_zero, zero_add]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      have h4 := topCdf_le_ringPriceCdf D C (h.1.trans (le_of_lt ht))
      have h5 := ringPriceCdf_le_one D C (h.1.trans (le_of_lt ht))
      rw [hle' t (le_of_lt ht)] at h4
      linarith
    linarith

/-- **Proposition 11.2** (Krishna, p. 165), for an arbitrary enlargement of the ring. Suppose that
the values of all bidders have the same support `[0, ω]`, `ω ≤ ∞`, and finite means; their
distributions may differ. If the ring grows from `I` to `J ⊃ I`, then every optimal reserve price
for `J` is strictly greater than every optimal reserve price for `I`. -/
theorem proposition_11_2_general [Nontrivial ι] (hC : C.Nonempty) {C' : Finset ι} (h : C ⊂ C')
    {D : ι → ValueDist} (hD : ∀ i, Integrable (fun x => x) (D i).law) {w : EReal}
    (hw : ∀ i, (D i).ω = w) {r₁ r₂ : ℝ} (h1 : IsRingOptimal D C r₁)
    (h2 : IsRingOptimal D C' r₂) : r₁ < r₂ := by
  have hC' := hC.mono h.1
  have m1 := ringOptimal_mem hC hD hw h1
  have m2 := ringOptimal_mem hC' hD hw h2
  obtain ⟨i, hi⟩ := hC
  obtain ⟨j, hj, hjC⟩ := Finset.exists_of_ssubset h
  have hpos : ∀ t ∈ openSupport w, ringPriceCdf D C t < ringPriceCdf D C' t := fun t ht =>
    (claim_11_dominance D ⟨i, hi⟩ h.1 (le_of_lt ht.1)).2 ht.1 ⟨i, hi, (hw i).symm ▸ ht.2⟩
      ⟨j, Finset.mem_sdiff.2 ⟨hj, hjC⟩, (hw j).symm ▸ ht.2⟩
  rcases lt_trichotomy r₁ r₂ with h3 | h3 | h3
  · exact h3
  · -- the first-order conditions (11.4) cannot both hold
    have hne : ∀ i, (r₁ : EReal) ≠ (D i).ω := fun i => by rw [hw i]; exact ne_of_lt m1.2
    have e1 := equation_11_4 ⟨i, hi⟩ hD h1 m1.1 hne
    have e2 := equation_11_4 hC' hD (h3 ▸ h2) m1.1 hne
    linarith [hpos r₁ m1]
  · have h4 := (claim_11_x ⟨i, hi⟩ h.1 hD h1 h2 h3).2.2
    have h5 := intervalIntegral.intervalIntegral_pos_of_pos_on
      (((ringPriceCdf_continuous D C').sub (ringPriceCdf_continuous D C)).intervalIntegrable
        (μ := volume) r₂ r₁) (fun t ht => sub_pos.2 (hpos t ⟨m2.1.trans ht.1,
          (EReal.coe_lt_coe_iff.2 ht.2).trans m1.2⟩)) h3
    exact absurd h4 h5.ne'

/-- **Proposition 11.2** (Krishna, p. 165). The addition of a bidder to a ring causes the optimal
reserve price to increase. In particular, the optimal reserve price with a ring of at least two
members is greater than the optimal reserve price with no ring. Optimal reserve prices exist, and
the inequality is strict for every selection of them. -/
theorem proposition_11_2 [Nontrivial ι] {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) {w : EReal} (hw : ∀ i, (D i).ω = w) :
    (∀ C : Finset ι, C.Nonempty → ∃ r, IsRingOptimal D C r) ∧
      (∀ (C : Finset ι) (i : ι), C.Nonempty → i ∉ C → ∀ r₁ r₂, IsRingOptimal D C r₁ →
        IsRingOptimal D (insert i C) r₂ → r₁ < r₂) ∧
      ∀ C : Finset ι, 2 ≤ C.card → ∀ r₁ r₂, IsRingOptimal D C r₂ → 0 ≤ r₁ →
        (∀ s, 0 ≤ s → (secondPriceDirect ι s).revenue (Env.ofDists D) ≤
          (secondPriceDirect ι r₁).revenue (Env.ofDists D)) → r₁ < r₂ := by
  refine ⟨fun C hC => exists_ringOptimal hC hD, fun C i hC hi r₁ r₂ h1 h2 =>
    proposition_11_2_general hC (Finset.ssubset_insert hi) hD hw h1 h2,
    fun C hC r₁ r₂ h2 h0 h1 => ?_⟩
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 hC
  refine proposition_11_2_general (C := {i}) (Finset.singleton_nonempty i)
    ((Finset.ssubset_iff_of_subset (Finset.singleton_subset_iff.2 hi)).2
      ⟨j, hj, fun h => hij (Finset.mem_singleton.1 h).symm⟩) hD hw ⟨h0, fun s hs => ?_⟩ h2
  simp only [ringRevenue, collusive_singleton]
  exact h1 s hs

/-! ### Examples -/

/-- Facing an all-inclusive ring the seller sells at the reserve price or not at all: his expected
revenue is `r (1 - G(r))`. -/
theorem ringRevenue_univ [Nontrivial ι] {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) (hr : 0 ≤ r) :
    ringRevenue D Finset.univ r = r * (1 - topCdf D r) := by
  rw [(ringRevenue_eq Finset.univ_nonempty hr hD).1]
  simp [ringPriceCdf_univ]

/-- Proposition 11.2 is stated for a common interval `[0, ω]` of values, an assumption that is
called notational on p. 157. Here it matters: with different supports the increase need not be
strict. Let bidder 1 have a value that is uniform on `[0, 1]` and bidder 2 one that is uniform on
`[0, 1/4]`. With and without a ring, `1/2` is the only optimal reserve price. -/
theorem proposition_11_2_different_supports : ∃ D : Fin 2 → ValueDist,
    (∀ r, IsRingOptimal D {0} r ↔ r = 1 / 2) ∧
      ∀ r, IsRingOptimal D (insert 1 {0}) r ↔ r = 1 / 2 := by
  let D : Fin 2 → ValueDist := ![ValueDist.uniformDist 1 one_pos,
    ValueDist.uniformDist (1 / 4) (by norm_num)]
  have hD : ∀ i, Integrable (fun x => x) (D i).law := fun i => by
    fin_cases i
    · exact ValueDist.integrable_id_of_finite _ (EReal.coe_lt_top 1)
    · exact ValueDist.integrable_id_of_finite _ (EReal.coe_lt_top (1 / 4))
  have hG : ∀ r, topCdf D r = (ValueDist.uniformDist 1 one_pos).F r *
      (ValueDist.uniformDist (1 / 4) (by norm_num)).F r := fun r => by
    simp [topCdf, Fin.prod_univ_two, D]
  have hF0 : ∀ r ∈ Set.Icc (0 : ℝ) 1, (ValueDist.uniformDist 1 one_pos).F r = r :=
    fun r hr => by rw [ValueDist.uniformDist_F one_pos hr, div_one]
  have hF1 : ∀ r, 1 / 4 ≤ r → (ValueDist.uniformDist (1 / 4) (by norm_num)).F r = 1 :=
    fun r hr => ValueDist.F_eq_one _ (EReal.coe_le_coe_iff.2 hr)
  have hGpos : ∀ r, 0 < r → 0 < topCdf D r := fun r hr => topCdf_pos D hr
  have huniv : (insert 1 {0} : Finset (Fin 2)) = Finset.univ := by decide
  -- both revenues are `r (1 - r)` for `r ≥ 1/4` and less than `1/4` for `r < 1/4`
  have key : ∀ C : Finset (Fin 2), C.Nonempty →
      (∀ t, 1 / 4 ≤ t → ringPriceCdf D C t = 1) → ∀ r, IsRingOptimal D C r ↔ r = 1 / 2 := by
    intro C hC hH
    have h1 : ∀ r, 1 / 4 ≤ r → r ≤ 1 → ringRevenue D C r = r * (1 - r) := fun r h1 h2 => by
      rw [(ringRevenue_eq hC (by linarith) hD).1, hG, hF0 r ⟨by linarith, h2⟩, hF1 r h1, mul_one,
        setIntegral_eq_zero_of_forall_eq_zero fun t ht => by
          rw [hH t (h1.trans (le_of_lt ht)), sub_self], add_zero]
    have h2 : ∀ r, 1 ≤ r → ringRevenue D C r = 0 := fun r h2 => by
      rw [(ringRevenue_eq hC (by linarith) hD).1, hG,
        ValueDist.F_eq_one _ (EReal.coe_le_coe_iff.2 h2), hF1 r (by linarith), mul_one, sub_self,
        mul_zero, zero_add]
      exact setIntegral_eq_zero_of_forall_eq_zero fun t ht => by
        rw [hH t (by have : r < t := ht; linarith), sub_self]
    have h3 : ∀ r, 0 < r → r < 1 / 4 → ringRevenue D C r < 1 / 4 := fun r h3 h4 => by
      have h5 := ringRevenue_eq hC h3.le hD
      have h6 := intervalIntegral.integral_Ioi_sub_Ioi
        (h5.2.mono_set (Set.Ioi_subset_Ioi h3.le)) h4.le
      have h7 : ∫ t in Set.Ioi (1 / 4 : ℝ), (1 - ringPriceCdf D C t) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun t ht => by rw [hH t (le_of_lt ht), sub_self]
      have h8 : ∫ t in r..(1 / 4), (1 - ringPriceCdf D C t) ≤ ∫ _t in r..(1 / 4), (1 : ℝ) :=
        intervalIntegral.integral_mono_on h4.le
          ((continuous_const.sub (ringPriceCdf_continuous D C)).intervalIntegrable _ _)
          intervalIntegrable_const fun t ht => by
            linarith [topCdf_nonneg D t, topCdf_le_ringPriceCdf D C (h3.le.trans ht.1)]
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h8
      rw [h5.1]
      nlinarith [mul_pos h3 (hGpos r h3)]
    have h4 : ringRevenue D C (1 / 2) = 1 / 4 := by
      rw [h1 _ (by norm_num) (by norm_num)]; norm_num
    have h5 : ∀ r, 0 < r → r ≠ 1 / 2 → ringRevenue D C r < 1 / 4 := fun r h5 h6 => by
      rcases lt_or_ge r (1 / 4) with h7 | h7
      · exact h3 r h5 h7
      · rcases le_or_gt r 1 with h8 | h8
        · rw [h1 r h7 h8]
          nlinarith [sq_pos_of_ne_zero (sub_ne_zero.2 h6)]
        · rw [h2 r h8.le]; norm_num
    obtain ⟨s, hs, hs0⟩ := claim_11_exclusion hC hD
    have h6 : ringRevenue D C 0 < 1 / 4 := by
      by_cases hs2 : s = 1 / 2
      · rwa [hs2, h4] at hs0
      · exact hs0.trans (h5 s hs hs2)
    have h7 : ∀ r, 0 ≤ r → r ≠ 1 / 2 → ringRevenue D C r < 1 / 4 := fun r hr hne => by
      rcases hr.eq_or_lt with e | h
      · exact e ▸ h6
      · exact h5 r h hne
    refine fun r => ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hne
      have := h.2 (1 / 2) (by norm_num)
      linarith [h7 r h.1 hne]
    · subst h
      refine ⟨by norm_num, fun s hs => ?_⟩
      rw [h4]
      by_cases hs2 : s = 1 / 2
      · rw [hs2, h4]
      · exact (h7 s hs hs2).le
  refine ⟨D, key {0} (Finset.singleton_nonempty 0) fun t ht => ?_, ?_⟩
  · have h1 : (Finset.univ \ {0} : Finset (Fin 2)) = {1} := by decide
    have h2 : (D 1).F t = 1 := hF1 t ht
    simp [ringPriceCdf, h1, h2]
  · rw [huniv]
    exact key Finset.univ Finset.univ_nonempty fun t _ => ringPriceCdf_univ D t

/-- **Example 11.1** (Krishna, pp. 165-166): two bidders with values uniform on `[0, 1]`. Without a
ring the optimal reserve price is `1/2`. If the bidders collude, the seller's expected profit is
`r Prob[max {X_1, X_2} > r] = r (1 - r²)`, and the optimal reserve price is `1/√3 > 1/2`. Both are
the only optimal ones. -/
theorem example_11_1 :
    (∀ k r, IsRingOptimal (fun _ : Fin 2 => ValueDist.uniformDist 1 one_pos) {k} r ↔
        r = 1 / 2) ∧
      (∀ r ∈ Set.Icc (0 : ℝ) 1,
        ringRevenue (fun _ : Fin 2 => ValueDist.uniformDist 1 one_pos) Finset.univ r =
          r * (1 - r ^ 2)) ∧
      (∀ r, IsRingOptimal (fun _ : Fin 2 => ValueDist.uniformDist 1 one_pos) Finset.univ r ↔
        r = 1 / √3) ∧ 1 / 2 < 1 / √3 := by
  have hD : ∀ _ : Fin 2, Integrable (fun x => x) (ValueDist.uniformDist 1 one_pos).law :=
    fun _ => ValueDist.integrable_id_of_finite _ (EReal.coe_lt_top 1)
  have h1 : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ringRevenue (fun _ : Fin 2 => ValueDist.uniformDist 1 one_pos) Finset.univ r =
        r * (1 - r ^ 2) := fun r hr => by
    rw [ringRevenue_univ hD hr.1, topCdf, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ValueDist.uniformDist_F one_pos hr, div_one]
  have h2 : ∀ r, 1 ≤ r →
      ringRevenue (fun _ : Fin 2 => ValueDist.uniformDist 1 one_pos) Finset.univ r = 0 :=
    fun r hr => by
      rw [ringRevenue_univ hD (by linarith), topCdf, Finset.prod_const,
        ValueDist.F_eq_one _ (EReal.coe_le_coe_iff.2 hr)]
      simp
  have hs : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set a := 1 / √3 with ha
  have ha0 : 0 < a := by positivity
  have ha2 : a ^ 2 = 1 / 3 := by rw [ha, div_pow, hs2]; norm_num
  have hhalf : 1 / 2 < a := by nlinarith
  have ha1 : a < 1 := by nlinarith
  have hval : ringRevenue (fun _ : Fin 2 => ValueDist.uniformDist 1 one_pos) Finset.univ a =
      2 / 3 * a := by rw [h1 a ⟨ha0.le, ha1.le⟩, ha2]; ring
  have hlt : ∀ r, 0 ≤ r → r ≠ a →
      ringRevenue (fun _ : Fin 2 => ValueDist.uniformDist 1 one_pos) Finset.univ r < 2 / 3 * a :=
    fun r hr hne => by
      rcases le_or_gt r 1 with h | h
      · rw [h1 r ⟨hr, h⟩]
        have h3 : 2 / 3 * a - r * (1 - r ^ 2) = (r - a) ^ 2 * (r + 2 * a) := by
          have h4 : a ^ 3 = a / 3 := by rw [pow_succ, ha2]; ring
          linear_combination 3 * r * ha2 - 2 * h4
        have h5 : 0 < (r - a) ^ 2 * (r + 2 * a) :=
          mul_pos (sq_pos_of_ne_zero (sub_ne_zero.2 hne)) (by linarith)
        linarith
      · rw [h2 r h.le]; linarith
  refine ⟨fun k r => ?_, h1, fun r => ⟨fun h => ?_, fun h => ?_⟩, hhalf⟩
  · have h3 := (claim_11_v k (hD 0) (by
      simpa using uniformDist_hasFiniteRevenue (N := 2) le_rfl)).2 r
    rw [h3, Fintype.card_fin, uniform_optimal_reserve le_rfl]
  · by_contra hne
    linarith [h.2 a ha0.le, hlt r h.1 hne]
  · subst h
    refine ⟨ha0.le, fun s hs => ?_⟩
    rw [hval]
    by_cases h3 : s = a
    · rw [h3, hval]
    · exact (hlt s hs h3).le

end Krishna.BiddingRings
