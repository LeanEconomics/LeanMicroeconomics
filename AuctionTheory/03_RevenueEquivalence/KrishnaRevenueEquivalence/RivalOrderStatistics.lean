/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.OrderStatisticsDensities
import KrishnaPrivateValues.SecondPrice

/-!
# The second-highest value of the rivals when the highest is below `x`

Krishna, *Auction Theory*, p. 31. Let `Y₁ ≥ Y₂` be the two highest of the `N - 1` values of the
rivals, `N ≥ 3`.

* `rivalSecond_law_below`: on the event `Y₁ < x`, `Y₂` has the density
  `(N-1) (F(x) - F(y)) f₁^{(N-2)}(y)` for `y < x`. Dividing by `Prob[Y₁ < x] = F(x)^{N-1}` gives the
  conditional density of the book (`claim_3_d`).
* `rivalSecond_integral`: `E[ψ(Y₂); Y₁ < x]` as an integral against that density.
* `orderStat_comp_of_strictMonoOn`: an increasing function maps order statistics to order
  statistics.
-/

namespace Krishna.RevenueEquivalence

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

variable {κ : Type*} [Fintype κ]

/-- An increasing function maps the `k`-th highest value to the `k`-th highest value. -/
theorem orderStat_comp_of_strictMonoOn {β : ℝ → ℝ} {S : Set ℝ} (hβ : MonotoneOn β S) {x : κ → ℝ}
    (hx : ∀ j, x j ∈ S) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ Fintype.card κ) :
    orderStat k (fun j => β (x j)) = β (orderStat k x) := by
  obtain ⟨e, he⟩ := exists_antitone_equiv rfl x
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [orderStat_eq_of_antitone e he ⟨m, by omega⟩,
    orderStat_eq_of_antitone (x := fun j => β (x j)) e
      (fun i j hij => hβ (hx _) (hx _) (he hij)) ⟨m, by omega⟩]

/-- An order statistic of independent draws is one of the draws, so it avoids null sets. -/
theorem orderStat_quasiMeasurePreserving (D : ValueDist) {k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ Fintype.card κ) :
    Measure.QuasiMeasurePreserving (orderStat k) (Measure.pi fun _ : κ => D.law) D.law := by
  classical
  have := D.isProbabilityMeasure_law
  refine ⟨measurable_orderStat k, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.map_apply (measurable_orderStat k) hs]
  refine measure_mono_null (t := ⋃ j, (fun x : κ → ℝ => x j) ⁻¹' s) (fun x hx => ?_)
    (measure_iUnion_null fun j => ?_)
  · obtain ⟨j, hj⟩ := exists_orderStat_eq hk hkn x
    exact Set.mem_iUnion.2 ⟨j, by rw [Set.mem_preimage, ← hj]; exact hx⟩
  · rw [(measurePreserving_eval (fun _ : κ => D.law) j).measure_preimage hs.nullMeasurableSet, h0]

/-- The density of `Y₂` on the event `Y₁ < c`, where `Y₁ ≥ Y₂` are the two highest of `n` draws:
`n (F(c) - F(z)) f₁^{(n-1)}(z)`, which is negative for `z > c`, where it has to be read as `0`. -/
noncomputable def secondBelowPDF (D : ValueDist) (n : ℕ) (c z : ℝ) : ℝ :=
  n * (D.F c - D.F z) * highestPDF D (n - 1) z

theorem measurable_secondBelowPDF (D : ValueDist) (n : ℕ) (c : ℝ) :
    Measurable (secondBelowPDF D n c) :=
  (measurable_const.mul (measurable_const.sub D.F_continuous.measurable)).mul
    (measurable_highestPDF D _)

theorem secondBelowPDF_nonneg (D : ValueDist) (n : ℕ) {c z : ℝ} (h : z ≤ c) :
    0 ≤ secondBelowPDF D n c z :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (D.F_mono h)))
    (highestPDF_nonneg D _ z)

theorem secondBelowPDF_nonpos (D : ValueDist) (n : ℕ) {c z : ℝ} (h : c ≤ z) :
    secondBelowPDF D n c z ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
    (sub_nonpos.2 (D.F_mono h))) (highestPDF_nonneg D _ z)

/-- **p. 31** (Krishna): on the event `Y₁ < c`, the second-highest of `n ≥ 2` draws has the density
`n (F(c) - F(z)) f₁^{(n-1)}(z)`, `z < c`. -/
theorem rivalSecond_law_below (D : ValueDist) {n : ℕ} (hn : Fintype.card κ = n) (h2 : 2 ≤ n)
    (c : ℝ) :
    ((Measure.pi fun _ : κ => D.law).restrict {x | orderStat 1 x < c}).map (orderStat 2) =
      volume.withDensity fun z => ENNReal.ofReal (secondBelowPDF D n c z) := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  refine Measure.ext fun s hs => ?_
  have hm1 := measurable_orderStat (ι := κ) 1
  have hm2 := measurable_orderStat (ι := κ) 2
  have hsc : MeasurableSet {x : κ → ℝ | orderStat 1 x < c} := hm1 measurableSet_Iio
  set g : ℝ × ℝ → ENNReal := (Set.Iio c ×ˢ s).indicator fun _ => 1 with hgdef
  have hg : Measurable g := measurable_const.indicator (measurableSet_Iio.prod hs)
  have hL := claim_C_c D (n := n - 1) (by omega)
  rw [Measure.map_apply hm2 hs, Measure.restrict_apply (hm2 hs), withDensity_apply _ hs]
  have h1 : (Measure.pi fun _ : κ => D.law) (orderStat 2 ⁻¹' s ∩ {x | orderStat 1 x < c}) =
      ∫⁻ x, g (orderStat 1 x, orderStat 2 x) ∂(Measure.pi fun _ : κ => D.law) := by
    rw [← lintegral_indicator_one ((hm2 hs).inter hsc)]
    refine lintegral_congr fun x => ?_
    by_cases h : orderStat 2 x ∈ s ∧ orderStat 1 x < c
    · rw [Set.indicator_of_mem (show x ∈ orderStat 2 ⁻¹' s ∩ {x | orderStat 1 x < c} from h),
        hgdef, Set.indicator_of_mem (show (orderStat 1 x, orderStat 2 x) ∈ Set.Iio c ×ˢ s from
          ⟨h.2, h.1⟩)]
      rfl
    · rw [Set.indicator_of_notMem (show x ∉ orderStat 2 ⁻¹' s ∩ {x | orderStat 1 x < c} from h),
        hgdef, Set.indicator_of_notMem (show (orderStat 1 x, orderStat 2 x) ∉ Set.Iio c ×ˢ s from
          fun h' => h ⟨h'.2, h'.1⟩)]
  rw [h1, lintegral_orderStat_one_two D.law hn h2 hg]
  -- exchange the order of integration
  set L := orderStatLaw D.law (n - 1) 1 with hLdef
  have hLp : IsProbabilityMeasure L := isProbabilityMeasure_orderStatLaw D.law (n - 1) 1
  have hk : Measurable fun p : ℝ × ℝ => ({p : ℝ × ℝ | p.2 < p.1}.indicator g) p :=
    hg.indicator (measurableSet_lt measurable_snd measurable_fst)
  have h3 : ∫⁻ y, ∫⁻ z in Set.Iio y, g (y, z) ∂L ∂D.law =
      ∫⁻ z, ∫⁻ y, ({p : ℝ × ℝ | p.2 < p.1}.indicator g) (y, z) ∂D.law ∂L := by
    rw [← lintegral_lintegral_swap (hk.aemeasurable)]
    refine lintegral_congr fun y => ?_
    rw [← lintegral_indicator measurableSet_Iio]
    refine lintegral_congr fun z => ?_
    by_cases h : z < y
    · rw [Set.indicator_of_mem (show z ∈ Set.Iio y from h),
        Set.indicator_of_mem (show (y, z) ∈ {p : ℝ × ℝ | p.2 < p.1} from h)]
    · rw [Set.indicator_of_notMem (show z ∉ Set.Iio y from h),
        Set.indicator_of_notMem (show (y, z) ∉ {p : ℝ × ℝ | p.2 < p.1} from h)]
  have h4 : ∀ z, ∫⁻ y, ({p : ℝ × ℝ | p.2 < p.1}.indicator g) (y, z) ∂D.law =
      s.indicator (fun z => ENNReal.ofReal (D.F c - D.F z)) z := by
    intro z
    by_cases hz : z ∈ s
    · rw [Set.indicator_of_mem hz]
      have : (fun y => ({p : ℝ × ℝ | p.2 < p.1}.indicator g) (y, z)) =
          (Set.Ioo z c).indicator fun _ => 1 := by
        funext y
        by_cases hy : y ∈ Set.Ioo z c
        · rw [Set.indicator_of_mem hy,
            Set.indicator_of_mem (show (y, z) ∈ {p : ℝ × ℝ | p.2 < p.1} from hy.1), hgdef,
            Set.indicator_of_mem (show (y, z) ∈ Set.Iio c ×ˢ s from ⟨hy.2, hz⟩)]
        · rw [Set.indicator_of_notMem hy]
          by_cases h1 : z < y
          · rw [Set.indicator_of_mem (show (y, z) ∈ {p : ℝ × ℝ | p.2 < p.1} from h1), hgdef,
              Set.indicator_of_notMem (show (y, z) ∉ Set.Iio c ×ˢ s from fun h => hy ⟨h1, h.1⟩)]
          · rw [Set.indicator_of_notMem (show (y, z) ∉ {p : ℝ × ℝ | p.2 < p.1} from h1)]
      rw [this, lintegral_indicator_const measurableSet_Ioo, one_mul]
      rcases le_total c z with h | h
      · rw [Set.Ioo_eq_empty (not_lt.2 h), measure_empty,
          ENNReal.ofReal_of_nonpos (sub_nonpos.2 (D.F_mono h))]
      · rw [measure_congr Ioo_ae_eq_Ioc, ← ofReal_measureReal, D.law_real_Ioc h]
    · rw [Set.indicator_of_notMem hz]
      have : (fun y => ({p : ℝ × ℝ | p.2 < p.1}.indicator g) (y, z)) = fun _ => 0 := by
        funext y
        have hy : g (y, z) = 0 := Set.indicator_of_notMem (fun h => hz h.2) _
        by_cases h1 : (y, z) ∈ {p : ℝ × ℝ | p.2 < p.1}
        · rw [Set.indicator_of_mem h1, hy]
        · rw [Set.indicator_of_notMem h1]
      rw [this, lintegral_zero]
  have hF : Measurable fun z => ENNReal.ofReal (D.F c - D.F z) :=
    (measurable_const.sub D.F_continuous.measurable).ennreal_ofReal
  rw [h3, lintegral_congr h4, lintegral_indicator hs, hL,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_highestPDF D _).ennreal_ofReal hF hs,
    ← lintegral_const_mul _ ((measurable_highestPDF D _).ennreal_ofReal.mul hF)]
  refine lintegral_congr fun z => ?_
  rw [Pi.mul_apply, secondBelowPDF, ENNReal.ofReal_mul' (highestPDF_nonneg D _ z),
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  ring

/-- `E[ψ(Y₂); Y₁ < c] = ∫₀ᶜ ψ(z) n (F(c) - F(z)) f₁^{(n-1)}(z) dz` for `c ≥ 0`. -/
theorem rivalSecond_integral (D : ValueDist) {n : ℕ} (hn : Fintype.card κ = n) (h2 : 2 ≤ n)
    {ψ : ℝ → ℝ} (hψ : AEMeasurable ψ D.law) {c : ℝ} (hc : 0 ≤ c) :
    ∫ x in {x : κ → ℝ | orderStat 1 x < c}, ψ (orderStat 2 x) ∂(Measure.pi fun _ => D.law) =
      ∫ z in (0 : ℝ)..c, ψ z * secondBelowPDF D n c z := by
  have hlaw := rivalSecond_law_below D hn h2 c
  have hzero : ∀ z, z ≤ 0 → highestPDF D (n - 1) z = 0 ∨ z = 0 := fun z hz => by
    rcases hz.lt_or_eq with h | h
    · exact Or.inl (by rw [highestPDF, D.f_zero z (Or.inl h), mul_zero])
    · exact Or.inr h
  have hac : (volume.withDensity fun z => ENNReal.ofReal (secondBelowPDF D n c z)) ≪ D.law := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    rw [withDensity_apply _ hs, setLIntegral_eq_zero_iff hs
      (measurable_secondBelowPDF D n c).ennreal_ofReal]
    rw [ValueDist.law, withDensity_apply _ hs, setLIntegral_eq_zero_iff hs
      (orderStat_measurable_f D).ennreal_ofReal] at h0
    filter_upwards [h0] with z hz hzs
    have := hz hzs
    have hf : D.f z = 0 := le_antisymm (ENNReal.ofReal_eq_zero.1 this) (D.f_nonneg z)
    rw [secondBelowPDF, highestPDF, hf, mul_zero, mul_zero, ENNReal.ofReal_zero]
  have hψ' : AEStronglyMeasurable ψ
      (((Measure.pi fun _ : κ => D.law).restrict {x | orderStat 1 x < c}).map (orderStat 2)) := by
    rw [hlaw]; exact (hψ.mono_ac hac).aestronglyMeasurable
  rw [← integral_map (measurable_orderStat 2).aemeasurable hψ', hlaw,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_secondBelowPDF D n c).ennreal_ofReal (by simp),
    intervalIntegral.integral_of_le hc, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae ?_
  have hne : ∀ᵐ z : ℝ, z ≠ 0 := by simp [ae_iff]
  filter_upwards [hne] with z hz0
  by_cases hz : z ∈ Set.Ioc 0 c
  · rw [Set.indicator_of_mem hz, ENNReal.toReal_ofReal (secondBelowPDF_nonneg D n hz.2),
      smul_eq_mul, mul_comm]
  · rw [Set.indicator_of_notMem hz]
    have : ENNReal.ofReal (secondBelowPDF D n c z) = 0 := by
      rcases le_or_gt z 0 with h | h
      · rcases hzero z h with h' | h'
        · rw [secondBelowPDF, h', mul_zero, ENNReal.ofReal_zero]
        · exact absurd h' hz0
      · exact ENNReal.ofReal_of_nonpos (secondBelowPDF_nonpos D n
          (not_le.1 fun h' => hz ⟨h, h'⟩).le)
    rw [this, ENNReal.toReal_zero, zero_smul]

/-- **p. 31** (Krishna): the density of `Y₂` conditional on the event `Y₁ < x`,

`f₂^{(N-1)}(y | Y₁ < x) = (1 / F₁^{(N-1)}(x)) (N-1) (F(x) - F(y)) f₁^{(N-2)}(y)`,

where `Y₁` and `Y₂` are the two highest of `N - 1 ≥ 2` independent draws. The conditional law is
the prior conditioned on the event; the density is `0` for `y > x`. -/
theorem claim_3_d (D : ValueDist) {N : ℕ} (hN : 3 ≤ N) {x : ℝ} (hx : 0 < x) :
    (ProbabilityTheory.cond (Measure.pi fun _ : Fin (N - 1) => D.law)
        {y | orderStat 1 y < x}).map (orderStat 2) =
      volume.withDensity fun y => ENNReal.ofReal (1 / D.F x ^ (N - 1) *
        (((N - 1 : ℕ) : ℝ) * (D.F x - D.F y) * highestPDF D (N - 2) y)) := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have hne : Nonempty (Fin (N - 1)) := ⟨⟨0, by omega⟩⟩
  have hF := D.F_pos hx
  have hP : (Measure.pi fun _ : Fin (N - 1) => D.law) {y | orderStat 1 y < x} =
      ENNReal.ofReal (D.F x ^ (N - 1)) := by
    have h1 := orderStatLaw_one_Iio D.law (m := N - 1) (by omega) x
    rw [orderStatLaw, Measure.map_apply (measurable_orderStat 1) measurableSet_Iio, D.law_Iic,
      ← ENNReal.ofReal_pow (D.F_nonneg x)] at h1
    exact h1
  rw [ProbabilityTheory.cond, Measure.map_smul,
    rivalSecond_law_below D (Fintype.card_fin (N - 1)) (by omega) x, hP,
    ← withDensity_smul _ (measurable_secondBelowPDF D _ x).ennreal_ofReal]
  swap
  · exact (measurable_orderStat 2).aemeasurable
  congr 1
  funext y
  have h2 : N - 1 - 1 = N - 2 := by omega
  rw [Pi.smul_apply, smul_eq_mul, secondBelowPDF, h2,
    ENNReal.ofReal_mul (one_div_pos.2 (pow_pos hF _)).le, one_div,
    ENNReal.ofReal_inv_of_pos (pow_pos hF _)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The values of the rivals of bidder `i` are independent draws from `D`. -/
theorem map_rivals (D : ValueDist) (i : ι) :
    (Measure.pi fun _ : ι => D.law).map (fun y => fun j : {j // j ≠ i} => y j) =
      Measure.pi fun _ : {j // j ≠ i} => D.law := by
  have := D.isProbabilityMeasure_law
  have h1 := (measurePreserving_own_others (fun _ : ι => D.law) i).map_eq
  have h2 : Measurable fun y : ι → ℝ => (y i, fun j : {j // j ≠ i} => y j) :=
    (measurePreserving_own_others (fun _ : ι => D.law) i).measurable
  have := congrArg (Measure.map Prod.snd) h1
  rwa [Measure.map_map measurable_snd h2, Measure.map_snd_prod, measure_univ, one_smul] at this

/-- The second-highest rival value, or bid: the second-highest among the bidders other than `i`. -/
noncomputable def secondRival (b : ι → ℝ) (i : ι) : ℝ :=
  orderStat 2 fun j : {j // j ≠ i} => b j

/-- The second-highest rival bid does not depend on one's own bid. -/
theorem secondRival_update (b : ι → ℝ) (i : ι) (a : ℝ) :
    secondRival (Function.update b i a) i = secondRival b i := by
  unfold secondRival
  congr 1
  funext j
  exact Function.update_of_ne j.2 a b

theorem measurable_secondRival (i : ι) : Measurable fun b : ι → ℝ => secondRival b i :=
  (measurable_orderStat 2).comp (measurable_pi_iff.2 fun j => measurable_pi_apply j.1)

/-- With at least three bidders, the second-highest rival bid is at most the highest. -/
theorem secondRival_le (h3 : 3 ≤ Fintype.card ι) (b : ι → ℝ) (i : ι) :
    secondRival b i ≤ highestRival b i :=
  orderStat_anti le_rfl (by norm_num) (by simp; omega) _

/-- `E[ψ(Y₂); Y₁ < c]` for the rivals of bidder `i`. -/
theorem secondRival_integral (D : ValueDist) (h3 : 3 ≤ Fintype.card ι) (i : ι) {ψ : ℝ → ℝ}
    (hψ : AEMeasurable ψ D.law) {c : ℝ} (hc : 0 ≤ c) :
    ∫ y, (Set.Iio c).indicator (fun _ => ψ (secondRival y i)) (highestRival y i)
        ∂(Measure.pi fun _ : ι => D.law) =
      ∫ z in (0 : ℝ)..c, ψ z * secondBelowPDF D (Fintype.card ι - 1) c z := by
  have := D.isProbabilityMeasure_law
  have hcard : Fintype.card {j // j ≠ i} = Fintype.card ι - 1 := by simp
  have hs : MeasurableSet {x : {j // j ≠ i} → ℝ | orderStat 1 x < c} :=
    measurable_orderStat 1 measurableSet_Iio
  have hm : AEStronglyMeasurable ({x : {j // j ≠ i} → ℝ | orderStat 1 x < c}.indicator
      fun x => ψ (orderStat 2 x)) (Measure.pi fun _ => D.law) :=
    ((hψ.comp_quasiMeasurePreserving (orderStat_quasiMeasurePreserving D (by norm_num)
      (by omega))).indicator hs).aestronglyMeasurable
  have hr : Measurable fun y : ι → ℝ => fun j : {j // j ≠ i} => y j :=
    measurable_pi_iff.2 fun j => measurable_pi_apply j.1
  rw [← rivalSecond_integral D hcard (by omega) hψ hc, ← integral_indicator hs, ← map_rivals D i,
    integral_map hr.aemeasurable (by rw [map_rivals D i]; exact hm)]
  rfl

end Krishna.RevenueEquivalence
