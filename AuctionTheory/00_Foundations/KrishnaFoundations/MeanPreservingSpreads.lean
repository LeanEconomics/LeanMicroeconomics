/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import MWGChoiceUnderUncertainty.Strassen
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Mean-preserving spreads of distributions with unbounded support

Preparation for Krishna, *Auction Theory*, p. 279. MWG's Proposition 6.D.2 (`MWG.Strassen`)
gives the equivalence of second-order dominance, mean-preserving spreads and the integral
condition for distributions with a bounded support. Krishna allows `ω = ∞`, so the existence of
the spread is extended here to all distributions on `(0, ∞)` with a finite mean
(`meanPreservingSpread_of_min`).

Proof. Collapse the mass above `n` to its conditional mean. For the dominating distribution this
is done at `n`, for the dominated one at a point beyond everything the first truncation charges;
the truncated pair still satisfies the integral condition, so MWG's theorem provides a martingale
coupling. The couplings are tight by Markov's inequality, since all the means agree, and a
cluster point has the right marginals. The martingale identity passes to the limit because
`E[Y - min(Y, c)]` is bounded uniformly along the sequence by a quantity that vanishes as
`c → ∞`. Disintegration of the limit gives the kernel.
-/

namespace Krishna.Foundations

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BoundedContinuousFunction NNReal

/-- A concave function on a set of real numbers has a supergradient at every point with
points of the set on both sides. -/
theorem spread_supergradient {U : ℝ → ℝ} {S : Set ℝ} (hU : ConcaveOn ℝ S U) {x a b : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hax : a < x) (hxb : x < b) :
    ∃ s : ℝ, ∀ y ∈ S, U y ≤ U x + s * (y - x) := by
  set A := {r : ℝ | ∃ y ∈ S, x < y ∧ r = (U y - U x) / (y - x)} with hA
  have hadj : ∀ z ∈ S, z < x → ∀ r ∈ A, r ≤ (U x - U z) / (x - z) := by
    rintro z hz hzx r ⟨y, hy, hxy, rfl⟩
    exact hU.slope_anti_adjacent hz hy hzx hxy
  have hbdd : BddAbove A := ⟨_, hadj a ha hax⟩
  have hne : A.Nonempty := ⟨_, b, hb, hxb, rfl⟩
  refine ⟨sSup A, fun y hy => ?_⟩
  rcases lt_trichotomy y x with h | h | h
  · have h1 := csSup_le hne (hadj y hy h)
    rw [le_div_iff₀ (sub_pos.mpr h)] at h1
    linarith
  · rw [h]; simp
  · have h1 : (U y - U x) / (y - x) ≤ sSup A := le_csSup hbdd ⟨y, hy, h, rfl⟩
    rw [div_le_iff₀ (sub_pos.mpr h)] at h1
    linarith

/-! ## From a martingale coupling to a kernel -/

/-- A coupling `κ` of `μ` and `ν` with `E[φ(X)(Y - X)] = 0` for every bounded continuous `φ`
makes `ν` a mean-preserving spread of `μ`. -/
theorem meanPreservingSpread_of_coupling {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    (iμ : Integrable (fun x => x) μ) (iν : Integrable (fun x => x) ν)
    {κ : Measure (ℝ × ℝ)} [IsProbabilityMeasure κ]
    (hκ1 : κ.map Prod.fst = μ) (hκ2 : κ.map Prod.snd = ν)
    (hκm : ∀ φ : ℝ →ᵇ ℝ, ∫ p, φ p.1 * (p.2 - p.1) ∂κ = 0) :
    MWG.ChoiceUnderUncertainty.IsMeanPreservingSpread μ ν := by
  set f : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.2 - p.1) with hf
  have mf : Measurable f := by fun_prop
  set ρ : Measure (ℝ × ℝ) := κ.map f
  have hρ : IsProbabilityMeasure ρ := inferInstance
  have hρfst : ρ.fst = μ := by
    rw [Measure.fst, Measure.map_map measurable_fst mf]
    exact hκ1
  have hρsum : ρ.map (fun p => p.1 + p.2) = ν := by
    rw [Measure.map_map (by fun_prop) mf, ← hκ2]
    congr 1
    funext p
    simp [f]
  have i1 : Integrable (fun p : ℝ × ℝ => p.1) κ := by
    rw [← hκ1] at iμ
    exact (integrable_map_measure aestronglyMeasurable_id measurable_fst.aemeasurable).mp iμ
  have i2 : Integrable (fun p : ℝ × ℝ => p.2) κ := by
    rw [← hκ2] at iν
    exact (integrable_map_measure aestronglyMeasurable_id measurable_snd.aemeasurable).mp iν
  have hρi : Integrable (fun p : ℝ × ℝ => p.2) ρ :=
    (integrable_map_measure measurable_snd.aestronglyMeasurable mf.aemeasurable).mpr (i2.sub i1)
  have hρm (φ : ℝ →ᵇ ℝ) : ∫ p, φ p.1 * p.2 ∂ρ = 0 := by
    rw [integral_map mf.aemeasurable (by fun_prop)]
    exact hκm φ
  set κ₀ := ρ.condKernel
  have hdis : ρ.fst ⊗ₘ κ₀ = ρ := ρ.disintegrate κ₀
  rw [hρfst] at hdis
  rw [← hdis] at hρi
  have hint : ∀ᵐ x ∂μ, Integrable (fun z : ℝ => z) (κ₀ x) :=
    ((Measure.integrable_compProd_iff hρi.aestronglyMeasurable).mp hρi).1
  set m : ℝ → ℝ := fun x => ∫ z, z ∂(κ₀ x) with hm
  have hmi : Integrable m μ := by
    have h := hρi
    rw [Measure.compProd] at h
    exact h.integral_compProd
  have hm0 : ∀ᵐ x ∂μ, m x = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hmi.locallyIntegrable fun g hg hgs => ?_
    obtain ⟨C, hC⟩ := hg.continuous.bounded_above_of_compact_support hgs
    set φ : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup g hg.continuous C hC
    have hφ : ∀ x, φ x = g x := fun _ => rfl
    have hgi : Integrable (fun p : ℝ × ℝ => g p.1 * p.2) (μ ⊗ₘ κ₀) :=
      hρi.bdd_mul (hg.continuous.comp continuous_fst).aestronglyMeasurable
        (ae_of_all _ fun p => hC p.1)
    have h := hρm φ
    simp only [hφ] at h
    rw [← hdis, Measure.integral_compProd hgi] at h
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [smul_eq_mul, hm]
    rw [← integral_const_mul]
  -- replace the kernel by `δ₀` off a measurable set of full measure
  obtain ⟨G, hGsub, hG, hG1⟩ : ∃ G ⊆ {x | Integrable (fun z : ℝ => z) (κ₀ x) ∧ m x = 0},
      MeasurableSet G ∧ ∀ᵐ x ∂μ, x ∈ G := by
    have h := hint.and hm0
    refine ⟨(toMeasurable μ {x | Integrable (fun z : ℝ => z) (κ₀ x) ∧ m x = 0}ᶜ)ᶜ,
      Set.compl_subset_comm.mp (subset_toMeasurable _ _),
      (measurableSet_toMeasurable _ _).compl, ?_⟩
    rw [ae_iff]
    simp only [Set.mem_compl_iff, not_not, Set.ofPred_mem_eq]
    rw [measure_toMeasurable]
    exact h
  classical
  set κ := Kernel.piecewise hG κ₀ (Kernel.const ℝ (Measure.dirac 0))
  refine ⟨κ, inferInstance, fun x => ?_, ?_⟩
  · rw [Kernel.piecewise_apply]
    split_ifs with hx
    · exact hGsub hx
    · simp only [Kernel.const_apply]
      exact ⟨integrable_dirac (by simp), by simp⟩
  · have hae : κ =ᵐ[μ] κ₀ := by
      filter_upwards [hG1] with x h1
      rw [Kernel.piecewise_apply]
      exact ite_eq_left_iff.mpr fun hn => absurd h1 hn
    rw [Measure.compProd_congr hae, hdis, hρsum]

/-! ## Collapsing the upper tail to its mean -/

/-- The conditional mean of the mass above `n`. -/
noncomputable def tailMean (μ : Measure ℝ) (n : ℝ) : ℝ :=
  (∫ t in Set.Ioi n, t ∂μ) / μ.real (Set.Ioi n)

/-- The map that sends every point above `n` to the conditional mean of the mass above `n`. -/
noncomputable def collapse (μ : Measure ℝ) (n t : ℝ) : ℝ := if t ≤ n then t else tailMean μ n

theorem collapse_measurable (μ : Measure ℝ) (n : ℝ) : Measurable (collapse μ n) :=
  Measurable.ite measurableSet_Iic measurable_id measurable_const

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem tailMean_mul (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℝ) :
    tailMean μ n * μ.real (Set.Ioi n) = ∫ t in Set.Ioi n, t ∂μ := by
  by_cases h : μ.real (Set.Ioi n) = 0
  · have h0 : μ (Set.Ioi n) = 0 := (measureReal_eq_zero_iff).mp h
    rw [h, mul_zero, Measure.restrict_eq_zero.mpr h0, integral_zero_measure]
  · exact div_mul_cancel₀ _ h

theorem le_tailMean (iμ : Integrable (fun x => x) μ) {n : ℝ} (h : μ (Set.Ioi n) ≠ 0) :
    n ≤ tailMean μ n := by
  have hp : 0 < μ.real (Set.Ioi n) := (measureReal_nonneg).lt_of_ne'
    fun h0 => h ((measureReal_eq_zero_iff).mp h0)
  rw [tailMean, le_div_iff₀ hp]
  have h1 : ∫ _ in Set.Ioi n, n ∂μ ≤ ∫ t in Set.Ioi n, t ∂μ :=
    setIntegral_mono_on (integrable_const _).integrableOn iμ.integrableOn measurableSet_Ioi
      fun t ht => (Set.mem_Ioi.mp ht).le
  rw [setIntegral_const, smul_eq_mul] at h1
  linarith

/-- Almost surely the collapsed value is the value itself, or `n < t` and `n ≤ tailMean`. -/
theorem collapse_ae (iμ : Integrable (fun x => x) μ) (n : ℝ) :
    ∀ᵐ t ∂μ, (t ≤ n ∧ collapse μ n t = t) ∨
      (n < t ∧ n ≤ tailMean μ n ∧ collapse μ n t = tailMean μ n) := by
  by_cases h : μ (Set.Ioi n) = 0
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with t ht
    have h1 : t ≤ n := not_lt.mp ht
    exact Or.inl ⟨h1, by simp [collapse, h1]⟩
  · refine ae_of_all _ fun t => ?_
    rcases le_or_gt t n with h1 | h1
    · exact Or.inl ⟨h1, by simp [collapse, h1]⟩
    · exact Or.inr ⟨h1, le_tailMean iμ h, by simp [collapse, not_le.mpr h1]⟩

theorem collapse_split (n : ℝ) {g : ℝ → ℝ}
    (hg : Integrable g μ) :
    Integrable (fun t => g (collapse μ n t)) μ ∧ ∫ t, g (collapse μ n t) ∂μ =
      ∫ t in Set.Iic n, g t ∂μ + g (tailMean μ n) * μ.real (Set.Ioi n) := by
  have h1 : Set.EqOn (fun t => g (collapse μ n t)) g (Set.Iic n) := fun t ht => by
    simp [collapse, Set.mem_Iic.mp ht]
  have h2 : Set.EqOn (fun t => g (collapse μ n t)) (fun _ => g (tailMean μ n)) (Set.Ioi n) :=
    fun t ht => by simp [collapse, not_le.mpr (Set.mem_Ioi.mp ht)]
  have i1 : IntegrableOn (fun t => g (collapse μ n t)) (Set.Iic n) μ :=
    hg.integrableOn.congr_fun h1.symm measurableSet_Iic
  have i2 : IntegrableOn (fun t => g (collapse μ n t)) (Set.Ioi n) μ :=
    ((integrable_const (g (tailMean μ n))).integrableOn).congr_fun h2.symm measurableSet_Ioi
  have hi : Integrable (fun t => g (collapse μ n t)) μ := by
    have := i1.union i2
    rwa [Set.Iic_union_Ioi, integrableOn_univ] at this
  refine ⟨hi, ?_⟩
  rw [← integral_add_compl measurableSet_Iic hi, Set.compl_Iic,
    setIntegral_congr_fun measurableSet_Iic h1, setIntegral_congr_fun measurableSet_Ioi h2,
    setIntegral_const, smul_eq_mul, mul_comm (μ.real _)]

/-- Collapsing the tail preserves the mean. -/
theorem collapse_mean (iμ : Integrable (fun x => x) μ) (n : ℝ) :
    ∫ t, collapse μ n t ∂μ = ∫ t, t ∂μ := by
  rw [(collapse_split n iμ).2, tailMean_mul μ, ← Set.compl_Iic,
    integral_add_compl measurableSet_Iic iμ]

theorem integrable_min (iμ : Integrable (fun x => x) μ) (x : ℝ) :
    Integrable (fun t => min t x) μ := iμ.inf (integrable_const x)

/-- Collapsing the tail raises the expectation of `min(·, x)`. -/
theorem min_le_collapse (iμ : Integrable (fun x => x) μ) (n x : ℝ) :
    ∫ t, min t x ∂μ ≤ ∫ t, min (collapse μ n t) x ∂μ := by
  have hi := integrable_min iμ x
  rw [(collapse_split n hi).2, ← integral_add_compl measurableSet_Iic hi, Set.compl_Iic]
  gcongr
  rcases min_choice (tailMean μ n) x with h | h <;> rw [h]
  · rw [tailMean_mul μ]
    exact setIntegral_mono hi.integrableOn iμ.integrableOn fun t => min_le_left _ _
  · have h1 := setIntegral_mono (s := Set.Ioi n) hi.integrableOn
      (integrable_const x).integrableOn fun t => min_le_right t x
    rw [setIntegral_const, smul_eq_mul] at h1
    linarith

/-- Up to the collapse point the expectation of `min(·, x)` does not change. -/
theorem min_collapse_eq (iμ : Integrable (fun x => x) μ) {n x : ℝ} (hx : x ≤ n) :
    ∫ t, min (collapse μ n t) x ∂μ = ∫ t, min t x ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [collapse_ae iμ n] with t ht
  rcases ht with ⟨-, h⟩ | ⟨h1, h2, h3⟩
  · rw [h]
  · rw [h3, min_eq_right (hx.trans h2), min_eq_right (hx.trans h1.le)]

theorem collapse_pos (iμ : Integrable (fun x => x) μ) (hμ : ∀ᵐ t ∂μ, 0 < t) {n : ℝ}
    (hn : 0 < n) : ∀ᵐ t ∂μ, collapse μ n t ∈ Set.Ioc 0 (max n (tailMean μ n)) := by
  filter_upwards [hμ, collapse_ae iμ n] with t h0 ht
  rcases ht with ⟨h1, h⟩ | ⟨-, h2, h3⟩
  · rw [h]; exact ⟨h0, h1.trans (le_max_left _ _)⟩
  · rw [h3]; exact ⟨hn.trans_le h2, le_max_right _ _⟩

theorem isMWGDist_collapse (iμ : Integrable (fun x => x) μ) (hμ : ∀ᵐ t ∂μ, 0 < t) {n : ℝ}
    (hn : 0 < n) : MWG.ChoiceUnderUncertainty.IsMWGDist (μ.map (collapse μ n)) := by
  have hm := (collapse_measurable μ n).aemeasurable (μ := μ)
  have hp : IsProbabilityMeasure (μ.map (collapse μ n)) := inferInstance
  have hc := collapse_pos iμ hμ hn
  refine ⟨hp, ?_, max n (tailMean μ n), ?_⟩
  · rw [cdf_eq_real, measureReal_def, Measure.map_apply_of_aemeasurable hm measurableSet_Iic]
    have h0 : μ (collapse μ n ⁻¹' Set.Iic 0) = 0 := measure_eq_zero_iff_ae_notMem.mpr
      (hc.mono fun t ht h => absurd ht.1 (not_lt.mpr h))
    rw [h0, ENNReal.toReal_zero]
  · rw [cdf_eq_real, measureReal_def, Measure.map_apply_of_aemeasurable hm measurableSet_Iic]
    have h1 : μ (collapse μ n ⁻¹' Set.Iic (max n (tailMean μ n))) = 1 := by
      rw [← prob_compl_eq_zero_iff (collapse_measurable μ n measurableSet_Iic)]
      exact measure_eq_zero_iff_ae_notMem.mpr (hc.mono fun t ht h => h ht.2)
    rw [h1, ENNReal.toReal_one]

theorem collapse_tendsto (f : ℝ →ᵇ ℝ) {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    Tendsto (fun n => ∫ t, f (collapse μ (a n) t) ∂μ) atTop (𝓝 (∫ t, f t ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) (fun n =>
    (f.continuous.measurable.comp (collapse_measurable μ (a n))).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun t => f.norm_coe_le_norm _)
    (ae_of_all _ fun t => tendsto_const_nhds.congr' ?_)
  filter_upwards [ha.eventually_ge_atTop t] with n hn
  simp [collapse, hn]

omit [IsProbabilityMeasure μ] in
/-- `E[X - min(X, c)] → 0` as `c → ∞` for an integrable variable. -/
theorem tendsto_excess (iμ : Integrable (fun x => x) μ) :
    Tendsto (fun c : ℕ => ∫ t, (t - min t c) ∂μ) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun (c : ℕ) (t : ℝ) => t - min t c) (f := fun _ => 0) (fun t => |t|)
    (fun c => by fun_prop) iμ.abs (fun c => ae_of_all _ fun t => ?_) (ae_of_all _ fun t => ?_)
  · simpa using h
  · have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
    rcases min_choice t c with h1 | h1 <;> rw [h1]
    · simp
    · linarith [le_abs_self t]
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge t
    filter_upwards [eventually_ge_atTop N] with c hc
    rw [min_eq_left (hN.trans (by exact_mod_cast hc)), sub_self]

/-! ## The coupling for unbounded distributions -/

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- A martingale coupling of the two truncated distributions. -/
theorem exists_truncated_coupling (hμ : ∀ᵐ t ∂μ, 0 < t) (hν : ∀ᵐ t ∂ν, 0 < t)
    (iμ : Integrable (fun x => x) μ) (iν : Integrable (fun x => x) ν)
    (hmean : ∫ x, x ∂μ = ∫ x, x ∂ν)
    (hmin : ∀ x, 0 ≤ x → ∫ t, min t x ∂ν ≤ ∫ t, min t x ∂μ) {n k : ℝ} (hn : 0 < n)
    (hnk : n ≤ k) (hk : tailMean μ n ≤ k) :
    ∃ κ : Measure (ℝ × ℝ), IsProbabilityMeasure κ ∧
      κ.map Prod.fst = μ.map (collapse μ n) ∧ κ.map Prod.snd = ν.map (collapse ν k) ∧
      ∀ φ : ℝ →ᵇ ℝ, ∫ p, φ p.1 * (p.2 - p.1) ∂κ = 0 := by
  have dμ := isMWGDist_collapse iμ hμ hn
  have dν := isMWGDist_collapse iν hν (hn.trans_le hnk)
  have mμ := (collapse_measurable μ n).aemeasurable (μ := μ)
  have mν := (collapse_measurable ν k).aemeasurable (μ := ν)
  have hpμ := dμ.1
  have hpν := dν.1
  have hIC : MWG.ChoiceUnderUncertainty.IntegralCondition (μ.map (collapse μ n))
      (ν.map (collapse ν k)) := by
    intro x hx
    have e1 := MWG.ChoiceUnderUncertainty.integral_min_eq dμ hx
    have e2 := MWG.ChoiceUnderUncertainty.integral_min_eq dν hx
    rw [integral_map mμ (by fun_prop)] at e1
    rw [integral_map mν (by fun_prop)] at e2
    have key : ∫ t, min (collapse ν k t) x ∂ν ≤ ∫ t, min (collapse μ n t) x ∂μ := by
      rcases le_or_gt x k with hxk | hxk
      · rw [min_collapse_eq iν hxk]
        exact (hmin x hx).trans (min_le_collapse iμ n x)
      · have h1 : ∫ t, min (collapse μ n t) x ∂μ = ∫ t, collapse μ n t ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [collapse_pos iμ hμ hn] with t ht
          exact min_eq_left (ht.2.trans ((max_le hnk hk).trans hxk.le))
        rw [h1, collapse_mean iμ, hmean, ← collapse_mean iν k]
        exact integral_mono (collapse_split k (integrable_min iν x)).1
          (collapse_split k iν).1 fun t => min_le_left _ _
    linarith
  have hsosd := MWG.ChoiceUnderUncertainty.sosd_of_integralCondition dμ dν hIC
  obtain ⟨M₁, hM₁, h1⟩ := dμ.ae_mem
  obtain ⟨M₂, -, h2⟩ := dν.ae_mem
  obtain ⟨κ, hκ, -, h3, h4, h5⟩ := MWG.ChoiceUnderUncertainty.exists_martingale_coupling
    (M := max M₁ M₂) (lt_max_of_lt_left hM₁)
    (h1.mono fun t ht => ⟨ht.1, ht.2.trans (le_max_left _ _)⟩)
    (h2.mono fun t ht => ⟨ht.1, ht.2.trans (le_max_right _ _)⟩)
    (fun U hm hc => hsosd U (hm.monotoneOn _) (hc.subset (Set.subset_univ _) (convex_Ici 0)))
    ((integral_map mμ aestronglyMeasurable_id).trans ((collapse_mean iμ n).trans (hmean.trans
      ((collapse_mean iν k).symm.trans (integral_map mν aestronglyMeasurable_id).symm))))
  exact ⟨κ, hκ, h3, h4, h5⟩

/-- The truncation of a real number to `[0, c]`. -/
noncomputable def cutAt (c t : ℝ) : ℝ := max 0 (min t c)

theorem cutAt_eq {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) : cutAt c t = min t c :=
  max_eq_right (le_min ht hc)

theorem abs_cutAt_le {c : ℝ} (hc : 0 ≤ c) (t : ℝ) : |cutAt c t| ≤ c := by
  rw [cutAt, abs_of_nonneg (le_max_left _ _)]
  exact max_le hc (min_le_right _ _)

/-- Replacing `y - x` by its truncation changes `E[φ(X)(Y - X)]` by at most
`‖φ‖ (E[Y - min(Y, c)] + E[X - min(X, c)])`. -/
theorem cutAt_error {κ : Measure (ℝ × ℝ)} [IsProbabilityMeasure κ] {c : ℝ} (hc : 0 ≤ c)
    (h1 : ∀ᵐ p ∂κ, 0 < p.1) (h2 : ∀ᵐ p ∂κ, 0 < p.2) (i1 : Integrable (fun p => p.1) κ)
    (i2 : Integrable (fun p => p.2) κ) (φ : ℝ →ᵇ ℝ) :
    |∫ p, φ p.1 * (cutAt c p.2 - cutAt c p.1) ∂κ - ∫ p, φ p.1 * (p.2 - p.1) ∂κ| ≤
      ‖φ‖ * (∫ p, (p.2 - min p.2 c) ∂κ + ∫ p, (p.1 - min p.1 c) ∂κ) := by
  have mφ : AEStronglyMeasurable (fun p : ℝ × ℝ => φ p.1) κ :=
    (φ.continuous.comp continuous_fst).aestronglyMeasurable
  have bφ : ∀ᵐ p : ℝ × ℝ ∂κ, ‖φ p.1‖ ≤ ‖φ‖ := ae_of_all _ fun p => φ.norm_coe_le_norm _
  have j1 : Integrable (fun p : ℝ × ℝ => p.1 - min p.1 c) κ := i1.sub (i1.inf (integrable_const c))
  have j2 : Integrable (fun p : ℝ × ℝ => p.2 - min p.2 c) κ := i2.sub (i2.inf (integrable_const c))
  have i3 : Integrable (fun p : ℝ × ℝ => φ p.1 * (cutAt c p.2 - cutAt c p.1)) κ := by
    refine Integrable.bdd_mul ?_ mφ bφ
    have hcut : Continuous (cutAt c) := by unfold cutAt; fun_prop
    refine Integrable.of_bound ((hcut.comp continuous_snd).sub
      (hcut.comp continuous_fst)).aestronglyMeasurable (c + c) (ae_of_all _ fun p => ?_)
    exact (norm_sub_le _ _).trans (add_le_add (abs_cutAt_le hc _) (abs_cutAt_le hc _))
  have i4 : Integrable (fun p : ℝ × ℝ => φ p.1 * (p.2 - p.1)) κ := (i2.sub i1).bdd_mul mφ bφ
  rw [← integral_sub i3 i4, ← integral_add j2 j1, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((j2.add j1).const_mul _) ?_
  filter_upwards [h1, h2] with p hp1 hp2
  rw [cutAt_eq hc hp1.le, cutAt_eq hc hp2.le, ← mul_sub, norm_mul]
  refine mul_le_mul (φ.norm_coe_le_norm _) ?_ (norm_nonneg _) (norm_nonneg _)
  have a1 : 0 ≤ p.1 - min p.1 c := sub_nonneg.mpr (min_le_left _ _)
  have a2 : 0 ≤ p.2 - min p.2 c := sub_nonneg.mpr (min_le_left _ _)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- **Strassen's theorem for distributions on `(0, ∞)` with a finite mean.** If the means agree
and `E[min(Y, x)] ≤ E[min(X, x)]` for all `x ≥ 0`, there is a martingale coupling of `X` and
`Y`. -/
theorem exists_coupling_of_min (hμ : ∀ᵐ t ∂μ, 0 < t) (hν : ∀ᵐ t ∂ν, 0 < t)
    (iμ : Integrable (fun x => x) μ) (iν : Integrable (fun x => x) ν)
    (hmean : ∫ x, x ∂μ = ∫ x, x ∂ν)
    (hmin : ∀ x, 0 ≤ x → ∫ t, min t x ∂ν ≤ ∫ t, min t x ∂μ) :
    ∃ κ : Measure (ℝ × ℝ), IsProbabilityMeasure κ ∧ κ.map Prod.fst = μ ∧ κ.map Prod.snd = ν ∧
      ∀ φ : ℝ →ᵇ ℝ, ∫ p, φ p.1 * (p.2 - p.1) ∂κ = 0 := by
  set a : ℕ → ℝ := fun n => n + 1 with ha
  set b : ℕ → ℝ := fun n => max (a n) (tailMean μ (a n)) with hb
  have ha0 (n : ℕ) : 0 < a n := by simp only [ha]; positivity
  have hat : Tendsto a atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hbt : Tendsto b atTop atTop := tendsto_atTop_mono (fun n => le_max_left _ _) hat
  have hb0 (n : ℕ) : 0 < b n := (ha0 n).trans_le (le_max_left _ _)
  have hfin (n : ℕ) := exists_truncated_coupling hμ hν iμ iν hmean hmin (ha0 n)
    (le_max_left (a n) (tailMean μ (a n))) (le_max_right _ _)
  choose κ hprob hfst hsnd hmart using hfin
  have mμ (n : ℕ) := (collapse_measurable μ (a n)).aemeasurable (μ := μ)
  have mν (n : ℕ) := (collapse_measurable ν (b n)).aemeasurable (μ := ν)
  -- expectations of functions of one coordinate
  have e1 (n : ℕ) (g : ℝ → ℝ) (hg : Continuous g) :
      ∫ p, g p.1 ∂(κ n) = ∫ t, g (collapse μ (a n) t) ∂μ := by
    rw [← integral_map (φ := Prod.fst) measurable_fst.aemeasurable hg.aestronglyMeasurable,
      hfst n, integral_map (mμ n) hg.aestronglyMeasurable]
  have e2 (n : ℕ) (g : ℝ → ℝ) (hg : Continuous g) :
      ∫ p, g p.2 ∂(κ n) = ∫ t, g (collapse ν (b n) t) ∂ν := by
    rw [← integral_map (φ := Prod.snd) measurable_snd.aemeasurable hg.aestronglyMeasurable,
      hsnd n, integral_map (mν n) hg.aestronglyMeasurable]
  have p1 (n : ℕ) : ∀ᵐ p ∂(κ n), 0 < p.1 := by
    have h : ∀ᵐ t ∂((κ n).map Prod.fst), 0 < t := by
      rw [hfst n]
      exact (ae_map_iff (mμ n) measurableSet_Ioi).mpr
        ((collapse_pos iμ hμ (ha0 n)).mono fun t ht => ht.1)
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have p2 (n : ℕ) : ∀ᵐ p ∂(κ n), 0 < p.2 := by
    have h : ∀ᵐ t ∂((κ n).map Prod.snd), 0 < t := by
      rw [hsnd n]
      exact (ae_map_iff (mν n) measurableSet_Ioi).mpr
        ((collapse_pos iν hν (hb0 n)).mono fun t ht => ht.1)
    exact ae_of_ae_map measurable_snd.aemeasurable h
  have q1 (n : ℕ) : Integrable (fun p : ℝ × ℝ => p.1) (κ n) := by
    refine (integrable_map_measure aestronglyMeasurable_id measurable_fst.aemeasurable).mp ?_
    rw [hfst n]
    exact (integrable_map_measure aestronglyMeasurable_id (mμ n)).mpr
      (collapse_split (a n) iμ).1
  have q2 (n : ℕ) : Integrable (fun p : ℝ × ℝ => p.2) (κ n) := by
    refine (integrable_map_measure aestronglyMeasurable_id measurable_snd.aemeasurable).mp ?_
    rw [hsnd n]
    exact (integrable_map_measure aestronglyMeasurable_id (mν n)).mpr
      (collapse_split (b n) iν).1
  -- tightness from Markov's inequality
  set m : ℝ := ∫ x, x ∂μ with hm
  have hm0 : 0 ≤ m := integral_nonneg_of_ae (hμ.mono fun t ht => ht.le)
  set u : ℕ → ℝ≥0 := fun j => Real.toNNReal (2 * m / (j + 1)) with hu
  have hut : Tendsto u atTop (𝓝 0) := by
    have h := tendsto_real_toNNReal
      ((tendsto_const_div_atTop_nhds_zero_nat (2 * m)).comp (tendsto_add_atTop_nat 1))
    simpa [hu, Function.comp_def] using h
  set K : ℕ → Set (ℝ × ℝ) := fun j => Set.Icc 0 (j + 1 : ℝ) ×ˢ Set.Icc 0 (j + 1 : ℝ) with hK
  have hKmono : Monotone K := fun i j hij => by
    have : (i : ℝ) + 1 ≤ j + 1 := by exact_mod_cast Nat.succ_le_succ hij
    exact Set.prod_mono (Set.Icc_subset_Icc_right this) (Set.Icc_subset_Icc_right this)
  have hS := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le hut
    (fun j => (isCompact_Icc.prod isCompact_Icc : IsCompact (K j))) (Or.inr hKmono)
  let P : ℕ → ProbabilityMeasure (ℝ × ℝ) := fun n => ⟨κ n, hprob n⟩
  have hPS (n : ℕ) : P n ∈ {R : ProbabilityMeasure (ℝ × ℝ) | ∀ j, R (K j)ᶜ ≤ u j} := by
    intro j
    have hj : (0 : ℝ) < j + 1 := by positivity
    have hpn := hprob n
    have m1 : (j + 1 : ℝ) * (κ n).real {p | (j + 1 : ℝ) ≤ p.1} ≤ m := by
      have h := mul_meas_ge_le_integral_of_nonneg ((p1 n).mono fun p hp => hp.le) (q1 n)
        (j + 1 : ℝ)
      rwa [e1 n (fun t => t) continuous_id, collapse_mean iμ] at h
    have m2 : (j + 1 : ℝ) * (κ n).real {p | (j + 1 : ℝ) ≤ p.2} ≤ m := by
      have h := mul_meas_ge_le_integral_of_nonneg ((p2 n).mono fun p hp => hp.le) (q2 n)
        (j + 1 : ℝ)
      rwa [e2 n (fun t => t) continuous_id, collapse_mean iν, ← hmean] at h
    have hle : (κ n).real (K j)ᶜ ≤ 2 * m / (j + 1) := by
      have h1 : (κ n).real (K j)ᶜ ≤
          (κ n).real ({p | (j + 1 : ℝ) ≤ p.1} ∪ {p | (j + 1 : ℝ) ≤ p.2}) := by
        refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
        filter_upwards [p1 n, p2 n] with p h1 h2 hp
        by_contra hn
        have hn' : ¬((j + 1 : ℝ) ≤ p.1 ∨ (j + 1 : ℝ) ≤ p.2) := hn
        push Not at hn'
        exact hp ⟨⟨h1.le, hn'.1.le⟩, ⟨h2.le, hn'.2.le⟩⟩
      have h2 := measureReal_union_le (μ := κ n) {p | (j + 1 : ℝ) ≤ p.1} {p | (j + 1 : ℝ) ≤ p.2}
      rw [le_div_iff₀ hj]
      nlinarith
    rw [← NNReal.coe_le_coe, hu, Real.coe_toNNReal _ (by positivity)]
    exact hle
  obtain ⟨Q, -, hQ⟩ := hS.exists_mapClusterPt (f := atTop) (u := P)
    (tendsto_principal.mpr (Eventually.of_forall hPS))
  have hlim (F : ℝ × ℝ →ᵇ ℝ) (c : ℝ)
      (hc : Tendsto (fun n => ∫ p, F p ∂(κ n)) atTop (𝓝 c)) :
      ∫ p, F p ∂(Q : Measure (ℝ × ℝ)) = c :=
    MWG.ChoiceUnderUncertainty.eq_of_mapClusterPt_of_tendsto hQ
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction F) hc
  have hQp : IsProbabilityMeasure (Q : Measure (ℝ × ℝ)) := inferInstance
  have hQ1 : (Q : Measure (ℝ × ℝ)).map Prod.fst = μ := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
    refine hlim (f.compContinuous ⟨Prod.fst, continuous_fst⟩) _ ?_
    simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
    simp_rw [e1 _ f f.continuous]
    exact collapse_tendsto f hat
  have hQ2 : (Q : Measure (ℝ × ℝ)).map Prod.snd = ν := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [integral_map measurable_snd.aemeasurable f.continuous.aestronglyMeasurable]
    refine hlim (f.compContinuous ⟨Prod.snd, continuous_snd⟩) _ ?_
    simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
    simp_rw [e2 _ f f.continuous]
    exact collapse_tendsto f hbt
  refine ⟨Q, hQp, hQ1, hQ2, fun φ => ?_⟩
  have r1 : ∀ᵐ p ∂(Q : Measure (ℝ × ℝ)), 0 < p.1 := by
    rw [← hQ1] at hμ; exact ae_of_ae_map measurable_fst.aemeasurable hμ
  have r2 : ∀ᵐ p ∂(Q : Measure (ℝ × ℝ)), 0 < p.2 := by
    rw [← hQ2] at hν; exact ae_of_ae_map measurable_snd.aemeasurable hν
  have s1 : Integrable (fun p : ℝ × ℝ => p.1) (Q : Measure (ℝ × ℝ)) := by
    have h := iμ
    rw [← hQ1] at h
    exact (integrable_map_measure aestronglyMeasurable_id measurable_fst.aemeasurable).mp h
  have s2 : Integrable (fun p : ℝ × ℝ => p.2) (Q : Measure (ℝ × ℝ)) := by
    have h := iν
    rw [← hQ2] at h
    exact (integrable_map_measure aestronglyMeasurable_id measurable_snd.aemeasurable).mp h
  -- the error of truncation at `c` is bounded uniformly along the sequence and in the limit
  have hbound (c : ℕ) : |∫ p, φ p.1 * (p.2 - p.1) ∂(Q : Measure (ℝ × ℝ))| ≤
      2 * (‖φ‖ * (∫ t, (t - min t c) ∂ν + ∫ t, (t - min t c) ∂μ)) := by
    have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    set B := ‖φ‖ * (∫ t, (t - min t c) ∂ν + ∫ t, (t - min t c) ∂μ) with hB
    have hcut : Continuous (cutAt c) := by unfold cutAt; fun_prop
    let H : ℝ × ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p => φ p.1 * (cutAt c p.2 - cutAt c p.1))
      ((φ.continuous.comp continuous_fst).mul
        ((hcut.comp continuous_snd).sub (hcut.comp continuous_fst))) (‖φ‖ * (c + c)) (fun p => by
          rw [norm_mul]
          exact mul_le_mul (φ.norm_coe_le_norm _) ((norm_sub_le _ _).trans
            (add_le_add (abs_cutAt_le hc _) (abs_cutAt_le hc _)))
            (norm_nonneg _) (norm_nonneg _))
    have hexc : Continuous fun t : ℝ => t - min t c := by fun_prop
    have hseq (n : ℕ) : ∫ p, H p ∂(κ n) ∈ Set.Icc (-B) B := by
      have hpn := hprob n
      have h := cutAt_error hc (p1 n) (p2 n) (q1 n) (q2 n) φ
      rw [hmart n φ, sub_zero, e1 n _ hexc, e2 n _ hexc] at h
      have h1 : ∫ t, (collapse μ (a n) t - min (collapse μ (a n) t) c) ∂μ ≤
          ∫ t, (t - min t c) ∂μ := by
        rw [integral_sub (collapse_split _ iμ).1 (collapse_split _ (integrable_min iμ c)).1,
          integral_sub iμ (integrable_min iμ c), collapse_mean iμ]
        exact sub_le_sub_left (min_le_collapse iμ _ _) _
      have h2 : ∫ t, (collapse ν (b n) t - min (collapse ν (b n) t) c) ∂ν ≤
          ∫ t, (t - min t c) ∂ν := by
        rw [integral_sub (collapse_split _ iν).1 (collapse_split _ (integrable_min iν c)).1,
          integral_sub iν (integrable_min iν c), collapse_mean iν]
        exact sub_le_sub_left (min_le_collapse iν _ _) _
      exact abs_le.mp (h.trans (mul_le_mul_of_nonneg_left (add_le_add h2 h1) (norm_nonneg _)))
    have hQH : ∫ p, H p ∂(Q : Measure (ℝ × ℝ)) ∈ Set.Icc (-B) B := by
      have h1 : MapClusterPt (∫ p, H p ∂(Q : Measure (ℝ × ℝ))) atTop
          (fun n => ∫ p, H p ∂(κ n)) := hQ.continuousAt_comp
        (ProbabilityMeasure.continuous_integral_boundedContinuousFunction H).continuousAt
      exact isClosed_Icc.mem_of_mapClusterPt h1 (Eventually.of_forall hseq)
    have h := cutAt_error hc r1 r2 s1 s2 φ
    have t1 : ∫ p : ℝ × ℝ, (p.1 - min p.1 c) ∂(Q : Measure (ℝ × ℝ)) = ∫ t, (t - min t c) ∂μ := by
      rw [← integral_map (φ := Prod.fst) (f := fun t : ℝ => t - min t c)
        measurable_fst.aemeasurable hexc.aestronglyMeasurable, hQ1]
    have t2 : ∫ p : ℝ × ℝ, (p.2 - min p.2 c) ∂(Q : Measure (ℝ × ℝ)) = ∫ t, (t - min t c) ∂ν := by
      rw [← integral_map (φ := Prod.snd) (f := fun t : ℝ => t - min t c)
        measurable_snd.aemeasurable hexc.aestronglyMeasurable, hQ2]
    rw [t1, t2, ← hB] at h
    have h3 : |∫ p, φ p.1 * (cutAt c p.2 - cutAt c p.1) ∂(Q : Measure (ℝ × ℝ))| ≤ B :=
      abs_le.mpr hQH
    rw [abs_le] at h h3 ⊢
    constructor <;> linarith [h.1, h.2, h3.1, h3.2]
  have hz := (((tendsto_excess iν).add (tendsto_excess iμ)).const_mul ‖φ‖).const_mul 2
  rw [add_zero, mul_zero, mul_zero] at hz
  exact abs_nonpos_iff.mp (ge_of_tendsto' hz hbound)

/-- Distributions on `(0, ∞)` with the same finite mean and `E[min(Y, x)] ≤ E[min(X, x)]` for
all `x ≥ 0`: `Y` is a mean-preserving spread of `X`. -/
theorem meanPreservingSpread_of_min (hμ : ∀ᵐ t ∂μ, 0 < t) (hν : ∀ᵐ t ∂ν, 0 < t)
    (iμ : Integrable (fun x => x) μ) (iν : Integrable (fun x => x) ν)
    (hmean : ∫ x, x ∂μ = ∫ x, x ∂ν)
    (hmin : ∀ x, 0 ≤ x → ∫ t, min t x ∂ν ≤ ∫ t, min t x ∂μ) :
    MWG.ChoiceUnderUncertainty.IsMeanPreservingSpread μ ν := by
  obtain ⟨κ, hκ, h1, h2, h3⟩ := exists_coupling_of_min hμ hν iμ iν hmean hmin
  exact meanPreservingSpread_of_coupling iμ iν h1 h2 h3

end Krishna.Foundations
