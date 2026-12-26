/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.MeasureTheory.Group.LIntegral
import StrzaleckiDiscreteChoice.MixedDifferences
import StrzaleckiDiscreteChoice.SurplusGradient

/-!
# Shocks from the mixed partial derivatives of a demand system

The sufficiency half of the corrected Theorem 10.5 of Strzalecki, *Stochastic Choice Theory*
(p. 143). Fix a good `x₀` and let `G(v) = (-1)^{|X|-1} ∂^{|X|-1} ρ_{x₀}/∏_{y ≠ x₀} ∂v_y`. The shocks
get the joint density `f(e) = g(e_{x₀}) G(-e)`, where `g` is the standard normal density.

1. By the fundamental theorem of calculus the shocks reproduce the share of `x₀`.
2. The total mass is one by full limit demand.
3. The other shares agree because both demand systems are gradients (`demand_eq_of_share_eq`):
   the difference of two shares of `x` does not depend on `v_{x₀}`, and it vanishes as
   `v_{x₀} → ∞`.
-/

namespace Strzalecki.DiscreteChoice

open Filter Topology MeasureTheory Strzalecki.RandomUtility Strzalecki.LogitMixtures

universe u

variable {X : Type u} [Fintype X] [DecidableEq X] {ρ : DemandSystem X}

/-! ### Monotonicity and limits -/

/-- **Weak gross substitutes for joint changes**: if the utilities of the other goods rise, the
share of `x` does not rise. -/
theorem WeakGrossSubstitutes.share_le (h : WeakGrossSubstitutes ρ) (hd : Differentiable ℝ ρ.P)
    {v w : X → ℝ} {x : X} (hx : v x = w x) (hvw : ∀ y, v y ≤ w y) : ρ.P w x ≤ ρ.P v x := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ρ.P (v + s • (w - v)) x)
      (fderiv ℝ ρ.P (v + t • (w - v)) (w - v) x) t := fun t => by
    have h2 : HasDerivAt (fun s : ℝ => v + s • (w - v)) (w - v) t := by
      simpa using ((hasDerivAt_id t).smul_const (w - v)).const_add v
    exact hasDerivAt_pi.1 ((hd _).hasFDerivAt.comp_hasDerivAt t h2) x
  have h3 : Antitone fun s : ℝ => ρ.P (v + s • (w - v)) x :=
    antitone_of_deriv_nonpos (fun t => (h1 t).differentiableAt) fun t => by
      rw [(h1 t).deriv, fderiv_eq_sum hd]
      refine Finset.sum_nonpos fun y _ => ?_
      by_cases hy : x = y
      · subst hy
        simp [hx]
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hvw y)) (h _ x y hy)
  have h4 := h3 (zero_le_one' ℝ)
  simpa using h4

/-- With full limit demand, the share of `x` vanishes if the utility of another good `y` goes to
infinity. -/
theorem FullLimitDemand.tendsto_other (h : FullLimitDemand ρ) (v : X → ℝ) {x y : X} (hxy : x ≠ y) :
    Tendsto (fun t => ρ.P (Function.update v y t) x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t => 1 - ρ.P (Function.update v y t) y) atTop (𝓝 0) := by
    simpa using (h v y).const_sub 1
  exact squeeze_zero (fun t => ρ.nonneg _ _)
    (fun t => by linarith [ρ.add_le_one (Function.update v y t) hxy]) h1

/-- **Zero limit demand follows from full limit demand** and weak gross substitutes, if there are at
least two goods. -/
theorem FullLimitDemand.zeroLimitDemand [Nontrivial X] (h : FullLimitDemand ρ)
    (hT : TranslationInvariance ρ) (hg : WeakGrossSubstitutes ρ) (hd : Differentiable ℝ ρ.P) :
    ZeroLimitDemand ρ := by
  intro v x
  obtain ⟨y, hy⟩ := exists_ne x
  have h1 := (h.tendsto_other v hy.symm).comp
    (tendsto_atTop_add_const_right atBot (v y + v x) tendsto_neg_atBot_atTop)
  refine squeeze_zero' (Eventually.of_forall fun t => ρ.nonneg _ _) ?_ h1
  filter_upwards [eventually_le_atBot (v x)] with t ht
  have h2 := hT (Function.update v x t) (v x - t)
  rw [← h2]
  refine hg.share_le hd ?_ fun z => ?_
  · simp [Function.update_of_ne hy.symm]
  · by_cases hzy : z = y
    · subst hzy
      rw [Function.update_self, Function.update_of_ne hy]
      linarith
    · rw [Function.update_of_ne hzy]
      by_cases hzx : z = x
      · subst hzx
        simp
      · rw [Function.update_of_ne hzx]
        linarith

/-- **A demand system with a potential is determined by the share of one good**, under full limit
demand. -/
theorem demand_eq_of_share_eq {ρ τ : DemandSystem X} {V W : (X → ℝ) → ℝ} (hV : IsGradient V ρ)
    (hW : IsGradient W τ) (h1 : FullLimitDemand ρ) (h2 : FullLimitDemand τ) {x₀ : X}
    (h : ∀ v, ρ.P v x₀ = τ.P v x₀) : ρ = τ := by
  have hconst : ∀ (v : X → ℝ) (s : ℝ), V (Function.update v x₀ s) - W (Function.update v x₀ s) =
      V v - W v := by
    intro v s
    have h3 : ∀ t, HasDerivAt (fun s => V (Function.update v x₀ s) - W (Function.update v x₀ s))
        0 t := fun t => by
      have h4 := (hV.hasDerivAt_update v x₀ t).sub (hW.hasDerivAt_update v x₀ t)
      rwa [h, sub_self] at h4
    have h5 := is_const_of_deriv_eq_zero (fun t => (h3 t).differentiableAt) (fun t => (h3 t).deriv)
      s (v x₀)
    simpa using h5
  refine AttributeSCF.ext_P fun v x => ?_
  by_cases hx : x = x₀
  · rw [hx, h]
  have hD : ∀ t, ρ.P (Function.update v x₀ t) x - τ.P (Function.update v x₀ t) x =
      ρ.P v x - τ.P v x := by
    intro t
    have h3 := (hV.hasDerivAt_update (Function.update v x₀ t) x (v x)).sub
      (hW.hasDerivAt_update (Function.update v x₀ t) x (v x))
    have h4 := (hV.hasDerivAt_update v x (v x)).sub (hW.hasDerivAt_update v x (v x))
    have e : ((fun s => V (Function.update (Function.update v x₀ t) x s)) -
        fun s => W (Function.update (Function.update v x₀ t) x s)) =
        (fun s => V (Function.update v x s)) - fun s => W (Function.update v x s) :=
      funext fun s => by
        simp only [Pi.sub_apply]
        rw [Function.update_comm (Ne.symm hx), hconst]
    rw [e] at h3
    have h5 := h3.unique h4
    have e2 : Function.update (Function.update v x₀ t) x (v x) = Function.update v x₀ t := by
      rw [Function.update_eq_iff]
      exact ⟨(Function.update_of_ne hx _ _).symm, fun _ _ => rfl⟩
    rwa [e2, Function.update_eq_self] at h5
  have h3 := (h1.tendsto_other v hx).sub (h2.tendsto_other v hx)
  simp only [hD, sub_zero] at h3
  exact sub_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h3)

/-! ### The density -/

/-- The goods other than `x₀`, as a list. -/
noncomputable def otherGoods (x₀ : X) : List X := (Finset.univ.erase x₀).toList

/-- The list of the other goods. -/
theorem mem_otherGoods {x₀ y : X} : y ∈ otherGoods x₀ ↔ y ≠ x₀ := by simp [otherGoods]

/-- All goods, listed with `x₀` first, are distinct. -/
theorem nodup_otherGoods (x₀ : X) : (x₀ :: otherGoods x₀).Nodup :=
  List.nodup_cons.2 ⟨fun h => mem_otherGoods.1 h rfl, Finset.nodup_toList _⟩

/-- The number of the other goods. -/
theorem length_otherGoods (x₀ : X) : (otherGoods x₀).length + 1 = Fintype.card X := by
  rw [otherGoods, Finset.length_toList, Finset.card_erase_of_mem (Finset.mem_univ x₀),
    Finset.card_univ]
  exact Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨x₀⟩)

/-- The signed mixed partial derivative of the share of `x₀` in the utilities of all other goods. -/
noncomputable def topPartial (ρ : DemandSystem X) (x₀ : X) (v : X → ℝ) : ℝ :=
  (-1) ^ (otherGoods x₀).length * mixedPartial (fun w => ρ.P w x₀) (otherGoods x₀) v

/-- The mixed partial derivative is continuous. -/
theorem continuous_topPartial (h : ContDiff ℝ (((Fintype.card X : ℕ) : ℕ∞) : WithTop ℕ∞) ρ.P)
    (x₀ : X) : Continuous (topPartial ρ x₀) := by
  refine continuous_const.mul (contDiff_mixedPartial (otherGoods x₀) 0 ?_).continuous
  refine (contDiff_share h x₀).of_le ?_
  rw [add_zero, ← length_otherGoods x₀]
  exact_mod_cast Nat.le_succ _

/-- The mixed partial derivative is nonnegative under the weak sign conditions. -/
theorem topPartial_nonneg (hg : WeakGrossSubstitutes ρ) (ha : WeakAlternatingSigns ρ) (x₀ : X)
    (v : X → ℝ) : 0 ≤ topPartial ρ x₀ v := by
  by_cases h : otherGoods x₀ = []
  · simpa [topPartial, h, mixedPartial] using ρ.nonneg v x₀
  · exact weak_signs_iff.1 ⟨hg, ha⟩ v x₀ _ (nodup_otherGoods x₀) h

/-- The mixed partial derivative is positive under the strict sign conditions. -/
theorem topPartial_pos (hg : GrossSubstitutes ρ) (ha : AlternatingSigns ρ) (x₀ : X)
    (v : X → ℝ) : 0 < topPartial ρ x₀ v := by
  by_cases h : otherGoods x₀ = []
  · have h1 : ∀ y : X, y = x₀ := fun y => by
      by_contra hy
      have h2 := mem_otherGoods.2 hy
      simp [h] at h2
    have h2 := ρ.sum_eq_one v
    rw [Finset.sum_eq_single_of_mem x₀ (Finset.mem_univ _) fun y _ hy => absurd (h1 y) hy] at h2
    simp [topPartial, h, mixedPartial, h2]
  · exact signs_iff.1 ⟨hg, ha⟩ v x₀ _ (nodup_otherGoods x₀) h

omit [Fintype X] in
/-- An iterated integral over the coordinates in `s` only depends on the values of the function at
points that agree with the given point outside `s`. -/
theorem lmarginal_congr_outside {s : Finset X} {f f' : (X → ℝ) → ENNReal}
    {v : X → ℝ} (h : ∀ w : X → ℝ, (∀ z, z ∉ s → w z = v z) → f w = f' w) :
    (∫⋯∫⁻_s, f ∂fun _ => (volume : Measure ℝ)) v = (∫⋯∫⁻_s, f' ∂fun _ => volume) v := by
  unfold lmarginal
  refine lintegral_congr fun y => h _ fun z hz => ?_
  simp [Function.updateFinset, hz]

/-- **The share of `x₀` is the integral of the mixed partial derivative** over all utilities of the
other goods above given bounds. -/
theorem lmarginal_topPartial (hC : ContDiff ℝ (((Fintype.card X : ℕ) : ℕ∞) : WithTop ℕ∞) ρ.P)
    (hF : FullLimitDemand ρ) (hg : WeakGrossSubstitutes ρ) (ha : WeakAlternatingSigns ρ) (x₀ : X)
    (c w : X → ℝ) :
    (∫⋯∫⁻_Finset.univ.erase x₀, ({u | ∀ y, y ≠ x₀ → c y < u y} : Set (X → ℝ)).indicator
      (fun u => ENNReal.ofReal (topPartial ρ x₀ u)) ∂fun _ => volume) w =
      ENNReal.ofReal (ρ.P (Function.update c x₀ (w x₀)) x₀) := by
  have hd : Differentiable ℝ ρ.P := hC.differentiable (by
    have := Fintype.card_pos_iff.2 ⟨x₀⟩
    exact_mod_cast this.ne')
  have hl : (otherGoods x₀).Nodup := (List.nodup_cons.1 (nodup_otherGoods x₀)).2
  have hset : (otherGoods x₀).toFinset = Finset.univ.erase x₀ := Finset.toList_toFinset _
  have hCl : ContDiff ℝ ((((otherGoods x₀).length : ℕ) : ℕ∞) : WithTop ℕ∞)
      fun v => ρ.P v x₀ := by
    refine (contDiff_share hC x₀).of_le ?_
    rw [← length_otherGoods x₀]
    exact_mod_cast Nat.le_succ _
  -- the limit of the mixed differences
  have hlim : Tendsto (fun n : ℕ => mixedDiff c (fun _ => (n : ℝ)) (otherGoods x₀)
      (fun v => ρ.P v x₀) w) atTop (𝓝 (ρ.P (Function.update c x₀ (w x₀)) x₀)) := by
    have e : (fun z => if z ∈ otherGoods x₀ then c z else w z) = Function.update c x₀ (w x₀) :=
      funext fun z => by
        by_cases hz : z = x₀
        · subst hz
          simp [mem_otherGoods]
        · simp [mem_otherGoods, hz]
    rw [← e]
    refine tendsto_mixedDiff hl fun S hS hne => ?_
    obtain ⟨y, hy⟩ := hne
    have hyx : y ≠ x₀ := mem_otherGoods.1 (List.mem_toFinset.1 (hS hy))
    have h1 := (hF.tendsto_other (Function.update c x₀ (w x₀)) hyx.symm).comp
      tendsto_natCast_atTop_atTop
    refine squeeze_zero' (Eventually.of_forall fun n => ρ.nonneg _ _) ?_ h1
    have h2 : ∀ᶠ n : ℕ in atTop, ∀ z, c z ≤ (n : ℝ) :=
      eventually_all.2 fun z => tendsto_natCast_atTop_atTop.eventually_ge_atTop (c z)
    filter_upwards [h2] with n hn
    refine hg.share_le hd ?_ fun z => ?_
    · have h3 : x₀ ∉ S := fun h => mem_otherGoods.1 (List.mem_toFinset.1 (hS h)) rfl
      simp [boxCorner, h3, mem_otherGoods, Function.update_of_ne hyx.symm]
    · by_cases hzy : z = y
      · subst hzy
        simp [boxCorner, hy]
      · rw [Function.update_of_ne hzy]
        by_cases hzx : z = x₀
        · subst hzx
          have h3 : z ∉ S := fun h => mem_otherGoods.1 (List.mem_toFinset.1 (hS h)) rfl
          simp [boxCorner, h3, mem_otherGoods]
        · rw [Function.update_of_ne hzx]
          by_cases hzS : z ∈ S
          · simpa [boxCorner, hzS] using hn z
          · simp [boxCorner, hzS, mem_otherGoods, hzx]
  -- monotone convergence of the integrals over the boxes
  have hmeas : Measurable fun u => ENNReal.ofReal (topPartial ρ x₀ u) :=
    ENNReal.measurable_ofReal.comp (continuous_topPartial hC x₀).measurable
  have hbox : ∀ n : ℕ, (∫⋯∫⁻_Finset.univ.erase x₀,
      (coordBox c (fun _ => (n : ℝ)) (otherGoods x₀)).indicator
        (fun u => ENNReal.ofReal (topPartial ρ x₀ u)) ∂fun _ => volume) w =
      ∫⁻ y, (coordBox c (fun _ => (n : ℝ)) (otherGoods x₀)).indicator
        (fun u => ENNReal.ofReal (topPartial ρ x₀ u))
          (Function.updateFinset w (Finset.univ.erase x₀) y) ∂Measure.pi fun _ => volume :=
    fun n => rfl
  have hconv : Tendsto (fun n : ℕ => (∫⋯∫⁻_Finset.univ.erase x₀,
      (coordBox c (fun _ => (n : ℝ)) (otherGoods x₀)).indicator
        (fun u => ENNReal.ofReal (topPartial ρ x₀ u)) ∂fun _ => volume) w) atTop
      (𝓝 ((∫⋯∫⁻_Finset.univ.erase x₀, ({u | ∀ y, y ≠ x₀ → c y < u y} : Set (X → ℝ)).indicator
        (fun u => ENNReal.ofReal (topPartial ρ x₀ u)) ∂fun _ => volume) w)) := by
    simp only [hbox]
    refine lintegral_tendsto_of_tendsto_of_monotone (fun n => ?_) ?_ ?_
    · exact ((hmeas.indicator (measurableSet_coordBox _ _ _)).comp
        measurable_updateFinset).aemeasurable
    · refine Eventually.of_forall fun y n m hnm => ?_
      have hsub : coordBox c (fun _ => (n : ℝ)) (otherGoods x₀) ⊆
          coordBox c (fun _ => (m : ℝ)) (otherGoods x₀) := fun u hu z hz =>
        ⟨(hu z hz).1, (hu z hz).2.trans (Nat.cast_le.2 hnm)⟩
      exact Set.indicator_le_indicator_of_subset hsub (fun _ => zero_le) _
    · refine Eventually.of_forall fun y => ?_
      set u := Function.updateFinset w (Finset.univ.erase x₀) y
      refine tendsto_const_nhds.congr' ?_
      have h2 : ∀ᶠ n : ℕ in atTop, ∀ z, u z ≤ (n : ℝ) :=
        eventually_all.2 fun z => tendsto_natCast_atTop_atTop.eventually_ge_atTop (u z)
      filter_upwards [h2] with n hn
      by_cases hu : ∀ y, y ≠ x₀ → c y < u y
      · rw [Set.indicator_of_mem (show u ∈ {u : X → ℝ | ∀ y, y ≠ x₀ → c y < u y} from hu),
          Set.indicator_of_mem (show u ∈ coordBox c (fun _ => (n : ℝ)) (otherGoods x₀) from
            fun z hz => ⟨hu z (mem_otherGoods.1 hz), hn z⟩)]
      · rw [Set.indicator_of_notMem (show u ∉ {u : X → ℝ | ∀ y, y ≠ x₀ → c y < u y} from hu),
          Set.indicator_of_notMem (show u ∉ coordBox c (fun _ => (n : ℝ)) (otherGoods x₀) from
            fun hm => hu fun z hz => (hm z (mem_otherGoods.2 hz)).1)]
  have hlim' := (ENNReal.continuous_ofReal.tendsto _).comp hlim
  refine tendsto_nhds_unique hconv (hlim'.congr' ?_)
  have h2 : ∀ᶠ n : ℕ in atTop, ∀ z, c z ≤ (n : ℝ) :=
    eventually_all.2 fun z => tendsto_natCast_atTop_atTop.eventually_ge_atTop (c z)
  filter_upwards [h2] with n hn
  have h3 := (lmarginal_mixedPartial (a := c) (b := fun _ => (n : ℝ)) (otherGoods x₀) hl
    (fun v => ρ.P v x₀) hCl (topPartial_nonneg hg ha x₀) (fun z _ => hn z) w).2
  rw [hset] at h3
  exact h3.symm

/-- **The density of the shocks**: the standard normal density at `e_{x₀}` times the mixed partial
derivative at `-e`. -/
noncomputable def shockDensity (ρ : DemandSystem X) (x₀ : X) (e : X → ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal 0 1 (e x₀) * topPartial ρ x₀ (-e)

/-- The density of the shocks is continuous. -/
theorem continuous_shockDensity
    (hC : ContDiff ℝ (((Fintype.card X : ℕ) : ℕ∞) : WithTop ℕ∞) ρ.P) (x₀ : X) :
    Continuous (shockDensity ρ x₀) := by
  have h1 : Continuous (ProbabilityTheory.gaussianPDFReal 0 1) := by
    unfold ProbabilityTheory.gaussianPDFReal
    fun_prop
  exact (h1.comp (continuous_apply x₀)).mul ((continuous_topPartial hC x₀).comp continuous_neg)

/-- **The constructed shocks give `x₀` its share.** For all utilities `v` the event that `x₀` is the
strict best choice has probability `ρ(x₀, v)`. -/
theorem shock_probability (hC : ContDiff ℝ (((Fintype.card X : ℕ) : ℕ∞) : WithTop ℕ∞) ρ.P)
    (hT : TranslationInvariance ρ) (hF : FullLimitDemand ρ) (hg : WeakGrossSubstitutes ρ)
    (ha : WeakAlternatingSigns ρ) (x₀ : X) (v : X → ℝ) :
    (volume.withDensity fun e => ENNReal.ofReal (shockDensity ρ x₀ e))
      {e | ∀ y, y ≠ x₀ → v y + e y < v x₀ + e x₀} = ENNReal.ofReal (ρ.P v x₀) := by
  have hmG : Measurable fun u => ENNReal.ofReal (topPartial ρ x₀ u) :=
    ENNReal.measurable_ofReal.comp (continuous_topPartial hC x₀).measurable
  have hmf : Measurable fun e => ENNReal.ofReal (shockDensity ρ x₀ e) :=
    ENNReal.measurable_ofReal.comp (continuous_shockDensity hC x₀).measurable
  have hE : MeasurableSet {e : X → ℝ | ∀ y, y ≠ x₀ → v y + e y < v x₀ + e x₀} := by
    have e1 : {e : X → ℝ | ∀ y, y ≠ x₀ → v y + e y < v x₀ + e x₀} =
        ⋂ y, {e : X → ℝ | y ≠ x₀ → v y + e y < v x₀ + e x₀} := by
      ext e
      simp
    rw [e1]
    refine MeasurableSet.iInter fun y => ?_
    by_cases hy : y = x₀
    · simp [hy]
    · simp only [hy, ne_eq, not_false_eq_true, true_implies]
      exact measurableSet_lt (by fun_prop) (by fun_prop)
  rw [withDensity_apply _ hE, ← lintegral_indicator hE, ← lintegral_neg_eq_self]
  have hmF : Measurable fun x : X → ℝ =>
      {e : X → ℝ | ∀ y, y ≠ x₀ → v y + e y < v x₀ + e x₀}.indicator
        (fun e => ENNReal.ofReal (shockDensity ρ x₀ e)) (-x) :=
    (hmf.indicator hE).comp measurable_neg
  rw [volume_pi, lintegral_eq_lmarginal_univ (0 : X → ℝ),
    ← Finset.insert_erase (Finset.mem_univ x₀),
    lmarginal_insert _ hmF (Finset.notMem_erase x₀ _)]
  have key : ∀ s : ℝ, (∫⋯∫⁻_Finset.univ.erase x₀, (fun e : X → ℝ =>
      ({e : X → ℝ | ∀ y, y ≠ x₀ → v y + e y < v x₀ + e x₀}.indicator
        fun e => ENNReal.ofReal (shockDensity ρ x₀ e)) (-e)) ∂fun _ => volume)
          (Function.update 0 x₀ s) =
      ProbabilityTheory.gaussianPDF 0 1 (-s) * ENNReal.ofReal (ρ.P v x₀) := by
    intro s
    have h1 := lmarginal_topPartial hC hF hg ha x₀ (fun y => v y + (s - v x₀))
      (Function.update 0 x₀ s)
    have e2 : Function.update (fun y => v y + (s - v x₀)) x₀
        (Function.update (0 : X → ℝ) x₀ s x₀) = fun y => v y + (s - v x₀) := by
      rw [Function.update_self, Function.update_eq_iff]
      exact ⟨by ring, fun _ _ => rfl⟩
    rw [e2, hT] at h1
    rw [← h1]
    have h2 : ∀ F : (X → ℝ) → ENNReal, Measurable F →
        ProbabilityTheory.gaussianPDF 0 1 (-s) * (∫⋯∫⁻_Finset.univ.erase x₀, F ∂fun _ => volume)
          (Function.update 0 x₀ s) = (∫⋯∫⁻_Finset.univ.erase x₀,
            (fun u => ProbabilityTheory.gaussianPDF 0 1 (-s) * F u) ∂fun _ => volume)
              (Function.update 0 x₀ s) := fun F hF => by
      exact (lintegral_const_mul _ (hF.comp measurable_updateFinset)).symm
    rw [h2 _ (hmG.indicator (by
      have e1 : {u : X → ℝ | ∀ y, y ≠ x₀ → v y + (s - v x₀) < u y} =
          ⋂ y, {u : X → ℝ | y ≠ x₀ → v y + (s - v x₀) < u y} := by
        ext e
        simp
      rw [e1]
      refine MeasurableSet.iInter fun y => ?_
      by_cases hy : y = x₀
      · simp [hy]
      · simp only [hy, ne_eq, not_false_eq_true, true_implies]
        exact measurableSet_lt (by fun_prop) (by fun_prop)))]
    refine lmarginal_congr_outside fun u hu => ?_
    have hs : u x₀ = s := by simpa using hu x₀ (Finset.notMem_erase _ _)
    by_cases hm : ∀ y, y ≠ x₀ → v y + (s - v x₀) < u y
    · rw [Set.indicator_of_mem (show -u ∈ {e : X → ℝ | ∀ y, y ≠ x₀ → v y + e y < v x₀ + e x₀} from
        fun y hy => by
          have h3 := hm y hy
          simp only [Pi.neg_apply, hs]
          linarith),
        Set.indicator_of_mem (show u ∈ {u : X → ℝ | ∀ y, y ≠ x₀ → v y + (s - v x₀) < u y} from hm),
        shockDensity, neg_neg, Pi.neg_apply, hs,
        ENNReal.ofReal_mul (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)]
      rfl
    · rw [Set.indicator_of_notMem (show -u ∉ {e : X → ℝ | ∀ y, y ≠ x₀ →
          v y + e y < v x₀ + e x₀} from fun h3 => hm fun y hy => by
          have h4 := h3 y hy
          simp only [Pi.neg_apply, hs] at h4
          linarith),
        Set.indicator_of_notMem (show u ∉ {u : X → ℝ | ∀ y, y ≠ x₀ →
          v y + (s - v x₀) < u y} from hm), mul_zero]
  have key' : ∀ s : ℝ, (∫⋯∫⁻_Finset.univ.erase x₀, (fun e : X → ℝ =>
      ({e : X → ℝ | ∀ y, y ≠ x₀ → v y + e y < v x₀ + e x₀}.indicator
        fun e => ENNReal.ofReal (shockDensity ρ x₀ e)) (-e)) ∂fun _ => volume)
          (Function.update 0 x₀ s) =
      (fun t => ProbabilityTheory.gaussianPDF 0 1 t * ENNReal.ofReal (ρ.P v x₀)) (-s) := key
  refine (lintegral_congr key').trans ?_
  refine (lintegral_neg_eq_self (μ := (volume : Measure ℝ)) fun t =>
    ProbabilityTheory.gaussianPDF 0 1 t * ENNReal.ofReal (ρ.P v x₀)).trans ?_
  rw [lintegral_mul_const _ (ProbabilityTheory.measurable_gaussianPDF 0 1),
    ProbabilityTheory.lintegral_gaussianPDF_eq_one 0 one_ne_zero, one_mul]

/-- **The constructed density has total mass one.** -/
theorem shock_isProbability (hC : ContDiff ℝ (((Fintype.card X : ℕ) : ℕ∞) : WithTop ℕ∞) ρ.P)
    (hT : TranslationInvariance ρ) (hF : FullLimitDemand ρ) (hg : WeakGrossSubstitutes ρ)
    (ha : WeakAlternatingSigns ρ) (x₀ : X) : IsProbabilityMeasure
      ((volume : Measure (X → ℝ)).withDensity fun e => ENNReal.ofReal (shockDensity ρ x₀ e)) := by
  let A : ℕ → Set (X → ℝ) := fun n =>
    {e | ∀ y, y ≠ x₀ → Function.update (0 : X → ℝ) x₀ (n : ℝ) y + e y <
      Function.update (0 : X → ℝ) x₀ (n : ℝ) x₀ + e x₀}
  have hmono : Monotone A := fun n m hnm e he y hy => by
    have h1 := he y hy
    have h2 : (n : ℝ) ≤ m := by exact_mod_cast hnm
    rw [Function.update_of_ne hy, Function.update_self] at h1 ⊢
    linarith
  have hU : ⋃ n, A n = Set.univ := by
    refine Set.eq_univ_of_forall fun e => Set.mem_iUnion.2 ?_
    have h2 : ∀ᶠ n : ℕ in atTop, ∀ y, e y - e x₀ < (n : ℝ) :=
      eventually_all.2 fun y => tendsto_natCast_atTop_atTop.eventually_gt_atTop _
    obtain ⟨n, hn⟩ := h2.exists
    refine ⟨n, fun y hy => ?_⟩
    rw [Function.update_of_ne hy, Function.update_self, Pi.zero_apply]
    linarith [hn y]
  have h1 := tendsto_measure_iUnion_atTop (μ := (volume : Measure (X → ℝ)).withDensity
    fun e => ENNReal.ofReal (shockDensity ρ x₀ e)) hmono
  have h2 : Tendsto (fun n : ℕ => ENNReal.ofReal
      (ρ.P (Function.update 0 x₀ (n : ℝ)) x₀)) atTop (𝓝 (ENNReal.ofReal 1)) :=
    (ENNReal.continuous_ofReal.tendsto _).comp ((hF 0 x₀).comp tendsto_natCast_atTop_atTop)
  refine ⟨?_⟩
  rw [← hU, ← ENNReal.ofReal_one]
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  exact (shock_probability hC hT hF hg ha x₀ _).symm

/-- **Sufficiency in the corrected Theorem 10.5.** If `ρ` is `|X|` times continuously differentiable
and satisfies full limit demand, symmetric partials and the weak sign conditions, it is a simple
IARU; the shocks have the density `shockDensity ρ x₀`, for any choice of `x₀`. -/
theorem simpleIARURep_of_conditions
    (hC : ContDiff ℝ (((Fintype.card X : ℕ) : ℕ∞) : WithTop ℕ∞) ρ.P) (hF : FullLimitDemand ρ)
    (hs : SymmetricPartials ρ) (hg : WeakGrossSubstitutes ρ) (ha : WeakAlternatingSigns ρ)
    (x₀ : X) : SimpleIARURep ((volume : Measure (X → ℝ)).withDensity
      fun e => ENNReal.ofReal (shockDensity ρ x₀ e)) (fun e => e) ρ := by
  have : Nonempty X := ⟨x₀⟩
  have hd : Differentiable ℝ ρ.P := hC.differentiable (by
    have := Fintype.card_pos_iff.2 ⟨x₀⟩
    exact_mod_cast this.ne')
  obtain ⟨V, hV⟩ := hs.exists_gradient hd
  have hT := hV.translationInvariance
  have hprob := shock_isProbability hC hT hF hg ha x₀
  have hsm : IsSmooth ((volume : Measure (X → ℝ)).withDensity
      fun e => ENNReal.ofReal (shockDensity ρ x₀ e)) (fun e => e) :=
    (isSmooth_iff measurable_id).2 (by
      rw [Measure.map_id]
      exact withDensity_absolutelyContinuous _ _)
  have hrep := simpleDemand_rep _ measurable_id' hsm
  have heq : ρ = simpleDemand _ measurable_id' hsm := by
    refine demand_eq_of_share_eq (x₀ := x₀) hV (claim_10_5_footnote_8 hrep).2 hF
      hrep.fullLimitDemand fun v => ?_
    rw [hrep.prob_eq, (hsm.isProper measurable_id' v).real_argmaxEvent (Finset.mem_univ x₀)]
    have h1 := shock_probability hC hT hF hg ha x₀ v
    simp only [Finset.mem_univ, true_implies]
    rw [Measure.real, h1, ENNReal.toReal_ofReal (ρ.nonneg v x₀)]
  rwa [← heq] at hrep

end Strzalecki.DiscreteChoice
