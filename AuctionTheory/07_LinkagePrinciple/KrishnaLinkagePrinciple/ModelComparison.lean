/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaLinkagePrinciple.FirstPriceLowest

/-!
# First-price bids in two models ordered by likelihood ratio

Krishna, *Auction Theory*, §7.2 (p. 109) uses that the equilibrium bid `β̂^I(s, x)` with the public
signal `s` increases in `s`. The argument compares two symmetric models `M` and `M'` (here the
models given `s` and given `s' ≥ s`) with
`f(x) f'(x') ≤ f'(x ∨ x') f(x ∧ x')`.

* `hazard_le_of_likelihood`: then `g(t | t) / G(t | t) ≤ g'(t | t) / G'(t | t)`.
* `firstPriceBid_le_of_likelihood`: if also `v(y, y) ≤ v'(y, y)`, then the first-price bids in `M`
  are at most those in `M'`.
-/

namespace Krishna.LinkagePrinciple

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

variable {k : ℕ} {M M' : SymmetricModel k}

/-- The likelihood-ratio order of the densities of `(X₁, Y₁)` in the two models. -/
theorem pairE_mul_le_of_likelihood (h : ∀ x x', M.f x * M'.f x' ≤ M'.f (x ⊔ x') * M.f (x ⊓ x'))
    {t y : ℝ} (hy : y ≤ t) :
    M.pairE t t * M'.pairE t y ≤ M'.pairE t t * M.pairE t y := by
  have hm : ∀ (N : SymmetricModel k) (s : ℝ), Measurable
      ((Set.Iic fun _ : Fin k => s).indicator fun z : Fin k → ℝ =>
        N.fE (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ))) := fun N s =>
    (N.measurable_fE.comp (SymmetricModel.measurable_cons_cons t s)).indicator measurableSet_Iic
  simp only [SymmetricModel.pairE, ← lintegral_indicator (measurableSet_Iic (α := Fin k → ℝ))]
  refine affiliatedLaw_volume_pi (Fin k) _ _ _ _ (hm M t) (hm M' y) (hm _ _) (hm _ _)
    fun z z' => ?_
  by_cases hz : z ∈ Set.Iic fun _ : Fin k => t
  · by_cases hz' : z' ∈ Set.Iic fun _ : Fin k => y
    · have h1 : z ⊔ z' ∈ Set.Iic fun _ : Fin k => t :=
        show z ⊔ z' ≤ fun _ => t from sup_le hz (le_trans hz' fun _ => hy)
      have h2 : z ⊓ z' ∈ Set.Iic fun _ : Fin k => y :=
        show z ⊓ z' ≤ fun _ => y from le_trans inf_le_right hz'
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz', Set.indicator_of_mem h1,
        Set.indicator_of_mem h2]
      unfold SymmetricModel.fE
      rw [← ENNReal.ofReal_mul (M.f_nonneg _), ← ENNReal.ofReal_mul (M'.f_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ((h _ _).trans (le_of_eq ?_))
      congr 2 <;> funext i <;> refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;>
        simp [hy]
    · simp [Set.indicator_of_notMem hz']
  · simp [Set.indicator_of_notMem hz]

/-- **The hazard rate `g(t | t) / G(t | t)` increases in the likelihood-ratio order.** -/
theorem hazard_le_of_likelihood (h : ∀ x x', M.f x * M'.f x' ≤ M'.f (x ⊔ x') * M.f (x ⊓ x'))
    {t : ℝ} (ht : t ∈ M.types) (ht' : t ∈ M'.types) (hf' : M'.FiniteAt t t)
    (hG : 0 < M.highestCdf t t) (hG' : 0 < M'.highestCdf t t) : M.hazard t ≤ M'.hazard t := by
  have h1 : M.pairE t t * M'.cumE t t ≤ M'.pairE t t * M.cumE t t := by
    unfold SymmetricModel.cumE
    rw [← lintegral_const_mul _ (M'.measurable_pairE t),
      ← lintegral_const_mul _ (M.measurable_pairE t)]
    exact setLIntegral_mono ((M.measurable_pairE t).const_mul _) fun y hy =>
      pairE_mul_le_of_likelihood h hy
  have h2 : M.pairMass t t * (M'.cumE t t).toReal ≤ M'.pairMass t t * (M.cumE t t).toReal := by
    rw [M.pairMass_eq_toReal, M'.pairMass_eq_toReal, ← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top (M'.finiteAt_iff.1 hf')
      (SymmetricModel.cumE_ne_top ht t)) h1
  have hm : 0 < M.marg t := ht
  have hm' : 0 < M'.marg t := ht'
  unfold SymmetricModel.hazard
  rw [div_le_div_iff₀ hG hG', SymmetricModel.highestCdf_eq ht, SymmetricModel.highestCdf_eq ht',
    SymmetricModel.highestDensity, SymmetricModel.highestDensity]
  have e1 : (k + 1) * M.pairMass t t / M.marg t * ((k + 1) * (M'.cumE t t).toReal / M'.marg t) =
      (k + 1) ^ 2 / (M.marg t * M'.marg t) * (M.pairMass t t * (M'.cumE t t).toReal) := by
    field_simp
  have e2 : (k + 1) * M'.pairMass t t / M'.marg t * ((k + 1) * (M.cumE t t).toReal / M.marg t) =
      (k + 1) ^ 2 / (M.marg t * M'.marg t) * (M'.pairMass t t * (M.cumE t t).toReal) := by
    field_simp
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- The first-price bid satisfies the differential equation (6.6) at almost every type. -/
theorem firstPriceBid_ae_hasDerivAt {v : ℝ → ℝ → ℝ} (hv : M.IsReducedValue v)
    (hR : M.FirstPriceRegular) : ∀ᵐ x, x ∈ openSupport M.ω →
      HasDerivAt (M.firstPriceBid v) ((v x x - M.firstPriceBid v x) * M.hazard x) x := by
  have h1 : ∀ᵐ x, ∀ q : ℚ × ℚ, 0 < (q.1 : ℝ) → (q.1 : ℝ) < q.2 → (q.2 : ℝ) ∈ M.bidDomain →
      x ∈ Set.uIcc (q.1 : ℝ) q.2 →
        HasDerivAt (M.firstPriceBid v) ((v x x - M.firstPriceBid v x) * M.hazard x) x := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : 0 < (q.1 : ℝ) ∧ (q.1 : ℝ) < q.2 ∧ (q.2 : ℝ) ∈ M.bidDomain
    · filter_upwards [((SymmetricModel.equation_6_6 hv hR).1 _ _ hq.1 hq.2.1 hq.2.2).2] with x hx
        _ _ _ hxI using hx hxI
    · exact .of_forall fun x h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hq
  filter_upwards [h1] with x hx hxo
  obtain ⟨a, ha0, hax⟩ := exists_rat_btwn hxo.1
  obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.1 hxo.2
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.1 hc1)
  have hbo : (b : ℝ) ∈ openSupport M.ω :=
    ⟨hxo.1.trans hb1, (EReal.coe_lt_coe_iff.2 hb2).trans hc2⟩
  exact hx (a, b) ha0 (hax.trans hb1) (SymmetricModel.mem_bidDomain_of_types hR (hR.types _ hbo))
    (by rw [Set.uIcc_of_le (hax.trans hb1).le]; exact ⟨hax.le, hb1.le⟩)

/-- **First-price bids increase in the likelihood-ratio order of the models** (used in Krishna,
p. 109, for the models given two public signals). If `M'` has a higher likelihood ratio than `M` and
higher values `v(y, y)`, then every type bids at least as much in `M'` as in `M`. -/
theorem firstPriceBid_le_of_likelihood {v v' : ℝ → ℝ → ℝ} (hω : M.ω = M'.ω)
    (h : ∀ x x', M.f x * M'.f x' ≤ M'.f (x ⊔ x') * M.f (x ⊓ x')) (hv : M.IsReducedValue v)
    (hv' : M'.IsReducedValue v') (hR : M.FirstPriceRegular) (hR' : M'.FirstPriceRegular)
    (hvv : ∀ y ∈ openSupport M.ω, v y y ≤ v' y y) {x : ℝ} (hx : x ∈ openSupport M.ω) :
    M.firstPriceBid v x ≤ M'.firstPriceBid v' x := by
  have hoc := openSupport_subset_closedSupport M.ω
  have hP := SymmetricModel.firstPriceBid_properties hv' hR'
  rw [← hω] at hP
  have hop : ∀ y ∈ openSupport M.ω, y ∈ M.bidDomain := fun y hy =>
    SymmetricModel.mem_bidDomain_of_types hR (hR.types y hy)
  rw [SymmetricModel.firstPriceBid_eq_rateBid (hop x hx)]
  refine rateBid_le_of_growth (ω := M.ω) hR.isRate hop
    (hv.monotoneOn_diag.mono SymmetricModel.bidDomain_subset)
    (fun y hy => hv.diag_nonneg y (SymmetricModel.bidDomain_subset hy)) (hP.2.2.1.mono hoc)
    (fun y hy => (hP.2.1 y (hoc hy)).1) ?_ hx
  have hd := firstPriceBid_ae_hasDerivAt hv' hR'
  rw [← hω] at hd
  filter_upwards [hd] with z hz hzo d hdz
  rw [hdz.unique (hz hzo)]
  have hzo' : z ∈ openSupport M'.ω := hω ▸ hzo
  have h1 := hazard_le_of_likelihood h (hR.types z hzo) (hR'.types z hzo') (hR'.finite z hzo')
    (hR.cdf_pos z hzo) (hR'.cdf_pos z hzo')
  have h2 : 0 ≤ M.hazard z := div_nonneg (SymmetricModel.highestDensity_nonneg (hR.types z hzo) z)
    (hR.cdf_pos z hzo).le
  have h3 := hvv z hzo
  have h4 := (hP.2.1 z (hoc hzo)).2
  calc _ ≤ M.hazard z * (v' z z - M'.firstPriceBid v' z) :=
        mul_le_mul_of_nonneg_left (by linarith) h2
    _ ≤ M'.hazard z * (v' z z - M'.firstPriceBid v' z) :=
        mul_le_mul_of_nonneg_right h1 (by linarith)
    _ = _ := mul_comm _ _

end Krishna.LinkagePrinciple
