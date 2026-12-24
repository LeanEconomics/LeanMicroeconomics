/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.OrderStatisticsJoint
import KrishnaInterdependentValues.WinnersCurse
import KrishnaPrivateValues.RevenueComparison

/-!
# Independent signals

Krishna, *Auction Theory*, pp. 96 and 98. If the signals are independent, then `G(· | x) = G` does
not depend on `x`, and `L(y | x) = G(y) / G(x) = K(y | x)`.

* `IndepValues`, `indepModel`: the symmetric model with independent signals from a distribution `D`.
  The two instances are private values with a finite mean (`indepValues_private`) and any bounded
  values (`indepValues_bounded`).
* `indepModel_regular`: the conditions `FirstPriceRegular` hold.
* `claim_6_lossCdf_independent`: `L(y | x) = G(y) / G(x)`.
* `claim_6_firstPrice_independent`: `β^I(x) = E[v(Y₁, Y₁) | Y₁ < x]`, and the first-price and the
  second-price auction (hence also the English auction) yield the same expected revenue.
* `claim_6_firstPrice_private`: with private values this is the strategy `E[Y₁ | Y₁ < x]` of
  Proposition 2.2, and the revenues are those of Chapter 2.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-- Values `u(x_i, x_{-i})` that satisfy the assumptions of the symmetric model with signals that
are independent draws from `D`. -/
structure IndepValues (D : ValueDist) (k : ℕ) (u : (Fin (k + 2) → ℝ) → ℝ) : Prop where
  meas : Measurable u
  symm : ∀ (σ : Equiv.Perm (Fin (k + 1))) x y, u (Fin.cons x (y ∘ σ)) = u (Fin.cons x y)
  mono : MonotoneOn u (cube (k + 2) D.ω)
  zero : u (fun _ => 0) = 0
  int : Integrable u (Measure.pi fun _ => D.law)
  int_slice : ∀ t ∈ closedSupport D.ω,
    Integrable (fun w : Fin (k + 1) → ℝ => u (Fin.cons t w)) (Measure.pi fun _ => D.law)

theorem valueDist_measurable_f (D : ValueDist) : Measurable D.f := orderStat_measurable_f D

theorem integrable_pi_law_iff {n : ℕ} (D : ValueDist) (h : (Fin n → ℝ) → ℝ) :
    Integrable h (Measure.pi fun _ => D.law) ↔ Integrable fun x => h x * ∏ i, D.f (x i) := by
  rw [pi_law_eq_withDensity]
  exact integrable_withDensity_ofReal_iff
    (Finset.measurable_prod _ fun i _ => (valueDist_measurable_f D).comp (measurable_pi_apply i))
    (fun x => Finset.prod_nonneg fun i _ => D.f_nonneg _) h

theorem integral_prod_density {n : ℕ} (D : ValueDist) :
    ∫ x : Fin n → ℝ, ∏ i, D.f (x i) = 1 := by
  rw [volume_pi, integral_fintype_prod_eq_prod (fun _ : Fin n => D.f)]
  simp [D.f_one]

/-- **The symmetric model with independent signals.** -/
noncomputable def indepModel {D : ValueDist} {k : ℕ} {u : (Fin (k + 2) → ℝ) → ℝ}
    (h : IndepValues D k u) : SymmetricModel k where
  ω := D.ω
  f x := ∏ i, D.f (x i)
  u := u
  ω_pos := D.ω_pos
  f_meas := Finset.measurable_prod _ fun i _ =>
    (valueDist_measurable_f D).comp (measurable_pi_apply i)
  f_nonneg _ := Finset.prod_nonneg fun _ _ => D.f_nonneg _
  f_one := integral_prod_density D
  f_symm σ x := Equiv.prod_comp σ fun i => D.f (x i)
  f_aff := affiliated_of_independent fun _ => D.f
  f_zero x hx := by
    rw [mem_cube, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    refine Finset.prod_eq_zero (Finset.mem_univ i) (D.f_zero _ ?_)
    by_contra hc
    rw [not_or, not_lt, not_lt] at hc
    exact hi hc
  u_meas := h.meas
  u_symm := h.symm
  u_mono := h.mono
  u_zero := h.zero
  u_int := (integrable_pi_law_iff D u).1 h.int
  u_int_slice t ht := by
    simp only [Fin.prod_univ_succ (n := k + 1), Fin.cons_zero, Fin.cons_succ] at ht ⊢
    rw [integral_const_mul, integral_prod_density, mul_one] at ht
    have htc : t ∈ closedSupport D.ω := by
      by_contra hc
      refine ht.ne' (D.f_zero _ ?_)
      by_contra hc'
      rw [not_or, not_lt, not_lt] at hc'
      exact hc hc'
    refine (((integrable_pi_law_iff D _).1 (h.int_slice t htc)).const_mul (D.f t)).congr
      (.of_forall fun w => ?_)
    simp only
    ring

/-- **Private values** with a finite mean satisfy the assumptions. -/
theorem indepValues_private (D : ValueDist) (hD : Integrable (fun x => x) D.law) (k : ℕ) :
    IndepValues D k fun x => x 0 := by
  have := D.isProbabilityMeasure_law
  exact
  { meas := measurable_pi_apply 0
    symm := fun _ _ _ => rfl
    mono := fun _ _ _ _ h => h 0
    zero := rfl
    int := (measurePreserving_eval (fun _ : Fin (k + 2) => D.law) 0).integrable_comp_of_integrable
        hD
    int_slice := fun t _ => integrable_const t }

/-- **Bounded values**: with a bounded support all monotone values satisfy the assumptions. -/
theorem indepValues_bounded (D : ValueDist) (hD : D.ω < ⊤) {k : ℕ} {u : (Fin (k + 2) → ℝ) → ℝ}
    (hm : Measurable u)
    (hs : ∀ (σ : Equiv.Perm (Fin (k + 1))) x y, u (Fin.cons x (y ∘ σ)) = u (Fin.cons x y))
    (hu : MonotoneOn u (cube (k + 2) D.ω)) (h0 : u (fun _ => 0) = 0) : IndepValues D k u := by
  have := D.isProbabilityMeasure_law
  obtain ⟨w, hw⟩ : ∃ w : ℝ, D.ω = w := by
    have h1 : D.ω ≠ ⊥ := (lt_trans EReal.bot_lt_zero D.ω_pos).ne'
    exact ⟨D.ω.toReal, (EReal.coe_toReal hD.ne h1).symm⟩
  have hw0 : 0 ≤ w := by
    have := D.ω_pos; rw [hw] at this; exact_mod_cast this.le
  have hc0 : (fun _ => 0 : Fin (k + 2) → ℝ) ∈ cube (k + 2) D.ω :=
    mem_cube.2 fun _ => ⟨le_rfl, by simpa using D.ω_pos.le⟩
  have hcw : (fun _ => w : Fin (k + 2) → ℝ) ∈ cube (k + 2) D.ω :=
    mem_cube.2 fun _ => ⟨hw0, hw.ge⟩
  have hb : ∀ x ∈ cube (k + 2) D.ω, ‖u x‖ ≤ u fun _ => w := fun x hx => by
    have h1 := hu hc0 hx fun j => (mem_cube.1 hx j).1
    rw [h0] at h1
    rw [Real.norm_of_nonneg h1]
    refine hu hx hcw fun j => ?_
    have := (mem_cube.1 hx j).2
    rw [hw] at this; exact_mod_cast this
  have hae : ∀ n, ∀ᵐ x ∂(Measure.pi fun _ : Fin n => D.law), x ∈ cube n D.ω := fun n => by
    have h1 : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => D.law), ∀ j, x j ∈ closedSupport D.ω :=
      ae_all_iff.2 fun j => ae_pi_of_ae (μ := fun _ : Fin n => D.law)
        (D.ae_mem_openSupport.mono fun _ h => openSupport_subset_closedSupport _ h)
    exact h1.mono fun x hx => mem_cube.2 hx
  exact
  { meas := hm
    symm := hs
    mono := hu
    zero := h0
    int := Integrable.of_bound hm.aestronglyMeasurable _ ((hae _).mono hb)
    int_slice := fun t ht => Integrable.of_bound (hm.comp ((measurable_fin_cons (k + 1)).comp
      measurable_prodMk_left)).aestronglyMeasurable (u fun _ => w)
      ((hae _).mono fun x hx => hb _ (cons_mem_cube.2 ⟨ht, hx⟩)) }

variable {D : ValueDist} {k : ℕ} {u : (Fin (k + 2) → ℝ) → ℝ} (h : IndepValues D k u)

/-- The signals are independent draws from `D`. -/
theorem indepModel_law : (indepModel h).law = Measure.pi fun _ => D.law :=
  (pi_law_eq_withDensity D).symm

theorem indepModel_marg (t : ℝ) : (indepModel h).marg t = D.f t := by
  change ∫ w : Fin (k + 1) → ℝ, ∏ i, D.f ((Fin.cons t w : Fin (k + 2) → ℝ) i) = _
  simp only [Fin.prod_univ_succ (n := k + 1), Fin.cons_zero, Fin.cons_succ]
  rw [integral_const_mul, integral_prod_density, mul_one]

theorem indepModel_mem_types {t : ℝ} : t ∈ (indepModel h).types ↔ 0 < D.f t := by
  rw [SymmetricModel.mem_types, indepModel_marg]

theorem indepModel_open_subset {t : ℝ} (ht : t ∈ openSupport D.ω) : t ∈ (indepModel h).types :=
  (indepModel_mem_types h).2 (D.f_pos t ht.1 ht.2)

/-- The own signal contains no information about the others. -/
theorem indepModel_belief {t : ℝ} (ht : t ∈ (indepModel h).types) :
    (indepModel h).belief t = Measure.pi fun _ => D.law := by
  rw [pi_law_eq_withDensity, SymmetricModel.belief]
  congr 1
  funext w
  rw [indepModel_marg]
  have hp := (indepModel_mem_types h).1 ht
  change ENNReal.ofReal ((∏ i, D.f ((Fin.cons t w : Fin (k + 2) → ℝ) i)) / D.f t) = _
  simp only [Fin.prod_univ_succ (n := k + 1), Fin.cons_zero, Fin.cons_succ]
  rw [mul_div_cancel_left₀ _ hp.ne']

/-- `G(· | t) = G` is the law of the highest of `N - 1` independent draws. -/
theorem indepModel_highestLaw {t : ℝ} (ht : t ∈ (indepModel h).types) :
    (indepModel h).highestLaw t = orderStatLaw D.law (k + 1) 1 := by
  rw [SymmetricModel.highestLaw, indepModel_belief h ht]; rfl

/-- `G(y | t) = F(y)^{N-1}`. -/
theorem indepModel_highestCdf {t : ℝ} (ht : t ∈ (indepModel h).types) (y : ℝ) :
    (indepModel h).highestCdf t y = D.F y ^ (k + 1) := by
  rw [SymmetricModel.highestCdf, indepModel_highestLaw h ht,
    ← highestDist_law D (Nat.le_add_left 1 k), ← ValueDist.F_eq_measureReal, highestDist_F]

theorem indepModel_pairMass (t s : ℝ) :
    (indepModel h).pairMass t s = D.f t * (D.f s * D.F s ^ k) := by
  have e1 : (volume : Measure (Fin k → ℝ)).restrict (Set.Iic fun _ => s) =
      Measure.pi fun _ => volume.restrict (Set.Iic s) := by
    rw [← Set.pi_univ_Iic, volume_pi, Measure.restrict_pi_pi]
  change ∫ z in Set.Iic (fun _ : Fin k => s),
    ∏ i, D.f ((Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ) : Fin (k + 2) → ℝ) i) = _
  simp only [Fin.prod_univ_succ (n := k + 1), Fin.prod_univ_succ (n := k), Fin.cons_zero,
    Fin.cons_succ]
  rw [integral_const_mul, integral_const_mul, e1,
    integral_fintype_prod_eq_prod (fun _ : Fin k => D.f)]
  simp [ValueDist.F]

theorem indepModel_finiteAt (t s : ℝ) : (indepModel h).FiniteAt t s := by
  change IntegrableOn (fun z : Fin k → ℝ =>
    ∏ i, D.f ((Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ) : Fin (k + 2) → ℝ) i)) _
  simp only [Fin.prod_univ_succ (n := k + 1), Fin.prod_univ_succ (n := k), Fin.cons_zero,
    Fin.cons_succ]
  exact (((Integrable.fintype_prod fun _ : Fin k => D.f_int).const_mul _).const_mul _).integrableOn

/-- `g(t | t) / G(t | t) = (N - 1) f(t) / F(t)`. -/
theorem indepModel_hazard {t : ℝ} (ht : t ∈ openSupport D.ω) :
    (indepModel h).hazard t = (k + 1) * D.f t / D.F t := by
  have hp := D.f_pos t ht.1 ht.2
  have hF := D.F_pos ht.1
  rw [SymmetricModel.hazard, indepModel_highestCdf h (indepModel_open_subset h ht),
    SymmetricModel.highestDensity, indepModel_pairMass, indepModel_marg, pow_succ]
  field_simp

theorem mem_open_of_mem_Ioo {ω : EReal} {a b t : ℝ} (ha : 0 ≤ a) (hb : b ∈ closedSupport ω)
    (ht : t ∈ Set.Ioo a b) : t ∈ openSupport ω :=
  ⟨ha.trans_lt ht.1, lt_of_lt_of_le (by exact_mod_cast ht.2) hb.2⟩

theorem indepModel_hazard_int {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ∈ closedSupport D.ω) :
    IntervalIntegrable (indepModel h).hazard volume a b := by
  have h1 : IntervalIntegrable (fun t => (D.F t)⁻¹ * ((k + 1) * D.f t)) volume a b := by
    refine (D.f_int.intervalIntegrable.const_mul _).continuousOn_mul ?_
    refine D.F_continuous.continuousOn.inv₀ fun t ht => ?_
    rw [Set.uIcc_of_le hab] at ht
    exact (D.F_pos (ha.trans_le ht.1)).ne'
  refine h1.congr_ae ?_
  rw [Set.uIoc_of_le hab, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [indepModel_hazard h (mem_open_of_mem_Ioo ha.le hb ht), div_eq_inv_mul]

/-- **The regularity conditions of the first-price auction hold** for independent signals, whatever
the distribution. -/
theorem indepModel_regular : (indepModel h).FirstPriceRegular where
  types _ ht := indepModel_open_subset h ht
  cdf_pos t ht := by
    rw [indepModel_highestCdf h (indepModel_open_subset h ht)]
    exact pow_pos (D.F_pos ht.1) _
  finite t _ := indepModel_finiteAt h t t
  hazard_int _ _ ha hab hb := indepModel_hazard_int h ha hab ((indepModel h).types_subset hb)

/-- For independent signals `L(· | x)` is a distribution function at every `x` in `[0, ω]`. -/
theorem indepModel_mem_bidDomain {x : ℝ} (hx : x ∈ closedSupport D.ω) :
    x ∈ (indepModel h).bidDomain :=
  ⟨hx, fun h0 => indepModel_hazard_int h (half_pos h0) (half_le_self h0.le) hx⟩

/-- **`L(y | x) = G(y) / G(x)` for independent signals** (Krishna, p. 96), for `0 < y ≤ x`. -/
theorem claim_6_lossCdf_independent {y x : ℝ} (hy : 0 < y) (hyx : y ≤ x)
    (hx : x ∈ closedSupport D.ω) :
    (indepModel h).lossCdf y x = D.F y ^ (k + 1) / D.F x ^ (k + 1) := by
  have hFy := D.F_pos hy
  have hFx := D.F_pos (hy.trans_le hyx)
  have hpos : ∀ t ∈ Set.Icc y x, 0 < D.F t := fun t ht => D.F_pos (hy.trans_le ht.1)
  have h1 : ∫ t in y..x, (indepModel h).hazard t =
      (k + 1) * Real.log (D.F x) - (k + 1) * Real.log (D.F y) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hyx
      (f := fun t => (k + 1) * Real.log (D.F t))
      (continuousOn_const.mul (D.F_continuous.continuousOn.log fun t ht => (hpos t ht).ne'))
      (fun t ht => ?_) (indepModel_hazard_int h hy hyx hx)
    have hto := mem_open_of_mem_Ioo hy.le hx ht
    rw [indepModel_hazard h hto, mul_div_assoc]
    exact ((D.hasDerivAt_F hto).log (hpos t (Set.Ioo_subset_Icc_self ht)).ne').const_mul _
  rw [SymmetricModel.equation_6_7 hy hyx]
  change Real.exp (-∫ t in y..x, (indepModel h).hazard t) = _
  rw [h1, neg_sub, Real.exp_sub]
  have e : ∀ z, 0 < D.F z →
      Real.exp ((k + 1) * Real.log (D.F z)) = D.F z ^ (k + 1) := fun z hz => by
    have h2 := Real.exp_nat_mul (Real.log (D.F z)) (k + 1)
    rw [Real.exp_log hz] at h2
    rw [← h2]
    push_cast
    rfl
  rw [e y hFy, e x hFx]

/-- For independent signals `L(· | x)` is the law of `Y₁` given `Y₁ < x`, the highest of `N - 1`
independent draws conditional on being below `x`. -/
theorem indepModel_lossLaw_eq {x : ℝ} (hxc : x ∈ closedSupport D.ω) (hx0 : 0 < x) :
    (indepModel h).lossLaw x =
      ProbabilityTheory.cond (orderStatLaw D.law (k + 1) 1) (Set.Iio x) := by
  obtain ⟨p1, -, c1, -⟩ := SymmetricModel.lossCdf_isDistribution (indepModel_regular h) hx0
    (indepModel_mem_bidDomain h hxc)
  rw [← highestDist_law D (Nat.le_add_left 1 k)]
  set E := highestDist D (k + 1) (Nat.le_add_left 1 k)
  have hE : ∀ y, E.F y = D.F y ^ (k + 1) := highestDist_F D _
  have := E.isProbabilityMeasure_law
  have hFx : 0 < E.F x := by rw [hE]; exact pow_pos (D.F_pos hx0) _
  have h0 : E.law (Set.Iio x) ≠ 0 := fun hc => by
    have h1 := E.law_real_Iio x
    rw [measureReal_def, hc] at h1
    exact hFx.ne h1
  have p2 := ProbabilityTheory.cond_isProbabilityMeasure h0
  refine Measure.ext_of_Iic _ _ fun y => ?_
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
  refine (c1 y).trans ?_
  rw [ProbabilityTheory.cond_apply measurableSet_Iio, ENNReal.toReal_mul, ENNReal.toReal_inv]
  have h2 : (E.law (Set.Iio x)).toReal = E.F x := E.law_real_Iio x
  rw [h2]
  rcases le_or_gt x y with hxy | hxy
  · rw [Set.inter_eq_left.2 (show Set.Iio x ⊆ Set.Iic y from fun z hz =>
      Set.mem_Iic.2 ((le_of_lt hz).trans hxy)), h2,
      inv_mul_cancel₀ hFx.ne']
    simp only [SymmetricModel.lossCdf, rateCdf, not_le.2 (hx0.trans_le hxy), hxy, ↓reduceIte]
  rw [Set.inter_eq_right.2 (show Set.Iic y ⊆ Set.Iio x from fun z hz => lt_of_le_of_lt hz hxy)]
  change _ = (E.F x)⁻¹ * E.law.real (Set.Iic y)
  rw [← E.F_eq_measureReal, hE, hE]
  rcases le_or_gt y 0 with hy | hy
  · rw [D.F_eq_zero hy, zero_pow (Nat.succ_ne_zero k), mul_zero]
    simp only [SymmetricModel.lossCdf, rateCdf, hy, ↓reduceIte]
  · rw [claim_6_lossCdf_independent h hy hxy.le hxc, div_eq_inv_mul]

/-- For independent signals `L(· | x) = K(· | x)`: both are the law of `Y₁` given `Y₁ < x`. -/
theorem indepModel_lossLaw {x : ℝ} (hx : x ∈ (indepModel h).types) (hx0 : 0 < x) :
    (indepModel h).lossLaw x = (indepModel h).lowerLaw x := by
  have hR := indepModel_regular h
  have hxc := (indepModel h).types_subset hx
  have hG := SymmetricModel.highestCdf_pos_of_types hR hx hx0
  obtain ⟨p1, -, c1, -⟩ := SymmetricModel.lossCdf_isDistribution hR hx0
    (indepModel_mem_bidDomain h hxc)
  obtain ⟨p2, c2, -⟩ := SymmetricModel.equation_6_9 hx hG
  refine Measure.ext_of_Iic _ _ fun y => ?_
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
  refine (c1 y).trans (Eq.trans ?_ (c2 y).symm)
  rw [SymmetricModel.lowerCdf, indepModel_highestCdf h hx, indepModel_highestCdf h hx]
  rcases le_or_gt y 0 with hy | hy
  · rw [min_eq_left (hy.trans hx0.le), D.F_eq_zero hy, zero_pow (Nat.succ_ne_zero k), zero_div]
    simp only [SymmetricModel.lossCdf, rateCdf, hy, ↓reduceIte]
  rcases le_or_gt x y with hxy | hxy
  · rw [min_eq_right hxy, div_self (pow_pos (D.F_pos hx0) _).ne']
    simp only [SymmetricModel.lossCdf, rateCdf, not_le.2 hy, hxy, ↓reduceIte]
  · rw [min_eq_left hxy.le, claim_6_lossCdf_independent h hy hxy.le hxc]

/-- **The first-price auction with independent signals** (Krishna, p. 96, there for private values):
`β^I(x) = E[v(Y₁, Y₁) | Y₁ < x]`. The bid is the expected payment on winning in the second-price
auction, so the two auctions, and the English auction, have the same expected revenue: Proposition
6.5 holds with equality. -/
theorem claim_6_firstPrice_independent {v : ℝ → ℝ → ℝ} (hv : (indepModel h).IsReducedValue v) :
    (∀ x ∈ (indepModel h).types, 0 < x →
      (indepModel h).firstPriceBid v x = ∫ y, v y y ∂((indepModel h).lowerLaw x)) ∧
    ((indepModel h).StrictTogether →
      (indepModel h).firstPriceRevenue v = (indepModel h).secondPriceRevenue v ∧
      (indepModel h).englishRevenue = (indepModel h).secondPriceRevenue v) := by
  have hR := indepModel_regular h
  have h1 : ∀ x ∈ (indepModel h).types, 0 < x →
      (indepModel h).firstPriceBid v x = ∫ y, v y y ∂((indepModel h).lowerLaw x) :=
    fun x hx hx0 => by
      rw [SymmetricModel.firstPriceBid_eq (SymmetricModel.mem_bidDomain_of_types hR hx),
        indepModel_lossLaw h hx hx0]
  refine ⟨h1, fun hu => ⟨?_, SymmetricModel.claim_6_equality_independent hu hR.hasPosDiag hv
    (p := D.f) fun x => rfl⟩⟩
  have hs := hv.strictMonoOn_diag hu hR.hasPosDiag
  rw [SymmetricModel.firstPriceRevenue_eq hv hR hs,
    SymmetricModel.secondPriceRevenue_eq hv hR.hasPosDiag hs]
  congr 1
  have hof : ∀ g : (Fin (k + 2) → ℝ) → ℝ, (fun x => g (ownFirst 0 x)) = g := fun g => by
    funext x; rw [ownFirst_first]
  have e1 := ((indepModel h).integral_law_eq 0 (h := SymmetricModel.payIf ((indepModel h).firstPay
      v))
    (by rw [hof]; exact (SymmetricModel.firstPay_le_secondPay hv hR).1)).2
  have e2 := ((indepModel h).integral_law_eq 0 (h := SymmetricModel.payIf ((indepModel
      h).secondPay v))
    (by rw [hof]; exact (SymmetricModel.secondPay_le_englishPay hv hR.hasPosDiag).1)).2
  rw [hof] at e1 e2
  rw [e1, e2]
  refine integral_congr_ae ?_
  have h0 : ∀ᵐ t ∂((indepModel h).law.map fun x => x 0), t ≠ 0 := by
    have hac : (indepModel h).law.map (fun x => x 0) ≪ volume :=
      ((indepModel h).law_absolutelyContinuous.map (measurable_pi_apply 0)).trans
        (Measure.quasiMeasurePreserving_eval (fun _ : Fin (k + 2) => (volume : Measure ℝ)) 0).2
    exact measure_eq_zero_iff_ae_notMem.1 (hac (measure_singleton 0))
  filter_upwards [(indepModel h).ae_mem_types 0, h0] with t ht ht0
  have htp : 0 < t := lt_of_le_of_ne ((indepModel h).types_subset ht).1 fun hc => ht0 hc.symm
  have hG := SymmetricModel.highestCdf_pos_of_types hR ht htp
  rw [(SymmetricModel.firstPay_interim_le hv hR ht).1, SymmetricModel.secondPay_interim hv ht,
    h1 t ht htp, (SymmetricModel.equation_6_9 ht hG).2.2.2 fun y => v y y,
    div_mul_cancel₀ _ hG.ne']

/-- **Proposition 6.3 generalizes Proposition 2.2** (Krishna, p. 96). With independent private
values `v(x, y) = x`, and the strategy of Proposition 6.3 is `β^I(x) = E[Y₁ | Y₁ < x]`, the
strategy of Chapter 2, at all types. The expected revenues are those of Chapter 2, where the
second-price auction has the equilibrium `β^II(x) = x`. -/
theorem claim_6_firstPrice_private (hD : Integrable (fun x => x) D.law) (k : ℕ) :
    (∀ x ∈ closedSupport D.ω, (indepModel (indepValues_private D hD k)).firstPriceBid
        (fun x _ => x) x = PrivateValues.firstPriceBid D (k + 2) x) ∧
      (indepModel (indepValues_private D hD k)).IsReducedValue (fun x _ => x) ∧
      ∀ (A : Format (Fin (k + 2))) (β : ℝ → ℝ),
        (indepModel (indepValues_private D hD k)).expRevenue A β =
          A.expRevenue (fun _ => D.law) fun _ => β := by
  set h := indepValues_private D hD k
  have hv : (indepModel h).IsReducedValue (fun x _ => x) :=
    SymmetricModel.isReducedValue_private fun x _ => rfl
  refine ⟨fun x hx => ?_, hv, fun A β => ?_⟩
  · rcases hx.1.eq_or_lt with h0 | h0
    · rw [← h0, (SymmetricModel.firstPriceBid_properties hv (indepModel_regular h)).1,
        PrivateValues.firstPriceBid_of_nonpos D (Nat.le_add_left 2 k) le_rfl]
    · rw [SymmetricModel.firstPriceBid_eq (indepModel_mem_bidDomain h hx),
        indepModel_lossLaw_eq h hx h0]
      rfl
  · rw [SymmetricModel.expRevenue, indepModel_law]; rfl

end Krishna.InterdependentValues
