/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentValues.RevenueRanking

/-!
# Building symmetric models with bounded signals, and two bidders

Tools for the examples of Krishna, *Auction Theory*, Chapter 6.

* `BoundedData`, `boundedModel`: the symmetric model for signals in `[0, w]` with `w` finite. The
  values are then bounded, so all integrability conditions hold.
* `PairData`, `pairModel`: two bidders, with the joint density `φ` of `(X₁, X₂)` and the value
  `V₁ = q(X₁, X₂)`. Here `Y₁ = X₂` and `v = q`.
* `pairModel_marg`, `pairModel_highestCdf`, `pairModel_hazard`: the marginal density, `G(y | x)` and
  `g(x | x) / G(x | x)` as integrals of `φ`.
* `pairModel_revenue`: the expected revenues of the first-price and the second-price auction as
  integrals over the triangle `y < x`.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-- Being a symmetric equilibrium depends only on the bids at signals in `[0, ω]`. -/
theorem SymmetricModel.IsSymmetricEq.congr {k : ℕ} {M : SymmetricModel k} {A : Format (Fin (k + 2))}
    {β β' : ℝ → ℝ} (h : M.IsSymmetricEq A β) (he : ∀ x ∈ closedSupport M.ω, β x = β' x) :
    M.IsSymmetricEq A β' := by
  intro i t ht b
  have key : ∀ b, (M.auction A).interim (fun _ => β') i t b =
      (M.auction A).interim (fun _ => β) i t b := fun b => by
    refine integral_congr_ae ?_
    filter_upwards [M.ae_post_mem_cube ht i] with x hx
    have : playAt (fun _ => β') x = playAt (fun _ => β) x :=
      funext fun j => (he _ (mem_cube.1 hx j)).symm
    simp only [IncompleteGame.devPayoff, this]
  have h1 := h i t ht b
  simp only [he t (M.types_subset ht)] at h1
  rw [key, key]
  exact h1

/-- The assumptions of the symmetric model when the signals lie in `[0, w]` with `w` finite. -/
structure BoundedData (k : ℕ) (w : ℝ) (f u : (Fin (k + 2) → ℝ) → ℝ) : Prop where
  pos : 0 < w
  f_meas : Measurable f
  f_nonneg : ∀ x, 0 ≤ f x
  f_one : ∫ x, f x = 1
  f_symm : SymmetricDensity f
  f_aff : Affiliated f
  f_zero : ∀ x, (∃ i, x i ∉ Set.Icc 0 w) → f x = 0
  u_meas : Measurable u
  u_symm : ∀ (σ : Equiv.Perm (Fin (k + 1))) x y, u (Fin.cons x (y ∘ σ)) = u (Fin.cons x y)
  u_mono : ∀ x y, (∀ i, x i ∈ Set.Icc 0 w) → (∀ i, y i ∈ Set.Icc 0 w) → x ≤ y → u x ≤ u y
  u_zero : u (fun _ => 0) = 0

namespace BoundedData

variable {k : ℕ} {w : ℝ} {f u : (Fin (k + 2) → ℝ) → ℝ}

theorem abs_le (h : BoundedData k w f u) (x : Fin (k + 2) → ℝ) :
    ‖u x * f x‖ ≤ ‖u (fun _ => w) * f x‖ := by
  by_cases hx : ∃ i, x i ∉ Set.Icc 0 w
  · rw [h.f_zero x hx, mul_zero, mul_zero]
  · push Not at hx
    have h0 : (0 : ℝ) ∈ Set.Icc 0 w := ⟨le_rfl, h.pos.le⟩
    have hw : w ∈ Set.Icc 0 w := ⟨h.pos.le, le_rfl⟩
    have h1 := h.u_mono _ _ (fun _ => h0) hx fun i => (hx i).1
    have h2 := h.u_mono _ _ hx (fun _ => hw) fun i => (hx i).2
    rw [h.u_zero] at h1
    rw [norm_mul, norm_mul, Real.norm_of_nonneg h1, Real.norm_of_nonneg (h1.trans h2)]
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

end BoundedData

/-- **The symmetric model for signals in a bounded interval `[0, w]`.** -/
noncomputable def boundedModel {k : ℕ} {w : ℝ} {f u : (Fin (k + 2) → ℝ) → ℝ}
    (h : BoundedData k w f u) : SymmetricModel k where
  ω := (w : EReal)
  f := f
  u := u
  ω_pos := by exact_mod_cast h.pos
  f_meas := h.f_meas
  f_nonneg := h.f_nonneg
  f_one := h.f_one
  f_symm := h.f_symm
  f_aff := h.f_aff
  f_zero x hx := h.f_zero x <| by
    by_contra hc
    push Not at hc
    exact hx (mem_cube.2 fun i => by rw [closedSupport_coe]; exact hc i)
  u_meas := h.u_meas
  u_symm := h.u_symm
  u_mono x hx y hy hxy := h.u_mono x y
    (fun i => by have := mem_cube.1 hx i; rwa [closedSupport_coe] at this)
    (fun i => by have := mem_cube.1 hy i; rwa [closedSupport_coe] at this) hxy
  u_zero := h.u_zero
  u_int := by
    have hf : Integrable f := not_imp_comm.1 integral_undef (by rw [h.f_one]; exact one_ne_zero)
    exact (hf.const_mul (u fun _ => w)).mono (h.u_meas.mul h.f_meas).aestronglyMeasurable
      (.of_forall h.abs_le)
  u_int_slice t ht := by
    have hf : Integrable fun z : Fin (k + 1) → ℝ => f (Fin.cons t z) :=
      not_imp_comm.1 integral_undef ht.ne'
    have hm : Measurable fun z : Fin (k + 1) → ℝ => (Fin.cons t z : Fin (k + 2) → ℝ) :=
      (measurable_fin_cons (k + 1)).comp measurable_prodMk_left
    exact (hf.const_mul (u fun _ => w)).mono
      ((h.u_meas.comp hm).mul (h.f_meas.comp hm)).aestronglyMeasurable
      (.of_forall fun z => h.abs_le _)

/-- Two bidders with signals in `[0, w]`: the joint density `φ` of the signals, and the value
`q(x, y)` of a bidder with signal `x` whose rival has the signal `y`. -/
structure PairData (w : ℝ) (φ q : ℝ × ℝ → ℝ) : Prop where
  pos : 0 < w
  meas : Measurable φ
  nonneg : ∀ p, 0 ≤ φ p
  one : ∫ p, φ p = 1
  symm : ∀ a b, φ (a, b) = φ (b, a)
  aff : Affiliated φ
  zero : ∀ a b, (a ∉ Set.Icc 0 w ∨ b ∉ Set.Icc 0 w) → φ (a, b) = 0
  q_meas : Measurable q
  q_mono : ∀ a a' b b', 0 ≤ a → a ≤ a' → a' ≤ w → 0 ≤ b → b ≤ b' → b' ≤ w → q (a, b) ≤ q (a', b')
  q_zero : q (0, 0) = 0

theorem measurable_pairOf : Measurable fun x : Fin 2 → ℝ => (x 0, x 1) :=
  (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)

/-- A function of two variables that does not depend on their order, as a density of a profile. -/
theorem symmetricDensity_pair {φ : ℝ × ℝ → ℝ} (h : ∀ a b, φ (a, b) = φ (b, a)) :
    SymmetricDensity fun x : Fin 2 → ℝ => φ (x 0, x 1) := fun σ x => by
  have h01 : σ 0 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
  have h2 : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by omega
  rcases h2 with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · simp only [h0, h1]
  · simp only [h0, h1]; exact h _ _

theorem PairData.boundedData {w : ℝ} {φ q : ℝ × ℝ → ℝ} (h : PairData w φ q) :
    BoundedData 0 w (fun x => φ (x 0, x 1)) fun x => q (x 0, x 1) where
  pos := h.pos
  f_meas := h.meas.comp measurable_pairOf
  f_nonneg _ := h.nonneg _
  f_one := by
    rw [← h.one]
    exact (volume_preserving_finTwoArrow ℝ).integral_comp
      (MeasurableEquiv.finTwoArrow).measurableEmbedding φ
  f_symm := symmetricDensity_pair h.symm
  f_aff := h.aff.comp (φ := fun x : Fin 2 → ℝ => (x 0, x 1)) (fun _ _ => rfl) fun _ _ => rfl
  f_zero x hx := by
    obtain ⟨i, hi⟩ := hx
    refine h.zero _ _ ?_
    revert hi
    refine Fin.cases Or.inl (fun l hl => Or.inr ?_) i
    rwa [Subsingleton.elim l 0] at hl
  u_meas := h.q_meas.comp measurable_pairOf
  u_symm σ x y := by
    have : y ∘ σ = y := funext fun i => congrArg y (Fin.ext (by omega))
    rw [this]
  u_mono x y hx hy hxy := h.q_mono _ _ _ _ (hx 0).1 (hxy 0) (hy 0).2 (hx 1).1 (hxy 1) (hy 1).2
  u_zero := h.q_zero

/-- **The symmetric model with two bidders.** -/
noncomputable def pairModel {w : ℝ} {φ q : ℝ × ℝ → ℝ} (h : PairData w φ q) : SymmetricModel 0 :=
  boundedModel h.boundedData

variable {w : ℝ} {φ q : ℝ × ℝ → ℝ} (h : PairData w φ q)

theorem pairModel_closed {x : ℝ} : x ∈ closedSupport (pairModel h).ω ↔ 0 ≤ x ∧ x ≤ w := by
  change x ∈ closedSupport (w : EReal) ↔ _
  rw [closedSupport_coe]; rfl

theorem pairModel_open {x : ℝ} : x ∈ openSupport (pairModel h).ω ↔ 0 < x ∧ x < w := by
  change (0 < x ∧ (x : EReal) < (w : EReal)) ↔ _
  rw [EReal.coe_lt_coe_iff]

theorem pairModel_pairMass (t s : ℝ) : (pairModel h).pairMass t s = φ (t, s) := by
  have h1 : (Set.Iic (fun _ : Fin 0 => s)) = Set.univ :=
    Set.eq_univ_of_forall fun z => Set.mem_Iic.2 fun i => i.elim0
  rw [SymmetricModel.pairMass, h1, setIntegral_univ]
  refine (integral_congr_ae (g := fun _ => φ (t, s)) (.of_forall fun z => rfl)).trans ?_
  rw [integral_const, volume_pi, measureReal_def, Measure.pi_univ]
  simp

/-- An integral over the signals of the single rival. -/
theorem integral_fin_one (g : ℝ → ℝ) : ∫ z : Fin 1 → ℝ, g (z 0) = ∫ s, g s :=
  (volume_preserving_funUnique (Fin 1) ℝ).integral_comp
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding g

theorem pairModel_marg (t : ℝ) : (pairModel h).marg t = ∫ s, φ (t, s) :=
  integral_fin_one fun s => φ (t, s)

theorem pairModel_finite (t s : ℝ) : (pairModel h).FiniteAt t s := by
  have h1 : IntegrableOn (fun _ : Fin 0 → ℝ => φ (t, s)) (Set.Iic fun _ => s) :=
    (integrable_const _).integrableOn
  exact h1

theorem pairModel_highestDensity (t s : ℝ) :
    (pairModel h).highestDensity t s = φ (t, s) / ∫ s, φ (t, s) := by
  rw [SymmetricModel.highestDensity, pairModel_pairMass, pairModel_marg]
  simp

/-- `G(y | t)` for a type `t`. -/
theorem pairModel_highestCdf {t : ℝ} (ht : t ∈ (pairModel h).types) (y : ℝ) :
    (pairModel h).highestCdf t y = (∫ s in Set.Iic y, φ (t, s)) / ∫ s, φ (t, s) := by
  rw [SymmetricModel.highestCdf_eq_integral ht]
  simp only [pairModel_highestDensity]
  exact integral_div _ _

/-- `g(t | t) / G(t | t)` for a type `t`. -/
theorem pairModel_hazard {t : ℝ} (ht : t ∈ (pairModel h).types) :
    (pairModel h).hazard t = φ (t, t) / ∫ s in Set.Iic t, φ (t, s) := by
  have h1 : 0 < ∫ s, φ (t, s) := by rw [← pairModel_marg h]; exact ht
  rw [SymmetricModel.hazard, pairModel_highestDensity, pairModel_highestCdf h ht,
    div_div_div_cancel_right₀ h1.ne']

/-- **`v(x, y) = q(x, y)`** for two bidders. -/
theorem pairModel_value : (pairModel h).IsReducedValue fun x y => q (x, y) :=
  SymmetricModel.isReducedValue_two _

theorem pairModel_val (x : Fin 2 → ℝ) :
    (pairModel h).val 0 x = q (x 0, x 1) ∧ (pairModel h).val 1 x = q (x 1, x 0) := ⟨rfl, rfl⟩

/-- Expectations over the signals. -/
theorem pairModel_integral (g : ℝ × ℝ → ℝ) :
    ∫ x, g (x 0, x 1) ∂(pairModel h).law = ∫ p, g p * φ p ∧
      (Integrable (fun x : Fin 2 → ℝ => g (x 0, x 1)) (pairModel h).law ↔
        Integrable fun p => g p * φ p) := by
  have hm := h.meas.comp measurable_pairOf
  have mp := volume_preserving_finTwoArrow ℝ
  constructor
  · refine (integral_withDensity_ofReal_eq hm (fun _ => h.nonneg _) _).trans ?_
    exact mp.integral_comp (MeasurableEquiv.finTwoArrow).measurableEmbedding fun p => g p * φ p
  · refine (integrable_withDensity_ofReal_iff hm (fun _ => h.nonneg _) _).trans ?_
    exact mp.integrable_comp_emb (MeasurableEquiv.finTwoArrow).measurableEmbedding
      (g := fun p => g p * φ p)

/-- An integral over the plane as an iterated integral over the triangle `y < x`, for a symmetric
integrand. -/
theorem integral_triangle {g : ℝ × ℝ → ℝ} (hg : Integrable g) (hs : ∀ a b, g (a, b) = g (b, a)) :
    ∫ p, g p = 2 * ∫ x, ∫ y in Set.Iio x, g (x, y) := by
  set A : Set (ℝ × ℝ) := {p | p.2 < p.1}
  set B : Set (ℝ × ℝ) := {p | p.1 < p.2}
  have hA : MeasurableSet A := measurableSet_lt measurable_snd measurable_fst
  have hB : MeasurableSet B := measurableSet_lt measurable_fst measurable_snd
  have hd : volume {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_eq_fun measurable_fst
      measurable_snd)]
    refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun x => ?_)
    have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
    change volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0
    rw [this]; simp
  have hAB : (A ∪ B : Set (ℝ × ℝ)) =ᵐ[volume] Set.univ := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hd] with p hp
    refine propext ⟨fun _ => trivial, fun _ => ?_⟩
    exact (lt_or_gt_of_ne hp).symm
  have hdis : Disjoint A B := Set.disjoint_left.2 fun p h1 h2 => lt_asymm (a := p.1) h2 h1
  have e1 : ∫ p, g p = (∫ p in A, g p) + ∫ p in B, g p := by
    rw [← setIntegral_univ, ← setIntegral_congr_set hAB,
      setIntegral_union hdis hB hg.integrableOn hg.integrableOn]
  have e2 : ∫ p in B, g p = ∫ p in A, g p := by
    have := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).setIntegral_preimage_emb
        MeasurableEquiv.prodComm.measurableEmbedding g A
    rw [Measure.volume_eq_prod, ← this]
    exact setIntegral_congr_fun hB fun p _ => (hs _ _).symm
  have e3 : ∫ p in A, g p = ∫ x, ∫ y in Set.Iio x, g (x, y) := by
    rw [← integral_indicator hA, Measure.volume_eq_prod, integral_prod _ (hg.indicator hA)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only
    rw [← integral_indicator measurableSet_Iio]
    rfl
  rw [e1, e2, e3]; ring

/-- The two order statistics of two numbers. -/
theorem orderStat_pair (b : Fin 2 → ℝ) :
    orderStat 1 b = max (b 0) (b 1) ∧ orderStat 2 b = min (b 0) (b 1) := by
  rcases le_total (b 0) (b 1) with h | h
  · have hj : ∀ j, b j ≤ b 1 := fun j => Fin.cases h (fun l => by rw [Subsingleton.elim l 0]; rfl) j
    rw [orderStat_one_eq_of_forall_le hj, max_eq_right h, min_eq_left h,
      ← highestRival_eq_orderStat_two hj]
    refine ⟨rfl, le_antisymm ((highestRival_le_iff _ _ _).2 fun j hj => ?_)
      (le_highestRival b (by decide))⟩
    rw [show j = 0 by omega]
  · have hj : ∀ j, b j ≤ b 0 := fun j =>
      Fin.cases le_rfl (fun l => by rw [Subsingleton.elim l 0]; exact h) j
    rw [orderStat_one_eq_of_forall_le hj, max_eq_left h, min_eq_right h,
      ← highestRival_eq_orderStat_two hj]
    refine ⟨rfl, le_antisymm ((highestRival_le_iff _ _ _).2 fun j hj => ?_)
      (le_highestRival b (by decide))⟩
    rw [show j = 1 by omega]

/-- Expected revenues with two bidders who follow `β ≥ 0`: the higher bid in the first-price
auction, and the lower bid in the second-price auction. -/
theorem pairModel_revenue {β : ℝ → ℝ} (hβ : ∀ x, 0 ≤ x → x ≤ w → 0 ≤ β x) :
    (pairModel h).expRevenue (firstPrice _ 0) β = ∫ p, max (β p.1) (β p.2) * φ p ∧
      (pairModel h).expRevenue (secondPrice _ 0) β = ∫ p, min (β p.1) (β p.2) * φ p := by
  have h0 : ∀ᵐ x ∂(pairModel h).law, ∀ j, 0 ≤ β (x j) :=
    (pairModel h).ae_law_mem_cube.mono fun x hx j =>
      have := (pairModel_closed h).1 (mem_cube.1 hx j)
      hβ _ this.1 this.2
  constructor
  · refine Eq.trans (integral_congr_ae (h0.mono fun x hx => ?_))
      (pairModel_integral h fun p => max (β p.1) (β p.2)).1
    simp only
    rw [firstPrice_revenueAt _ hx, (orderStat_pair _).1]
  · refine Eq.trans (integral_congr_ae (h0.mono fun x hx => ?_))
      (pairModel_integral h fun p => min (β p.1) (β p.2)).1
    simp only
    rw [secondPrice_revenueAt _ hx, (orderStat_pair _).2]

/-- A bounded density has integrable slices. -/
theorem PairData.integrable_slice (h : PairData w φ q) {C : ℝ} (hC : ∀ p, φ p ≤ C) (t : ℝ) :
    Integrable fun s => φ (t, s) := by
  have h1 : IntegrableOn (fun s => φ (t, s)) (Set.Icc 0 w) :=
    Integrable.of_bound (h.meas.comp measurable_prodMk_left).aestronglyMeasurable C
      (.of_forall fun s => by rw [Real.norm_of_nonneg (h.nonneg _)]; exact hC _)
  refine (integrable_indicator_iff measurableSet_Icc).2 h1 |>.congr (.of_forall fun s => ?_)
  by_cases hs : s ∈ Set.Icc 0 w
  · exact Set.indicator_of_mem hs _
  · exact (Set.indicator_of_notMem hs _).trans (h.zero _ _ (Or.inr hs)).symm

/-- **The regularity conditions of the first-price auction** in terms of `φ`. The function `r` is
`g(t | t) / G(t | t)`. -/
theorem pairModel_regular {r : ℝ → ℝ} (hint : ∀ t, Integrable fun s => φ (t, s))
    (hpos : ∀ t, 0 < t → t < w → 0 < ∫ s in Set.Iic t, φ (t, s))
    (hr : ∀ t, 0 < t → t < w → φ (t, t) = r t * ∫ s in Set.Iic t, φ (t, s))
    (hi : ∀ a b, 0 < a → a ≤ b → b ≤ w → 0 < ∫ s, φ (b, s) → IntervalIntegrable r volume a b) :
    (pairModel h).FirstPriceRegular ∧
      ∀ t, 0 < t → t < w → t ∈ (pairModel h).types ∧ (pairModel h).hazard t = r t := by
  have h1 : ∀ t, 0 < t → t < w → t ∈ (pairModel h).types := fun t h0 h1 => by
    change 0 < (pairModel h).marg t
    rw [pairModel_marg]
    exact (hpos t h0 h1).trans_le (setIntegral_le_integral (hint t) (.of_forall fun s => h.nonneg
        _))
  have h2 : ∀ t, 0 < t → t < w → (pairModel h).hazard t = r t := fun t h0 h2 => by
    rw [pairModel_hazard h (h1 t h0 h2), hr t h0 h2, mul_div_cancel_right₀ _ (hpos t h0 h2).ne']
  refine ⟨⟨fun t ht => ?_, fun t ht => ?_, fun t _ => pairModel_finite h t t,
    fun a b ha hab hb => ?_⟩, fun t h0 h3 => ⟨h1 t h0 h3, h2 t h0 h3⟩⟩
  · obtain ⟨a, b⟩ := (pairModel_open h).1 ht
    exact h1 t a b
  · obtain ⟨a, b⟩ := (pairModel_open h).1 ht
    rw [pairModel_highestCdf h (h1 t a b)]
    refine div_pos (hpos t a b) ?_
    rw [← pairModel_marg h]; exact h1 t a b
  · have hbw := ((pairModel_closed h).1 ((pairModel h).types_subset hb)).2
    refine (hi a b ha hab hbw (by rw [← pairModel_marg h]; exact hb)).congr_ae ?_
    rw [Set.uIoc_of_le hab, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (h2 t (ha.trans ht.1) (ht.2.trans_le hbw)).symm

end Krishna.InterdependentValues
