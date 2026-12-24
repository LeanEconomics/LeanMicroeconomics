/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentValues.ValueFunction

/-!
# Reverse hazard rates of the highest signal of the others

Krishna, *Auction Theory*, equation (6.1) and §6.4 (pp. 87 and 94-95).

`g(· | t)` and `G(· | t)` are the density and the distribution function of `Y₁` given `X₁ = t`.

* `equation_6_1_le`, `equation_6_1_ge`: the reverse hazard rate `g(y | t) / G(y | t)` is
  nondecreasing in `t`, in the form in which it is used, at `y = u` against `t = u`.
* `FirstPriceRegular`: the regularity conditions for the first-price auction.
* `hazard_not_integrable`: the integral of `g(t | t) / G(t | t)` over `(0, x]` diverges. This is
  what makes `L(· | x)` a distribution function. The proof does not use `g(· | 0)`, which may not
  exist. With `R(t)` the probability that all signals are at most `t`, affiliation and symmetry give
  `R(t) ≤ N ∫₀ᵗ R(u) g(u | u) / G(u | u) du`, so the integral over `(0, t]` is at least `1 / N` for
  every `t > 0`.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-- Integrals over vectors with coordinates below `b`, first coordinate first. -/
theorem lintegral_Iic_cons {n : ℕ} {K : (Fin (n + 1) → ℝ) → ENNReal} (hK : Measurable K) (b : ℝ) :
    ∫⁻ w in Set.Iic (fun _ => b), K w =
      ∫⁻ s in Set.Iic b, ∫⁻ z in Set.Iic (fun _ : Fin n => b), K (Fin.cons s z) := by
  have mp : MeasurePreserving (fun y : Fin (n + 1) → ℝ => (y 0, Fin.tail y)) volume volume :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
  have hKc : Measurable fun q : ℝ × (Fin n → ℝ) => K (Fin.cons q.1 q.2) :=
    hK.comp (measurable_fin_cons n)
  have hB : MeasurableSet (Set.Iic b ×ˢ Set.Iic fun _ : Fin n => b) :=
    measurableSet_Iic.prod measurableSet_Iic
  have e := mp.setLIntegral_comp_preimage hB hKc
  simp only [Fin.cons_self_tail] at e
  have hs : (fun y : Fin (n + 1) → ℝ => (y 0, Fin.tail y)) ⁻¹'
      (Set.Iic b ×ˢ Set.Iic fun _ : Fin n => b) = Set.Iic fun _ => b := by
    ext y
    simp [Pi.le_def, Fin.forall_fin_succ, Fin.tail]
  rw [hs] at e
  rw [e, Measure.volume_eq_prod, setLIntegral_prod _ hKc.aemeasurable]

namespace SymmetricModel

variable {k : ℕ} (M : SymmetricModel k)

/-- The density `f` with values in `[0, ∞]`. -/
noncomputable def fE (x : Fin (k + 2) → ℝ) : ENNReal := ENNReal.ofReal (M.f x)

theorem measurable_fE : Measurable M.fE := M.f_meas.ennreal_ofReal

/-- `pairMass` with values in `[0, ∞]`. -/
noncomputable def pairE (t s : ℝ) : ENNReal :=
  ∫⁻ z in Set.Iic (fun _ : Fin k => s), M.fE (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ))

theorem measurable_pairE (t : ℝ) : Measurable (M.pairE t) := measurable_iIc_block M.measurable_fE t

theorem pairMass_eq_toReal (t s : ℝ) : M.pairMass t s = (M.pairE t s).toReal :=
  integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => M.f_nonneg _)
    (M.f_meas.comp (measurable_cons_cons t s)).aestronglyMeasurable

theorem finiteAt_iff {t s : ℝ} : M.FiniteAt t s ↔ M.pairE t s ≠ ⊤ := by
  exact (lintegral_ofReal_ne_top_iff_integrable
    (M.f_meas.comp (measurable_cons_cons t s)).aestronglyMeasurable
    (.of_forall fun _ => M.f_nonneg _)).symm

theorem measurable_cons_fE (t : ℝ) :
    Measurable fun w : Fin (k + 1) → ℝ => M.fE (Fin.cons t w) :=
  (M.measurable_cons_f t).ennreal_ofReal

/-- `(X₁, Y₁)` is affiliated. -/
theorem pairE_mul_le (a b c d : ℝ) :
    M.pairE a b * M.pairE c d ≤ M.pairE (a ⊔ c) (b ⊔ d) * M.pairE (a ⊓ c) (b ⊓ d) := by
  have hm : ∀ t s : ℝ, Measurable ((Set.Iic fun _ : Fin k => s).indicator fun z : Fin k → ℝ =>
      M.fE (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ))) := fun t s =>
    (M.measurable_fE.comp (measurable_cons_cons t s)).indicator measurableSet_Iic
  simp only [pairE, ← lintegral_indicator (measurableSet_Iic (α := Fin k → ℝ))]
  refine affiliatedLaw_volume_pi (Fin k) _ _ _ _ (hm a b) (hm c d) (hm _ _) (hm _ _) fun z z' => ?_
  by_cases hz : z ∈ Set.Iic fun _ : Fin k => b
  · by_cases hz' : z' ∈ Set.Iic fun _ : Fin k => d
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz', Set.indicator_of_mem,
        Set.indicator_of_mem]
      · unfold fE
        rw [← ENNReal.ofReal_mul (M.f_nonneg _), ← ENNReal.ofReal_mul (M.f_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ((M.f_aff _ _).trans (le_of_eq ?_))
        congr 2 <;> funext i <;> refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;>
          simp
      · exact fun i => inf_le_inf (hz i) (hz' i)
      · exact fun i => sup_le_sup (hz i) (hz' i)
    · simp [Set.indicator_of_notMem hz']
  · simp [Set.indicator_of_notMem hz]

/-- The mass of `{Y₁ ≤ z}` at `X₁ = t`, up to the factor `N - 1`. -/
noncomputable def cumE (t z : ℝ) : ENNReal := ∫⁻ s in Set.Iic z, M.pairE t s

theorem lintegral_pairE (t : ℝ) :
    (k + 1) * ∫⁻ s, M.pairE t s = ∫⁻ w : Fin (k + 1) → ℝ, M.fE (Fin.cons t w) :=
  (lintegral_fold_first (M.measurable_cons_fE t) fun σ w => by
    unfold fE; rw [M.f_symm.fin_cons]).symm

variable {M}

theorem lintegral_pairE_ne_top {t : ℝ} (ht : t ∈ M.types) : ∫⁻ s, M.pairE t s ≠ ⊤ := by
  have h := M.lintegral_pairE t
  have h2 : ∫⁻ w : Fin (k + 1) → ℝ, M.fE (Fin.cons t w) ≠ ⊤ :=
    (M.integrable_cons_f ht).lintegral_lt_top.ne
  intro hn
  rw [hn, ENNReal.mul_top (by positivity)] at h
  exact h2 h.symm

theorem ae_pairE_ne_top {t : ℝ} (ht : t ∈ M.types) : ∀ᵐ s, M.pairE t s ≠ ⊤ :=
  (ae_lt_top (M.measurable_pairE t) (lintegral_pairE_ne_top ht)).mono fun _ h => h.ne

theorem cumE_ne_top {t : ℝ} (ht : t ∈ M.types) (z : ℝ) : M.cumE t z ≠ ⊤ :=
  ne_top_of_le_ne_top (lintegral_pairE_ne_top ht) (setLIntegral_le_lintegral _ _)

/-- For a type, `pairMass` has a finite integral. -/
theorem integrable_pairMass {t : ℝ} (ht : t ∈ M.types) : Integrable (M.pairMass t) := by
  have : M.pairMass t = fun s => (M.pairE t s).toReal := funext fun s => M.pairMass_eq_toReal t s
  rw [this]
  exact integrable_toReal_of_lintegral_ne_top (M.measurable_pairE t).aemeasurable
    (lintegral_pairE_ne_top ht)

theorem setIntegral_pairMass {t : ℝ} (ht : t ∈ M.types) (z : ℝ) :
    ∫ s in Set.Iic z, M.pairMass t s = (M.cumE t z).toReal := by
  simp only [pairMass_eq_toReal]
  exact integral_toReal (M.measurable_pairE t).aemeasurable
    (ae_restrict_of_ae ((ae_pairE_ne_top ht).mono fun _ h => lt_top_iff_ne_top.2 h))

/-! ### The density and the distribution function of `Y₁` -/

/-- **`g(y | t)`**: the conditional density of `Y₁` given `X₁ = t` (Krishna, p. 88). -/
noncomputable def highestDensity (M : SymmetricModel k) (t y : ℝ) : ℝ :=
  (k + 1) * M.pairMass t y / M.marg t

/-- **`G(y | t)`**: the conditional distribution function of `Y₁` given `X₁ = t`. -/
noncomputable def highestCdf (M : SymmetricModel k) (t y : ℝ) : ℝ :=
  (M.highestLaw t).real (Set.Iic y)

theorem measurable_highestDensity (M : SymmetricModel k) (t : ℝ) :
    Measurable (M.highestDensity t) := ((M.measurable_pairMass t).const_mul _).div_const _

theorem highestDensity_nonneg {t : ℝ} (ht : t ∈ M.types) (y : ℝ) : 0 ≤ M.highestDensity t y :=
  div_nonneg (mul_nonneg (by positivity) (M.pairMass_nonneg t y)) (le_of_lt ht)

theorem integrable_highestDensity {t : ℝ} (ht : t ∈ M.types) : Integrable (M.highestDensity t) :=
  ((integrable_pairMass ht).const_mul _).div_const _

/-- `G(· | t)` has the density `g(· | t)`. -/
theorem highestLaw_eq_density {t : ℝ} (ht : t ∈ M.types) : M.highestLaw t =
    volume.withDensity fun s => ENNReal.ofReal (M.highestDensity t s) := M.highestLaw_eq ht

/-- Integrals against `G(· | t)` as integrals with the density. -/
theorem setIntegral_highestLaw {t : ℝ} (ht : t ∈ M.types) {S : Set ℝ} (hS : MeasurableSet S)
    (h : ℝ → ℝ) : ∫ s in S, h s ∂(M.highestLaw t) = ∫ s in S, h s * M.highestDensity t s := by
  rw [highestLaw_eq_density ht, restrict_withDensity hS]
  exact integral_withDensity_ofReal_eq (M.measurable_highestDensity t)
    (highestDensity_nonneg ht) _

theorem integrableOn_highestLaw_iff {t : ℝ} (ht : t ∈ M.types) {S : Set ℝ} (hS : MeasurableSet S)
    (h : ℝ → ℝ) : IntegrableOn h S (M.highestLaw t) ↔
      IntegrableOn (fun s => h s * M.highestDensity t s) S := by
  rw [IntegrableOn, highestLaw_eq_density ht, restrict_withDensity hS,
    integrable_withDensity_iff_integrable_smul₀'
      (integrable_highestDensity ht).1.aemeasurable.ennreal_ofReal.restrict
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr (.of_forall fun s => ?_)
  simp only [ENNReal.toReal_ofReal (highestDensity_nonneg ht s), smul_eq_mul]
  ring

theorem highestCdf_eq_integral {t : ℝ} (ht : t ∈ M.types) (y : ℝ) :
    M.highestCdf t y = ∫ s in Set.Iic y, M.highestDensity t s := by
  have h := setIntegral_highestLaw ht (measurableSet_Iic (a := y)) fun _ => 1
  simp only [one_mul, setIntegral_const, smul_eq_mul, mul_one] at h
  exact h

theorem highestCdf_eq {t : ℝ} (ht : t ∈ M.types) (y : ℝ) :
    M.highestCdf t y = (k + 1) * (M.cumE t y).toReal / M.marg t := by
  rw [highestCdf_eq_integral ht, ← setIntegral_pairMass ht]
  simp only [highestDensity]
  rw [integral_div, integral_const_mul]

theorem highestCdf_nonneg (t y : ℝ) : 0 ≤ M.highestCdf t y := measureReal_nonneg

theorem highestCdf_mono {t : ℝ} (ht : t ∈ M.types) : Monotone (M.highestCdf t) := fun _ _ h => by
  have := M.isProbabilityMeasure_highestLaw ht
  exact measureReal_mono (Set.Iic_subset_Iic.2 h)

/-- No mass below zero. -/
theorem highestCdf_of_nonpos {t : ℝ} (ht : t ∈ M.types) {y : ℝ} (hy : y ≤ 0) :
    M.highestCdf t y = 0 := by
  have : M.highestLaw t (Set.Iic y) = 0 := by
    refine measure_mono_null (t := {s | ¬ s ∈ closedSupport M.ω} ∪ {0}) (fun s hs => ?_)
      (measure_union_null ?_ (M.highestLaw_absolutelyContinuous t (measure_singleton 0)))
    · by_cases h : s ∈ closedSupport M.ω
      · exact Or.inr (le_antisymm (le_trans hs hy) h.1)
      · exact Or.inl h
    · exact ae_iff.1 ((M.ae_highestLaw ht).mono fun _ h => h.1)
  rw [highestCdf, measureReal_def, this, ENNReal.toReal_zero]

/-! ### Affiliation: equation (6.1) -/

theorem pairE_mul_cumE_le {x u : ℝ} (h : x ≤ u) :
    M.pairE x u * M.cumE u u ≤ M.pairE u u * M.cumE x u := by
  unfold cumE
  rw [← lintegral_const_mul _ (M.measurable_pairE u), ← lintegral_const_mul _ (M.measurable_pairE
      x)]
  refine setLIntegral_mono ((M.measurable_pairE x).const_mul _) fun s hs => ?_
  have := M.pairE_mul_le x u u s
  rwa [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 hs, inf_eq_right.2 hs] at this

theorem cumE_mul_pairE_le {x u : ℝ} (h : u ≤ x) :
    M.pairE u u * M.cumE x u ≤ M.pairE x u * M.cumE u u := by
  unfold cumE
  rw [← lintegral_const_mul _ (M.measurable_pairE u), ← lintegral_const_mul _ (M.measurable_pairE
      x)]
  refine setLIntegral_mono ((M.measurable_pairE u).const_mul _) fun s hs => ?_
  have := M.pairE_mul_le u u x s
  rwa [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 hs, inf_eq_right.2 hs] at this

/-- **Equation (6.1)** (Krishna, p. 87): for `x ≤ u` the reverse hazard rate of `G(· | x)` at `u` is
at most that of `G(· | u)`: `g(u | x) G(u | u) ≤ g(u | u) G(u | x)`. -/
theorem equation_6_1_le {x u : ℝ} (hx : x ∈ M.types) (hu : u ∈ M.types) (hf : M.FiniteAt u u)
    (h : x ≤ u) : M.highestDensity x u * M.highestCdf u u ≤
      M.highestDensity u u * M.highestCdf x u := by
  rw [highestCdf_eq hx, highestCdf_eq hu, highestDensity, highestDensity, pairMass_eq_toReal,
    pairMass_eq_toReal]
  have h1 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (M.finiteAt_iff.1 hf) (cumE_ne_top hx u)) (pairE_mul_cumE_le h)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at h1
  have hm : 0 < M.marg x := hx
  have hm' : 0 < M.marg u := hu
  calc _ = (k + 1) ^ 2 / (M.marg x * M.marg u) *
        ((M.pairE x u).toReal * (M.cumE u u).toReal) := by field_simp
    _ ≤ (k + 1) ^ 2 / (M.marg x * M.marg u) *
        ((M.pairE u u).toReal * (M.cumE x u).toReal) := by gcongr
    _ = _ := by field_simp

/-- **Equation (6.1)** (Krishna, p. 87) for `u ≤ x`: `g(u | u) G(u | x) ≤ g(u | x) G(u | u)`. The
joint density of `(X₁, Y₁)` at `(x, u)` has to be finite, which holds for almost every `u`. -/
theorem equation_6_1_ge {x u : ℝ} (hx : x ∈ M.types) (hu : u ∈ M.types) (hf : M.FiniteAt x u)
    (h : u ≤ x) : M.highestDensity u u * M.highestCdf x u ≤
      M.highestDensity x u * M.highestCdf u u := by
  rw [highestCdf_eq hx, highestCdf_eq hu, highestDensity, highestDensity, pairMass_eq_toReal,
    pairMass_eq_toReal]
  have h1 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (M.finiteAt_iff.1 hf) (cumE_ne_top hu u)) (cumE_mul_pairE_le h)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at h1
  have hm : 0 < M.marg x := hx
  have hm' : 0 < M.marg u := hu
  calc _ = (k + 1) ^ 2 / (M.marg x * M.marg u) *
        ((M.pairE u u).toReal * (M.cumE x u).toReal) := by field_simp
    _ ≤ (k + 1) ^ 2 / (M.marg x * M.marg u) *
        ((M.pairE x u).toReal * (M.cumE u u).toReal) := by gcongr
    _ = _ := by field_simp

/-! ### The hazard rate on the diagonal -/

/-- **`g(t | t) / G(t | t)`**, the rate in the differential equation (6.6). -/
noncomputable def hazard (M : SymmetricModel k) (t : ℝ) : ℝ :=
  M.highestDensity t t / M.highestCdf t t

/-- **Regularity for the first-price auction.** On the interior `(0, ω)` the marginal density and
`G(t | t)` are positive, the joint density of `(X₁, Y₁)` is finite on the diagonal, and
`g(t | t) / G(t | t)` is integrable on every interval `[a, b]` with `0 < a ≤ b` whose right endpoint
`b` is a type, that is, has a positive marginal density. The book takes these for granted by writing
`L(y | x) = exp (-∫ g(t | t) / G(t | t) dt)`. At `b = ω` nothing is required if the marginal density
vanishes there, as in Problem 6.1, where the integral up to `ω` is infinite. -/
structure FirstPriceRegular (M : SymmetricModel k) : Prop where
  types : ∀ t ∈ openSupport M.ω, t ∈ M.types
  cdf_pos : ∀ t ∈ openSupport M.ω, 0 < M.highestCdf t t
  finite : ∀ t ∈ openSupport M.ω, M.FiniteAt t t
  hazard_int : ∀ a b, 0 < a → a ≤ b → b ∈ M.types → IntervalIntegrable M.hazard volume a b

theorem hazard_nonneg_of_types {t : ℝ} (ht : t ∈ M.types) : 0 ≤ M.hazard t :=
  div_nonneg (highestDensity_nonneg ht t) (highestCdf_nonneg t t)

theorem ofReal_hazard {t : ℝ} (ht : t ∈ M.types) (hf : M.FiniteAt t t)
    (hG : 0 < M.highestCdf t t) :
    M.cumE t t ≠ 0 ∧ ENNReal.ofReal (M.hazard t) = M.pairE t t / M.cumE t t := by
  have hm : 0 < M.marg t := ht
  have h0 : 0 < (M.cumE t t).toReal := by
    refine (ENNReal.toReal_nonneg).lt_of_ne fun h => hG.ne' ?_
    rw [highestCdf_eq ht, ← h]; simp
  refine ⟨fun h => by simp [h] at h0, ?_⟩
  have : M.hazard t = (M.pairE t t).toReal / (M.cumE t t).toReal := by
    rw [hazard, highestCdf_eq ht, highestDensity, pairMass_eq_toReal]
    have : (k + 1 : ℝ) ≠ 0 := by positivity
    field_simp
  rw [this, ENNReal.ofReal_div_of_pos h0, ENNReal.ofReal_toReal (M.finiteAt_iff.1 hf),
    ENNReal.ofReal_toReal (cumE_ne_top ht t)]

/-- The probability that all signals are at most `t`. -/
noncomputable def allBelow (M : SymmetricModel k) (t : ℝ) : ENNReal :=
  ∫⁻ x in Set.Iic (fun _ : Fin (k + 2) => t), M.fE x

/-- The density of `X₁ = u` with all other signals below `u`. -/
noncomputable def firstHighest (M : SymmetricModel k) (u : ℝ) : ENNReal :=
  ∫⁻ w in Set.Iic (fun _ : Fin (k + 1) => u), M.fE (Fin.cons u w)

theorem allBelow_eq (t : ℝ) :
    M.allBelow t = (k + 2) * ∫⁻ u in Set.Iic t, M.firstHighest u := by
  have hS : MeasurableSet (Set.Iic fun _ : Fin (k + 2) => t) := measurableSet_Iic
  rw [allBelow, ← lintegral_indicator hS, lintegral_fold_first (M.measurable_fE.indicator hS),
    ← lintegral_indicator measurableSet_Iic]
  · congr 1
    · push_cast; ring
    · refine lintegral_congr fun s => ?_
      by_cases hs : s ≤ t
      · rw [Set.indicator_of_mem (show s ∈ Set.Iic t from hs)]
        refine setLIntegral_congr_fun measurableSet_Iic fun z hz => ?_
        exact Set.indicator_of_mem (s := Set.Iic fun _ : Fin (k + 2) => t)
          (fun i => Fin.cases (by simpa using hs) (fun l => by simpa using (hz l).trans hs) i) _
      · rw [Set.indicator_of_notMem (show s ∉ Set.Iic t from hs)]
        refine (setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Iic fun z _ => ?_).trans
          (by simp)
        exact Set.indicator_of_notMem (s := Set.Iic fun _ : Fin (k + 2) => t)
          (fun h => hs (by simpa using h 0)) _
  · intro σ w
    have : (w ∘ σ ∈ Set.Iic fun _ : Fin (k + 2) => t) ↔ w ∈ Set.Iic fun _ : Fin (k + 2) => t :=
      ⟨fun h i => by simpa using h (σ.symm i), fun h i => h (σ i)⟩
    have hf : M.fE (w ∘ σ) = M.fE w := congrArg ENNReal.ofReal (M.f_symm σ w)
    by_cases h : w ∈ Set.Iic fun _ : Fin (k + 2) => t
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (this.2 h), hf]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h (this.1 h')]

theorem firstHighest_eq (u : ℝ) : M.firstHighest u = ∫⁻ y in Set.Iic u, M.pairE y u := by
  rw [firstHighest, lintegral_Iic_cons (M.measurable_cons_fE _)]
  refine lintegral_congr fun y => lintegral_congr fun z => ?_
  refine congrArg ENNReal.ofReal ?_
  rw [← M.f_symm (Equiv.swap 0 1)]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
  · rw [Equiv.swap_apply_left]; rfl
  · change (Fin.cons u (Fin.cons y z : Fin (k + 1) → ℝ) : Fin (k + 2) → ℝ) (Equiv.swap 0 1 1) = _
    rw [Equiv.swap_apply_right]; rfl
  · have h : i.succ.succ ≠ (1 : Fin (k + 2)) :=
      fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h)
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) h]
    rfl

theorem cumE_le (t u : ℝ) :
    M.cumE t u ≤ ∫⁻ w in Set.Iic (fun _ : Fin (k + 1) => u), M.fE (Fin.cons t w) := by
  rw [lintegral_Iic_cons (M.measurable_cons_fE _)]
  refine setLIntegral_mono' measurableSet_Iic fun s hs => ?_
  exact lintegral_mono_set (Set.Iic_subset_Iic.2 fun _ => hs)

theorem firstHighest_le {u : ℝ} (hu : u ∈ M.types) (hf : M.FiniteAt u u)
    (hG : 0 < M.highestCdf u u) :
    M.firstHighest u ≤ ENNReal.ofReal (M.hazard u) * M.allBelow u := by
  obtain ⟨h0, h1⟩ := ofReal_hazard hu hf hG
  have hm : Measurable fun y => ∫⁻ w in Set.Iic (fun _ : Fin (k + 1) => u), M.fE (Fin.cons y w) :=
    (M.measurable_fE.comp (measurable_fin_cons (k + 1))).lintegral_prod_right'
  have key : M.firstHighest u * M.cumE u u ≤ M.pairE u u * M.allBelow u := by
    rw [firstHighest_eq, allBelow, lintegral_Iic_cons M.measurable_fE, ← lintegral_const_mul _ hm]
    refine (lintegral_mul_const_le _ _).trans ?_
    refine setLIntegral_mono' measurableSet_Iic fun y hy => ?_
    exact (pairE_mul_cumE_le hy).trans (mul_le_mul' le_rfl (cumE_le y u))
  rw [h1, ENNReal.mul_comm_div, ← mul_div_assoc,
    ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl (cumE_ne_top hu u))]
  exact key

/-- `g(t | t) / G(t | t)` is positive on `(0, ω)`. -/
theorem FirstPriceRegular.hazard_pos (hR : M.FirstPriceRegular) {t : ℝ}
    (ht : t ∈ openSupport M.ω) : 0 < M.hazard t := by
  have h1 := firstHighest_le (hR.types t ht) (hR.finite t ht) (hR.cdf_pos t ht)
  have h2 := (ofReal_hazard (hR.types t ht) (hR.finite t ht) (hR.cdf_pos t ht)).1
  refine (hazard_nonneg_of_types (hR.types t ht)).lt_of_ne fun h => h2 ?_
  rw [← h, ENNReal.ofReal_zero, zero_mul] at h1
  exact le_antisymm ((cumE_le t t).trans h1) bot_le

/-- The regularity conditions imply that the joint density of `(X₁, Y₁)` is positive on the
diagonal. -/
theorem FirstPriceRegular.hasPosDiag (hR : M.FirstPriceRegular) : M.HasPosDiag := by
  intro t ht
  refine (M.pairMass_nonneg t t).lt_of_ne fun h => (hR.hazard_pos ht).ne' ?_
  rw [hazard, highestDensity, ← h]; simp

theorem allBelow_pos (hR : M.FirstPriceRegular) {t : ℝ} (ht : t ∈ openSupport M.ω) :
    0 < M.allBelow t := by
  rw [allBelow_eq]
  refine ENNReal.mul_pos (by positivity) ?_
  have hm : Measurable M.firstHighest := by
    have hc : Measurable fun q : ℝ × (Fin (k + 1) → ℝ) => M.fE (Fin.cons q.1 q.2) :=
      M.measurable_fE.comp (measurable_fin_cons (k + 1))
    have hB : MeasurableSet {q : ℝ × (Fin (k + 1) → ℝ) | ∀ l, q.2 l ≤ q.1} := by
      have : {q : ℝ × (Fin (k + 1) → ℝ) | ∀ l, q.2 l ≤ q.1} = ⋂ l, {q | q.2 l ≤ q.1} := by
        ext q; simp
      rw [this]
      exact MeasurableSet.iInter fun l =>
        measurableSet_le ((measurable_pi_apply l).comp measurable_snd) measurable_fst
    have : M.firstHighest = fun s => ∫⁻ z, {q : ℝ × (Fin (k + 1) → ℝ) | ∀ l, q.2 l ≤ q.1}.indicator
        (fun q => M.fE (Fin.cons q.1 q.2)) (s, z) := by
      funext s
      rw [firstHighest, ← lintegral_indicator measurableSet_Iic]
      rfl
    rw [this]
    exact (hc.indicator hB).lintegral_prod_right'
  refine ((setLIntegral_pos_iff hm).2 ?_).ne'
  refine lt_of_lt_of_le (?_ : (0 : ENNReal) < volume (Set.Ioo 0 t)) (measure_mono fun u hu => ?_)
  · rw [Real.volume_Ioo, sub_zero]; exact ENNReal.ofReal_pos.2 ht.1
  · have hu' : u ∈ openSupport M.ω := ⟨hu.1, lt_trans (by exact_mod_cast hu.2) ht.2⟩
    refine ⟨fun h => ?_, hu.2.le⟩
    refine (ofReal_hazard (hR.types u hu') (hR.finite u hu') (hR.cdf_pos u hu')).1 ?_
    exact le_antisymm ((cumE_le u u).trans h.le) bot_le

/-- **Lower bound for the integrated hazard rate**: `∫₀ᵗ g(u | u) / G(u | u) du ≥ 1 / N` for every
`0 < t < ω`. -/
theorem one_le_lintegral_hazard (hR : M.FirstPriceRegular) {t : ℝ} (ht : t ∈ openSupport M.ω) :
    1 ≤ (k + 2) * ∫⁻ u in Set.Ioc 0 t, ENNReal.ofReal (M.hazard u) := by
  have hR0 := allBelow_pos hR ht
  have hRt : M.allBelow t ≠ ⊤ := ne_top_of_le_ne_top
    (integrable_of_integral_eq_one M.f_one).lintegral_lt_top.ne (setLIntegral_le_lintegral _ _)
  have h0 : ∀ u < 0, M.firstHighest u = 0 := fun u hu => by
    refine (lintegral_congr fun w => ?_).trans lintegral_zero
    refine ENNReal.ofReal_eq_zero.2 (le_of_eq (M.f_zero _ fun h => ?_))
    exact absurd (cons_mem_cube.1 h).1.1 (not_le.2 hu)
  have h1 : ∫⁻ u in Set.Iic t, M.firstHighest u = ∫⁻ u in Set.Ioc 0 t, M.firstHighest u := by
    rw [← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) (0 : ℝ))]
      with u hu
    by_cases h : u ∈ Set.Ioc 0 t
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show u ∈ Set.Iic t from h.2)]
    · rw [Set.indicator_of_notMem h]
      by_cases h' : u ≤ t
      · rw [Set.indicator_of_mem (show u ∈ Set.Iic t from h')]
        exact h0 u (lt_of_le_of_ne (not_lt.1 fun h2 => h ⟨h2, h'⟩) hu)
      · rw [Set.indicator_of_notMem (show u ∉ Set.Iic t from h')]
  have h2 : M.allBelow t ≤
      (k + 2) * ((∫⁻ u in Set.Ioc 0 t, ENNReal.ofReal (M.hazard u)) * M.allBelow t) := by
    conv_lhs => rw [allBelow_eq, h1]
    refine mul_le_mul' le_rfl ?_
    rw [← lintegral_mul_const' _ _ hRt]
    refine setLIntegral_mono' measurableSet_Ioc fun u hu => ?_
    have hu' : u ∈ openSupport M.ω :=
      ⟨hu.1, lt_of_le_of_lt (by exact_mod_cast hu.2) ht.2⟩
    exact (firstHighest_le (hR.types u hu') (hR.finite u hu') (hR.cdf_pos u hu')).trans
      (mul_le_mul' le_rfl (lintegral_mono_set (Set.Iic_subset_Iic.2 fun _ => hu.2)))
  rw [← mul_assoc] at h2
  by_contra hlt
  have := ENNReal.mul_lt_mul_left hR0.ne' hRt (not_le.1 hlt)
  rw [one_mul] at this
  exact absurd h2 (not_le.2 this)

theorem mem_openSupport_of_lt {t x : ℝ} (ht : 0 < t) (h : t < x) (hx : x ∈ closedSupport M.ω) :
    t ∈ openSupport M.ω := ⟨ht, lt_of_lt_of_le (by exact_mod_cast h) hx.2⟩

/-- **`∫₀ˣ g(t | t) / G(t | t) dt = ∞`** (Krishna, p. 95), for every `0 < x ≤ ω`. -/
theorem hazard_not_integrable (hR : M.FirstPriceRegular) {x : ℝ} (hx0 : 0 < x)
    (hx : x ∈ closedSupport M.ω) : ¬ IntegrableOn M.hazard (Set.Ioc 0 x) := by
  intro hi
  have hfin : ∫⁻ u in Set.Ioc 0 x, ENNReal.ofReal (M.hazard u) ≠ ⊤ := hi.lintegral_lt_top.ne
  set μ : Measure ℝ := (volume.restrict (Set.Ioc 0 x)).withDensity fun u =>
    ENNReal.ofReal (M.hazard u)
  have hμ : ∀ t, t ≤ x → μ (Set.Ioc 0 t) = ∫⁻ u in Set.Ioc 0 t, ENNReal.ofReal (M.hazard u) :=
    fun t ht => by
      rw [withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.2 (Set.Ioc_subset_Ioc_right ht)]
  have hlim := tendsto_measure_iInter_atTop (μ := μ) (s := fun n : ℕ => Set.Ioc 0 (x / (n + 2)))
    (fun n => measurableSet_Ioc.nullMeasurableSet)
    (fun m n hmn => Set.Ioc_subset_Ioc_right (by gcongr))
    ⟨0, by
      rw [hμ _ (div_le_self hx0.le (by norm_num))]
      exact ne_top_of_le_ne_top hfin (lintegral_mono_set
        (Set.Ioc_subset_Ioc_right (div_le_self hx0.le (by norm_num))))⟩
  have hempty : (⋂ n : ℕ, Set.Ioc 0 (x / (n + 2))) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun u hu => ?_
    have h0 := (Set.mem_iInter.1 hu 0).1
    obtain ⟨n, hn⟩ := exists_nat_gt (x / u)
    have h1 := (Set.mem_iInter.1 hu n).2
    rw [le_div_iff₀ (by positivity)] at h1
    rw [div_lt_iff₀ h0] at hn
    nlinarith
  rw [hempty, measure_empty] at hlim
  have hge : ∀ n : ℕ, ((k : ENNReal) + 2)⁻¹ ≤ μ (Set.Ioc 0 (x / (n + 2))) := fun n => by
    have hlt : x / (n + 2) < x := div_lt_self hx0 (by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)
    rw [hμ _ hlt.le]
    have := one_le_lintegral_hazard hR (mem_openSupport_of_lt (by positivity) hlt hx)
    rw [← one_div]
    exact ENNReal.div_le_of_le_mul' this
  have := ge_of_tendsto' hlim hge
  simp at this

end SymmetricModel

end Krishna.InterdependentValues
