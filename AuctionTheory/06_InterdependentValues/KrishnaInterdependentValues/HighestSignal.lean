/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentValues.SymmetricModel

/-!
# The highest signal of the others and the function v(x, y)

Krishna, *Auction Theory*, §6.1 (pp. 88-89). `Y₁` is the highest signal of the others.

* `SymmetricModel.highestLaw t`: the law `G(· | t)` of `Y₁` given the own signal `t`, and
  `highestLaw_eq`: its density `g(· | t)` in terms of the joint density of the signals.
* `SymmetricModel.condVal H t s`: the expectation of a function `H` of the profile given `X₁ = t`
  and `Y₁ = s`, through the joint density. For `H = u` it is the function `v(t, s)` of (6.3).
* `SymmetricModel.integral_mul_highest`: `condVal` is a conditional expectation.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-! ### Splitting off the highest of several variables -/

/-- **Folding**: the integral of a symmetric function of `k + 1` variables is `k + 1` times its
integral over the vectors whose first coordinate is the highest. -/
theorem lintegral_fold_first {k : ℕ} {K : (Fin (k + 1) → ℝ) → ENNReal} (hK : Measurable K)
    (hs : ∀ (σ : Equiv.Perm (Fin (k + 1))) w, K (w ∘ σ) = K w) :
    ∫⁻ w, K w = (k + 1) * ∫⁻ s, ∫⁻ z in Set.Iic (fun _ : Fin k => s), K (Fin.cons s z) := by
  set A : Fin (k + 1) → Set (Fin (k + 1) → ℝ) := fun j => {w | ∀ l, w l ≤ w j}
  have hAm : ∀ j, MeasurableSet (A j) := fun j => by
    have : A j = ⋂ l, {w : Fin (k + 1) → ℝ | w l ≤ w j} := by ext w; simp [A]
    rw [this]
    exact MeasurableSet.iInter fun l =>
      measurableSet_le (measurable_pi_apply l) (measurable_pi_apply j)
  have hU : (⋃ j, A j) = Set.univ := by
    refine Set.eq_univ_of_forall fun w => ?_
    obtain ⟨j, hj⟩ := Finite.exists_max w
    exact Set.mem_iUnion.2 ⟨j, hj⟩
  have hd : Pairwise (Function.onFun (AEDisjoint volume) A) := by
    intro i j hij
    refine measure_mono_null (t := {w | ¬ Function.Injective w}) ?_ (ae_injective_pi (k + 1))
    rintro w ⟨h1, h2⟩ hinj
    exact hij (hinj (le_antisymm (h2 i) (h1 j)))
  have hj : ∀ j, ∫⁻ w in A j, K w = ∫⁻ w in A 0, K w := by
    intro j
    have mp := measurePreserving_comp_perm (m := k + 1) (Equiv.swap 0 j)
    rw [← mp.setLIntegral_comp_preimage (hAm j) hK]
    simp only [hs]
    congr 2
    ext w
    simp only [A, Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply, Equiv.swap_apply_right]
    exact ⟨fun h l => by simpa using h (Equiv.swap 0 j l), fun h l => h _⟩
  have h1 : ∫⁻ w, K w = ∑ j, ∫⁻ w in A j, K w := by
    rw [← setLIntegral_univ, ← hU, lintegral_iUnion₀ (fun j => (hAm j).nullMeasurableSet) hd,
      tsum_fintype]
  have mp : MeasurePreserving (fun y : Fin (k + 1) → ℝ => (y 0, Fin.tail y)) volume volume :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
  have hKc : Measurable fun q : ℝ × (Fin k → ℝ) => K (Fin.cons q.1 q.2) :=
    hK.comp (measurable_fin_cons k)
  have hB : MeasurableSet {q : ℝ × (Fin k → ℝ) | ∀ l, q.2 l ≤ q.1} := by
    have : {q : ℝ × (Fin k → ℝ) | ∀ l, q.2 l ≤ q.1} = ⋂ l, {q | q.2 l ≤ q.1} := by ext q; simp
    rw [this]
    exact MeasurableSet.iInter fun l =>
      measurableSet_le ((measurable_pi_apply l).comp measurable_snd) measurable_fst
  have h2 : ∫⁻ w in A 0, K w = ∫⁻ s, ∫⁻ z in Set.Iic (fun _ : Fin k => s), K (Fin.cons s z) := by
    have e := mp.lintegral_comp (hKc.indicator hB)
    rw [Measure.volume_eq_prod, lintegral_prod _ (hKc.indicator hB).aemeasurable] at e
    rw [← lintegral_indicator (hAm 0)]
    refine Eq.trans (lintegral_congr fun w => ?_) (e.trans (lintegral_congr fun s => ?_))
    · have : w ∈ A 0 ↔ (w 0, Fin.tail w) ∈ {q : ℝ × (Fin k → ℝ) | ∀ l, q.2 l ≤ q.1} := by
        simp [A, Fin.forall_fin_succ, Fin.tail]
      by_cases h : w ∈ A 0
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (this.1 h), Fin.cons_self_tail]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h (this.2 h')]
    · rw [← lintegral_indicator measurableSet_Iic]
      rfl
  rw [h1, Finset.sum_congr rfl fun j _ => hj j, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, h2]
  push_cast
  rfl

/-- The highest of `k + 1` numbers when the first is the highest. -/
theorem orderStat_one_cons {k : ℕ} {s : ℝ} {z : Fin k → ℝ} (h : z ∈ Set.Iic fun _ => s) :
    orderStat 1 (Fin.cons s z : Fin (k + 1) → ℝ) = s := by
  refine (orderStat_one_eq_of_forall_le (i := 0) fun j => ?_).trans (Fin.cons_zero ..)
  refine Fin.cases ?_ (fun l => ?_) j
  · simp
  · simpa using h l

/-- The law of the highest of `k + 1` variables under a symmetric density `K`. -/
theorem map_orderStat_one_withDensity {k : ℕ} {K : (Fin (k + 1) → ℝ) → ENNReal} (hK : Measurable K)
    (hs : ∀ (σ : Equiv.Perm (Fin (k + 1))) w, K (w ∘ σ) = K w) :
    (volume.withDensity K).map (orderStat 1) = volume.withDensity fun s =>
      (k + 1) * ∫⁻ z in Set.Iic (fun _ : Fin k => s), K (Fin.cons s z) := by
  have hKc : Measurable fun q : ℝ × (Fin k → ℝ) => K (Fin.cons q.1 q.2) :=
    hK.comp (measurable_fin_cons k)
  have hB : MeasurableSet {q : ℝ × (Fin k → ℝ) | ∀ l, q.2 l ≤ q.1} := by
    have : {q : ℝ × (Fin k → ℝ) | ∀ l, q.2 l ≤ q.1} = ⋂ l, {q | q.2 l ≤ q.1} := by ext q; simp
    rw [this]
    exact MeasurableSet.iInter fun l =>
      measurableSet_le ((measurable_pi_apply l).comp measurable_snd) measurable_fst
  have hI : Measurable fun s => ∫⁻ z in Set.Iic (fun _ : Fin k => s), K (Fin.cons s z) := by
    simp only [← lintegral_indicator (measurableSet_Iic (α := Fin k → ℝ))]
    exact (hKc.indicator hB).lintegral_prod_right'
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  have hφ' : Measurable fun w : Fin (k + 1) → ℝ => φ (orderStat 1 w) :=
    hφ.comp (measurable_orderStat 1)
  rw [lintegral_map hφ (measurable_orderStat 1), lintegral_withDensity_eq_lintegral_mul _ hK hφ',
    lintegral_withDensity_eq_lintegral_mul _ (hI.const_mul _) hφ]
  rw [lintegral_fold_first (hK.mul hφ') fun σ w => by
    simp only [Pi.mul_apply, hs]
    rw [show (w ∘ σ) = fun j => w (σ j) from rfl, orderStat_comp_equiv σ 1 w]]
  rw [← lintegral_const_mul _ ?_]
  · refine lintegral_congr fun s => ?_
    have hKs : Measurable fun z : Fin k → ℝ => K (Fin.cons s z) := hKc.comp measurable_prodMk_left
    simp only [Pi.mul_apply]
    rw [mul_assoc, ← lintegral_mul_const _ hKs]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Iic fun z hz => ?_
    simp only [orderStat_one_cons hz]
  · simp only [← lintegral_indicator (measurableSet_Iic (α := Fin k → ℝ))]
    exact ((hKc.mul (hφ'.comp (measurable_fin_cons k))).indicator
      hB).lintegral_prod_right'

namespace SymmetricModel

variable {k : ℕ} (M : SymmetricModel k)

/-! ### Conditioning on the highest signal of the others -/

/-- Up to the factor `N - 1`, the joint density of `X₁` and `Y₁ = max (X₂, ..., X_N)` at `(t, s)`:
the density of `X₁ = t`, `X₂ = s`, and all other signals below `s`. -/
noncomputable def pairMass (t s : ℝ) : ℝ :=
  ∫ z in Set.Iic (fun _ : Fin k => s), M.f (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ))

/-- The pairs `(t, s)` at which the joint density of `(X₁, Y₁)` is positive (and finite). -/
def pairs : Set (ℝ × ℝ) := {p | 0 < M.pairMass p.1 p.2}

/-- **Conditional expectations given `X₁ = t` and `Y₁ = s`** of a function `H` of the profile,
through the joint density. -/
noncomputable def condVal (H : (Fin (k + 2) → ℝ) → ℝ) (t s : ℝ) : ℝ :=
  (∫ z in Set.Iic (fun _ : Fin k => s), H (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) *
    M.f (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ))) / M.pairMass t s

/-- **`G(· | t)`** (Krishna, p. 88): the law of the highest signal `Y₁` of the others given the own
signal `t`. -/
noncomputable def highestLaw (t : ℝ) : Measure ℝ := (M.belief t).map (orderStat 1)

theorem isProbabilityMeasure_highestLaw {t : ℝ} (ht : t ∈ M.types) :
    IsProbabilityMeasure (M.highestLaw t) := by
  have := M.isProbabilityMeasure_belief ht
  exact (Measure.isProbabilityMeasure_map_iff (measurable_orderStat 1).aemeasurable).2 this

theorem measurable_cons_cons (t s : ℝ) :
    Measurable fun z : Fin k → ℝ => (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ) :
      Fin (k + 2) → ℝ) :=
  ((measurable_fin_cons (k + 1)).comp measurable_prodMk_left).comp
    ((measurable_fin_cons k).comp measurable_prodMk_left)

/-- The densities for `Y₁` weighted by a function `H` of the profile. -/
theorem highest_density_ae {t : ℝ} (ht : t ∈ M.types) {H : (Fin (k + 2) → ℝ) → ℝ}
    (hH : Measurable H) (hH0 : ∀ x ∈ cube (k + 2) M.ω, 0 ≤ H x)
    (hHs : ∀ (σ : Equiv.Perm (Fin (k + 1))) x y, H (Fin.cons x (y ∘ σ)) = H (Fin.cons x y))
    (hi : Integrable (fun w => H (Fin.cons t w)) (M.belief t)) :
    ∀ᵐ s, (k + 1 : ENNReal) * ∫⁻ z in Set.Iic (fun _ : Fin k => s),
        ENNReal.ofReal (H (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) *
          (M.f (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) / M.marg t)) =
      ENNReal.ofReal (M.condVal H t s) *
        ENNReal.ofReal ((k + 1) * M.pairMass t s / M.marg t) := by
  have hm : 0 < M.marg t := ht
  have hnn : ∀ x, 0 ≤ H x * (M.f x / M.marg t) := fun x => by
    by_cases hx : x ∈ cube (k + 2) M.ω
    · exact mul_nonneg (hH0 x hx) (div_nonneg (M.f_nonneg _) hm.le)
    · simp [M.f_zero x hx]
  have hmeas : ∀ s, Measurable fun z : Fin k → ℝ =>
      H (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) *
        (M.f (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) / M.marg t) := fun s =>
    (hH.comp (measurable_cons_cons t s)).mul
      ((M.f_meas.comp (measurable_cons_cons t s)).div_const _)
  have hF : Measurable fun w : Fin (k + 1) → ℝ => ENNReal.ofReal (H (Fin.cons t w) *
      (M.f (Fin.cons t w) / M.marg t)) :=
    ((hH.comp ((measurable_fin_cons (k + 1)).comp measurable_prodMk_left)).mul
      ((M.measurable_cons_f t).div_const _)).ennreal_ofReal
  have hF1 : Measurable fun w : Fin (k + 1) → ℝ => ENNReal.ofReal (M.f (Fin.cons t w)) :=
    (M.measurable_cons_f t).ennreal_ofReal
  have hfin : ∀ {K : (Fin (k + 1) → ℝ) → ENNReal}, Measurable K →
      (∀ (σ : Equiv.Perm (Fin (k + 1))) w, K (w ∘ σ) = K w) → ∫⁻ w, K w < ⊤ →
      ∀ᵐ s, ∫⁻ z in Set.Iic (fun _ : Fin k => s), K (Fin.cons s z) < ⊤ := by
    intro K hK hs hlt
    have hKc : Measurable fun q : ℝ × (Fin k → ℝ) => K (Fin.cons q.1 q.2) :=
      hK.comp (measurable_fin_cons k)
    have mp : MeasurePreserving (fun y : Fin (k + 1) → ℝ => (y 0, Fin.tail y)) volume volume :=
      volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
    have e := mp.lintegral_comp hKc
    simp only [Fin.cons_self_tail] at e
    rw [e, Measure.volume_eq_prod, lintegral_prod _ hKc.aemeasurable] at hlt
    filter_upwards [ae_lt_top hKc.lintegral_prod_right' hlt.ne] with s hs
    exact (setLIntegral_le_lintegral _ _).trans_lt hs
  have h1 := hfin hF (fun σ w => by rw [hHs, M.f_symm.fin_cons]) (by
    have := (M.integrable_belief_iff ht _).1 hi
    have h2 : Integrable fun w : Fin (k + 1) → ℝ =>
        H (Fin.cons t w) * (M.f (Fin.cons t w) / M.marg t) := by
      refine (this.div_const (M.marg t)).congr (.of_forall fun w => ?_)
      simp only; ring
    exact h2.lintegral_lt_top)
  have h2 := hfin hF1 (fun σ w => by rw [M.f_symm.fin_cons])
    (M.integrable_cons_f ht).lintegral_lt_top
  filter_upwards [h1, h2] with s hs1 hs2
  have i1 : IntegrableOn (fun z : Fin k → ℝ =>
      H (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) *
        (M.f (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) / M.marg t))
      (Set.Iic fun _ => s) :=
    ⟨(hmeas s).aestronglyMeasurable, by
      rwa [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => hnn _)]⟩
  have i2 : IntegrableOn (fun z : Fin k → ℝ =>
      M.f (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ))) (Set.Iic fun _ => s) :=
    ⟨(M.f_meas.comp (measurable_cons_cons t s)).aestronglyMeasurable, by
      rwa [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => M.f_nonneg _)]⟩
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hp0 : 0 ≤ M.pairMass t s := integral_nonneg fun _ => M.f_nonneg _
  have e1 : ∫ z in Set.Iic (fun _ : Fin k => s),
      H (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) *
        (M.f (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) / M.marg t) =
      M.condVal H t s * M.pairMass t s / M.marg t := by
    have e0 : ∀ z : Fin k → ℝ, H (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) *
        (M.f (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) / M.marg t) =
        H (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) *
          M.f (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) / M.marg t := fun z => by ring
    simp only [e0]
    rw [integral_div]
    congr 1
    rcases hp0.eq_or_lt with h | h
    · rw [← h, mul_zero]
      have hz : ∀ᵐ z ∂(volume.restrict (Set.Iic fun _ : Fin k => s)),
          M.f (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) = 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ => M.f_nonneg _) i2).1 h.symm
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hz] with z hz
      simp [hz]
    · rw [condVal, div_mul_cancel₀ _ h.ne']
  have hc0 : 0 ≤ M.condVal H t s := by
    refine div_nonneg (integral_nonneg fun z => ?_) hp0
    by_cases hx : (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ) : Fin (k + 2) → ℝ) ∈
        cube (k + 2) M.ω
    · exact mul_nonneg (hH0 _ hx) (M.f_nonneg _)
    · simp [M.f_zero _ hx]
  rw [← ofReal_integral_eq_lintegral_ofReal i1 (.of_forall fun _ => hnn _), e1,
    ← ENNReal.ofReal_mul hc0, show (k + 1 : ENNReal) = ENNReal.ofReal (k + 1) by
      rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one], ← ENNReal.ofReal_mul hk.le]
  congr 1
  ring

theorem measurable_iIc_block {K : (Fin (k + 2) → ℝ) → ENNReal} (hK : Measurable K) (t : ℝ) :
    Measurable fun s => ∫⁻ z in Set.Iic (fun _ : Fin k => s),
      K (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) := by
  have hKc : Measurable fun q : ℝ × (Fin k → ℝ) =>
      K (Fin.cons t (Fin.cons q.1 q.2 : Fin (k + 1) → ℝ)) :=
    hK.comp (((measurable_fin_cons (k + 1)).comp measurable_prodMk_left).comp
      (measurable_fin_cons k))
  have hB : MeasurableSet {q : ℝ × (Fin k → ℝ) | ∀ l, q.2 l ≤ q.1} := by
    have : {q : ℝ × (Fin k → ℝ) | ∀ l, q.2 l ≤ q.1} = ⋂ l, {q | q.2 l ≤ q.1} := by ext q; simp
    rw [this]
    exact MeasurableSet.iInter fun l =>
      measurableSet_le ((measurable_pi_apply l).comp measurable_snd) measurable_fst
  simp only [← lintegral_indicator (measurableSet_Iic (α := Fin k → ℝ))]
  exact (hKc.indicator hB).lintegral_prod_right'

theorem measurable_pairMass (t : ℝ) : Measurable (M.pairMass t) := by
  have h : M.pairMass t = fun s => (∫⁻ z in Set.Iic (fun _ : Fin k => s),
      ENNReal.ofReal (M.f (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)))).toReal := by
    funext s
    exact integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => M.f_nonneg _)
      (M.f_meas.comp (measurable_cons_cons t s)).aestronglyMeasurable
  rw [h]
  exact (measurable_iIc_block M.f_meas.ennreal_ofReal t).ennreal_toReal

theorem pairMass_nonneg (t s : ℝ) : 0 ≤ M.pairMass t s := integral_nonneg fun _ => M.f_nonneg _

theorem measurable_condVal {H : (Fin (k + 2) → ℝ) → ℝ} (hH : Measurable H)
    (hH0 : ∀ x ∈ cube (k + 2) M.ω, 0 ≤ H x) (t : ℝ) : Measurable (M.condVal H t) := by
  have hnn : ∀ x, 0 ≤ H x * M.f x := fun x => by
    by_cases hx : x ∈ cube (k + 2) M.ω
    · exact mul_nonneg (hH0 x hx) (M.f_nonneg _)
    · simp [M.f_zero x hx]
  have h : (fun s => ∫ z in Set.Iic (fun _ : Fin k => s),
      H (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) *
        M.f (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ))) =
      fun s => (∫⁻ z in Set.Iic (fun _ : Fin k => s), ENNReal.ofReal
        (H (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)) *
          M.f (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ)))).toReal := by
    funext s
    exact integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => hnn _)
      ((hH.mul M.f_meas).comp (measurable_cons_cons t s)).aestronglyMeasurable
  have h2 := (measurable_iIc_block (hH.mul M.f_meas).ennreal_ofReal t).ennreal_toReal
  simp only [Pi.mul_apply] at h2
  rw [← h] at h2
  exact h2.div (M.measurable_pairMass t)

theorem condVal_nonneg {H : (Fin (k + 2) → ℝ) → ℝ} (hH0 : ∀ x ∈ cube (k + 2) M.ω, 0 ≤ H x)
    (t s : ℝ) : 0 ≤ M.condVal H t s := by
  refine div_nonneg (integral_nonneg fun z => ?_) (M.pairMass_nonneg t s)
  by_cases hx : (Fin.cons t (Fin.cons s z : Fin (k + 1) → ℝ) : Fin (k + 2) → ℝ) ∈
      cube (k + 2) M.ω
  · exact mul_nonneg (hH0 _ hx) (M.f_nonneg _)
  · simp [M.f_zero _ hx]

/-- **The density `g(s | t)` of `Y₁` given `X₁ = t`** (Krishna, p. 88). -/
theorem highestLaw_eq {t : ℝ} (ht : t ∈ M.types) : M.highestLaw t =
    volume.withDensity fun s => ENNReal.ofReal ((k + 1) * M.pairMass t s / M.marg t) := by
  have := M.isProbabilityMeasure_belief ht
  rw [highestLaw, belief, map_orderStat_one_withDensity
    ((M.measurable_cons_f t).div_const _).ennreal_ofReal fun σ w => by rw [M.f_symm.fin_cons]]
  refine withDensity_congr_ae ?_
  filter_upwards [M.highest_density_ae ht (H := fun _ => 1) measurable_const
    (fun _ _ => zero_le_one) (fun _ _ _ => rfl) (integrable_const 1)] with s hs
  simp only [one_mul] at hs
  rw [hs]
  rcases (M.pairMass_nonneg t s).eq_or_lt with h | h
  · simp [← h]
  · have : M.condVal (fun _ => 1) t s = 1 := by
      simp only [condVal, one_mul]; exact div_self h.ne'
    rw [this, ENNReal.ofReal_one, one_mul]

theorem highestLaw_absolutelyContinuous (t : ℝ) : M.highestLaw t ≪ volume := by
  rw [highestLaw, belief, map_orderStat_one_withDensity
    ((M.measurable_cons_f t).div_const _).ennreal_ofReal fun σ w => by rw [M.f_symm.fin_cons]]
  exact withDensity_absolutelyContinuous _ _

/-- Given a type `t`, the highest signal `s` of the others is in `[0, ω]`, and the joint density is
positive at `(t, s)`, with probability one. -/
theorem ae_highestLaw {t : ℝ} (ht : t ∈ M.types) :
    ∀ᵐ s ∂(M.highestLaw t), s ∈ closedSupport M.ω ∧ (t, s) ∈ M.pairs := by
  refine Filter.Eventually.and ?_ ?_
  · refine (ae_map_iff (measurable_orderStat 1).aemeasurable
      (measurableSet_closedSupport _)).2 ?_
    filter_upwards [M.ae_belief_mem_cube t] with w hw
    obtain ⟨i, hi⟩ := exists_orderStat_eq le_rfl (by simp) w
    rw [hi]; exact mem_cube.1 hw i
  · rw [M.highestLaw_eq ht, ae_withDensity_iff
      (((M.measurable_pairMass t).const_mul _).div_const _).ennreal_ofReal]
    refine .of_forall fun s hs => ?_
    by_contra h
    refine hs ?_
    have : M.pairMass t s = 0 := le_antisymm (not_lt.1 h) (M.pairMass_nonneg t s)
    simp [this]

/-- The law of `Y₁` weighted by `H`: the density with respect to `G(· | t)` is
`E[H(X) | X₁ = t, Y₁ = s]`. -/
theorem map_weighted {t : ℝ} (ht : t ∈ M.types) {H : (Fin (k + 2) → ℝ) → ℝ}
    (hH : Measurable H) (hH0 : ∀ x ∈ cube (k + 2) M.ω, 0 ≤ H x)
    (hHs : ∀ (σ : Equiv.Perm (Fin (k + 1))) x y, H (Fin.cons x (y ∘ σ)) = H (Fin.cons x y))
    (hi : Integrable (fun w => H (Fin.cons t w)) (M.belief t)) :
    ((M.belief t).withDensity fun w => ENNReal.ofReal (H (Fin.cons t w))).map (orderStat 1) =
      (M.highestLaw t).withDensity fun s => ENNReal.ofReal (M.condVal H t s) := by
  have hHt : Measurable fun w : Fin (k + 1) → ℝ => H (Fin.cons t w) :=
    hH.comp ((measurable_fin_cons (k + 1)).comp measurable_prodMk_left)
  have hm : 0 < M.marg t := ht
  have hf := (M.measurable_cons_f t).div_const (M.marg t)
  have hc := M.measurable_condVal hH hH0 t
  have hd : Measurable fun s => ENNReal.ofReal ((k + 1) * M.pairMass t s / M.marg t) :=
    (((M.measurable_pairMass t).const_mul _).div_const _).ennreal_ofReal
  have e : ((M.belief t).withDensity fun w => ENNReal.ofReal (H (Fin.cons t w))) =
      volume.withDensity fun w => ENNReal.ofReal
        (H (Fin.cons t w) * (M.f (Fin.cons t w) / M.marg t)) := by
    rw [belief, ← withDensity_mul _ hf.ennreal_ofReal hHt.ennreal_ofReal]
    congr 1
    funext w
    rw [Pi.mul_apply, mul_comm, ← ENNReal.ofReal_mul' (M.belief_density_nonneg ht w)]
  have hK : Measurable fun w : Fin (k + 1) → ℝ => ENNReal.ofReal
      (H (Fin.cons t w) * (M.f (Fin.cons t w) / M.marg t)) := (hHt.mul hf).ennreal_ofReal
  rw [e, map_orderStat_one_withDensity hK
    (fun σ w => by rw [hHs, M.f_symm.fin_cons]), M.highestLaw_eq ht,
    ← withDensity_mul _ hd hc.ennreal_ofReal]
  refine withDensity_congr_ae ?_
  filter_upwards [M.highest_density_ae ht hH hH0 hHs hi] with s hs
  rw [Pi.mul_apply, mul_comm (ENNReal.ofReal ((k + 1) * M.pairMass t s / M.marg t)), ← hs]

/-- **Conditioning on `Y₁`**: for every function `φ` of the highest signal of the others,
`E[φ(Y₁) H(X) | X₁ = t] = ∫ φ(s) E[H(X) | X₁ = t, Y₁ = s] dG(s | t)`. This is the sense in which
`condVal` is a conditional expectation. -/
theorem integral_mul_highest {t : ℝ} (ht : t ∈ M.types) {H : (Fin (k + 2) → ℝ) → ℝ}
    (hH : Measurable H) (hH0 : ∀ x ∈ cube (k + 2) M.ω, 0 ≤ H x)
    (hHs : ∀ (σ : Equiv.Perm (Fin (k + 1))) x y, H (Fin.cons x (y ∘ σ)) = H (Fin.cons x y))
    (hi : Integrable (fun w => H (Fin.cons t w)) (M.belief t)) {φ : ℝ → ℝ}
    (hφ : AEStronglyMeasurable φ (M.highestLaw t)) :
    ∫ w, φ (orderStat 1 w) * H (Fin.cons t w) ∂(M.belief t) =
        ∫ s, φ s * M.condVal H t s ∂(M.highestLaw t) ∧
      (Integrable (fun w => φ (orderStat 1 w) * H (Fin.cons t w)) (M.belief t) ↔
        Integrable (fun s => φ s * M.condVal H t s) (M.highestLaw t)) := by
  have hHt : Measurable fun w : Fin (k + 1) → ℝ => H (Fin.cons t w) :=
    hH.comp ((measurable_fin_cons (k + 1)).comp measurable_prodMk_left)
  have hc := M.measurable_condVal hH hH0 t
  have hmap := M.map_weighted ht hH hH0 hHs hi
  have hφ' : AEStronglyMeasurable φ
      (((M.belief t).withDensity fun w =>
        ENNReal.ofReal (H (Fin.cons t w))).map (orderStat 1)) := by
    rw [hmap]; exact hφ.mono_ac (withDensity_absolutelyContinuous _ _)
  have hnn : ∀ᵐ w ∂(M.belief t), 0 ≤ H (Fin.cons t w) := by
    filter_upwards [M.ae_belief_mem_cube t] with w hw
    exact hH0 _ (cons_mem_cube.2 ⟨M.types_subset ht, hw⟩)
  have e1 : ∀ h : (Fin (k + 1) → ℝ) → ℝ, (fun w => (ENNReal.ofReal (H (Fin.cons t w))).toReal •
      h w) =ᵐ[M.belief t] fun w => h w * H (Fin.cons t w) := fun h => by
    filter_upwards [hnn] with w hw
    rw [ENNReal.toReal_ofReal hw, smul_eq_mul, mul_comm]
  have e2 : (fun s => (ENNReal.ofReal (M.condVal H t s)).toReal • φ s) =
      fun s => φ s * M.condVal H t s := by
    funext s
    rw [ENNReal.toReal_ofReal (M.condVal_nonneg hH0 t s), smul_eq_mul, mul_comm]
  constructor
  · rw [← e2, ← integral_withDensity_eq_integral_toReal_smul hc.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top), ← hmap,
      integral_map (measurable_orderStat 1).aemeasurable hφ',
      integral_withDensity_eq_integral_toReal_smul hHt.ennreal_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact (integral_congr_ae (e1 fun w => φ (orderStat 1 w))).symm
  · rw [← e2, ← integrable_withDensity_iff_integrable_smul' hc.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top), ← hmap,
      integrable_map_measure hφ' (measurable_orderStat 1).aemeasurable,
      integrable_withDensity_iff_integrable_smul' hHt.ennreal_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact (integrable_congr (e1 fun w => φ (orderStat 1 w))).symm

end SymmetricModel

end Krishna.InterdependentValues
