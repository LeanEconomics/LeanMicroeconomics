/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentValues.SealedBidGames
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Signals uniform on the unit interval

Tools for the numerical examples of Krishna, *Auction Theory*, Chapter 8.

* `unitLaw`: the uniform distribution on `[0, 1]`; `unitSignals`: independent uniform signals.
* `integral_cube`, `integral_square`: expectations over three or two independent uniform signals as
  iterated integrals.
* `integral_of_cdf`: the expectation of a bounded variable from its distribution function.
* `integral_cut`, `integral_quartic`, `integral_max`: exact integrals of piecewise polynomials.
-/

namespace Krishna.Asymmetries

open MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

/-- The uniform distribution on `[0, 1]`. -/
noncomputable def unitLaw : Measure ℝ := volume.restrict (Set.Icc 0 1)

theorem isProbabilityMeasure_unitLaw : IsProbabilityMeasure unitLaw :=
  ⟨by rw [unitLaw, Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩

/-- Independent signals, uniform on `[0, 1]`. -/
noncomputable def unitSignals (n : ℕ) : SignalStructure fun _ : Fin n => ℝ :=
  have := isProbabilityMeasure_unitLaw
  SignalStructure.indep fun _ : Fin n => unitLaw

/-- The joint law of `n` independent uniform signals. -/
noncomputable def cubeLaw (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => unitLaw

theorem unitSignals_prior (n : ℕ) : (unitSignals n).prior = cubeLaw n := rfl

theorem isProbabilityMeasure_cubeLaw (n : ℕ) : IsProbabilityMeasure (cubeLaw n) := by
  have := isProbabilityMeasure_unitLaw
  exact inferInstanceAs (IsProbabilityMeasure (Measure.pi _))

theorem integral_unitLaw (g : ℝ → ℝ) : ∫ x, g x ∂unitLaw = ∫ x in (0 : ℝ)..1, g x := by
  rw [unitLaw, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]

/-- Each signal has the uniform distribution. -/
theorem ae_cubeLaw {n : ℕ} (j : Fin n) {p : ℝ → Prop} (h : ∀ᵐ t ∂unitLaw, p t) :
    ∀ᵐ x ∂(cubeLaw n), p (x j) := by
  have := isProbabilityMeasure_unitLaw
  exact ae_pi_of_ae (μ := fun _ : Fin n => unitLaw) h

theorem ae_unitLaw_mem : ∀ᵐ t ∂unitLaw, t ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc

theorem ae_unitLaw_ne (c : ℝ) : ∀ᵐ t ∂unitLaw, t ≠ c :=
  ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) c))

/-- With probability one all signals lie in `[0, 1]`. -/
theorem ae_cubeLaw_mem (n : ℕ) : ∀ᵐ x ∂(cubeLaw n), ∀ j, x j ∈ Set.Icc (0 : ℝ) 1 :=
  ae_all_iff.2 fun j => ae_cubeLaw j ae_unitLaw_mem

/-- With probability one a signal differs from a given number. -/
theorem ae_cubeLaw_ne {n : ℕ} (j : Fin n) (c : ℝ) : ∀ᵐ x ∂(cubeLaw n), x j ≠ c :=
  ae_cubeLaw j (ae_unitLaw_ne c)

/-- The joint law is Lebesgue measure on the unit cube. -/
theorem cubeLaw_eq_restrict (n : ℕ) : cubeLaw n = (volume : Measure (Fin n → ℝ)).restrict
    (Set.univ.pi fun _ => Set.Icc 0 1) := by
  rw [volume_pi, Measure.restrict_pi_pi]; rfl

/-- Every open set that contains an interior point of the cube has positive probability. -/
theorem cubeLaw_pos {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U) {x : Fin n → ℝ} (hx : x ∈ U)
    (h01 : ∀ j, x j ∈ Set.Ioo (0 : ℝ) 1) : 0 < cubeLaw n U := by
  have hV : IsOpen (Set.univ.pi fun _ : Fin n => Set.Ioo (0 : ℝ) 1) :=
    isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have h1 : 0 < (volume : Measure (Fin n → ℝ)) (U ∩ Set.univ.pi fun _ => Set.Ioo 0 1) :=
    (hU.inter hV).measure_pos volume ⟨x, hx, fun j _ => h01 j⟩
  rw [cubeLaw_eq_restrict, Measure.restrict_apply hU.measurableSet]
  refine h1.trans_le (measure_mono (Set.inter_subset_inter_right _ ?_))
  exact Set.pi_mono fun _ _ => Set.Ioo_subset_Icc_self

/-- With probability one a nontrivial linear combination of the signals is not zero. -/
theorem ae_cubeLaw_linear {n : ℕ} {c : Fin n → ℝ} (h : c ≠ 0) :
    ∀ᵐ x ∂(cubeLaw n), ∑ i, c i * x i ≠ 0 := by
  let ℓ : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => ∑ i, c i * x i
      map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a x => by simp [Finset.mul_sum, mul_left_comm] }
  have h0 : ℓ ≠ 0 := fun hc => h <| funext fun j => by
    have h1 : ∑ i, c i * (Pi.single j 1 : Fin n → ℝ) i = 0 :=
      LinearMap.congr_fun hc (Pi.single j 1)
    simpa [Pi.single_apply] using h1
  have h1 : (volume : Measure (Fin n → ℝ)) (LinearMap.ker ℓ) = 0 :=
    Measure.addHaar_submodule _ _ fun hc => h0 (LinearMap.ker_eq_top.1 hc)
  rw [cubeLaw_eq_restrict]
  refine ae_restrict_of_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with x hx h0
  exact hx h0

/-- A function that is bounded on the cube is integrable. -/
theorem integrable_cubeLaw {n : ℕ} {g : (Fin n → ℝ) → ℝ} (hm : Measurable g) {C : ℝ}
    (hC : ∀ x, (∀ j, x j ∈ Set.Icc (0 : ℝ) 1) → |g x| ≤ C) : Integrable g (cubeLaw n) := by
  have := isProbabilityMeasure_cubeLaw n
  exact (integrable_const C).mono' hm.aestronglyMeasurable
    ((ae_cubeLaw_mem n).mono fun x hx => hC x hx)

/-- Integrating over the first signal last. -/
theorem integral_cubeLaw_succ {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ}
    (hg : Integrable g (cubeLaw (n + 1))) :
    ∫ x, g x ∂(cubeLaw (n + 1)) = ∫ a in (0 : ℝ)..1, ∫ y, g (Fin.cons a y) ∂(cubeLaw n) ∧
      ∀ᵐ a ∂unitLaw, Integrable (fun y => g (Fin.cons a y)) (cubeLaw n) := by
  have := isProbabilityMeasure_unitLaw
  have := isProbabilityMeasure_cubeLaw n
  have mp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0)
      (cubeLaw (n + 1)) (unitLaw.prod (cubeLaw n)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => unitLaw) 0
  have e : ∀ x : Fin (n + 1) → ℝ,
      (fun p : ℝ × (Fin n → ℝ) => g (Fin.cons p.1 p.2))
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 x) = g x := fun x => by
    change g (Fin.cons (x 0) (Fin.tail x)) = g x
    rw [Fin.cons_self_tail]
  have hi : Integrable (fun p : ℝ × (Fin n → ℝ) => g (Fin.cons p.1 p.2))
      (unitLaw.prod (cubeLaw n)) := by
    refine (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).1 ?_
    exact hg.congr (.of_forall fun x => (e x).symm)
  refine ⟨?_, hi.prod_right_ae⟩
  rw [← integral_unitLaw, ← integral_prod _ hi,
    ← mp.integral_comp (MeasurableEquiv.measurableEmbedding _)]
  exact integral_congr_ae (.of_forall fun x => (e x).symm)

theorem integral_cubeLaw_one (g : (Fin 1 → ℝ) → ℝ) :
    ∫ x, g x ∂(cubeLaw 1) = ∫ a in (0 : ℝ)..1, g ![a] := by
  have := isProbabilityMeasure_unitLaw
  rw [← integral_unitLaw]
  have mp := measurePreserving_funUnique unitLaw (Fin 1)
  rw [← mp.integral_comp (MeasurableEquiv.measurableEmbedding _)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change g x = g ![x default]
  congr 1
  funext i
  rw [Subsingleton.elim i default]
  rfl

/-- **Expectations over two uniform signals** as iterated integrals. -/
theorem integral_square {g : (Fin 2 → ℝ) → ℝ} (hg : Integrable g (cubeLaw 2)) :
    ∫ x, g x ∂(cubeLaw 2) = ∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, g ![a, b] := by
  rw [(integral_cubeLaw_succ hg).1]
  refine intervalIntegral.integral_congr fun a _ => ?_
  exact integral_cubeLaw_one _

/-- **Expectations over three uniform signals** as iterated integrals. -/
theorem integral_cube {g : (Fin 3 → ℝ) → ℝ} (hg : Integrable g (cubeLaw 3)) :
    ∫ x, g x ∂(cubeLaw 3) =
      ∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, ∫ c in (0 : ℝ)..1, g ![a, b, c] := by
  obtain ⟨h1, h2⟩ := integral_cubeLaw_succ hg
  rw [h1, ← integral_unitLaw, ← integral_unitLaw]
  refine integral_congr_ae ?_
  filter_upwards [h2] with a ha
  exact integral_square ha

/-- **The expectation from the distribution function**: if `0 ≤ X ≤ M` almost surely and `L` is the
distribution function of `X` on `[0, M]`, then `E[X] = ∫₀ᴹ (1 - L)`. -/
theorem integral_of_cdf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hm : Measurable X) {M : ℝ} (hM : 0 ≤ M) (h : ∀ᵐ x ∂μ, X x ∈ Set.Icc 0 M)
    {L : ℝ → ℝ} (hL : ∀ p ∈ Set.Icc 0 M, μ.real {x | X x ≤ p} = L p) :
    ∫ x, X x ∂μ = ∫ p in (0 : ℝ)..M, (1 - L p) := by
  have hint : Integrable X μ := (integrable_const M).mono' hm.aestronglyMeasurable
    (h.mono fun x hx => by rw [Real.norm_of_nonneg hx.1]; exact hx.2)
  rw [hint.integral_eq_integral_meas_lt (h.mono fun x hx => hx.1),
    intervalIntegral.integral_of_le hM]
  have h1 : ∫ t in Set.Ioi (0 : ℝ), μ.real {a | t < X a} =
      ∫ t in Set.Ioc 0 M, μ.real {a | t < X a} := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Set.Ioc 0 M)
      measurableSet_Ioi (fun t (ht : t ∈ Set.Ioc 0 M) => ht.1) fun t ht => ?_
    have h2 : M < t := not_le.1 fun hc => ht.2 ⟨ht.1, hc⟩
    refine (measureReal_eq_zero_iff).2 (measure_eq_zero_iff_ae_notMem.2 ?_)
    exact h.mono fun x hx hc => absurd (hx.2.trans h2.le) (not_le.2 hc)
  rw [h1]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  rw [← hL t ⟨ht.1.le, ht.2⟩, ← probReal_compl_eq_one_sub (measurableSet_le hm measurable_const)]
  congr 1
  ext x
  simp

/-- The payoff after a deviation is a measurable function of the signals. -/
theorem measurable_deviation {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Format ι}
    (hA : A.IsMeasurable) {β : ι → ℝ → ℝ} (hβ : ∀ j, Measurable (β j)) {V : (ι → ℝ) → ℝ}
    (hV : Measurable V) (i : ι) (b : ℝ) :
    Measurable fun x : ι → ℝ =>
      A.payoff (Function.update (fun j => β j (x j)) i b) i (V x) := by
  have h1 : Measurable fun x : ι → ℝ => (fun j => β j (x j) : ι → ℝ) :=
    measurable_pi_iff.2 fun l => (hβ l).comp (measurable_pi_apply l)
  have h2 : Measurable fun x : ι → ℝ => Function.update (fun j => β j (x j)) i b :=
    measurable_update_left.comp h1
  have h3 := (hA.payoff i).comp (h2.prodMk hV)
  exact h3

/-! ### Piecewise polynomials -/

/-- The integral over `[0, 1]` of a function that vanishes above `A`. -/
theorem integral_cut {f g : ℝ → ℝ} {A : ℝ} (h0 : 0 ≤ A) (h1 : A ≤ 1)
    (hf : ∀ z, 0 < z → z < A → f z = g z) (hf0 : ∀ z, A < z → z < 1 → f z = 0) :
    ∫ z in (0 : ℝ)..1, f z = ∫ z in (0 : ℝ)..A, g z := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le h0,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
    ← Set.inter_eq_self_of_subset_right (Set.Ioo_subset_Ioo_right h1),
    ← setIntegral_indicator measurableSet_Ioo]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) A)] with z hne hz
  rcases lt_trichotomy z A with h | h | h
  · rw [Set.indicator_of_mem (show z ∈ Set.Ioo 0 A from ⟨hz.1, h⟩), hf z hz.1 h]
  · exact absurd h hne
  · rw [Set.indicator_of_notMem fun hc => lt_asymm h hc.2, hf0 z h hz.2]

/-- The integral of a polynomial of degree four. -/
theorem integral_quartic (c₀ c₁ c₂ c₃ c₄ a b : ℝ) :
    ∫ x in a..b, (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4) =
      c₀ * (b - a) + c₁ * (b ^ 2 - a ^ 2) / 2 + c₂ * (b ^ 3 - a ^ 3) / 3 +
        c₃ * (b ^ 4 - a ^ 4) / 4 + c₄ * (b ^ 5 - a ^ 5) / 5 := by
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ => c₀ * x + c₁ * x ^ 2 / 2 + c₂ * x ^ 3 / 3 +
      c₃ * x ^ 4 / 4 + c₄ * x ^ 5 / 5)
      (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4) x := fun x _ => by
    have h1 := (hasDerivAt_id x).const_mul c₀
    have h2 := ((hasDerivAt_pow 2 x).const_mul c₁).div_const 2
    have h3 := ((hasDerivAt_pow 3 x).const_mul c₂).div_const 3
    have h4 := ((hasDerivAt_pow 4 x).const_mul c₃).div_const 4
    have h5 := ((hasDerivAt_pow 5 x).const_mul c₄).div_const 5
    refine ((((h1.add h2).add h3).add h4).add h5).congr_deriv ?_
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- `integral_quartic` for a function that agrees with a polynomial on the interval. -/
theorem integral_eq_quartic {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (c₀ c₁ c₂ c₃ c₄ : ℝ)
    (hf : ∀ x, a < x → x < b → f x = c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4) :
    ∫ x in a..b, f x = c₀ * (b - a) + c₁ * (b ^ 2 - a ^ 2) / 2 + c₂ * (b ^ 3 - a ^ 3) / 3 +
      c₃ * (b ^ 4 - a ^ 4) / 4 + c₄ * (b ^ 5 - a ^ 5) / 5 := by
  rw [← integral_quartic, intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun x hx => hf x hx.1 hx.2

/-- A function on `[a, b]` that is given by two polynomials, one on each side of `m`. -/
theorem integral_two_quartics {f : ℝ → ℝ} {a m b : ℝ} (h1 : a ≤ m) (h2 : m ≤ b)
    (c₀ c₁ c₂ c₃ c₄ d₀ d₁ d₂ d₃ d₄ : ℝ)
    (hf : ∀ x, a < x → x < m → f x = c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4)
    (hf' : ∀ x, m < x → x < b → f x = d₀ + d₁ * x + d₂ * x ^ 2 + d₃ * x ^ 3 + d₄ * x ^ 4) :
    ∫ x in a..b, f x = (c₀ * (m - a) + c₁ * (m ^ 2 - a ^ 2) / 2 + c₂ * (m ^ 3 - a ^ 3) / 3 +
        c₃ * (m ^ 4 - a ^ 4) / 4 + c₄ * (m ^ 5 - a ^ 5) / 5) +
      (d₀ * (b - m) + d₁ * (b ^ 2 - m ^ 2) / 2 + d₂ * (b ^ 3 - m ^ 3) / 3 +
        d₃ * (b ^ 4 - m ^ 4) / 4 + d₄ * (b ^ 5 - m ^ 5) / 5) := by
  have key : ∀ (u v : ℝ) (e₀ e₁ e₂ e₃ e₄ : ℝ), u ≤ v →
      (∀ x, u < x → x < v → f x = e₀ + e₁ * x + e₂ * x ^ 2 + e₃ * x ^ 3 + e₄ * x ^ 4) →
      IntervalIntegrable f volume u v := fun u v e₀ e₁ e₂ e₃ e₄ huv h => by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le huv]
    refine IntegrableOn.congr_fun (f := fun x => e₀ + e₁ * x + e₂ * x ^ 2 + e₃ * x ^ 3 + e₄ * x ^ 4)
      ?_ (fun x hx => (h x hx.1 hx.2).symm) measurableSet_Ioo
    exact ((by fun_prop : Continuous fun x : ℝ => e₀ + e₁ * x + e₂ * x ^ 2 + e₃ * x ^ 3 +
      e₄ * x ^ 4).integrableOn_Icc (a := u) (b := v)).mono_set Set.Ioo_subset_Icc_self
  rw [← intervalIntegral.integral_add_adjacent_intervals (key a m _ _ _ _ _ h1 hf)
    (key m b _ _ _ _ _ h2 hf'), integral_eq_quartic h1 _ _ _ _ _ hf,
    integral_eq_quartic h2 _ _ _ _ _ hf']

/-- The integral of `max c z` over `[0, A]`. -/
theorem integral_max {c A : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ A) (V : ℝ) :
    ∫ z in (0 : ℝ)..A, (V - max c z) = V * A - (A ^ 2 + c ^ 2) / 2 := by
  rw [integral_two_quartics h0 h1 (V - c) 0 0 0 0 V (-1) 0 0 0
    (fun x _ hx => by rw [max_eq_left hx.le]; ring) fun x hx _ => by rw [max_eq_right hx.le]; ring]
  ring

end Krishna.Asymmetries
