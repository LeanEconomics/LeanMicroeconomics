/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import StrzaleckiFechnerTransitivity.IdentificationIID

/-!
# Differences of two i.i.d. random variables

Strzalecki, *Stochastic Choice Theory*, Example A.2 (pp. 168-169) with footnote 7 (p. 37), and the
remarks on p. 32 about the shocks behind a given `F`.

* The characteristic function of the difference of two independent shocks with distribution `μ` is
  `|φ|²`, where `φ` is the characteristic function of `μ` (`charFun_differenceLaw`).
* The characteristic function of the uniform distribution on `[-1, 1]` is `sin(t)/t`, which takes
  negative values; so this distribution is not that of a difference (`footnote_7`).
* Example A.2: `X = [-1/2, 1/2]` and `ρ(x, y) = (1 + x - y)/2` is Fechnerian and satisfies Richness,
  but it is not an i.i.d. ARU model, whatever the density of the shocks is. The uniqueness part of
  Theorem 3.21 applies only to strictly increasing `F`; that this holds for shocks whose density may
  vanish needs an argument (`differenceRep_of_iid`).
* Within the normal distributions `F` determines the distribution of the shocks up to the mean
  (`claim_3_2_normal`).
-/

namespace Strzalecki.FechnerTransitivity

open MeasureTheory ProbabilityTheory Strzalecki.RandomUtility Strzalecki.LogitMixtures

/-! ### Characteristic functions -/

/-- **The characteristic function of the difference of two i.i.d. random variables is `|φ|²`**, a
real and nonnegative function (Strzalecki, p. 169). -/
theorem charFun_differenceLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    charFun (differenceLaw μ) t = ((‖charFun μ t‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : ∀ p : ℝ × ℝ, Complex.exp (t * ((p.2 - p.1 : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((-t : ℝ) : ℂ) * p.1 * Complex.I) * Complex.exp (t * p.2 * Complex.I) :=
    fun p => by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
  rw [charFun_apply_real, differenceLaw, integral_map (by fun_prop) (by fun_prop)]
  simp only [h1]
  rw [integral_prod_mul (fun s : ℝ => Complex.exp (((-t : ℝ) : ℂ) * s * Complex.I))
    fun s : ℝ => Complex.exp (t * s * Complex.I), ← charFun_apply_real, ← charFun_apply_real,
    charFun_neg, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

/-- Two distributions with characteristic functions of the same absolute value have the same `F`. -/
theorem differenceCDF_eq_iff {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    differenceCDF μ = differenceCDF ν ↔ ∀ t, ‖charFun μ t‖ = ‖charFun ν t‖ := by
  have := isProbabilityMeasure_differenceLaw μ
  have := isProbabilityMeasure_differenceLaw ν
  rw [← differenceLaw_eq_iff]
  constructor
  · intro h t
    have h1 := congrArg (fun κ => charFun κ t) h
    rw [charFun_differenceLaw, charFun_differenceLaw, Complex.ofReal_inj] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
  · intro h
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_differenceLaw, charFun_differenceLaw, h t]

/-! ### The uniform distribution -/

/-- The uniform distribution on `[-1, 1]`. -/
noncomputable def uniformLaw : Measure ℝ :=
  (2⁻¹ : ENNReal) • (volume : Measure ℝ).restrict (Set.Ioc (-1) 1)

theorem isProbabilityMeasure_uniformLaw : IsProbabilityMeasure uniformLaw := by
  refine ⟨?_⟩
  rw [uniformLaw, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc]
  norm_num
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- The distribution function of the uniform distribution on `[-1, 1]` is `(1 + t)/2`. -/
theorem uniformLaw_real_Iic {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 1) :
    uniformLaw.real (Set.Iic t) = (1 + t) / 2 := by
  have h3 : Set.Iic t ∩ Set.Ioc (-1) 1 = Set.Ioc (-1) t := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans h2⟩⟩
  rw [measureReal_def, uniformLaw, Measure.smul_apply, Measure.restrict_apply measurableSet_Iic, h3,
    Real.volume_Ioc, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
  norm_num
  ring

/-- **The characteristic function of the uniform distribution on `[-1, 1]` is `sin(t)/t`**
(Strzalecki, p. 169). -/
theorem claim_A_3_2_sinc {t : ℝ} (ht : t ≠ 0) :
    charFun uniformLaw t = ((Real.sin t / t : ℝ) : ℂ) := by
  have h1 : (t * Complex.I : ℂ) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 ht) Complex.I_ne_zero
  have h2 : ∀ x : ℝ, Complex.exp (t * x * Complex.I) = Complex.exp (t * Complex.I * x) :=
    fun x => by congr 1; ring
  rw [charFun_apply_real, uniformLaw, integral_smul_measure]
  simp only [h2]
  rw [← intervalIntegral.integral_of_le (by norm_num), integral_exp_mul_complex h1]
  have h3 : Complex.exp (t * Complex.I * (1 : ℝ)) - Complex.exp (t * Complex.I * (-1 : ℝ)) =
      2 * Complex.sin t * Complex.I := by
    rw [Complex.sin]
    push_cast
    have h4 : (t : ℂ) * Complex.I * 1 = t * Complex.I := mul_one _
    have h5 : (t : ℂ) * Complex.I * (-1) = -t * Complex.I := by ring
    rw [h4, h5]
    linear_combination (Complex.exp (t * Complex.I) - Complex.exp (-t * Complex.I)) *
      Complex.I_sq
  rw [h3]
  have h6 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht
  have h7 : (2⁻¹ : ENNReal).toReal = 2⁻¹ := by norm_num
  rw [h7, Complex.real_smul]
  push_cast
  field_simp

/-- `sin(t)/t` takes negative values, for example at `t = 3π/2`. -/
theorem sinc_neg : Real.sin (3 * Real.pi / 2) / (3 * Real.pi / 2) < 0 := by
  have h1 : Real.sin (3 * Real.pi / 2) = -1 := by
    have h2 : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    rw [h2, Real.sin_add_pi, Real.sin_pi_div_two]
  rw [h1]
  exact div_neg_of_neg_of_pos (by norm_num) (by linarith [Real.pi_pos])

/-- No multiple of a uniform random variable is the difference of two i.i.d. random variables. -/
theorem uniform_scaled_not_difference {α : ℝ} (hα : α ≠ 0) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : differenceLaw μ ≠ uniformLaw.map (α * ·) := by
  intro h
  have h1 := congrArg (fun κ => charFun κ (α⁻¹ * (3 * Real.pi / 2))) h
  have hne : 3 * Real.pi / 2 ≠ 0 := by have := Real.pi_pos; positivity
  rw [charFun_differenceLaw, charFun_map_mul, mul_inv_cancel_left₀ hα, claim_A_3_2_sinc hne,
    Complex.ofReal_inj] at h1
  have h2 := sinc_neg
  rw [← h1] at h2
  exact absurd h2 (not_lt.2 (by positivity))

/-- **Footnote 7** (Strzalecki, p. 37): "the uniform distribution is not decomposable": the uniform
distribution on `[-1, 1]` is not the distribution of the difference of two i.i.d. random variables,
with or without a density. -/
theorem footnote_7 : ¬ ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ differenceLaw μ = uniformLaw := by
  rintro ⟨μ, hμ, h⟩
  refine uniform_scaled_not_difference one_ne_zero μ (h.trans ?_)
  simp only [one_mul, Measure.map_id']

/-! ### Example A.2 -/

/-- If `ρ` is the model `ρ(x, y) = (1 + x - y)/2` on `[-1/2, 1/2]` and has an i.i.d. ARU
representation with utility `w`, then `ρ(x, y)` is strictly increasing in `w(x) - w(y)`, also if the
density of the shocks vanishes somewhere: a flat piece of `F` would mean that `w` has infinitely
many jumps of the same size. -/
theorem differenceRep_of_iid {ρ : SCF (Set.Icc (-1 / 2 : ℝ) (1 / 2))}
    (hρ : ∀ x y, ρ.binary x y = (1 + (x - y : ℝ)) / 2) {F : ℝ → ℝ} (hF : Monotone F)
    {w : Set.Icc (-1 / 2 : ℝ) (1 / 2) → ℝ} (h : ∀ x y, ρ.binary x y = F (w x - w y)) :
    DifferenceRep w ρ := by
  have hlt : ∀ x y z u : Set.Icc (-1 / 2 : ℝ) (1 / 2), (x - y : ℝ) < z - u →
      w x - w y < w z - w u := by
    intro x y z u h1
    by_contra! h2
    have h3 := hF h2
    rw [← h, ← h, hρ, hρ] at h3
    linarith
  -- equal differences: first for a positive difference
  have key : ∀ x y z u : Set.Icc (-1 / 2 : ℝ) (1 / 2), (x - y : ℝ) = z - u → (0 : ℝ) < x - y →
      ¬ w x - w y < w z - w u := by
    intro x y z u h1 h0 h2
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = x - y := ⟨_, rfl⟩
    have hx := x.2
    have hy := y.2
    have hz := z.2
    have hu := u.2
    simp only [Set.mem_Icc] at hx hy hz hu
    have hc1 : c < 1 := by
      by_contra! h3
      have e1 : x = z := Subtype.ext (by linarith)
      have e2 : y = u := Subtype.ext (by linarith)
      rw [e1, e2] at h2
      exact lt_irrefl _ h2
    obtain ⟨n, hn⟩ := exists_nat_gt ((w ⟨1 / 2, by norm_num⟩ - w ⟨-1 / 2, by norm_num⟩) /
      ((w z - w u) - (w x - w y)))
    rw [div_lt_iff₀ (by linarith)] at hn
    have hn0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | h3
      · have h4 := hlt ⟨-1 / 2, by norm_num⟩ ⟨-1 / 2, by norm_num⟩ ⟨1 / 2, by norm_num⟩
          ⟨-1 / 2, by norm_num⟩ (by norm_num)
        rw [Nat.cast_zero, zero_mul] at hn
        linarith
      · exact h3
    have hn1 : (0 : ℝ) < n := Nat.cast_pos.2 hn0
    -- the points `p_i = -1/2 + c + (1 - c) i / n`
    let p : ℕ → ℝ := fun i => -1 / 2 + c + (1 - c) * (i / n)
    have hp : ∀ i ≤ n, p i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := fun i hi => by
      have h3 : (i : ℝ) / n ≤ 1 := (div_le_one hn1).2 (Nat.cast_le.2 hi)
      have h4 : (0 : ℝ) ≤ i / n := by positivity
      constructor
      · dsimp only [p]
        nlinarith
      · dsimp only [p]
        nlinarith
    have hstep : ∀ i (hi : i ≤ n), w ⟨p 0, hp 0 (Nat.zero_le n)⟩ +
        i * ((w z - w u) - (w x - w y)) ≤ w ⟨p i, hp i hi⟩ := by
      intro i
      induction i with
      | zero => intro hi; rw [Nat.cast_zero, zero_mul, add_zero]
      | succ i ih =>
        intro hi
        have h3 := ih (by omega)
        have h4 : p i < p (i + 1) := by
          dsimp only [p]
          have h5 : (i : ℝ) / n < ((i + 1 : ℕ) : ℝ) / n := by
            gcongr
            exact Nat.lt_succ_self i
          nlinarith
        have hi1 := hp i (by omega)
        have hi2 := hp (i + 1) hi
        have h6 : -1 / 2 + c ≤ p i := by
          have h7 : (0 : ℝ) ≤ i / n := by positivity
          dsimp only [p]
          nlinarith
        have hq : (p i + p (i + 1)) / 2 - c ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
          ⟨by linarith, by linarith [hi1.2, hi2.2]⟩
        have h7 := hlt ⟨p i, hi1⟩ ⟨_, hq⟩ x y (by dsimp only; linarith)
        have h8 := hlt z u ⟨p (i + 1), hi2⟩ ⟨_, hq⟩ (by dsimp only; linarith)
        push_cast
        linarith
    have h3 := hstep n le_rfl
    have hmono : ∀ a b : Set.Icc (-1 / 2 : ℝ) (1 / 2), (a : ℝ) ≤ b → w a ≤ w b := fun a b hab => by
      rcases hab.eq_or_lt with h4 | h4
      · rw [Subtype.ext h4]
      · linarith [hlt a a b a (by linarith)]
    have h4 := hmono ⟨p n, hp n le_rfl⟩ ⟨1 / 2, by norm_num⟩ (hp n le_rfl).2
    have h5 := hmono ⟨-1 / 2, by norm_num⟩ ⟨p 0, hp 0 (Nat.zero_le n)⟩ (hp 0 (Nat.zero_le n)).1
    linarith
  have heq : ∀ x y z u : Set.Icc (-1 / 2 : ℝ) (1 / 2), (x - y : ℝ) = z - u →
      w x - w y = w z - w u := by
    intro x y z u h1
    rcases lt_trichotomy (x - y : ℝ) 0 with h0 | h0 | h0
    · have h2 := key y x u z (by linarith) (by linarith)
      have h3 := key u z y x (by linarith) (by linarith)
      linarith [not_lt.1 h2, not_lt.1 h3]
    · have e1 : x = y := Subtype.ext (by linarith)
      have e2 : z = u := Subtype.ext (by linarith)
      rw [e1, e2, sub_self, sub_self]
    · have h2 := key x y z u h1 h0
      have h3 := key z u x y h1.symm (h1 ▸ h0)
      linarith [not_lt.1 h2, not_lt.1 h3]
  intro x y z u
  rw [hρ, hρ]
  constructor
  · intro h1
    rcases (by linarith : (z - u : ℝ) ≤ x - y).eq_or_lt with h2 | h2
    · exact (heq _ _ _ _ h2).le
    · exact (hlt _ _ _ _ h2).le
  · intro h1
    by_contra! h2
    exact absurd (hlt x y z u (by linarith)) (not_lt.2 h1)

/-- **Example A.2** (Jetlir Duraj; Strzalecki, pp. 168-169), Fechnerian but not i.i.d. ARU: on
`X = [-1/2, 1/2]` let `ρ(x, y) = (1 + x - y)/2`. Then `v(x) = x` and the distribution function
`F(t) = (1 + t)/2` of the uniform distribution on `[-1, 1]` are a Fechnerian representation, `ρ`
satisfies Richness, and `ρ` has no i.i.d. ARU representation. -/
theorem example_A_2 : ∃ ρ : SCF (Set.Icc (-1 / 2 : ℝ) (1 / 2)),
    (∀ x y, ρ.binary x y = (1 + (x - y : ℝ)) / 2) ∧
    FechnerRep Subtype.val (fun t => uniformLaw.real (Set.Iic t)) ρ ∧ Richness ρ ∧
      ¬ HasIIDARU ρ := by
  have hbd : ∀ x y : Set.Icc (-1 / 2 : ℝ) (1 / 2), -1 ≤ (x - y : ℝ) ∧ (x - y : ℝ) ≤ 1 :=
    fun x y => ⟨by linarith [x.2.1, y.2.2], by linarith [x.2.2, y.2.1]⟩
  obtain ⟨ρ, hρ⟩ := exists_scf_of_binary
    (fun x y : Set.Icc (-1 / 2 : ℝ) (1 / 2) => (1 + (x - y : ℝ)) / 2)
    (fun x y => by linarith [(hbd x y).1]) fun x y => by ring
  have hrep : FechnerRep Subtype.val (fun t => uniformLaw.real (Set.Iic t)) ρ := by
    refine ⟨fun x y => ?_, ?_, ?_⟩
    · rw [hρ, uniformLaw_real_Iic (hbd x y).1 (hbd x y).2]
    · rintro _ ⟨x, y, rfl⟩ _ ⟨z, w, rfl⟩ h
      dsimp only at h ⊢
      rw [uniformLaw_real_Iic (hbd x y).1 (hbd x y).2, uniformLaw_real_Iic (hbd z w).1 (hbd z w).2]
      linarith
    · rintro _ ⟨x, y, rfl⟩
      rw [neg_sub, uniformLaw_real_Iic (hbd x y).1 (hbd x y).2,
        uniformLaw_real_Iic (hbd y x).1 (hbd y x).2]
      ring
  have hrich : Richness ρ := fun x y z α h1 h2 => by
    rw [hρ] at h1 h2
    refine ⟨⟨2 * α - 1 + y, by linarith [x.2.1], by linarith [z.2.2]⟩, ?_⟩
    rw [hρ]
    ring
  refine ⟨ρ, hρ, hrep, hrich, ?_⟩
  rintro ⟨Ω, m, P, μ, w, ε, h⟩
  have := h.iid.isProb
  have hw := differenceRep_of_iid hρ (differenceCDF_mono μ) (equation_3_3 h)
  obtain ⟨α, hα, β, hαβ⟩ := claim_A_3_3_debreu_unique hrep.differenceRep hw hrich
  -- the difference of the shocks is uniform on `[-α, α]`
  have hF : ∀ t : ℝ, -1 ≤ t → t ≤ 1 → differenceCDF μ (α * t) = (1 + t) / 2 := fun t h1 h2 => by
    have h3 := equation_3_3 h ⟨t / 2, by linarith, by linarith⟩ ⟨-t / 2, by linarith, by linarith⟩
    rw [hρ, hαβ, hαβ] at h3
    dsimp only at h3
    have h4 : α * (t / 2) + β - (α * (-t / 2) + β) = α * t := by ring
    rw [h4] at h3
    rw [← h3]
    ring
  have := isProbabilityMeasure_differenceLaw μ
  have := isProbabilityMeasure_uniformLaw
  have hmp : IsProbabilityMeasure (uniformLaw.map (α * ·)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  refine uniform_scaled_not_difference hα.ne' μ (Measure.eq_of_cdf _ _ ?_)
  refine StieltjesFunction.ext fun s => ?_
  have hpre : (α * ·) ⁻¹' Set.Iic s = Set.Iic (s / α) := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Iic]
    rw [le_div_iff₀ hα, mul_comm]
  rw [cdf_eq_real, cdf_eq_real, differenceLaw_real_Iic, map_measureReal_apply (by fun_prop)
    measurableSet_Iic, hpre]
  obtain ⟨t, ht⟩ : ∃ t, t = s / α := ⟨_, rfl⟩
  have hs : s = α * t := by rw [ht, mul_div_cancel₀ _ hα.ne']
  rw [← ht, hs]
  have hle : ∀ r, differenceCDF μ r ≤ 1 := fun r => measureReal_le_one
  rcases lt_or_ge t (-1) with h1 | h1
  · have h2 := differenceCDF_mono μ (mul_le_mul_of_nonneg_left h1.le hα.le)
    rw [hF (-1) le_rfl (by norm_num)] at h2
    have h3 : uniformLaw.real (Set.Iic t) ≤ uniformLaw.real (Set.Iic (-1)) :=
      measureReal_mono (Set.Iic_subset_Iic.2 h1.le)
    rw [uniformLaw_real_Iic le_rfl (by norm_num)] at h3
    have h4 : 0 ≤ differenceCDF μ (α * t) := measureReal_nonneg
    have h5 : 0 ≤ uniformLaw.real (Set.Iic t) := measureReal_nonneg
    linarith
  · rcases le_or_gt t 1 with h2 | h2
    · rw [hF t h1 h2, uniformLaw_real_Iic h1 h2]
    · have h3 := differenceCDF_mono μ (mul_le_mul_of_nonneg_left h2.le hα.le)
      rw [hF 1 (by norm_num) le_rfl] at h3
      have h4 : uniformLaw.real (Set.Iic 1) ≤ uniformLaw.real (Set.Iic t) :=
        measureReal_mono (Set.Iic_subset_Iic.2 h2.le)
      rw [uniformLaw_real_Iic (by norm_num) le_rfl] at h4
      have h5 : uniformLaw.real (Set.Iic t) ≤ 1 := measureReal_le_one
      linarith [hle (α * t)]

/-! ### The shocks behind a given `F` -/

/-- **Within the normal distributions `F` pins down the shocks up to the mean** (Strzalecki,
p. 32). -/
theorem claim_3_2_normal (m₁ m₂ : ℝ) (s₁ s₂ : NNReal) :
    differenceCDF (gaussianReal m₁ s₁) = differenceCDF (gaussianReal m₂ s₂) ↔ s₁ = s₂ := by
  have h1 : ∀ (m : ℝ) (s : NNReal) (t : ℝ),
      ‖charFun (gaussianReal m s) t‖ = Real.exp (-(s * t ^ 2 / 2)) := fun m s t => by
    rw [charFun_gaussianReal, Complex.norm_exp]
    congr 1
    have h2 : (t * m * Complex.I - s * t ^ 2 / 2 : ℂ) =
        ((-(s * t ^ 2 / 2) : ℝ) : ℂ) + ((t * m : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h2, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
      add_zero]
  rw [differenceCDF_eq_iff]
  constructor
  · intro h
    have h2 := h 1
    rw [h1, h1, Real.exp_eq_exp] at h2
    exact NNReal.coe_injective (by linarith)
  · rintro rfl t
    rw [h1, h1]

end Strzalecki.FechnerTransitivity
