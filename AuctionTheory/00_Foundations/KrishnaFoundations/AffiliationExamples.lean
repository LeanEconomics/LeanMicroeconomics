/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.AffiliationExpectation
import KrishnaFoundations.AffiliationHessian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Examples of affiliated densities, and correlation without affiliation

Instances for Krishna, *Auction Theory*, Appendix D, pp. 285-288, including the signal
distributions of Examples 6.1 and 6.2 (pp. 90 and 96).

* `squareDensity`: `(4/5) (1 + x y)` on the unit square, a density that satisfies every hypothesis
  of the results on two variables, with dependent variables.
* `affiliated_sharedNoise`: the density of `X₁ = S₁ + T`, `X₂ = S₂ + T` in Example 6.2.
* `affiliated_antitone_max`: a nonincreasing function of the highest coordinate is affiliated; this
  gives the density of the signals in Example 6.1.
* `affiliated_commonValue`: signals that are independent given a common value `V`, each affiliated
  with `V`, are affiliated (the "mineral rights" model of p. 90).
* `correlation_not_affiliation`: positive correlation does not imply affiliation.
-/

namespace Krishna.Foundations

open MeasureTheory

/-! ### A density on the unit square -/

/-- The unit square. -/
def unitSquare : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1

/-- The unit square is measurable. -/
theorem measurableSet_unitSquare : MeasurableSet unitSquare :=
  measurableSet_Icc.prod measurableSet_Icc

/-- The unit square is a sublattice. -/
theorem isSublattice_unitSquare : IsSublattice unitSquare :=
  isSublattice_prod_set (isSublattice_Icc _ _) (isSublattice_Icc _ _)

/-- Integrals of products over the unit square. -/
theorem integral_unitSquare_mul (g h : ℝ → ℝ) :
    ∫ p in unitSquare, g p.1 * h p.2 = (∫ x in (0 : ℝ)..1, g x) * ∫ y in (0 : ℝ)..1, h y := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_prod_mul g h _ _

/-- Continuous functions are integrable over the unit square. -/
theorem integrableOn_unitSquare {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    IntegrableOn g unitSquare :=
  hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

/-- The density `(4/5) (1 + x y)` on the unit square, zero elsewhere. -/
noncomputable def squareDensity : ℝ × ℝ → ℝ :=
  unitSquare.indicator fun p => 4 / 5 * (1 + p.1 * p.2)

/-- `squareDensity` is nonnegative. -/
theorem squareDensity_nonneg (p : ℝ × ℝ) : 0 ≤ squareDensity p :=
  Set.indicator_nonneg (fun p hp => by
    have := mul_nonneg hp.1.1 hp.2.1
    positivity) p

/-- `squareDensity` is measurable. -/
theorem measurable_squareDensity : Measurable squareDensity :=
  Measurable.indicator (by fun_prop) measurableSet_unitSquare

/-- `squareDensity` integrates to one. -/
theorem integral_squareDensity : ∫ p, squareDensity p = 1 := by
  rw [squareDensity, integral_indicator measurableSet_unitSquare]
  have e : ∀ p : ℝ × ℝ, 4 / 5 * (1 + p.1 * p.2) =
      (fun _ => (4 / 5 : ℝ)) p.1 * (fun _ => 1) p.2 + (fun x => 4 / 5 * x) p.1 * id p.2 := by
    intro p
    simp only [id]
    ring
  simp only [e]
  rw [integral_add (integrableOn_unitSquare (by fun_prop)) (integrableOn_unitSquare (by fun_prop)),
    integral_unitSquare_mul (fun _ => 4 / 5) fun _ => 1,
    integral_unitSquare_mul (fun x => 4 / 5 * x) id]
  have c : ∫ x in (0 : ℝ)..1, 4 / 5 * x = 2 / 5 := by
    rw [intervalIntegral.integral_const_mul (4 / 5 : ℝ) fun x => x, integral_id]
    norm_num
  rw [c]
  simp only [id, integral_id, intervalIntegral.integral_const]
  norm_num

/-- `squareDensity` is affiliated. -/
theorem affiliated_squareDensity : Affiliated squareDensity := by
  refine AffiliatedOn.indicator ?_ isSublattice_unitSquare fun p hp => ?_
  · refine (Affiliated.const_mul ?_ _).affiliatedOn _ |>.mono subset_rfl |> fun h => h
    exact affiliated_prod_iff.2 fun x x' y y' hx hy => by
      nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hy)]
  · have := mul_nonneg hp.1.1 hp.2.1
    positivity

/-- The variables with density `squareDensity` are dependent: (D.1) is strict at some points. -/
theorem squareDensity_strict : squareDensity (1, 0) * squareDensity (0, 1) <
    squareDensity (0, 0) * squareDensity (1, 1) := by
  have h : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
      squareDensity (a, b) = 4 / 5 * (1 + a * b) :=
    fun a ha b hb => Set.indicator_of_mem (show (a, b) ∈ unitSquare from ⟨ha, hb⟩) _
  rw [h 1 (by simp) 0 (by simp), h 0 (by simp) 1 (by simp), h 0 (by simp) 0 (by simp),
    h 1 (by simp) 1 (by simp)]
  norm_num

/-- The slices of `squareDensity` are integrable. -/
theorem integrable_squareDensity_slice (x : ℝ) : Integrable fun y => squareDensity (x, y) := by
  have hm : Measurable fun y => squareDensity (x, y) :=
    measurable_squareDensity.comp measurable_prodMk_left
  refine Integrable.mono' (g := (Set.Icc (0 : ℝ) 1).indicator fun _ => 2)
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc)
    hm.aestronglyMeasurable (.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (squareDensity_nonneg _)]
  by_cases h : (x, y) ∈ unitSquare
  · rw [squareDensity, Set.indicator_of_mem h, Set.indicator_of_mem h.2]
    have h1 := h.1
    have h2 := h.2
    simp only [Set.mem_Icc] at h1 h2
    nlinarith
  · rw [squareDensity, Set.indicator_of_notMem h]
    exact Set.indicator_nonneg (fun _ _ => zero_le_two) y

/-- The marginal density of `squareDensity` is `(4/5) (1 + x / 2)` on `[0, 1]`, so that the
hypotheses of the results on conditional distributions hold for all `x` in `[0, 1]`. -/
theorem condMass_squareDensity {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    condMass squareDensity x = 4 / 5 * (1 + x / 2) := by
  have e : (fun y => squareDensity (x, y)) =
      (Set.Icc (0 : ℝ) 1).indicator fun y => 4 / 5 * (1 + x * y) := by
    funext y
    by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hy, squareDensity,
        Set.indicator_of_mem (show (x, y) ∈ unitSquare from ⟨hx, hy⟩)]
    · rw [Set.indicator_of_notMem hy, squareDensity,
        Set.indicator_of_notMem (show (x, y) ∉ unitSquare from fun h => hy h.2)]
  rw [condMass, e, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
  norm_num
  ring

/-- All the comparisons hold for this density, with nothing left to assume: the conditional
distribution function falls and the conditional mean rises with the conditioning variable. -/
theorem squareDensity_comparisons {x x' : ℝ} (hx : 0 ≤ x) (hxx : x ≤ x') (hx' : x' ≤ 1) :
    (∀ y, condCdf squareDensity x' y ≤ condCdf squareDensity x y) ∧
      condMean squareDensity id x ≤ condMean squareDensity id x' := by
  have m : ∀ {z : ℝ}, z ∈ Set.Icc (0 : ℝ) 1 → 0 < condMass squareDensity z := fun {z} hz => by
    rw [condMass_squareDensity hz]
    linarith [hz.1]
  have h1 := m ⟨hx, hxx.trans hx'⟩
  have h2 := m ⟨hx.trans hxx, hx'⟩
  have i : ∀ z, Integrable fun y => y * squareDensity (z, y) := by
    intro z
    refine (integrable_squareDensity_slice z).mono'
      (measurable_id.mul (measurable_squareDensity.comp
        measurable_prodMk_left)).aestronglyMeasurable (.of_forall fun y => ?_)
    rw [norm_mul, Real.norm_of_nonneg (squareDensity_nonneg _)]
    by_cases h : (z, y) ∈ unitSquare
    · refine mul_le_of_le_one_left (squareDensity_nonneg _) ?_
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [h.2.1], h.2.2⟩
    · simp [squareDensity, h]
  exact ⟨condCdf_antitone affiliated_squareDensity squareDensity_nonneg hxx
      (integrable_squareDensity_slice _) (integrable_squareDensity_slice _) h1 h2,
    condMean_id_mono affiliated_squareDensity measurable_squareDensity squareDensity_nonneg hxx
      (i _) (i _) h1 h2⟩

/-- The same function of two variables as a function on `ℝ²` in coordinates. -/
theorem affiliated_one_add_mul : AffiliatedOn (Set.univ.pi fun _ : Fin 2 => Set.Icc (0 : ℝ) 1)
    fun x => 1 + x 0 * x 1 := by
  have h : Affiliated fun p : ℝ × ℝ => 1 + p.1 * p.2 :=
    affiliated_prod_iff.2 fun x x' y y' hx hy => by
      nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hy)]
  exact (h.comp (φ := fun x : Fin 2 → ℝ => (x 0, x 1)) (fun _ _ => rfl)
    fun _ _ => rfl).affiliatedOn _

/-- (D.2) holds for `1 + x₁ x₂` on the open square: an instance of `equation_D_2_iff`. -/
theorem crossDeriv_one_add_mul_nonneg :
    ∀ x ∈ Set.univ.pi fun _ : Fin 2 => Set.Ioo (0 : ℝ) 1, ∀ i j, i ≠ j →
      0 ≤ crossDeriv (fun x : Fin 2 → ℝ => Real.log (1 + x 0 * x 1)) i j x := by
  refine (equation_D_2_iff (fun _ => isOpen_Ioo) (fun _ => Set.ordConnected_Ioo)
    (fun x hx => ?_) (ContDiff.contDiffOn (by fun_prop))).1
    (affiliated_one_add_mul.mono (Set.pi_mono fun _ _ => Set.Ioo_subset_Icc_self))
  have := mul_pos (hx 0 trivial).1 (hx 1 trivial).1
  linarith

/-- An instance of the result on boxes with nothing left to assume: for the density proportional
to `1 + x₁ x₂` on the unit square, the mean of `x₁ + x₂` given a box is nondecreasing in all four
endpoints. -/
theorem boxMean_one_add_mul {a b a' b' : Fin 2 → ℝ} (h : ∀ i, a i < b i) (h' : ∀ i, a' i < b' i)
    (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, b' i ≤ 1) (ha : a ≤ a') (hb : b ≤ b') :
    (∫ x in Set.Icc a b, (x 0 + x 1) * (1 + x 0 * x 1)) / ∫ x in Set.Icc a b, (1 + x 0 * x 1) ≤
      (∫ x in Set.Icc a' b', (x 0 + x 1) * (1 + x 0 * x 1)) /
        ∫ x in Set.Icc a' b', (1 + x 0 * x 1) := by
  have hc : IsCompact (Set.univ.pi fun _ : Fin 2 => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine boxMean_mono_of_pos (I := fun _ => Set.Icc (0 : ℝ) 1) (f := fun x => 1 + x 0 * x 1)
    (γ := fun x => x 0 + x 1) (fun _ => measurableSet_Icc) affiliated_one_add_mul (by fun_prop)
    (fun x hx => ?_) (fun x hx => ?_) (ContinuousOn.integrableOn_compact hc (by fun_prop))
    (fun x _ y _ hxy => add_le_add (hxy 0) (hxy 1)) (by fun_prop)
    (ContinuousOn.integrableOn_compact hc (by fun_prop)) h h' (fun x hx i _ => ?_)
    (fun x hx i _ => ?_) ha hb
  · have := mul_nonneg (hx 0 trivial).1 (hx 1 trivial).1
    linarith
  · have := mul_nonneg (interior_subset (hx 0 trivial)).1 (interior_subset (hx 1 trivial)).1
    linarith
  · exact ⟨(h0 i).trans (hx.1 i), (hx.2 i).trans ((hb i).trans (h1 i))⟩
  · exact ⟨(h0 i).trans ((ha i).trans (hx.1 i)), (hx.2 i).trans (h1 i)⟩

/-! ### The signals of Examples 6.1 and 6.2 -/

/-- The points `((x₁, x₂), t)` with `0 ≤ t ≤ 1` and `0 ≤ xᵢ - t ≤ 1`, the support of
`(S₁ + T, S₂ + T, T)` for `S₁, S₂, T` in the unit interval. -/
def sharedNoiseSet : Set ((ℝ × ℝ) × ℝ) :=
  {q | 0 ≤ q.2 ∧ q.2 ≤ 1 ∧ q.2 ≤ q.1.1 ∧ q.1.1 ≤ q.2 + 1 ∧ q.2 ≤ q.1.2 ∧ q.1.2 ≤ q.2 + 1}

/-- The support is a sublattice. -/
theorem isSublattice_sharedNoiseSet : IsSublattice sharedNoiseSet := by
  constructor
  · rintro ⟨⟨a, b⟩, t⟩ ⟨h1, h2, h3, h4, h5, h6⟩ ⟨⟨a', b'⟩, t'⟩ ⟨k1, k2, k3, k4, k5, k6⟩
    simp only at *
    refine ⟨le_sup_of_le_left h1, sup_le h2 k2, sup_le_sup h3 k3, ?_, sup_le_sup h5 k5, ?_⟩
    · exact sup_le (h4.trans (by gcongr; exact le_sup_left))
        (k4.trans (by gcongr; exact le_sup_right))
    · exact sup_le (h6.trans (by gcongr; exact le_sup_left))
        (k6.trans (by gcongr; exact le_sup_right))
  · rintro ⟨⟨a, b⟩, t⟩ ⟨h1, h2, h3, h4, h5, h6⟩ ⟨⟨a', b'⟩, t'⟩ ⟨k1, k2, k3, k4, k5, k6⟩
    simp only at *
    refine ⟨le_inf h1 k1, inf_le_of_left_le h2, inf_le_inf h3 k3, ?_, inf_le_inf h5 k5, ?_⟩
    · change min a a' ≤ min t t' + 1
      rw [← min_add_add_right]
      exact min_le_min h4 k4
    · change min b b' ≤ min t t' + 1
      rw [← min_add_add_right]
      exact min_le_min h6 k6

/-- The joint density of `X₁ = S₁ + T` and `X₂ = S₂ + T` in Example 6.2 (Krishna, p. 96), with
`S₁, S₂, T` independent and uniform on `[0, 1]`: the integral of the joint density with `T` over the
values of `T`, which is the length of the interval of `t` with `0 ≤ t ≤ 1` and
`0 ≤ xᵢ - t ≤ 1`. -/
noncomputable def sharedNoiseDensity (p : ℝ × ℝ) : ℝ :=
  max (min 1 (min p.1 p.2) - max 0 (max (p.1 - 1) (p.2 - 1))) 0

/-- `sharedNoiseDensity` is the marginal of the uniform density on `sharedNoiseSet`. -/
theorem sharedNoiseDensity_eq (p : ℝ × ℝ) : sharedNoiseDensity p =
    ∫ t, sharedNoiseSet.indicator (fun _ => (1 : ℝ)) (p, t) := by
  have e : (fun t => sharedNoiseSet.indicator (fun _ => (1 : ℝ)) (p, t)) =
      (Set.Icc (max 0 (max (p.1 - 1) (p.2 - 1))) (min 1 (min p.1 p.2))).indicator fun _ => 1 := by
    funext t
    have : (p, t) ∈ sharedNoiseSet ↔
        t ∈ Set.Icc (max 0 (max (p.1 - 1) (p.2 - 1))) (min 1 (min p.1 p.2)) := by
      simp only [sharedNoiseSet, Set.mem_ofPred_eq, Set.mem_Icc, max_le_iff, le_min_iff,
        sub_le_iff_le_add]
      tauto
    by_cases h : (p, t) ∈ sharedNoiseSet
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (this.1 h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h (this.2 h')]
  rw [e, integral_indicator measurableSet_Icc]
  simp [sharedNoiseDensity, measureReal_def, ENNReal.toReal_ofReal']

/-- **The signals of Example 6.2 are affiliated** (Krishna, p. 96, claimed there without
calculation). -/
theorem affiliated_sharedNoise : Affiliated sharedNoiseDensity := by
  have hm : MeasurableSet sharedNoiseSet := by
    have : sharedNoiseSet = {q | 0 ≤ q.2} ∩ ({q | q.2 ≤ 1} ∩ ({q | q.2 ≤ q.1.1} ∩
        ({q | q.1.1 ≤ q.2 + 1} ∩ ({q | q.2 ≤ q.1.2} ∩ {q | q.1.2 ≤ q.2 + 1})))) := rfl
    rw [this]
    refine .inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ ?_)))) <;>
      exact measurableSet_le (by fun_prop) (by fun_prop)
  have hfm : Measurable (sharedNoiseSet.indicator fun _ => (1 : ℝ)) :=
    measurable_const.indicator hm
  have h0 : ∀ q, 0 ≤ sharedNoiseSet.indicator (fun _ => (1 : ℝ)) q :=
    Set.indicator_nonneg fun _ _ => zero_le_one
  have h := (affiliated_indicator_one isSublattice_sharedNoiseSet).integral_right
    (affiliatedLaw_of_linearOrder (volume : Measure ℝ)) hfm h0 fun p => by
      refine Integrable.mono' (g := (Set.Icc (0 : ℝ) 1).indicator fun _ => 1)
        ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc)
        (hfm.comp measurable_prodMk_left).aestronglyMeasurable (.of_forall fun t => ?_)
      rw [Real.norm_of_nonneg (h0 _)]
      by_cases ht : (p, t) ∈ sharedNoiseSet
      · rw [Set.indicator_of_mem ht,
          Set.indicator_of_mem (show t ∈ Set.Icc (0 : ℝ) 1 from ⟨ht.1, ht.2.1⟩)]
      · rw [Set.indicator_of_notMem ht]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) t
  convert h using 1
  funext p
  exact sharedNoiseDensity_eq p

/-- **A nonincreasing function of the highest signal is affiliated.** If `h ≥ 0` is nonincreasing
on `C`, then `x ↦ h (max x₁, ..., xₙ)` satisfies (D.1) for vectors with coordinates in `C`. -/
theorem affiliated_antitone_max {ι : Type*} [Fintype ι] [Nonempty ι] {C : Set ℝ} {h : ℝ → ℝ}
    (hh : AntitoneOn h C) (h0 : ∀ z ∈ C, 0 ≤ h z) :
    AffiliatedOn (Set.univ.pi fun _ : ι => C)
      fun x => h (Finset.univ.sup' Finset.univ_nonempty x) := by
  have mem : ∀ x ∈ Set.univ.pi fun _ : ι => C,
      Finset.univ.sup' Finset.univ_nonempty x ∈ C := by
    intro x hx
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := ι)) x
    rw [hi]
    exact hx i trivial
  have hL : IsSublattice (Set.univ.pi fun _ : ι => C) := isSublattice_pi_linearOrder _ _
  have main : ∀ x ∈ Set.univ.pi fun _ : ι => C, ∀ y ∈ Set.univ.pi fun _ : ι => C,
      Finset.univ.sup' Finset.univ_nonempty x ≤ Finset.univ.sup' Finset.univ_nonempty y →
      h (Finset.univ.sup' Finset.univ_nonempty x) * h (Finset.univ.sup' Finset.univ_nonempty y) ≤
        h (Finset.univ.sup' Finset.univ_nonempty (x ⊔ y)) *
          h (Finset.univ.sup' Finset.univ_nonempty (x ⊓ y)) := by
    intro x hx y hy hxy
    have e1 : Finset.univ.sup' Finset.univ_nonempty (x ⊔ y) =
        Finset.univ.sup' Finset.univ_nonempty y := by
      refine le_antisymm (Finset.sup'_le _ _ fun i hi => sup_le ?_ ?_)
        (Finset.sup'_mono_fun fun i _ => le_sup_right)
      · exact (Finset.le_sup' x hi).trans hxy
      · exact Finset.le_sup' y hi
    have e2 : Finset.univ.sup' Finset.univ_nonempty (x ⊓ y) ≤
        Finset.univ.sup' Finset.univ_nonempty x :=
      Finset.sup'_mono_fun fun i _ => inf_le_left
    rw [e1, mul_comm]
    exact mul_le_mul_of_nonneg_left (hh (mem _ (hL.infClosed hx hy)) (mem x hx) e2)
      (h0 _ (mem y hy))
  intro x hx y hy
  rcases le_total (Finset.univ.sup' Finset.univ_nonempty x)
    (Finset.univ.sup' Finset.univ_nonempty y) with hxy | hxy
  · exact main x hx y hy hxy
  · have := main y hy x hx hxy
    rw [sup_comm, inf_comm]
    linarith

/-- **The signals of Example 6.1 are affiliated** (Krishna, p. 90): their joint density is
`(4 - z²) / (16 z²)` with `z = max (x₁, x₂, x₃)`, for signals in `(0, 2]`. -/
theorem affiliated_mineralRights : AffiliatedOn (Set.univ.pi fun _ : Fin 3 => Set.Ioc (0 : ℝ) 2)
    fun x => (4 - (Finset.univ.sup' Finset.univ_nonempty x) ^ 2) /
      (16 * (Finset.univ.sup' Finset.univ_nonempty x) ^ 2) := by
  refine affiliated_antitone_max (h := fun z => (4 - z ^ 2) / (16 * z ^ 2)) ?_ ?_
  · intro z hz w hw hzw
    have h1 := pow_pos hz.1 2
    have h2 := pow_le_pow_left₀ hz.1.le hzw 2
    simp only
    rw [div_le_div_iff₀ (mul_pos (by norm_num) (h1.trans_le h2)) (mul_pos (by norm_num) h1)]
    nlinarith
  · intro z hz
    have h2 := pow_le_pow_left₀ hz.1.le hz.2 2
    exact div_nonneg (by linarith) (by positivity)

/-- **Signals that are independent given a common value** (the mineral rights model, Krishna,
p. 90). If `V` has density `g` and given `V = v` the signals are independent with densities
`h i (· , v)`, each affiliated in `(xᵢ, v)`, then the signals have an affiliated joint density. -/
theorem affiliated_commonValue {ι : Type*} [Fintype ι] {g : ℝ → ℝ} {h : ι → ℝ × ℝ → ℝ}
    (hg : Measurable g) (hg0 : ∀ v, 0 ≤ g v) (hh : ∀ i, Affiliated (h i))
    (hhm : ∀ i, Measurable (h i)) (hh0 : ∀ i p, 0 ≤ h i p)
    (hi : ∀ x : ι → ℝ, Integrable fun v => g v * ∏ i, h i (x i, v)) :
    Affiliated fun x : ι → ℝ => ∫ v, g v * ∏ i, h i (x i, v) := by
  have h1 : Affiliated fun q : (ι → ℝ) × ℝ => g q.2 * ∏ i, h i (q.1 i, q.2) := by
    refine Affiliated.mul ((affiliated_of_linearOrder g).comp (φ := Prod.snd) (fun _ _ => rfl)
      fun _ _ => rfl) (affiliated_finset_prod _ (fun i _ => (hh i).comp
        (φ := fun q : (ι → ℝ) × ℝ => (q.1 i, q.2)) (fun _ _ => rfl) fun _ _ => rfl)
        fun i _ _ => hh0 i _) (fun _ => hg0 _) fun _ => Finset.prod_nonneg fun i _ => hh0 i _
  refine h1.integral_right (affiliatedLaw_of_linearOrder (volume : Measure ℝ)) ?_
    (fun _ => mul_nonneg (hg0 _) (Finset.prod_nonneg fun i _ => hh0 i _)) hi
  refine (hg.comp measurable_snd).mul (Finset.measurable_prod _ fun i _ => ?_)
  exact (hhm i).comp (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)

/-! ### Correlation without affiliation -/

/-- **Positive correlation does not imply affiliation** (Krishna, p. 87, calls affiliation a strong
form of positive correlation). On the unit square take the density `1 + φ x * φ y` with
`φ t = -5/6 + 3 t - 2 t²`, which is not monotone and has mean zero. The two variables are uniform
on `[0, 1]` and have covariance `(1/12)²`, but the density is not affiliated. -/
theorem correlation_not_affiliation : ∃ f : ℝ × ℝ → ℝ, (∀ p, 0 ≤ f p) ∧ Measurable f ∧
    (∀ p, p ∉ unitSquare → f p = 0) ∧ ∫ p, f p = 1 ∧
    (∫ p, p.1 * f p) * (∫ p, p.2 * f p) < ∫ p, p.1 * p.2 * f p ∧ ¬Affiliated f := by
  set φ : ℝ → ℝ := fun t => -5 / 6 + 3 * t - 2 * t ^ 2 with hφ
  have hφc : Continuous φ := by fun_prop
  have i0 : ∫ t in (0 : ℝ)..1, φ t = 0 := by
    simp only [hφ]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow, integral_id,
      intervalIntegral.integral_const]
    norm_num
  have i1 : ∫ t in (0 : ℝ)..1, t * φ t = 1 / 12 := by
    have e : ∀ t : ℝ, t * φ t = -5 / 6 * t + 3 * t ^ 2 - 2 * t ^ 3 := fun t => by
      simp only [hφ]
      ring
    simp only [e]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
      integral_pow, integral_id]
    norm_num
  set f : ℝ × ℝ → ℝ := unitSquare.indicator fun p => 1 + φ p.1 * φ p.2 with hf
  -- integrals against products
  have key : ∀ g h : ℝ → ℝ, Continuous g → Continuous h → ∫ p, g p.1 * h p.2 * f p =
      (∫ x in (0 : ℝ)..1, g x) * (∫ y in (0 : ℝ)..1, h y) +
        (∫ x in (0 : ℝ)..1, g x * φ x) * ∫ y in (0 : ℝ)..1, h y * φ y := by
    intro g h hg hh
    have e : (fun p : ℝ × ℝ => g p.1 * h p.2 * f p) = unitSquare.indicator fun p =>
        g p.1 * h p.2 + (fun x => g x * φ x) p.1 * (fun y => h y * φ y) p.2 := by
      funext p
      by_cases hp : p ∈ unitSquare
      · rw [hf, Set.indicator_of_mem hp, Set.indicator_of_mem hp]
        ring
      · rw [hf, Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, mul_zero]
    rw [e, integral_indicator measurableSet_unitSquare, integral_add
      (integrableOn_unitSquare (by fun_prop)) (integrableOn_unitSquare (by fun_prop)),
      integral_unitSquare_mul g h,
      integral_unitSquare_mul (fun x => g x * φ x) fun y => h y * φ y]
  have c1 : ∫ _ in (0 : ℝ)..1, (1 : ℝ) = 1 := by simp
  have c2 : ∫ x in (0 : ℝ)..1, x = 1 / 2 := by rw [integral_id]; norm_num
  have k0 := key (fun _ => 1) (fun _ => 1) continuous_const continuous_const
  have k1 := key (fun x => x) (fun _ => 1) continuous_id continuous_const
  have k2 := key (fun _ => 1) (fun x => x) continuous_const continuous_id
  have k3 := key (fun x => x) (fun x => x) continuous_id continuous_id
  simp only [one_mul, mul_one, c1, c2, i0, i1] at k0 k1 k2 k3
  have val : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, f (a, b) = 1 + φ a * φ b :=
    fun a ha b hb => Set.indicator_of_mem (show (a, b) ∈ unitSquare from ⟨ha, hb⟩) _
  have hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, |φ t| ≤ 1 := by
    intro t ht
    simp only [hφ, abs_le]
    constructor <;> nlinarith [ht.1, ht.2, sq_nonneg (t - 3 / 4), mul_nonneg ht.1
      (sub_nonneg.2 ht.2)]
  refine ⟨f, Set.indicator_nonneg fun p hp => ?_, ?_, fun p hp => Set.indicator_of_notMem hp _,
    ?_, ?_, fun h => ?_⟩
  · have h1 := abs_le.1 (hb _ hp.1)
    have h2 := abs_le.1 (hb _ hp.2)
    nlinarith [mul_nonneg (neg_le_iff_add_nonneg.1 h1.1) (neg_le_iff_add_nonneg.1 h2.1),
      mul_nonneg (sub_nonneg.2 h1.2) (sub_nonneg.2 h2.2)]
  · exact Measurable.indicator (by fun_prop) measurableSet_unitSquare
  · rw [k0]
    norm_num
  · rw [k1, k2, k3]
    norm_num
  · have := affiliated_prod_iff.1 h 0 (3 / 4) (3 / 4) 1 (by norm_num) (by norm_num)
    rw [val _ (by norm_num) _ (by norm_num), val _ (by norm_num) _ (by norm_num),
      val _ (by norm_num) _ (by norm_num), val _ (by norm_num) _ (by norm_num)] at this
    simp only [hφ] at this
    norm_num at this

end Krishna.Foundations
