/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaCaseBased.Techniques
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Kernel estimation, and the mean of a normal distribution

Gilboa, section 19.2 (pp. 244-246), Example B and one case of Example D. Ranking real numbers by an
estimated kernel density is the special case (27) for every kernel, so A1, A2 and A3 hold. The text
says that all the axioms can be verified. Diversity can fail: it does for a kernel that ignores the
data. It holds for a kernel that is continuous in the data, integrates to one over the data as well
and has no row that is an affine combination of three others; the Gaussian kernel is of this kind.
Maximum likelihood for the mean of a normal distribution with known variance violates Diversity,
because the logarithm of the likelihood is a concave function of the mean.
-/

namespace Gilboa.CaseBased

/-- A **kernel** (Gilboa, pp. 244-245): a nonnegative function of the data point and the value that
is a density in the value. -/
structure IsKernel (k : ℝ → ℝ → ℝ) : Prop where
  nonneg : ∀ z x, 0 ≤ k z x
  integrable : ∀ z, MeasureTheory.Integrable (k z)
  integral_one : ∀ z, ∫ x, k z x = 1

/-- The **kernel density estimate** (Gilboa, p. 245) from a sample. -/
noncomputable def kernelDensity (k : ℝ → ℝ → ℝ) (l : List ℝ) (x : ℝ) : ℝ :=
  1 / (l.length : ℝ) * (l.map fun z => k z x).sum

/-- The estimate from a nonempty sample is itself a density. -/
theorem claim_19_2_kernel_density {k : ℝ → ℝ → ℝ} (hk : IsKernel k) {l : List ℝ} (hl : l ≠ []) :
    (∀ x, 0 ≤ kernelDensity k l x) ∧ ∫ x, kernelDensity k l x = 1 := by
  have hint : ∀ m : List ℝ, MeasureTheory.Integrable (fun x => (m.map fun z => k z x).sum) ∧
      ∫ x, (m.map fun z => k z x).sum = m.length := by
    intro m
    induction m with
    | nil => simp
    | cons z m ih =>
      simp only [List.map_cons, List.sum_cons]
      refine ⟨(hk.integrable z).add ih.1, ?_⟩
      rw [MeasureTheory.integral_add (hk.integrable z) ih.1, hk.integral_one, ih.2,
        List.length_cons]
      push_cast
      ring
  refine ⟨fun x => mul_nonneg (by positivity) (List.sum_nonneg ?_), ?_⟩
  · intro y hy
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
    exact hk.nonneg z x
  · have h1 : (l.length : ℝ) ≠ 0 := by simpa using hl
    simp only [kernelDensity]
    rw [MeasureTheory.integral_const_mul, (hint l).2, one_div_mul_cancel h1]

/-- **Example B** (Gilboa, p. 245): ranking values by the estimated density is the special case
of (27) with the kernel as matrix. -/
theorem claim_19_2_kernel_estimation (k : ℝ → ℝ → ℝ) (l : List ℝ) (hl : l ≠ []) (x y : ℝ) :
    kernelDensity k l y ≤ kernelDensity k l x ↔
      matrixRanking (fun a z => k z a) (countVector l) x y := by
  have h1 : 0 < 1 / (l.length : ℝ) :=
    one_div_pos.mpr (Nat.cast_pos.mpr (List.length_pos_iff.mpr hl))
  rw [kernelDensity, kernelDensity, mul_le_mul_iff_right₀ h1]
  change _ ↔ total _ _ ≤ total _ _
  rw [total_countVector, total_countVector]

/-- Kernel estimation satisfies A1, A2 and A3 for every kernel. -/
theorem claim_19_2_kernel_axioms (k : ℝ → ℝ → ℝ) :
    OrderAxiom (matrixRanking fun a z => k z a) ∧
      CombinationAxiom (matrixRanking fun a z => k z a) ∧
        ArchimedeanAxiom (matrixRanking fun a z => k z a) :=
  ⟨claim_19_1_order (represents_matrixRanking _),
    claim_19_1_combination (represents_matrixRanking _),
    claim_19_1_archimedean (represents_matrixRanking _)⟩

/-- The normal density as a kernel that ignores the data point. -/
noncomputable def blindKernel (_ x : ℝ) : ℝ := ProbabilityTheory.gaussianPDFReal 0 1 x

/-- The kernel that ignores the data is a kernel. -/
theorem blindKernel_isKernel : IsKernel blindKernel where
  nonneg := fun _ x => ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x
  integrable := fun _ => ProbabilityTheory.integrable_gaussianPDFReal 0 1
  integral_one := fun _ => ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero

/-- **Correction to Example B** (Gilboa, p. 245). The text says that the rankings of kernel
estimation satisfy the axioms. Diversity fails for a kernel that ignores the data. -/
theorem claim_19_2_kernel_axioms_printed_false :
    ¬ ∀ k, IsKernel k → DiversityAxiom (matrixRanking fun a z => k z a) := by
  intro h
  have h1 := (claim_19_1_diversity_iff (represents_matrixRanking _)).mp (h _ blindKernel_isKernel)
  rcases le_total (ProbabilityTheory.gaussianPDFReal 0 1 0)
    (ProbabilityTheory.gaussianPDFReal 0 1 1) with h2 | h2
  · exact diversified_two h1 (a := (0 : ℝ)) (b := 1) (by norm_num) fun _ => h2
  · exact diversified_two h1 (a := (1 : ℝ)) (b := 0) (by norm_num) fun _ => h2

/-- **When kernel estimation is diverse.** Suppose that the kernel also integrates to one over the
data point, as a function of the distance does, is continuous in the data point, and that no row
is an affine combination of three others. Then all four axioms hold. -/
theorem claim_19_2_kernel_diversity {k : ℝ → ℝ → ℝ}
    (hcont : ∀ x, Continuous fun z => k z x)
    (hint : ∀ x, MeasureTheory.Integrable fun z => k z x) (hone : ∀ x, ∫ z, k z x = 1)
    (hind : ∀ a b c d : ℝ, b ≠ a → c ≠ a → d ≠ a → ∀ l m t : ℝ, l + m + t = 1 →
      ¬ ∀ z, k z a = l * k z b + m * k z c + t * k z d) :
    let r : RankingFamily ℝ ℝ := matrixRanking fun a z => k z a
    OrderAxiom r ∧ CombinationAxiom r ∧ ArchimedeanAxiom r ∧ DiversityAxiom r := by
  refine (theorem_10 _).mpr ⟨_, ?_, represents_matrixRanking _⟩
  rintro ⟨a, b, c, d, l, m, t, hb, hc, hd, hsum, h⟩
  let g : ℝ → ℝ := fun z => l * k z b + m * k z c + t * k z d - k z a
  have hg0 : ∀ z, 0 ≤ g z := fun z => sub_nonneg.mpr (h z)
  have hi1 := (hint b).const_mul l
  have hi2 := (hint c).const_mul m
  have hi3 := (hint d).const_mul t
  have hgi : MeasureTheory.Integrable g := ((hi1.add hi2).add hi3).sub (hint a)
  have hgc : Continuous g := by
    have := hcont a
    have := hcont b
    have := hcont c
    have := hcont d
    fun_prop
  have hgz : ∫ z, g z = 0 := by
    have h1 : ∫ z, g z = l * (∫ z, k z b) + m * (∫ z, k z c) + t * (∫ z, k z d) -
        ∫ z, k z a := by
      have e1 : ∫ z, (l * k z b + m * k z c) = _ := MeasureTheory.integral_add hi1 hi2
      have e2 : ∫ z, (l * k z b + m * k z c + t * k z d) =
          (∫ z, (l * k z b + m * k z c)) + ∫ z, t * k z d :=
        MeasureTheory.integral_add (hi1.add hi2) hi3
      have e3 : ∫ z, g z = (∫ z, (l * k z b + m * k z c + t * k z d)) - ∫ z, k z a :=
        MeasureTheory.integral_sub ((hi1.add hi2).add hi3) (hint a)
      rw [e3, e2, e1, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul]
    rw [h1, hone, hone, hone, hone]
    linarith
  have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg hg0 hgi).mp hgz
  have hzero : g = 0 := (Continuous.ae_eq_iff_eq MeasureTheory.volume hgc continuous_zero).mp hae
  refine hind a b c d hb hc hd l m t hsum fun z => ?_
  have h2 := congrFun hzero z
  simp only [g, Pi.zero_apply] at h2
  linarith

/-- The **Gaussian kernel** with a given variance. -/
noncomputable def gaussianKernel (s : NNReal) (z x : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal z s x

/-- The Gaussian kernel is a kernel. -/
theorem gaussianKernel_isKernel {s : NNReal} (hs : s ≠ 0) : IsKernel (gaussianKernel s) where
  nonneg := fun z x => ProbabilityTheory.gaussianPDFReal_nonneg z s x
  integrable := fun z => ProbabilityTheory.integrable_gaussianPDFReal z s
  integral_one := fun z => ProbabilityTheory.integral_gaussianPDFReal_eq_one z hs

/-- The Gaussian kernel is symmetric in the data point and the value. -/
theorem gaussianKernel_symm (s : NNReal) (z x : ℝ) :
    gaussianKernel s z x = gaussianKernel s x z := by
  simp only [gaussianKernel, ProbabilityTheory.gaussianPDFReal]
  rw [show (x - z) ^ 2 = (z - x) ^ 2 by ring]

/-- An exponential function is not a combination of three exponential functions with other
rates. -/
theorem exp_not_combination {a b c d : ℝ} (hb : b ≠ a) (hc : c ≠ a) (hd : d ≠ a) (l m t : ℝ) :
    ¬ ∀ z : ℝ, Real.exp (a * z) =
      l * Real.exp (b * z) + m * Real.exp (c * z) + t * Real.exp (d * z) := by
  intro h
  let e : ℝ → (Multiplicative ℝ →* ℝ) := fun y =>
    { toFun := fun z => Real.exp (y * z.toAdd)
      map_one' := by simp
      map_mul' := fun z w => by simp [mul_add, Real.exp_add] }
  have he : ∀ y z : ℝ, e y (Multiplicative.ofAdd z) = Real.exp (y * z) := fun _ _ => rfl
  have hinj : Function.Injective e := by
    intro y w hyw
    have h1 := DFunLike.congr_fun hyw (Multiplicative.ofAdd 1)
    rw [he, he, mul_one, mul_one] at h1
    exact Real.exp_injective h1
  have hli := (linearIndependent_monoidHom (Multiplicative ℝ) ℝ).comp e hinj
  have hn := hli.notMem_span_image (s := {b, c, d}) (x := a) (by
    simp [hb.symm, hc.symm, hd.symm])
  refine hn ?_
  have h2 : (((fun f : Multiplicative ℝ →* ℝ => (f : Multiplicative ℝ → ℝ)) ∘ e) a) =
      l • (((fun f : Multiplicative ℝ →* ℝ => (f : Multiplicative ℝ → ℝ)) ∘ e) b) +
      m • (((fun f : Multiplicative ℝ →* ℝ => (f : Multiplicative ℝ → ℝ)) ∘ e) c) +
      t • (((fun f : Multiplicative ℝ →* ℝ => (f : Multiplicative ℝ → ℝ)) ∘ e) d) := by
    funext z
    exact h z.toAdd
  rw [h2]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, by simp, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, by simp, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, by simp, rfl⟩)

/-- The Gaussian kernel as a product of an exponential function of the data point and factors that
separate the data point from the value. -/
theorem gaussianKernel_factor (s : NNReal) (z x : ℝ) :
    gaussianKernel s z x = ((Real.sqrt (2 * Real.pi * s))⁻¹ * Real.exp (-z ^ 2 / (2 * s))) *
      (Real.exp (-x ^ 2 / (2 * s)) * Real.exp (x / s * z)) := by
  have h : Real.exp (-(x - z) ^ 2 / (2 * s)) = Real.exp (-z ^ 2 / (2 * s)) *
      (Real.exp (-x ^ 2 / (2 * s)) * Real.exp (x / s * z)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    by_cases hs : (s : ℝ) = 0
    · simp [hs]
    · field_simp
      ring
  rw [gaussianKernel, ProbabilityTheory.gaussianPDFReal, h]
  ring

/-- **Example B with a Gaussian kernel** (Gilboa, p. 245): all four axioms hold. -/
theorem claim_19_2_gaussian_kernel {s : NNReal} (hs : s ≠ 0) :
    let r : RankingFamily ℝ ℝ := matrixRanking fun a z => gaussianKernel s z a
    OrderAxiom r ∧ CombinationAxiom r ∧ ArchimedeanAxiom r ∧ DiversityAxiom r := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs)
  have hk := gaussianKernel_isKernel hs
  have hsw : ∀ x, (fun z => gaussianKernel s z x) = gaussianKernel s x :=
    fun x => funext fun z => gaussianKernel_symm s z x
  refine claim_19_2_kernel_diversity (fun x => ?_) (fun x => ?_) (fun x => ?_) ?_
  · simp only [gaussianKernel_factor]
    fun_prop
  · rw [hsw]; exact hk.integrable x
  · rw [hsw]; exact hk.integral_one x
  · intro a b c d hb hc hd l m t _ h
    have hdiv : ∀ {y : ℝ}, y ≠ a → y / s ≠ a / s := fun hy h1 =>
      hy ((div_left_inj' hs'.ne').mp h1)
    refine exp_not_combination (hdiv hb) (hdiv hc) (hdiv hd)
      (l * Real.exp (-b ^ 2 / (2 * s)) / Real.exp (-a ^ 2 / (2 * s)))
      (m * Real.exp (-c ^ 2 / (2 * s)) / Real.exp (-a ^ 2 / (2 * s)))
      (t * Real.exp (-d ^ 2 / (2 * s)) / Real.exp (-a ^ 2 / (2 * s))) fun z => ?_
    have h1 := h z
    simp only [gaussianKernel_factor] at h1
    have h2 : 0 < (Real.sqrt (2 * Real.pi * s))⁻¹ * Real.exp (-z ^ 2 / (2 * s)) := by positivity
    have h3 : Real.exp (-a ^ 2 / (2 * s)) * Real.exp (a / s * z) =
        l * (Real.exp (-b ^ 2 / (2 * s)) * Real.exp (b / s * z)) +
        m * (Real.exp (-c ^ 2 / (2 * s)) * Real.exp (c / s * z)) +
        t * (Real.exp (-d ^ 2 / (2 * s)) * Real.exp (d / s * z)) :=
      mul_left_cancel₀ h2.ne' (by linear_combination h1)
    have h4 := (Real.exp_pos (-a ^ 2 / (2 * s))).ne'
    refine mul_left_cancel₀ h4 (h3.trans ?_)
    generalize Real.exp (-a ^ 2 / (2 * s)) = u at h4 ⊢
    field_simp

/-- **Correction to Example D** (Gilboa, pp. 246-247). For the mean of a normal distribution with
known variance, maximum likelihood is represented by (27), and A1, A2 and A3 hold, but Diversity
fails: a mean between two others is never the strictly worst of the three. The text says that the
four techniques satisfy the axioms. -/
theorem claim_19_2_likelihood_axioms_printed_false {s : NNReal} (hs : s ≠ 0) :
    let f : ℝ → ℝ → ℝ := fun x a => ProbabilityTheory.gaussianPDFReal a s x
    RepresentsRankings (fun a x => Real.log (f x a)) (likelihoodRanking f) ∧
      ¬ DiversityAxiom (likelihoodRanking f) := by
  intro f
  have hf : ∀ x a, 0 < f x a := fun x a => ProbabilityTheory.gaussianPDFReal_pos a s x hs
  have hrep := claim_19_2_maximum_likelihood hf
  refine ⟨hrep, fun h => ?_⟩
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs)
  obtain ⟨I, h1, h2, _⟩ := h.1 0 2 1 3 (by norm_num)
  rw [strictAt_iff hrep] at h1 h2
  have hlog : ∀ x a, Real.log (f x a) =
      Real.log (Real.sqrt (2 * Real.pi * s))⁻¹ + -(x - a) ^ 2 / (2 * s) := by
    intro x a
    have h3 : (Real.sqrt (2 * Real.pi * s))⁻¹ ≠ 0 := by positivity
    simp only [f, ProbabilityTheory.gaussianPDFReal]
    rw [Real.log_mul h3 (Real.exp_pos _).ne', Real.log_exp]
  have h4 := total_mono (s := fun x => Real.log (f x 0) + Real.log (f x 2))
    (t := fun x => 2 * Real.log (f x 1)) (fun x => by
      rw [hlog, hlog, hlog]
      have h5 : -(x - 0) ^ 2 / (2 * (s : ℝ)) + -(x - 2) ^ 2 / (2 * s) =
          2 * (-(x - 1) ^ 2 / (2 * s)) - 1 / s := by
        field_simp
        ring
      have h6 : 0 < 1 / (s : ℝ) := by positivity
      linarith) I
  rw [total_add_fun, total_const_mul] at h4
  linarith

end Gilboa.CaseBased
