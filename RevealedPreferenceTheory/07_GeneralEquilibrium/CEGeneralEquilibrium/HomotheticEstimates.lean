/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEGeneralEquilibrium.HomotheticDual
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The perturbed indirect utility functions of Mantel's theorem

Chambers and Echenique, *Revealed Preference Theory*, Section 9.2 (pp. 134-135). For a matrix `B`
with positive entries and weights `a` with positive entries and sum one, the function

`g(p) = (1/m) z(p) - ∑ₗ aₗ log (B p)ₗ`

(`mantelG`) is the book's `gⁱ` when `a` is the `i`-th column of `A`, `B = A` and
`z(p) = Zᵢ(p / ∑ pₗ)`. The book says that for `m` large enough `g` is convex because the second
derivatives of `Z` are bounded on `K`. We make this precise with first-order inequalities:

* `mantelBase_quad`: the base function is strongly convex on bounded sets of prices;
* `smooth_quad`: a `C²` function differs from its linearization by at most `β ‖q - p‖²` on a compact
  convex set;
* `mantel_support`: for `m` large, `g(q) ≥ g(p) - X(p) · (q - p)` for all `p` and `q` in the cone
  over the normalized prices `q ≥ ε`, where `X = -∇g`; the inequality is uniform on the whole cone
  although the cone is not bounded, because it is enough to check it at `q / (q · X(p))`;
* `claim_9_2_g_convex`: hence `g` is convex on the cone.
-/

namespace CE.GeneralEquilibrium

open CE.Foundations MWG.ConsumerChoice Filter Topology

variable {n : ℕ}

/-- The base indirect utility `-∑ₗ aₗ log (B p)ₗ`. -/
noncomputable def mantelBase (B : Matrix (Fin n) (Fin n) ℝ) (a p : Fin n → ℝ) : ℝ :=
  -∑ l, a l * Real.log (B.mulVec p l)

/-- Minus its gradient, `∑ₗ (aₗ / (B p)ₗ) Bₗ`. -/
noncomputable def mantelBaseX (B : Matrix (Fin n) (Fin n) ℝ) (a p : Fin n → ℝ) : Fin n → ℝ :=
  fun j => ∑ l, a l / B.mulVec p l * B l j

/-- The gradient of a function on `ℝⁿ` as a vector. -/
noncomputable def gradVec (z : (Fin n → ℝ) → ℝ) (p : Fin n → ℝ) : Fin n → ℝ :=
  fun j => fderiv ℝ z p (Pi.single j 1)

/-- The function `g` of the proof of Theorem 9.4. -/
noncomputable def mantelG (B : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (z : (Fin n → ℝ) → ℝ)
    (m : ℝ) (p : Fin n → ℝ) : ℝ := 1 / m * z p + mantelBase B a p

/-- Minus the gradient of `g`: the demand at income one. -/
noncomputable def mantelX (B : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (z : (Fin n → ℝ) → ℝ)
    (m : ℝ) (p : Fin n → ℝ) : Fin n → ℝ := mantelBaseX B a p - (1 / m) • gradVec z p

theorem dot_gradVec (z : (Fin n → ℝ) → ℝ) (p v : Fin n → ℝ) :
    v ⬝ᵥ gradVec z p = fderiv ℝ z p v := by
  have hv : v = ∑ j, v j • (Pi.single j (1 : ℝ) : Fin n → ℝ) := by
    funext l
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  rfl

/-! ### The base function -/

theorem mulVec_pos {B : Matrix (Fin n) (Fin n) ℝ} (hB : ∀ l j, 0 < B l j) (hn : 0 < n)
    {p : Fin n → ℝ} (hp : StrictlyPositive p) (l : Fin n) : 0 < B.mulVec p l :=
  Finset.sum_pos (fun j _ => mul_pos (hB l j) (hp j)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

/-- A quantitative version of the strict concavity of the logarithm. -/
theorem log_quad {u w b : ℝ} (hu : 0 < u) (hub : u ≤ b) (hw : 0 < w) (hwb : w ≤ b) :
    Real.log w - Real.log u ≤ (w - u) / u - (w - u) ^ 2 / (4 * b ^ 2) := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ u = s ^ 2 :=
    ⟨√u, Real.sqrt_pos.2 hu, (Real.sq_sqrt hu.le).symm⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 < t ∧ w = t ^ 2 :=
    ⟨√w, Real.sqrt_pos.2 hw, (Real.sq_sqrt hw.le).symm⟩
  have hb : 0 < b := hu.trans_le hub
  have h1 : Real.log (t ^ 2) - Real.log (s ^ 2) ≤ 2 * (t / s - 1) := by
    have := Real.log_le_sub_one_of_pos (div_pos ht hs)
    rw [Real.log_div ht.ne' hs.ne'] at this
    rw [Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have h2 : (t ^ 2 - s ^ 2) / s ^ 2 - 2 * (t / s - 1) = (t - s) ^ 2 / s ^ 2 := by
    field_simp
    ring
  have h3 : (t ^ 2 - s ^ 2) ^ 2 / (4 * b ^ 2) ≤ (t - s) ^ 2 / s ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : s * (t + s) ≤ 2 * b := by nlinarith [sq_nonneg (t - s)]
    have h5 : (s * (t + s)) ^ 2 ≤ (2 * b) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
    have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg (t - s))
    nlinarith
  linarith

/-- The base function is **strongly convex** on bounded sets of strictly positive prices. -/
theorem mantelBase_quad (hn : 0 < n) {B : Matrix (Fin n) (Fin n) ℝ} (hB : ∀ l j, 0 < B l j)
    (hinj : ∀ v, B.mulVec v = 0 → v = 0) {a : Fin n → ℝ} (ha : ∀ l, 0 < a l) (S : ℝ) :
    ∃ c > 0, ∀ p q : Fin n → ℝ, StrictlyPositive p → StrictlyPositive q → ∑ l, p l ≤ S →
      ∑ l, q l ≤ S → mantelBase B a p - (q - p) ⬝ᵥ mantelBaseX B a p + c * ‖q - p‖ ^ 2 ≤
        mantelBase B a q := by
  obtain ⟨a₀, ha₀, haa⟩ := exists_pos_le_all ha
  obtain ⟨κ, hκ, hanti⟩ := LinearMap.exists_antilipschitzWith B.mulVecLin
    (LinearMap.ker_eq_bot'.2 fun v hv => hinj v (by simpa using hv))
  have hκ' : (0 : ℝ) < κ := hκ
  set β := ∑ l, ∑ j, B l j with hβ
  have hle : ∀ l j, B l j ≤ β := fun l j =>
    (Finset.single_le_sum (fun j _ => (hB l j).le) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun l => ∑ j, B l j)
        (fun l _ => Finset.sum_nonneg fun j _ => (hB l j).le) (Finset.mem_univ l))
  have hβ0 : 0 < β := (hB ⟨0, hn⟩ ⟨0, hn⟩).trans_le (hle _ _)
  set b := β * (|S| + 1) with hb
  have hb0 : 0 < b := by positivity
  have hub : ∀ p : Fin n → ℝ, StrictlyPositive p → ∑ l, p l ≤ S → ∀ l, B.mulVec p l ≤ b := by
    intro p hp hpS l
    calc B.mulVec p l ≤ ∑ j, β * p j :=
          Finset.sum_le_sum (s := Finset.univ) (f := fun j => B l j * p j) fun j _ =>
            mul_le_mul_of_nonneg_right (hle l j) (hp j).le
      _ = β * ∑ j, p j := by rw [Finset.mul_sum]
      _ ≤ b := mul_le_mul_of_nonneg_left (by linarith [le_abs_self S]) hβ0.le
  refine ⟨a₀ / (4 * b ^ 2 * κ ^ 2), by positivity, fun p q hp hq hpS hqS => ?_⟩
  set v := q - p with hv
  have hBv : ∀ l, B.mulVec v l = B.mulVec q l - B.mulVec p l := fun l => by
    rw [hv, Matrix.mulVec_sub, Pi.sub_apply]
  -- the quadratic term
  have h1 : ‖v‖ ^ 2 / κ ^ 2 ≤ ∑ l, B.mulVec v l ^ 2 := by
    have h2 : ‖v‖ ≤ κ * ‖B.mulVec v‖ := by
      have := hanti.le_mul_dist v 0
      simpa [dist_eq_norm] using this
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨k, hk⟩ := Finite.exists_max fun l => ‖B.mulVec v l‖
    have h3 : ‖B.mulVec v‖ ≤ ‖B.mulVec v k‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hk
    have h4 : ‖B.mulVec v‖ ^ 2 ≤ ∑ l, B.mulVec v l ^ 2 := by
      calc ‖B.mulVec v‖ ^ 2 ≤ ‖B.mulVec v k‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
        _ = B.mulVec v k ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
        _ ≤ _ := Finset.single_le_sum (f := fun l => B.mulVec v l ^ 2)
          (fun l _ => sq_nonneg _) (Finset.mem_univ k)
    rw [div_le_iff₀ (by positivity)]
    have h5 : ‖v‖ ^ 2 ≤ (κ * ‖B.mulVec v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h6 := mul_le_mul_of_nonneg_left h4 (sq_nonneg (κ : ℝ))
    nlinarith
  have h7 : a₀ / (4 * b ^ 2 * κ ^ 2) * ‖v‖ ^ 2 ≤ ∑ l, a l * (B.mulVec v l ^ 2 / (4 * b ^ 2)) := by
    calc a₀ / (4 * b ^ 2 * κ ^ 2) * ‖v‖ ^ 2 = a₀ / (4 * b ^ 2) * (‖v‖ ^ 2 / κ ^ 2) := by
          field_simp
      _ ≤ a₀ / (4 * b ^ 2) * ∑ l, B.mulVec v l ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ∑ l, a₀ * (B.mulVec v l ^ 2 / (4 * b ^ 2)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ ≤ _ := Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (haa l) (by positivity)
  -- the linear term
  have h8 : v ⬝ᵥ mantelBaseX B a p = ∑ l, a l * (B.mulVec v l / B.mulVec p l) := by
    simp only [dotProduct, mantelBaseX, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Matrix.mulVec, dotProduct, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h9 : ∑ l, a l * Real.log (B.mulVec q l) - ∑ l, a l * Real.log (B.mulVec p l) ≤
      ∑ l, a l * (B.mulVec v l / B.mulVec p l) -
        ∑ l, a l * (B.mulVec v l ^ 2 / (4 * b ^ 2)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [← mul_sub, ← mul_sub, hBv l]
    exact mul_le_mul_of_nonneg_left (log_quad (mulVec_pos hB hn hp l) (hub p hp hpS l)
      (mulVec_pos hB hn hq l) (hub q hq hqS l)) (ha l).le
  simp only [mantelBase]
  rw [h8]
  linarith

theorem mantelBase_smul (hn : 0 < n) {B : Matrix (Fin n) (Fin n) ℝ} (hB : ∀ l j, 0 < B l j)
    {a : Fin n → ℝ} (ha1 : ∑ l, a l = 1) {p : Fin n → ℝ} (hp : StrictlyPositive p) {t : ℝ}
    (ht : 0 < t) : mantelBase B a (t • p) = mantelBase B a p - Real.log t := by
  simp only [mantelBase, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  have h : ∀ l, a l * Real.log (t * B.mulVec p l) =
      a l * Real.log t + a l * Real.log (B.mulVec p l) := fun l => by
    rw [Real.log_mul ht.ne' (mulVec_pos hB hn hp l).ne', mul_add]
  simp only [h, Finset.sum_add_distrib, ← Finset.sum_mul, ha1]
  ring

theorem dot_mantelBaseX (hn : 0 < n) {B : Matrix (Fin n) (Fin n) ℝ} (hB : ∀ l j, 0 < B l j)
    {a : Fin n → ℝ} (ha1 : ∑ l, a l = 1) {p : Fin n → ℝ} (hp : StrictlyPositive p) :
    p ⬝ᵥ mantelBaseX B a p = 1 := by
  rw [← ha1]
  simp only [dotProduct, mantelBaseX, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h1 : ∑ j, p j * (a l / B.mulVec p l * B l j) = a l / B.mulVec p l * B.mulVec p l := by
    generalize a l / B.mulVec p l = d
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, div_mul_cancel₀ _ (mulVec_pos hB hn hp l).ne']

theorem mantelBaseX_pos (hn : 0 < n) {B : Matrix (Fin n) (Fin n) ℝ} (hB : ∀ l j, 0 < B l j)
    {a : Fin n → ℝ} (ha : ∀ l, 0 < a l) {p : Fin n → ℝ} (hp : StrictlyPositive p) :
    StrictlyPositive (mantelBaseX B a p) := fun j =>
  Finset.sum_pos (fun l _ => mul_pos (div_pos (ha l) (mulVec_pos hB hn hp l)) (hB l j))
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩

theorem mulVec_continuous (B : Matrix (Fin n) (Fin n) ℝ) (l : Fin n) :
    Continuous fun p : Fin n → ℝ => B.mulVec p l := by
  unfold Matrix.mulVec dotProduct
  fun_prop

theorem mantelBaseX_continuousOn (hn : 0 < n) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ l j, 0 < B l j) (a : Fin n → ℝ) :
    ContinuousOn (mantelBaseX B a) {p | StrictlyPositive p} :=
  continuousOn_pi.2 fun _ => continuousOn_finsetSum _ fun l _ =>
    (continuousOn_const.div (mulVec_continuous B l).continuousOn
      fun _ hp => (mulVec_pos hB hn hp l).ne').mul continuousOn_const

theorem mantelBase_continuousOn (hn : 0 < n) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ l j, 0 < B l j) (a : Fin n → ℝ) :
    ContinuousOn (mantelBase B a) {p | StrictlyPositive p} :=
  (continuousOn_finsetSum _ fun l _ => continuousOn_const.mul
    ((mulVec_continuous B l).continuousOn.log fun _ hp => (mulVec_pos hB hn hp l).ne')).neg

theorem mantelBase_hasDerivAt (hn : 0 < n) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ l j, 0 < B l j) (a : Fin n → ℝ) {p : Fin n → ℝ} (hp : StrictlyPositive p)
    (v : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => mantelBase B a (p + t • v)) (-(v ⬝ᵥ mantelBaseX B a p)) 0 := by
  have h1 : ∀ l, HasDerivAt (fun t : ℝ => a l * Real.log (B.mulVec (p + t • v) l))
      (a l * (B.mulVec v l / B.mulVec p l)) 0 := by
    intro l
    have h2 : HasDerivAt (fun t : ℝ => B.mulVec p l + t * B.mulVec v l) (B.mulVec v l) 0 := by
      simpa using (hasDerivAt_mul_const (x := (0 : ℝ)) (B.mulVec v l)).const_add (B.mulVec p l)
    have h3 := h2.log (by simpa using (mulVec_pos hB hn hp l).ne')
    simp only [zero_mul, add_zero] at h3
    have h4 := h3.const_mul (a l)
    refine h4.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp [Matrix.mulVec_add, Matrix.mulVec_smul]
  have h5 := (HasDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) => h1 l).neg
  have h6 : v ⬝ᵥ mantelBaseX B a p = ∑ l, a l * (B.mulVec v l / B.mulVec p l) := by
    simp only [dotProduct, mantelBaseX, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Matrix.mulVec, dotProduct, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h6]
  exact h5

/-! ### The smooth perturbation -/

theorem isOpen_strictlyPositive : IsOpen {p : Fin n → ℝ | StrictlyPositive p} := by
  have : {p : Fin n → ℝ | StrictlyPositive p} = ⋂ l, {p | 0 < p l} := by
    ext p
    simp [StrictlyPositive]
  rw [this]
  exact isOpen_iInter_of_finite fun l => isOpen_lt continuous_const (continuous_apply l)

/-- A `C²` function differs from its linearization by a quadratic term, uniformly on a compact
convex subset of an open set: "the second derivatives of `Z` are bounded on `K`" (p. 135). -/
theorem smooth_quad {O C : Set (Fin n → ℝ)} (hO : IsOpen O) {z : (Fin n → ℝ) → ℝ}
    (hz : ContDiffOn ℝ 2 z O) (hC : IsCompact C) (hCc : Convex ℝ C) (hCO : C ⊆ O) :
    ∃ β, 0 ≤ β ∧ ∀ p ∈ C, ∀ q ∈ C, |z q - z p - (q - p) ⬝ᵥ gradVec z p| ≤ β * ‖q - p‖ ^ 2 := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ z) O := hz.fderiv_of_isOpen hO (by norm_num)
  have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ z)) O := h1.continuousOn_fderiv_of_isOpen hO le_rfl
  obtain ⟨β, hβ⟩ := hC.exists_bound_of_continuousOn
    (E := (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) (h2.mono hCO)
  have hd1 : ∀ x ∈ C, DifferentiableAt ℝ (fderiv ℝ z) x := fun x hx =>
    (h1.differentiableOn one_ne_zero).differentiableAt (hO.mem_nhds (hCO hx))
  have hd0 : ∀ x ∈ C, DifferentiableAt ℝ z x := fun x hx =>
    (hz.differentiableOn two_ne_zero).differentiableAt (hO.mem_nhds (hCO hx))
  refine ⟨|β|, abs_nonneg _, fun p hp q hq => ?_⟩
  have hD : Convex ℝ (C ∩ Metric.closedBall p ‖q - p‖) := hCc.inter (convex_closedBall _ _)
  have h3 : ∀ x ∈ C ∩ Metric.closedBall p ‖q - p‖,
      ‖fderiv ℝ z x - fderiv ℝ z p‖ ≤ |β| * ‖q - p‖ := by
    rintro x ⟨hx, hxb⟩
    have h4 := hCc.norm_image_sub_le_of_norm_fderiv_le hd1
      (fun y hy => (hβ y hy).trans (le_abs_self β)) hp hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hxb
    exact h4.trans (mul_le_mul_of_nonneg_left hxb (abs_nonneg _))
  have h5 := hD.norm_image_sub_le_of_norm_fderiv_le' (fun x hx => hd0 x hx.1) h3
    ⟨hp, Metric.mem_closedBall_self (norm_nonneg _)⟩
    (⟨hq, by rw [Metric.mem_closedBall, dist_eq_norm]⟩ : q ∈ C ∩ Metric.closedBall p ‖q - p‖)
  rw [Real.norm_eq_abs] at h5
  rw [dot_gradVec]
  calc _ ≤ _ := h5
    _ = _ := by ring

/-- Euler's identity for functions homogeneous of degree zero. -/
theorem dot_gradVec_of_homogeneous {z : (Fin n → ℝ) → ℝ} {p : Fin n → ℝ}
    (hz : DifferentiableAt ℝ z p) (hh : ∀ t : ℝ, 0 < t → z (t • p) = z p) :
    p ⬝ᵥ gradVec z p = 0 := by
  rw [dot_gradVec]
  have h1 : HasDerivAt (fun t : ℝ => t • p) p 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const p
  have h2 : HasDerivAt (fun t : ℝ => z (t • p)) (fderiv ℝ z p p) 1 := by
    have h3 : HasFDerivAt z (fderiv ℝ z p) ((1 : ℝ) • p) := by
      rw [one_smul]
      exact hz.hasFDerivAt
    exact h3.comp_hasDerivAt 1 h1
  have h4 : HasDerivAt (fun t : ℝ => z (t • p)) 0 1 := by
    refine (hasDerivAt_const (1 : ℝ) (z p)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with t ht
    exact hh t ht
  exact h2.unique h4

theorem gradVec_continuousOn {O : Set (Fin n → ℝ)} (hO : IsOpen O) {z : (Fin n → ℝ) → ℝ}
    (hz : ContDiffOn ℝ 2 z O) : ContinuousOn (gradVec z) O :=
  continuousOn_pi.2 fun _ =>
    (hz.continuousOn_fderiv_of_isOpen hO (by norm_num)).clm_apply continuousOn_const

/-! ### The normalized prices with coordinates at least `ε` -/

/-- The convex compact set of normalized prices with all coordinates at least `ε`. -/
def simplexAtLeast (n : ℕ) (ε : ℝ) : Set (Fin n → ℝ) := {p | (∀ l, ε ≤ p l) ∧ ∑ l, p l = 1}

theorem simplexAtLeast_subset {ε : ℝ} (hε : 0 < ε) : simplexAtLeast n ε ⊆ priceSimplexInt n :=
  fun _ hp => ⟨fun l => hε.trans_le (hp.1 l), hp.2⟩

theorem simplexAtLeast_isCompact {ε : ℝ} (hε : 0 < ε) : IsCompact (simplexAtLeast n ε) := by
  have h2 : IsClosed {p : Fin n → ℝ | ∑ l, p l = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have e : simplexAtLeast n ε =
      Set.Icc (fun _ => ε) (fun _ => 1) ∩ {p : Fin n → ℝ | ∑ l, p l = 1} := by
    ext p
    refine ⟨fun hp => ⟨⟨hp.1, fun l => ?_⟩, hp.2⟩, fun hp => ⟨hp.1.1, hp.2⟩⟩
    have := Finset.single_le_sum (f := p) (fun l _ => hε.le.trans (hp.1 l)) (Finset.mem_univ l)
    rw [hp.2] at this
    exact this
  rw [e]
  exact isCompact_Icc.inter_right h2

/-- **The supporting inequality for `g`** on normalized prices `p` and all strictly positive
multiples of normalized prices `q`, for all large `m`: `g(t q) ≥ g(p) + 1 - t q · X(p)`; moreover
`X(p) = -∇g(p)` is strictly positive. -/
theorem mantel_support (hn : 0 < n) {B : Matrix (Fin n) (Fin n) ℝ} (hB : ∀ l j, 0 < B l j)
    (hinj : ∀ v, B.mulVec v = 0 → v = 0) {a : Fin n → ℝ} (ha : ∀ l, 0 < a l)
    (ha1 : ∑ l, a l = 1) {z : (Fin n → ℝ) → ℝ}
    (hz : ContDiffOn ℝ 2 z {p | StrictlyPositive p})
    (hh : ∀ p, StrictlyPositive p → ∀ t : ℝ, 0 < t → z (t • p) = z p) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ > 0, ∀ m ≥ m₀, ∀ p ∈ simplexAtLeast n ε, StrictlyPositive (mantelX B a z m p) ∧
      p ⬝ᵥ mantelX B a z m p = 1 ∧ ∀ q ∈ simplexAtLeast n ε,
        (∀ t : ℝ, 0 < t → mantelG B a z m p + 1 - t * (q ⬝ᵥ mantelX B a z m p) ≤
          mantelG B a z m (t • q)) ∧
        Real.exp (mantelG B a z m p - mantelG B a z m q) ≤ q ⬝ᵥ mantelX B a z m p := by
  set Q := simplexAtLeast n ε with hQ
  have hQc : IsCompact Q := simplexAtLeast_isCompact hε
  have hQpos : ∀ p ∈ Q, StrictlyPositive p := fun p hp => (simplexAtLeast_subset hε hp).1
  have hOo := isOpen_strictlyPositive (n := n)
  -- bounds for the base demand and for the gradient of `z` on `Q`
  have hXc := (mantelBaseX_continuousOn hn hB a).mono hQpos
  obtain ⟨xl, hxl, hXl⟩ := exists_coord_lower_bound (hQc.image_of_continuousOn hXc) (by
    rintro _ ⟨p, hp, rfl⟩
    exact mantelBaseX_pos hn hB ha (hQpos p hp))
  obtain ⟨xu', hXu'⟩ := hQc.exists_bound_of_continuousOn hXc
  obtain ⟨G', hG'⟩ := hQc.exists_bound_of_continuousOn ((gradVec_continuousOn hOo hz).mono hQpos)
  set xu := |xu'|
  set G := |G'|
  have hxu0 : 0 ≤ xu := abs_nonneg _
  have hG0 : 0 ≤ G := abs_nonneg _
  have hXu : ∀ p ∈ Q, ∀ j, mantelBaseX B a p j ≤ xu := fun p hp j =>
    ((le_abs_self _).trans ((norm_le_pi_norm _ j).trans (hXu' p hp))).trans (le_abs_self _)
  have hG : ∀ p ∈ Q, ∀ j, |gradVec z p j| ≤ G := fun p hp j =>
    ((norm_le_pi_norm (gradVec z p) j).trans (hG' p hp)).trans (le_abs_self _)
  -- the bounded convex set of prices that contains the rescaled prices
  set S := 2 / xl + 1 with hS
  set ε' := ε / (xu + G + 1) with hε'
  have hε'0 : 0 < ε' := by positivity
  set C : Set (Fin n → ℝ) := {p | (∀ l, ε' ≤ p l) ∧ ∑ l, p l ≤ S} with hCdef
  have hCpos : ∀ p ∈ C, StrictlyPositive p := fun p hp l => hε'0.trans_le (hp.1 l)
  have hCconv : Convex ℝ C := by
    intro p hp q hq s t hs ht hst
    constructor
    · intro l
      have h1 := mul_le_mul_of_nonneg_left (hp.1 l) hs
      have h2 := mul_le_mul_of_nonneg_left (hq.1 l) ht
      have h3 : s * ε' + t * ε' = ε' := by rw [← add_mul, hst, one_mul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    · have h1 := mul_le_mul_of_nonneg_left hp.2 hs
      have h2 := mul_le_mul_of_nonneg_left hq.2 ht
      have h3 : s * S + t * S = S := by rw [← add_mul, hst, one_mul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      linarith
  have hCc : IsCompact C := by
    refine (isCompact_Icc (a := fun _ : Fin n => ε') (b := fun _ => S)).of_isClosed_subset ?_ ?_
    · have e : C = (⋂ l, {p : Fin n → ℝ | ε' ≤ p l}) ∩ {p | ∑ l, p l ≤ S} := by
        ext p
        simp [hCdef]
      rw [e]
      exact (isClosed_iInter fun l => isClosed_le continuous_const (continuous_apply l)).inter
        (isClosed_le (by fun_prop) continuous_const)
    · intro p hp
      exact ⟨hp.1, fun l => (Finset.single_le_sum (f := p) (fun l _ => (hCpos p hp l).le)
        (Finset.mem_univ l)).trans hp.2⟩
  have hQC : Q ⊆ C := fun p hp => by
    refine ⟨fun l => le_trans ?_ (hp.1 l), ?_⟩
    · exact div_le_self hε.le (by linarith)
    · rw [hp.2, hS]
      have : 0 < 2 / xl := by positivity
      linarith
  obtain ⟨c, hc, hbase⟩ := mantelBase_quad hn hB hinj ha S
  obtain ⟨β, hβ0, hsm⟩ := smooth_quad hOo hz hCc hCconv hCpos
  refine ⟨max 1 (max (2 * G / xl) (β / c)), lt_max_of_lt_left one_pos, fun m hm p hp => ?_⟩
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
  have hm0 : 0 < m := one_pos.trans_le hm1
  have hm2 : 2 * G / xl ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
  have hm3 : β / c ≤ m := ((le_max_right _ _).trans (le_max_right _ _)).trans hm
  have hpp := hQpos p hp
  -- bounds for `X`
  have hGm : ∀ j, |1 / m * gradVec z p j| ≤ G / m := fun j => by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / m), div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right (hG p hp j) hm0.le
  have hGm2 : G / m ≤ xl / 2 := by
    rw [div_le_iff₀ hxl] at hm2
    rw [div_le_iff₀ hm0]
    linarith
  have hGm1 : G / m ≤ G := div_le_self hG0 hm1
  have hXlo : ∀ j, xl / 2 ≤ mantelX B a z m p j := fun j => by
    have h1 := hXl _ ⟨p, hp, rfl⟩ j
    have h2 := (abs_le.1 (hGm j)).2
    simp only [mantelX, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hXhi : ∀ j, mantelX B a z m p j ≤ xu + G := fun j => by
    have h1 := hXu p hp j
    have h2 := (abs_le.1 (hGm j)).1
    simp only [mantelX, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hpX : p ⬝ᵥ mantelX B a z m p = 1 := by
    rw [mantelX, dotProduct_sub, dotProduct_smul, dot_mantelBaseX hn hB ha1 hpp,
      dot_gradVec_of_homogeneous ((hz.differentiableOn two_ne_zero).differentiableAt
        (hOo.mem_nhds hpp)) (hh p hpp), smul_zero, sub_zero]
  refine ⟨fun j => (half_pos hxl).trans_le (hXlo j), hpX, fun q hq => ?_⟩
  have hqp := hQpos q hq
  set X := mantelX B a z m p
  -- the inequality on `C`
  have hkey : ∀ r ∈ C, mantelG B a z m p + 1 - r ⬝ᵥ X ≤ mantelG B a z m r := by
    intro r hr
    have h1 := hbase p r hpp (hCpos r hr) (hQC hp).2 hr.2
    have h2 := (abs_le.1 (hsm p (hQC hp) r hr)).1
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / m)
    have h4 : 1 / m * β ≤ c := by
      rw [div_le_iff₀ hc] at hm3
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hm0]
      linarith
    have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖r - p‖)
    have h6 : (r - p) ⬝ᵥ X = r ⬝ᵥ X - 1 := by rw [sub_dotProduct, hpX]
    have h7 : (r - p) ⬝ᵥ X = (r - p) ⬝ᵥ mantelBaseX B a p -
        1 / m * ((r - p) ⬝ᵥ gradVec z p) := by
      simp only [X, mantelX, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    simp only [mantelG]
    nlinarith
  -- homogeneity
  have hhom : ∀ t : ℝ, 0 < t → mantelG B a z m (t • q) = mantelG B a z m q - Real.log t := by
    intro t ht
    simp only [mantelG]
    rw [hh q hqp t ht, mantelBase_smul hn hB ha1 hqp ht]
    ring
  -- rescale `q` to cost one at `X`
  have hqX1 : xl / 2 ≤ q ⬝ᵥ X := by
    calc xl / 2 = ∑ l, q l * (xl / 2) := by rw [← Finset.sum_mul, hq.2, one_mul]
      _ ≤ q ⬝ᵥ X := Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hXlo l) (hqp l).le
  have hqX2 : q ⬝ᵥ X ≤ xu + G := by
    calc q ⬝ᵥ X ≤ ∑ l, q l * (xu + G) :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hXhi l) (hqp l).le
      _ = xu + G := by rw [← Finset.sum_mul, hq.2, one_mul]
  have hqX0 : 0 < q ⬝ᵥ X := (half_pos hxl).trans_le hqX1
  have hrC : (q ⬝ᵥ X)⁻¹ • q ∈ C := by
    constructor
    · intro l
      simp only [Pi.smul_apply, smul_eq_mul]
      calc ε' ≤ ε / (q ⬝ᵥ X) := div_le_div_of_nonneg_left hε.le hqX0 (by linarith)
        _ = (q ⬝ᵥ X)⁻¹ * ε := by rw [div_eq_inv_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hq.1 l) (inv_pos.2 hqX0).le
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hq.2, mul_one]
      have h1 : (q ⬝ᵥ X)⁻¹ ≤ (xl / 2)⁻¹ := inv_anti₀ (half_pos hxl) hqX1
      have h2 : (xl / 2)⁻¹ = 2 / xl := by rw [inv_div]
      rw [hS]
      linarith
  have hlog : mantelG B a z m p ≤ mantelG B a z m q + Real.log (q ⬝ᵥ X) := by
    have h1 := hkey _ hrC
    rw [hhom _ (inv_pos.2 hqX0), smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ hqX0.ne',
      Real.log_inv] at h1
    linarith
  constructor
  · intro t ht
    rw [hhom t ht]
    have h1 := Real.log_le_sub_one_of_pos (mul_pos ht hqX0)
    rw [Real.log_mul ht.ne' hqX0.ne'] at h1
    linarith
  · rw [← Real.le_log_iff_exp_le hqX0]
    linarith

/-- **`gⁱ` is convex for large `m`** (Chambers-Echenique, p. 135), on the convex cone of all prices
`p ≫ 0` whose normalization has coordinates at least `ε`. (The set `K'` of the book, the cone over
an arbitrary compact `K ⊆ int Δ`, need not be convex; every such `K'` is contained in one of our
cones.) -/
theorem claim_9_2_g_convex (hn : 0 < n) {B : Matrix (Fin n) (Fin n) ℝ} (hB : ∀ l j, 0 < B l j)
    (hinj : ∀ v, B.mulVec v = 0 → v = 0) {a : Fin n → ℝ} (ha : ∀ l, 0 < a l)
    (ha1 : ∑ l, a l = 1) {z : (Fin n → ℝ) → ℝ}
    (hz : ContDiffOn ℝ 2 z {p | StrictlyPositive p})
    (hh : ∀ p, StrictlyPositive p → ∀ t : ℝ, 0 < t → z (t • p) = z p) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ > 0, ∀ m ≥ m₀, ConvexOn ℝ
      {p : Fin n → ℝ | StrictlyPositive p ∧ (∑ l, p l)⁻¹ • p ∈ simplexAtLeast n ε}
      (mantelG B a z m) := by
  obtain ⟨m₀, hm₀, h⟩ := mantel_support hn hB hinj ha ha1 hz hh hε
  refine ⟨m₀, hm₀, fun m hm => ?_⟩
  have hmem : ∀ p : Fin n → ℝ, (StrictlyPositive p ∧ (∑ l, p l)⁻¹ • p ∈ simplexAtLeast n ε) ↔
      StrictlyPositive p ∧ ∀ l, ε * ∑ j, p j ≤ p l := by
    intro p
    refine and_congr_right fun hp => ?_
    obtain ⟨hs, -, hs1⟩ := normalize_simplex hn hp
    have hs' : 0 < ∑ l, p l := inv_pos.1 hs
    refine ⟨fun h l => ?_, fun h => ⟨fun l => ?_, hs1⟩⟩
    · have := h.1 l
      rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ hs'] at this
      exact this
    · rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ hs']
      exact h l
  -- the supporting inequality at an arbitrary point of the cone
  have hsup : ∀ w ∈ {p : Fin n → ℝ | StrictlyPositive p ∧ (∑ l, p l)⁻¹ • p ∈ simplexAtLeast n ε},
      ∃ Y : Fin n → ℝ, w ⬝ᵥ Y = 1 ∧ ∀ q, StrictlyPositive q →
        (∑ l, q l)⁻¹ • q ∈ simplexAtLeast n ε →
          mantelG B a z m w + 1 - q ⬝ᵥ Y ≤ mantelG B a z m q := by
    rintro w ⟨hw, hwQ⟩
    have hs : 0 < (∑ l, w l)⁻¹ := (normalize_simplex hn hw).1
    set s := (∑ l, w l)⁻¹
    obtain ⟨-, h1, h2⟩ := h m hm _ hwQ
    refine ⟨s • mantelX B a z m (s • w), ?_, fun q hq hqQ => ?_⟩
    · rw [dotProduct_smul, ← smul_dotProduct]
      exact h1
    · have hr : 0 < (∑ l, q l)⁻¹ := (normalize_simplex hn hq).1
      set r := (∑ l, q l)⁻¹
      have h3 := (h2 _ hqQ).1 (s * r⁻¹) (by positivity)
      have h4 : (s * r⁻¹) • r • q = s • q := by
        rw [smul_smul, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]
      have hhom : ∀ p, StrictlyPositive p →
          mantelG B a z m (s • p) = mantelG B a z m p - Real.log s := fun p hp => by
        simp only [mantelG]
        rw [hh p hp s hs, mantelBase_smul hn hB ha1 hp hs]
        ring
      rw [h4, hhom w hw, hhom q hq, smul_dotProduct, smul_eq_mul, mul_assoc, ← mul_assoc r⁻¹,
        inv_mul_cancel₀ hr.ne', one_mul] at h3
      rw [dotProduct_smul, smul_eq_mul]
      linarith
  constructor
  · intro p hp q hq s t hs ht hst
    have hp' := (hmem p).1 hp
    have hq' := (hmem q).1 hq
    refine (hmem _).2 ⟨fun l => ?_, fun l => ?_⟩
    · exact (convex_Ioi (0 : ℝ)) (hp'.1 l) (hq'.1 l) hs ht hst
    · have h1 := mul_le_mul_of_nonneg_left (hp'.2 l) hs
      have h2 := mul_le_mul_of_nonneg_left (hq'.2 l) ht
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      linarith
  · intro p hp q hq s t hs ht hst
    have hw : s • p + t • q ∈
        {p : Fin n → ℝ | StrictlyPositive p ∧ (∑ l, p l)⁻¹ • p ∈ simplexAtLeast n ε} := by
      have hp' := (hmem p).1 hp
      have hq' := (hmem q).1 hq
      refine (hmem _).2 ⟨fun l => (convex_Ioi (0 : ℝ)) (hp'.1 l) (hq'.1 l) hs ht hst, fun l => ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (hp'.2 l) hs
      have h2 := mul_le_mul_of_nonneg_left (hq'.2 l) ht
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      linarith
    obtain ⟨Y, h1, h2⟩ := hsup _ hw
    have h3 := mul_le_mul_of_nonneg_left (h2 p hp.1 hp.2) hs
    have h4 := mul_le_mul_of_nonneg_left (h2 q hq.1 hq.2) ht
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h1
    obtain rfl : t = 1 - s := by linarith
    simp only [smul_eq_mul]
    nlinarith

end CE.GeneralEquilibrium
