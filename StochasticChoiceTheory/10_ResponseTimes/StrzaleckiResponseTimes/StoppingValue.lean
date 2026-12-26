/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Convex.Integral

/-!
# Optimal stopping on a grid: the value function

The backward induction behind Strzalecki, *Stochastic Choice Theory*, Proposition 9.10 (p. 130).
A process moves in steps `j = 0, 1, 2, …`; step `j` adds an independent `N(0, u j)` variable and
costs `κ`. The agent who stops at `x` gets `|x| / 2`. `gridValue u κ N j x` is the value at step
`j` with at most `N` further steps.

The value function is even, convex and has slope at most one half (`niceFn_gridValue`), is
increasing in `N` (`gridValue_le_succ`), decreasing in `j` if the steps get smaller
(`gridValue_antitone`), does not fall when the grid is refined (`gridValue_refine`), and equals
`|x| / 2` when `|x|` is large (`gridValue_le_parabola`, `gridValue_eq_of_large`).
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- Even convex functions with slope at most one half. -/
def NiceFn (f : ℝ → ℝ) : Prop :=
  (∀ x y, |f x - f y| ≤ |x - y| / 2) ∧ (∀ x, f (-x) = f x) ∧ ConvexOn ℝ Set.univ f

/-- The reward `|x| / 2` is even, convex and has slope one half. -/
theorem niceFn_abs : NiceFn fun x => |x| / 2 := by
  refine ⟨fun x y => ?_, fun x => by simp only [abs_neg], ?_⟩
  · beta_reduce
    rw [← sub_div, abs_div, abs_two]
    have := abs_abs_sub_abs_le_abs_sub x y
    linarith
  · have h := (convexOn_norm (convex_univ (𝕜 := ℝ) (E := ℝ))).smul (c := (1 / 2 : ℝ)) (by norm_num)
    refine h.congr fun x _ => ?_
    simp only [smul_eq_mul, Real.norm_eq_abs]
    ring

/-- Functions with bounded slope are continuous. -/
theorem NiceFn.continuous {f : ℝ → ℝ} (hf : NiceFn f) : Continuous f := by
  have h : LipschitzWith (1 / 2) f := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, Real.dist_eq]
    have := hf.1 x y
    push_cast
    linarith
  exact h.continuous

/-- Away from zero the excess over `|x| / 2` falls. -/
theorem NiceFn.excess_antitone {f : ℝ → ℝ} (hf : NiceFn f) {x y : ℝ} (hxy : |x| ≤ |y|) :
    f y - |y| / 2 ≤ f x - |x| / 2 := by
  have e : ∀ z, f z = f |z| := fun z => by
    rcases abs_choice z with h | h
    · rw [h]
    · rw [h, hf.2.1]
  have h1 := (abs_le.1 (hf.1 |y| |x|)).2
  rw [abs_of_nonneg (sub_nonneg.2 hxy), ← e, ← e] at h1
  linarith

/-! ## Gaussian averages -/

/-- The average of `f` over `x + N(0, s)`. -/
noncomputable def gaussAvg (s : ℝ≥0) (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, f (x + y) ∂gaussianReal 0 s

/-- Functions with bounded slope are integrable. -/
theorem NiceFn.integrable {f : ℝ → ℝ} (hf : NiceFn f) (s : ℝ≥0) (x : ℝ) :
    Integrable (fun y => f (x + y)) (gaussianReal 0 s) := by
  have hid : Integrable (fun y : ℝ => y) (gaussianReal 0 s) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  refine ((integrable_const |f x|).add (hid.abs.div_const 2)).mono'
    (hf.continuous.comp (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  have h1 := hf.1 (x + y) x
  rw [add_sub_cancel_left] at h1
  rw [Real.norm_eq_abs, Pi.add_apply]
  have h2 := abs_sub_abs_le_abs_sub (f (x + y)) (f x)
  linarith

/-- The Gaussian law is symmetric. -/
theorem integral_gaussian_neg (s : ℝ≥0) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ y, g (-y) ∂gaussianReal 0 s = ∫ y, g y ∂gaussianReal 0 s := by
  have h : (gaussianReal 0 s).map (fun y => -y) = gaussianReal 0 s := by
    rw [gaussianReal_map_neg, neg_zero]
  conv_rhs => rw [← h]
  rw [integral_map (by fun_prop) hg.aestronglyMeasurable]

/-- Gaussian averages are monotone in the function. -/
theorem gaussAvg_mono {f g : ℝ → ℝ} (hf : NiceFn f) (hg : NiceFn g) (h : ∀ x, f x ≤ g x) (s : ℝ≥0)
    (x : ℝ) : gaussAvg s f x ≤ gaussAvg s g x :=
  integral_mono (hf.integrable s x) (hg.integrable s x) fun _ => h _

/-- Gaussian averages are even, convex and have slope at most one half. -/
theorem niceFn_gaussAvg {f : ℝ → ℝ} (hf : NiceFn f) (s : ℝ≥0) : NiceFn (gaussAvg s f) := by
  refine ⟨fun x y => ?_, fun x => ?_, convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  · unfold gaussAvg
    rw [← integral_sub (hf.integrable s x) (hf.integrable s y)]
    have h := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 s) (C := |x - y| / 2)
      (f := fun z => f (x + z) - f (y + z)) (Eventually.of_forall fun z => by
        have := hf.1 (x + z) (y + z)
        rwa [add_sub_add_right_eq_sub] at this)
    simpa using h
  · unfold gaussAvg
    rw [← integral_gaussian_neg s (g := fun y => f (x + y)) (hf.continuous.comp (by fun_prop))]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    beta_reduce
    rw [← hf.2.1]
    congr 1
    ring
  · unfold gaussAvg
    simp only [smul_eq_mul]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      ((hf.integrable s x).const_mul a) ((hf.integrable s y).const_mul b)]
    refine integral_mono (hf.integrable s _) (((hf.integrable s x).const_mul a).add
      ((hf.integrable s y).const_mul b)) fun z => ?_
    have h := hf.2.2.2 (Set.mem_univ (x + z)) (Set.mem_univ (y + z)) ha hb hab
    simp only [smul_eq_mul] at h
    beta_reduce
    have e : a * x + b * y + z = a * (x + z) + b * (y + z) := by
      have : z = (a + b) * z := by rw [hab, one_mul]
      linear_combination this
    rw [e]
    exact h

/-- **Jensen**: a convex function is at most its Gaussian average. -/
theorem le_gaussAvg {f : ℝ → ℝ} (hf : NiceFn f) (s : ℝ≥0) (x : ℝ) : f x ≤ gaussAvg s f x := by
  have h1 : ∫ y, f (x + -y) ∂gaussianReal 0 s = gaussAvg s f x :=
    integral_gaussian_neg s (g := fun y => f (x + y)) (hf.continuous.comp (by fun_prop))
  have hi : Integrable (fun y => f (x + -y)) (gaussianReal 0 s) := by
    have h := hf.integrable s (-x)
    refine h.congr (Eventually.of_forall fun y => ?_)
    beta_reduce
    rw [← hf.2.1]
    congr 1
    ring
  have h2 : ∫ _y, f x + f x ∂gaussianReal 0 s
      ≤ ∫ y, (f (x + y) + f (x + -y)) ∂gaussianReal 0 s := by
    refine integral_mono (integrable_const _) ((hf.integrable s x).add hi) fun y => ?_
    have h := hf.2.2.2 (Set.mem_univ (x + y)) (Set.mem_univ (x + -y))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h
    have e : 1 / 2 * (x + y) + 1 / 2 * (x + -y) = x := by ring
    rw [e] at h
    beta_reduce
    linarith
  rw [integral_add (hf.integrable s x) hi, h1, integral_const] at h2
  simp only [probReal_univ, one_smul] at h2
  unfold gaussAvg at h2 ⊢
  linarith

/-- Two Gaussian averages in a row are one with the sum of the variances. -/
theorem gaussAvg_gaussAvg {f : ℝ → ℝ} (hf : NiceFn f) (s r : ℝ≥0) (x : ℝ) :
    gaussAvg s (gaussAvg r f) x = gaussAvg (s + r) f x := by
  have hc : Continuous fun y => f (x + y) := hf.continuous.comp (by fun_prop)
  have h1 : gaussianReal 0 (s + r) = (gaussianReal 0 s) ∗ (gaussianReal 0 r) := by
    rw [gaussianReal_conv_gaussianReal, add_zero]
  unfold gaussAvg
  rw [h1, integral_conv (by rw [← h1]; exact hf.integrable _ x)]
  simp only [add_assoc]

/-- Averages of convex functions increase with the variance. -/
theorem gaussAvg_le_of_le {f : ℝ → ℝ} (hf : NiceFn f) {s r : ℝ≥0} (h : s ≤ r) (x : ℝ) :
    gaussAvg s f x ≤ gaussAvg r f x := by
  obtain ⟨d, rfl⟩ := exists_add_of_le h
  rw [← gaussAvg_gaussAvg hf]
  exact gaussAvg_mono hf (niceFn_gaussAvg hf d) (le_gaussAvg hf d) s x

/-! ## The value function -/

/-- The value at step `j` in state `x` with at most `N` further steps. -/
noncomputable def gridValue (u : ℕ → ℝ≥0) (κ : ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, _, x => |x| / 2
  | N + 1, j, x => max (|x| / 2) (gaussAvg (u j) (gridValue u κ N (j + 1)) x - κ)

/-- The value function is even, convex and has slope at most one half. -/
theorem niceFn_gridValue (u : ℕ → ℝ≥0) (κ : ℝ) (N : ℕ) : ∀ j, NiceFn (gridValue u κ N j) := by
  induction N with
  | zero => exact fun _ => niceFn_abs
  | succ N ih =>
    intro j
    have h1 := niceFn_abs
    have h2 := niceFn_gaussAvg (ih (j + 1)) (u j)
    refine ⟨fun x y => ?_, fun x => ?_, ?_⟩
    · simp only [gridValue]
      refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (h1.1 x y) ?_)
      rw [sub_sub_sub_cancel_right]
      exact h2.1 x y
    · simp only [gridValue]
      rw [abs_neg, h2.2.1]
    · have h3 : ConvexOn ℝ Set.univ fun x => gaussAvg (u j) (gridValue u κ N (j + 1)) x - κ :=
        h2.2.2.sub (concaveOn_const κ convex_univ)
      exact h1.2.2.sup h3

/-- Stopping at once is always possible. -/
theorem abs_le_gridValue (u : ℕ → ℝ≥0) (κ : ℝ) (N j : ℕ) (x : ℝ) :
    |x| / 2 ≤ gridValue u κ N j x := by
  cases N with
  | zero => exact le_rfl
  | succ N => exact le_max_left _ _

/-- Continuing for one step is always possible. -/
theorem continue_le_gridValue (u : ℕ → ℝ≥0) (κ : ℝ) (N j : ℕ) (x : ℝ) :
    gaussAvg (u j) (gridValue u κ N (j + 1)) x - κ ≤ gridValue u κ (N + 1) j x := le_max_right _ _

/-- Where stopping is not optimal the value is the value of continuing. -/
theorem gridValue_eq_continue {u : ℕ → ℝ≥0} {κ : ℝ} {N j : ℕ} {x : ℝ}
    (h : |x| / 2 < gridValue u κ (N + 1) j x) :
    gridValue u κ (N + 1) j x = gaussAvg (u j) (gridValue u κ N (j + 1)) x - κ := by
  simp only [gridValue] at h ⊢
  rcases max_choice (|x| / 2) (gaussAvg (u j) (gridValue u κ N (j + 1)) x - κ) with h1 | h1
  · rw [h1] at h
    exact absurd h (lt_irrefl _)
  · exact h1

/-- The value increases with the number of steps that are left. -/
theorem gridValue_le_succ (u : ℕ → ℝ≥0) (κ : ℝ) (N : ℕ) :
    ∀ j x, gridValue u κ N j x ≤ gridValue u κ (N + 1) j x := by
  induction N with
  | zero => exact fun j x => abs_le_gridValue u κ 1 j x
  | succ N ih =>
    intro j x
    refine max_le_max le_rfl (sub_le_sub_right ?_ κ)
    exact gaussAvg_mono (niceFn_gridValue u κ N _) (niceFn_gridValue u κ (N + 1) _) (ih (j + 1)) _ x

/-- The value increases with the number of steps that are left. -/
theorem gridValue_mono (u : ℕ → ℝ≥0) (κ : ℝ) (j : ℕ) (x : ℝ) :
    Monotone fun N => gridValue u κ N j x :=
  monotone_nat_of_le_succ fun N => gridValue_le_succ u κ N j x

/-- **The option value of waiting is decreasing**: if later steps carry less information, the
value falls over time. -/
theorem gridValue_antitone {u : ℕ → ℝ≥0} (hu : Antitone u) (κ : ℝ) (N : ℕ) (x : ℝ) :
    Antitone fun j => gridValue u κ N j x := by
  suffices h : ∀ N j x, gridValue u κ N (j + 1) x ≤ gridValue u κ N j x from
    antitone_nat_of_succ_le fun j => h N j x
  intro N
  induction N with
  | zero => exact fun _ _ => le_rfl
  | succ N ih =>
    intro j x
    refine max_le_max le_rfl (sub_le_sub_right ?_ κ)
    exact (gaussAvg_le_of_le (niceFn_gridValue u κ N _) (hu (Nat.le_succ j)) x).trans
      (gaussAvg_mono (niceFn_gridValue u κ N _) (niceFn_gridValue u κ N _) (ih (j + 1)) _ x)

/-- **Refining the grid does not lower the value.** -/
theorem gridValue_refine {u u' : ℕ → ℝ≥0} (hu : ∀ j, u j = u' (2 * j) + u' (2 * j + 1)) (κ : ℝ)
    (N : ℕ) : ∀ j x, gridValue u κ N j x ≤ gridValue u' (κ / 2) (2 * N) (2 * j) x := by
  induction N with
  | zero => exact fun _ _ => le_rfl
  | succ N ih =>
    intro j x
    have n1 := niceFn_gridValue u κ N (j + 1)
    have n2 := niceFn_gridValue u' (κ / 2) (2 * N) (2 * j + 2)
    have n3 := niceFn_gridValue u' (κ / 2) (2 * N + 1) (2 * j + 1)
    refine max_le (abs_le_gridValue _ _ _ _ _) ?_
    have h1 : gaussAvg (u j) (gridValue u κ N (j + 1)) x
        ≤ gaussAvg (u' (2 * j)) (gaussAvg (u' (2 * j + 1))
          (gridValue u' (κ / 2) (2 * N) (2 * j + 2))) x := by
      rw [gaussAvg_gaussAvg n2, ← hu]
      exact gaussAvg_mono n1 n2 (ih (j + 1)) _ x
    have h2 : gaussAvg (u' (2 * j)) (gaussAvg (u' (2 * j + 1))
          (gridValue u' (κ / 2) (2 * N) (2 * j + 2))) x - κ / 2
        ≤ gaussAvg (u' (2 * j)) (gridValue u' (κ / 2) (2 * N + 1) (2 * j + 1)) x := by
      have n4 := niceFn_gaussAvg n2 (u' (2 * j + 1))
      have h3 : gaussAvg (u' (2 * j)) (gaussAvg (u' (2 * j + 1))
          (gridValue u' (κ / 2) (2 * N) (2 * j + 2))) x - κ / 2
          = ∫ y, (gaussAvg (u' (2 * j + 1)) (gridValue u' (κ / 2) (2 * N) (2 * j + 2)) (x + y)
            - κ / 2) ∂gaussianReal 0 (u' (2 * j)) := by
        rw [integral_sub (n4.integrable _ x) (integrable_const _), integral_const]
        simp [gaussAvg]
      rw [h3]
      exact integral_mono ((n4.integrable _ x).sub (integrable_const _)) (n3.integrable _ x)
        fun y => continue_le_gridValue u' (κ / 2) (2 * N) (2 * j + 1) (x + y)
    have h4 := continue_le_gridValue u' (κ / 2) (2 * N + 1) (2 * j) x
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring]
    linarith

/-! ## An upper bound -/

/-- The parabola that touches `x / 2` at `a`. -/
noncomputable def parabola (a x : ℝ) : ℝ := x / 2 + (x - a) ^ 2 / (4 * a)

/-- The parabola lies above `|x| / 2`. -/
theorem abs_le_parabola {a : ℝ} (ha : 0 < a) (x : ℝ) : |x| / 2 ≤ parabola a x := by
  unfold parabola
  rcases abs_choice x with h | h
  · rw [h]
    have : 0 ≤ (x - a) ^ 2 / (4 * a) := by positivity
    linarith
  · rw [h]
    have h1 : 0 ≤ (x + a) ^ 2 / (4 * a) := by positivity
    have h2 : (x - a) ^ 2 / (4 * a) = (x + a) ^ 2 / (4 * a) - x := by field_simp; ring
    linarith

/-- The Gaussian average of the parabola. -/
theorem integral_parabola {a : ℝ} (ha : 0 < a) (s : ℝ≥0) (x : ℝ) :
    Integrable (fun y => parabola a (x + y)) (gaussianReal 0 s) ∧
      ∫ y, parabola a (x + y) ∂gaussianReal 0 s = parabola a x + s / (4 * a) := by
  have hid : Integrable (fun y : ℝ => y) (gaussianReal 0 s) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hsq : Integrable (fun y : ℝ => y ^ 2) (gaussianReal 0 s) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hv : ∫ y, y ^ 2 ∂gaussianReal 0 s = s := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := s)
    rw [variance_eq_integral measurable_id'.aemeasurable] at h
    simpa using h
  have hm : ∫ y, y ∂gaussianReal 0 s = 0 := integral_id_gaussianReal
  have e : ∀ y, parabola a (x + y)
      = parabola a x + ((1 / 2 + (x - a) / (2 * a)) * y + 1 / (4 * a) * y ^ 2) := fun y => by
    unfold parabola
    field_simp
    ring
  have hi : Integrable (fun y : ℝ => (1 / 2 + (x - a) / (2 * a)) * y + 1 / (4 * a) * y ^ 2)
      (gaussianReal 0 s) := (hid.const_mul _).add (hsq.const_mul _)
  simp only [e]
  refine ⟨(integrable_const _).add hi, ?_⟩
  rw [integral_add (integrable_const _) hi, integral_add (hid.const_mul _) (hsq.const_mul _),
    integral_const_mul, integral_const_mul, hm, hv, integral_const]
  simp
  ring

/-- **Large values**: if a step is worth less than its cost at `a`, that is `u j ≤ 4 a κ`, the
value lies below the parabola. -/
theorem gridValue_le_parabola {u : ℕ → ℝ≥0} {κ a : ℝ} (ha : 0 < a) (hu : ∀ j, (u j : ℝ) ≤ 4 * a * κ)
    (N : ℕ) : ∀ j x, gridValue u κ N j x ≤ parabola a x := by
  induction N with
  | zero => exact fun _ x => abs_le_parabola ha x
  | succ N ih =>
    intro j x
    refine max_le (abs_le_parabola ha x) ?_
    obtain ⟨h1, h2⟩ := integral_parabola ha (u j) x
    have h3 : gaussAvg (u j) (gridValue u κ N (j + 1)) x ≤ parabola a x + u j / (4 * a) := by
      rw [← h2]
      exact integral_mono ((niceFn_gridValue u κ N _).integrable _ x) h1 fun y => ih (j + 1) _
    have h4 : (u j : ℝ) / (4 * a) ≤ κ := by
      rw [div_le_iff₀ (by positivity)]
      linarith [hu j]
    linarith

/-- For `|x| ≥ a` stopping is optimal. -/
theorem gridValue_eq_of_large {u : ℕ → ℝ≥0} {κ a : ℝ} (ha : 0 < a) (hκ : 0 ≤ κ)
    (hu : ∀ j, (u j : ℝ) ≤ 4 * a * κ) (N j : ℕ) {x : ℝ} (hx : a ≤ |x|) :
    gridValue u κ N j x = |x| / 2 := by
  refine le_antisymm ?_ (abs_le_gridValue _ _ _ _ _)
  have e : gridValue u κ N j x = gridValue u κ N j |x| := by
    rcases abs_choice x with h | h
    · rw [h]
    · rw [h, (niceFn_gridValue u κ N j).2.1]
  have h1 := gridValue_le_parabola (ha.trans_le hx) (fun j => (hu j).trans (by gcongr)) N j |x|
  rw [e]
  simpa [parabola] using h1

/-- The gain from waiting is at most `a / 4`. -/
theorem gridValue_excess_le {u : ℕ → ℝ≥0} {κ a : ℝ} (ha : 0 < a) (hu : ∀ j, (u j : ℝ) ≤ 4 * a * κ)
    (N j : ℕ) (x : ℝ) : gridValue u κ N j x - |x| / 2 ≤ a / 4 := by
  have h1 := (niceFn_gridValue u κ N j).excess_antitone (x := 0) (y := x) (by simp)
  have h2 := gridValue_le_parabola ha hu N j 0
  have h3 : parabola a 0 = a / 4 := by unfold parabola; field_simp; ring
  rw [h3] at h2
  simp only [abs_zero, zero_div, sub_zero] at h1
  linarith

end Strzalecki.ResponseTimes
