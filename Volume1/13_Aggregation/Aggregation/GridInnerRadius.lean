/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Aggregation.InnerRadius
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Exact inner radii of the four-point grids

Kreps I, Problem 13.7, p. 328. The real grid has inner radius one. Its Cartesian
square has inner radius `sqrt 5 / 2` in the Euclidean metric. The complex plane
is used as the real Euclidean plane; the distance identity and an explicit bridge
to `EuclideanSpace ℝ (Fin 2)` are proved. The upper bound expresses each point as
a convex combination of a nearest grid corner and its two neighbors. Points just
above an edge midpoint prove that every smaller radius fails. Both finite sets
attain their scalar radii, so the infimum convention introduces no discrepancy.
-/

namespace Kreps.Aggregation
open scoped ENNReal NNReal

/-- The literal one-dimensional set in Problem 13.7. -/
def fourPointGrid : Set ℝ := {1, 2, 3, 4}

/-- The convex hull of the four-point grid lies between its endpoints. -/
theorem fourPointGrid_hull_bounds {x : ℝ} (hx : x ∈ convexHull ℝ fourPointGrid) :
    1 ≤ x ∧ x ≤ 4 := by
  apply convexHull_min (t := Set.Icc (1 : ℝ) 4) ?_ (convex_Icc _ _) hx
  intro y hy
  simp only [fourPointGrid, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl | rfl <;> norm_num

/-- Every point between one and four lies between adjacent grid points. -/
theorem fourPointGrid_bracket {x : ℝ} (hx : 1 ≤ x ∧ x ≤ 4) :
    ∃ a : ℝ, a ∈ fourPointGrid ∧ a + 1 ∈ fourPointGrid ∧ a ≤ x ∧ x ≤ a + 1 := by
  by_cases h2 : x ≤ 2
  · exact ⟨1, by simp [fourPointGrid], by norm_num [fourPointGrid], hx.1, by linarith⟩
  by_cases h3 : x ≤ 3
  · exact ⟨2, by simp [fourPointGrid], by norm_num [fourPointGrid], by linarith, by linarith⟩
  exact ⟨3, by simp [fourPointGrid], by norm_num [fourPointGrid], by linarith, by linarith [hx.2]⟩

/-- Adjacent grid points give a radius-one certificate for the line grid. -/
theorem fourPointGrid_radius_bound : InnerRadiusBound fourPointGrid 1 := by
  intro x hx
  obtain ⟨a, ha, hb, hax, hxb⟩ := fourPointGrid_bracket (fourPointGrid_hull_bounds hx)
  have ha' : a ∈ fourPointGrid ∩ Metric.closedBall x 1 :=
    ⟨ha, by rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith⟩
  have hb' : a + 1 ∈ fourPointGrid ∩ Metric.closedBall x 1 :=
    ⟨hb, by rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith⟩
  have hh := (convex_convexHull ℝ (fourPointGrid ∩ Metric.closedBall x 1))
    (subset_convexHull ℝ _ ha') (subset_convexHull ℝ _ hb')
    (show 0 ≤ a + 1 - x by linarith) (show 0 ≤ x - a by linarith)
    (show a + 1 - x + (x - a) = 1 by ring)
  convert hh using 1
  simp only [smul_eq_mul]
  ring

/-- Points immediately to the right of one rule out every radius below one. -/
theorem fourPointGrid_radius_lower {r : ℝ} (hr : 0 ≤ r)
    (h : InnerRadiusBound fourPointGrid r) : 1 ≤ r := by
  by_contra hn
  have hr1 : r < 1 := lt_of_not_ge hn
  let x : ℝ := 1 + (1 - r) / 2
  have hx1 : 1 < x := by dsimp [x]; linarith
  have hx2 : x < 2 := by dsimp [x]; linarith
  have hx : x ∈ convexHull ℝ fourPointGrid := by
    have hh := (convex_convexHull ℝ fourPointGrid)
      (subset_convexHull ℝ _ (by simp [fourPointGrid] : (1 : ℝ) ∈ fourPointGrid))
      (subset_convexHull ℝ _ (by simp [fourPointGrid] : (2 : ℝ) ∈ fourPointGrid))
      (show 0 ≤ 2 - x by linarith) (show 0 ≤ x - 1 by linarith)
      (show 2 - x + (x - 1) = 1 by ring)
    convert hh using 1
    simp
    ring
  have hs : fourPointGrid ∩ Metric.closedBall x r ⊆ Set.Iic (1 : ℝ) := by
    rintro y ⟨hy, hyr⟩
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hyr
    simp only [fourPointGrid, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    dsimp [x] at hyr
    rcases hy with rfl | rfl | rfl | rfl <;> simp only [Set.mem_Iic] <;> linarith
  have := convexHull_min hs (convex_Iic (1 : ℝ)) (h x hx)
  exact (not_le_of_gt hx1) this

/-- Problem 13.7, first part: the exact inner radius of the real four-point grid is one. -/
theorem problem_13_7_line : innerRadius fourPointGrid = 1 := by
  apply le_antisymm
  · simpa using innerRadius_le_of_bound (by norm_num : (0 : ℝ) ≤ 1) fourPointGrid_radius_bound
  · have hf : fourPointGrid.Finite := by simp [fourPointGrid]
    have h := fourPointGrid_radius_lower ENNReal.toReal_nonneg (innerRadius_attained_of_finite hf)
    have hn := (innerRadius_lt_top_of_isBounded hf.isBounded).ne
    exact_mod_cast (ENNReal.toReal_le_toReal (by norm_num) hn).mp (by simpa using h)

/-- The literal Cartesian square of the four-point grid, in the Euclidean complex plane. -/
def fourPointSquare : Set ℂ := {z | z.re ∈ fourPointGrid ∧ z.im ∈ fourPointGrid}

/-- Choose a nearest grid point and a neighboring point toward the given coordinate. -/
theorem fourPointGrid_nearest {x : ℝ} (hx : 1 ≤ x ∧ x ≤ 4) :
    ∃ a u t : ℝ, a ∈ fourPointGrid ∧ a + u ∈ fourPointGrid ∧
      u ^ 2 = 1 ∧ 0 ≤ t ∧ t ≤ 1 / 2 ∧ x = a + t * u := by
  obtain ⟨b, hb, hb1, hbx, hxb⟩ := fourPointGrid_bracket hx
  by_cases ht : x - b ≤ 1 / 2
  · refine ⟨b, 1, x - b, hb, hb1, by norm_num, by linarith, ht, ?_⟩
    ring
  · refine ⟨b + 1, -1, b + 1 - x, hb1, ?_, by norm_num, by linarith,
      by linarith, ?_⟩
    · simpa using hb
    · ring

/-- The complex plane uses the ordinary sum of squared coordinate differences. -/
theorem complex_dist_sq (x y : ℂ) :
    dist x y ^ 2 = (x.re - y.re) ^ 2 + (x.im - y.im) ^ 2 := by
  rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply, pow_two]

/-- The real/imaginary coordinate map preserves Euclidean distance exactly. -/
theorem complex_dist_euclidean (z w : ℂ) :
    dist z w = dist (WithLp.toLp 2 ![z.re, z.im] : EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 ![w.re, w.im]) := by
  have he := EuclideanSpace.real_norm_sq_eq
    ((WithLp.toLp 2 ![z.re, z.im] : EuclideanSpace ℝ (Fin 2)) -
      WithLp.toLp 2 ![w.re, w.im])
  simp only [Fin.sum_univ_succ, Fin.isValue, Fin.succ_zero_eq_one, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero] at he
  change ‖(WithLp.toLp 2 ![z.re, z.im] : EuclideanSpace ℝ (Fin 2)) -
    WithLp.toLp 2 ![w.re, w.im]‖ ^ 2 =
      (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 at he
  rw [← dist_eq_norm] at he
  nlinarith [complex_dist_sq z w, dist_nonneg (x := z) (y := w),
    dist_nonneg (x := (WithLp.toLp 2 ![z.re, z.im] : EuclideanSpace ℝ (Fin 2)))
      (y := WithLp.toLp 2 ![w.re, w.im])]

/-- A nonnegative three-point combination with total weight one belongs to the convex hull. -/
theorem triangle_mem_convexHull {S : Set ℂ} {a b c : ℂ} {s t : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t ≤ 1) :
    (1 - s - t) • a + s • b + t • c ∈ convexHull ℝ S := by
  have h := (convex_convexHull ℝ S).sum_mem (t := Finset.univ)
    (w := ![1 - s - t, s, t]) (z := ![a, b, c])
    (by intro i _; fin_cases i <;> simp <;> linarith)
    (by simp [Fin.sum_univ_succ])
    (by
      intro i _
      fin_cases i
      · exact subset_convexHull ℝ S ha
      · exact subset_convexHull ℝ S hb
      · exact subset_convexHull ℝ S hc)
  simpa [Fin.sum_univ_succ, add_assoc] using h

/-- A point in a quarter of a unit cell is a convex combination of three grid points at distance
at most sqrt(5)/2. -/
theorem square_corner_radius {a b u v s t : ℝ}
    (ha : a ∈ fourPointGrid) (hau : a + u ∈ fourPointGrid)
    (hb : b ∈ fourPointGrid) (hbv : b + v ∈ fourPointGrid)
    (hu : u ^ 2 = 1) (hv : v ^ 2 = 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    (⟨a + s * u, b + t * v⟩ : ℂ) ∈
      convexHull ℝ (fourPointSquare ∩
        Metric.closedBall (⟨a + s * u, b + t * v⟩ : ℂ) (Real.sqrt 5 / 2)) := by
  let x : ℂ := ⟨a + s * u, b + t * v⟩
  let A : ℂ := ⟨a, b⟩
  let B : ℂ := ⟨a + u, b⟩
  let C : ℂ := ⟨a, b + v⟩
  have hr : 0 ≤ Real.sqrt 5 / 2 := by positivity
  have hr2 : (Real.sqrt 5 / 2) ^ 2 = 5 / 4 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hss : s ^ 2 ≤ 1 / 4 := by nlinarith
  have htt : t ^ 2 ≤ 1 / 4 := by nlinarith
  have hs1 : (1 - s) ^ 2 ≤ 1 := by nlinarith
  have ht1 : (1 - t) ^ 2 ≤ 1 := by nlinarith
  have hA : A ∈ fourPointSquare ∩ Metric.closedBall x (Real.sqrt 5 / 2) := by
    refine ⟨⟨ha, hb⟩, ?_⟩
    rw [Metric.mem_closedBall]
    have he : dist A x ^ 2 = s ^ 2 + t ^ 2 := by
      rw [complex_dist_sq]
      change (a - (a + s * u)) ^ 2 + (b - (b + t * v)) ^ 2 = _
      calc
        _ = s ^ 2 * u ^ 2 + t ^ 2 * v ^ 2 := by ring
        _ = _ := by rw [hu, hv]; ring
    nlinarith [dist_nonneg (x := A) (y := x)]
  have hB : B ∈ fourPointSquare ∩ Metric.closedBall x (Real.sqrt 5 / 2) := by
    refine ⟨⟨hau, hb⟩, ?_⟩
    rw [Metric.mem_closedBall]
    have he : dist B x ^ 2 = (1 - s) ^ 2 + t ^ 2 := by
      rw [complex_dist_sq]
      change (a + u - (a + s * u)) ^ 2 + (b - (b + t * v)) ^ 2 = _
      calc
        _ = (1 - s) ^ 2 * u ^ 2 + t ^ 2 * v ^ 2 := by ring
        _ = _ := by rw [hu, hv]; ring
    nlinarith [dist_nonneg (x := B) (y := x)]
  have hC : C ∈ fourPointSquare ∩ Metric.closedBall x (Real.sqrt 5 / 2) := by
    refine ⟨⟨ha, hbv⟩, ?_⟩
    rw [Metric.mem_closedBall]
    have he : dist C x ^ 2 = s ^ 2 + (1 - t) ^ 2 := by
      rw [complex_dist_sq]
      change (a - (a + s * u)) ^ 2 + (b + v - (b + t * v)) ^ 2 = _
      calc
        _ = s ^ 2 * u ^ 2 + (1 - t) ^ 2 * v ^ 2 := by ring
        _ = _ := by rw [hu, hv]; ring
    nlinarith [dist_nonneg (x := C) (y := x)]
  have h := triangle_mem_convexHull hA hB hC hs ht (by linarith)
  convert h using 1
  apply Complex.ext <;> simp [A, B, C, Complex.add_re, Complex.add_im] <;> ring

/-- The planar grid hull lies in the coordinate square from one to four. -/
theorem fourPointSquare_hull_bounds {x : ℂ} (hx : x ∈ convexHull ℝ fourPointSquare) :
    (1 ≤ x.re ∧ x.re ≤ 4) ∧ (1 ≤ x.im ∧ x.im ≤ 4) := by
  have hc : Convex ℝ {z : ℂ | (1 ≤ z.re ∧ z.re ≤ 4) ∧ (1 ≤ z.im ∧ z.im ≤ 4)} := by
    intro a ha b hb s t hs ht hst
    simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul] at *
    constructor <;> constructor <;> nlinarith [mul_nonneg hs (sub_nonneg.mpr ha.1.1),
      mul_nonneg ht (sub_nonneg.mpr hb.1.1), mul_nonneg hs (sub_nonneg.mpr ha.1.2),
      mul_nonneg ht (sub_nonneg.mpr hb.1.2), mul_nonneg hs (sub_nonneg.mpr ha.2.1),
      mul_nonneg ht (sub_nonneg.mpr hb.2.1), mul_nonneg hs (sub_nonneg.mpr ha.2.2),
      mul_nonneg ht (sub_nonneg.mpr hb.2.2)]
  apply convexHull_min ?_ hc hx
  intro z hz
  exact ⟨fourPointGrid_hull_bounds (subset_convexHull ℝ _ hz.1),
    fourPointGrid_hull_bounds (subset_convexHull ℝ _ hz.2)⟩

/-- Nearest-corner triangles supply the planar radius certificate sqrt(5)/2. -/
theorem fourPointSquare_radius_bound :
    InnerRadiusBound fourPointSquare (Real.sqrt 5 / 2) := by
  intro x hx
  obtain ⟨hxr, hxi⟩ := fourPointSquare_hull_bounds hx
  obtain ⟨a, u, s, ha, hau, hu, hs, hs', hxe⟩ := fourPointGrid_nearest hxr
  obtain ⟨b, v, t, hb, hbv, hv, ht, ht', hye⟩ := fourPointGrid_nearest hxi
  have he : x = (⟨a + s * u, b + t * v⟩ : ℂ) := Complex.ext hxe hye
  rw [he]
  exact square_corner_radius ha hau hb hbv hu hv hs hs' ht ht'

/-- Points just above a lower-edge midpoint rule out every smaller Euclidean radius. -/
theorem fourPointSquare_radius_lower {r : ℝ} (hr : 0 ≤ r)
    (h : InnerRadiusBound fourPointSquare r) : Real.sqrt 5 / 2 ≤ r := by
  by_contra hn
  have hrlt : r < Real.sqrt 5 / 2 := lt_of_not_ge hn
  have hsqrt := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hr2 : r ^ 2 < 5 / 4 := by nlinarith [Real.sqrt_nonneg (5 : ℝ)]
  let δ : ℝ := (5 / 4 - r ^ 2) / 4
  have hd : 0 < δ := by dsimp [δ]; linarith
  have hd' : δ ≤ 1 / 2 := by dsimp [δ]; nlinarith [sq_nonneg r]
  let x : ℂ := ⟨3 / 2, 1 + δ⟩
  have hx : x ∈ convexHull ℝ fourPointSquare := by
    have ht := square_corner_radius (a := 1) (b := 1) (u := 1) (v := 1)
      (s := 1 / 2) (t := δ) (by simp [fourPointGrid]) (by norm_num [fourPointGrid])
      (by simp [fourPointGrid]) (by norm_num [fourPointGrid]) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hd.le hd'
    norm_num at ht
    exact convexHull_mono Set.inter_subset_left ht
  have hc : Convex ℝ {z : ℂ | z.im ≤ 1} := by
    intro a ha b hb s t hs ht hst
    simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.smul_im, smul_eq_mul] at *
    nlinarith [mul_nonneg hs (sub_nonneg.mpr ha), mul_nonneg ht (sub_nonneg.mpr hb)]
  have hsub : fourPointSquare ∩ Metric.closedBall x r ⊆ {z : ℂ | z.im ≤ 1} := by
    rintro z ⟨hz, hzr⟩
    have hreal : 1 / 4 ≤ (z.re - 3 / 2) ^ 2 := by
      rcases hz.1 with he | he | he | he
      all_goals rw [he]; norm_num
    have hdist : dist z x ^ 2 ≤ r ^ 2 := by
      rw [Metric.mem_closedBall] at hzr
      nlinarith [dist_nonneg (x := z) (y := x)]
    rw [complex_dist_sq] at hdist
    change (z.re - 3 / 2) ^ 2 + (z.im - (1 + δ)) ^ 2 ≤ r ^ 2 at hdist
    have hde : 4 * δ = 5 / 4 - r ^ 2 := by dsimp [δ]; ring
    rcases hz.2 with he | he | he | he
    · change z.im ≤ 1
      rw [he]
    all_goals rw [he] at hdist; exfalso; nlinarith [sq_nonneg δ]
  have hh := convexHull_min hsub hc (h x hx)
  change 1 + δ ≤ 1 at hh
  linarith

/-- The Cartesian square of the four-point grid is finite. -/
theorem fourPointSquare_finite : fourPointSquare.Finite := by
  have hf : fourPointGrid.Finite := by simp [fourPointGrid]
  apply ((hf.prod hf).image (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ))).subset
  intro z hz
  exact ⟨(z.re, z.im), hz, rfl⟩

/-- Problem 13.7, second part: the exact Euclidean inner radius is sqrt(5)/2. -/
theorem problem_13_7_plane : innerRadius fourPointSquare = ENNReal.ofReal (Real.sqrt 5 / 2) := by
  apply le_antisymm (innerRadius_le_of_bound (by positivity) fourPointSquare_radius_bound)
  have h := fourPointSquare_radius_lower ENNReal.toReal_nonneg
    (innerRadius_attained_of_finite fourPointSquare_finite)
  have hn := (innerRadius_lt_top_of_isBounded fourPointSquare_finite.isBounded).ne
  apply (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hn).mp
  simpa [ENNReal.toReal_ofReal (show 0 ≤ Real.sqrt 5 / 2 by positivity)] using h

end Kreps.Aggregation
