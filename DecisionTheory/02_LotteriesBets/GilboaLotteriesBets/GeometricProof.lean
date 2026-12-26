/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaLotteriesBets.AlgebraicProof
import GilboaLotteriesBets.Differences

/-!
# The geometric proof of Theorem 3 in the Marschak-Machina triangle

Gilboa, Section 9.3.2, pp. 121-122, with footnote 69. For three outcomes `x₁ ≻ x₂ ≻ x₃` (here
`0`, `1`, `2`) a lottery is a point `(p₁, p₃)` of a triangle. The indifference curve of `x₂` is
the graph of a continuous function and a straight segment; every indifference curve is a segment
with the same slope; so one linear function ranks all lotteries. Footnote 69 is shown by a
preference whose indifference curves are segments of lines that meet at `(-1, -1)`.
-/

namespace Gilboa.LotteriesBets

open Kreps.ChoiceUnderUncertainty Convexity

variable {r : SimpleLottery (Fin 3) → SimpleLottery (Fin 3) → Prop}

/-- The Marschak-Machina triangle (Gilboa, p. 121). -/
def Triangle : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1}

/-- The point `(p₁, p₃)` of a lottery on three outcomes (Gilboa, p. 121). -/
def triPoint (P : SimpleLottery (Fin 3)) : ℝ × ℝ := (P.weights 0, P.weights 2)

/-- The three probabilities sum to one. -/
theorem geometric_total (P : SimpleLottery (Fin 3)) :
    P.weights 0 + P.weights 1 + P.weights 2 = 1 := by
  rw [← P.total_of_fintype, Fin.sum_univ_three]

/-- **Lotteries are the points of the triangle** (Gilboa, p. 121): the correspondence is one to
one and onto. -/
theorem claim_9_3_2_triangle : Set.BijOn triPoint Set.univ Triangle := by
  refine ⟨fun P _ => ?_, fun P _ Q _ h => ?_, fun q hq => ?_⟩
  · have h1 := geometric_total P
    have h2 : 0 ≤ P.weights 1 := P.nonneg 1
    exact ⟨P.nonneg 0, P.nonneg 2, by change P.weights 0 + P.weights 2 ≤ 1; linarith⟩
  · have h1 : P.weights 0 = Q.weights 0 := congrArg Prod.fst h
    have h2 : P.weights 2 = Q.weights 2 := congrArg Prod.snd h
    have h3 := geometric_total P
    have h4 := geometric_total Q
    apply StdSimplex.ext
    ext x
    fin_cases x
    · exact h1
    · change P.weights 1 = Q.weights 1
      linarith
    · exact h2
  · obtain ⟨h1, h2, h3⟩ := hq
    let P : SimpleLottery (Fin 3) :=
      { weights := Finsupp.equivFunOnFinite.symm ![q.1, 1 - q.1 - q.2, q.2]
        nonneg := by
          intro x
          fin_cases x
          · exact h1
          · change (0 : ℝ) ≤ 1 - q.1 - q.2
            linarith
          · exact h2
        total := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]
          change q.1 + (1 - q.1 - q.2) + q.2 = 1
          ring }
    exact ⟨P, Set.mem_univ _, rfl⟩

/-- The three sure outcomes are the corners `(1, 0)`, `(0, 0)` and `(0, 1)` (Gilboa, p. 121). -/
theorem claim_9_3_2_corners : triPoint (PureLottery 0) = (1, 0) ∧
    triPoint (PureLottery 1) = (0, 0) ∧ triPoint (PureLottery 2) = (0, 1) := by
  simp [triPoint, PureLottery]

/-- The point of a mixture is the same mixture of the points. -/
theorem geometric_point_mix (a : Weight) (P Q : SimpleLottery (Fin 3)) :
    triPoint (Mix a P Q) = (a.val * P.weights 0 + (1 - a.val) * Q.weights 0,
      a.val * P.weights 2 + (1 - a.val) * Q.weights 2) := by
  simp only [triPoint, lottery_mix_weight]

/-- The lottery at the point `(0, c)` of the vertical side. -/
noncomputable def SidePoint (c : Weight) : SimpleLottery (Fin 3) :=
  Mix c (PureLottery 2) (PureLottery 1)

/-- **One equivalent point on every segment** (Gilboa, p. 121). For every `c` in `[0, 1]` the
segment from `(1, 0)` to `(0, c)` has exactly one point indifferent to `(0, 0)`. -/
theorem claim_9_3_2_unique_point (h : VNMAxioms r) (h12 : Strict r (PureLottery 0) (PureLottery 1))
    (h23 : Strict r (PureLottery 1) (PureLottery 2)) (c : Weight) :
    ∃! a : Weight, Indifferent r (PureLottery 1) (Mix a (PureLottery 0) (SidePoint c)) := by
  have h1 : r (PureLottery 1) (SidePoint c) := by
    unfold SidePoint
    rw [mix_swap]
    exact (alt_segment_bounds h.1 (segment_strictIndependence h.1 h.2.2) h23.1 _).1
  exact claim_9_3_1_calibration h (strict_weak_trans h.1.2 h12 h1) h12.1 h1

/-- The calibrating weight of the middle outcome lies strictly between zero and one. -/
theorem geometric_weight_interior (h12 : Strict r (PureLottery 0) (PureLottery 1))
    (h23 : Strict r (PureLottery 1) (PureLottery 2)) {t : Weight}
    (ht : Indifferent r (PureLottery 1) (Mix t (PureLottery 0) (PureLottery 2))) :
    0 < t.val ∧ t.val < 1 := by
  constructor
  · refine lt_of_le_of_ne t.property.1 fun e => ?_
    rw [show t = 0 from Subtype.ext e.symm, mix_zero] at ht
    exact h23.2 ht.2
  · refine lt_of_le_of_ne t.property.2 fun e => ?_
    rw [show t = 1 from Subtype.ext e, mix_one] at ht
    exact h12.2 ht.1

/-- **The indifference curve of the middle outcome** (Gilboa, p. 121). The equivalent point on the
segment from `(1, 0)` to `(0, c)` depends continuously on `c`, and all these points lie on one
line through `(0, 0)`: with `t` the calibrating weight of `x₂`, they satisfy
`(1 - t) p₁ = t p₃`. -/
theorem claim_9_3_2_curve (h : VNMAxioms r) (h12 : Strict r (PureLottery 0) (PureLottery 1))
    (h23 : Strict r (PureLottery 1) (PureLottery 2)) {t : Weight}
    (ht : Indifferent r (PureLottery 1) (Mix t (PureLottery 0) (PureLottery 2))) :
    ∃ f : Weight → Weight, Continuous f ∧
      (∀ c a, Indifferent r (PureLottery 1) (Mix a (PureLottery 0) (SidePoint c)) ↔ a = f c) ∧
      Continuous (fun c => triPoint (Mix (f c) (PureLottery 0) (SidePoint c))) ∧
      ∀ c, (1 - t.val) * (triPoint (Mix (f c) (PureLottery 0) (SidePoint c))).1 =
        t.val * (triPoint (Mix (f c) (PureLottery 0) (SidePoint c))).2 := by
  obtain ⟨h0, h1⟩ := geometric_weight_interior h12 h23 ht
  have hd (c : Weight) : 0 < 1 - t.val + c.val * t.val := by
    have := mul_nonneg c.property.1 h0.le
    linarith
  let f : Weight → Weight := fun c => ⟨c.val * t.val / (1 - t.val + c.val * t.val),
    div_nonneg (mul_nonneg c.property.1 h0.le) (hd c).le,
    (div_le_one (hd c)).mpr (by linarith)⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.mul continuous_const).div
      (continuous_const.add (continuous_subtype_val.mul continuous_const)) fun c => (hd c).ne'
  have hp (c : Weight) : triPoint (Mix (f c) (PureLottery 0) (SidePoint c)) =
      ((f c).val, (1 - (f c).val) * c.val) := by
    rw [geometric_point_mix]
    simp [SidePoint, lottery_mix_weight, PureLottery]
  have hfc (c : Weight) : (f c).val = c.val * t.val / (1 - t.val + c.val * t.val) := rfl
  have hind (c : Weight) :
      Indifferent r (PureLottery 1) (Mix (f c) (PureLottery 0) (SidePoint c)) := by
    let s : Weight := ⟨c.val / (1 - t.val + c.val * t.val), div_nonneg c.property.1 (hd c).le,
      (div_le_one (hd c)).mpr (by nlinarith [c.property.2])⟩
    have hs : Mix (f c) (PureLottery 0) (SidePoint c) =
        Mix s (Mix t (PureLottery 0) (PureLottery 2)) (PureLottery 1) := by
      apply claim_9_3_2_triangle.injOn (Set.mem_univ _) (Set.mem_univ _)
      rw [hp, geometric_point_mix, hfc]
      have := (hd c).ne'
      simp only [lottery_mix_weight, PureLottery, StdSimplex.weights_single]
      simp only [Prod.mk.injEq]
      constructor
      · simp [s]
        ring
      · simp [s]
        field_simp
        ring
    rw [hs]
    have h2 := fact_16 h.1 h.2.2 (proposition_1_9e ht) s
    exact proposition_1_9f h.1.2 ht (proposition_1_9e h2)
  refine ⟨f, hf, fun c a => ⟨fun ha => ?_, fun ha => ha ▸ hind c⟩, ?_, fun c => ?_⟩
  · exact (claim_9_3_2_unique_point h h12 h23 c).unique ha (hind c)
  · simp only [hp]
    exact (continuous_subtype_val.comp hf).prodMk
      ((continuous_const.sub (continuous_subtype_val.comp hf)).mul continuous_subtype_val)
  · have h2 : (f c).val * (1 - t.val + c.val * t.val) = c.val * t.val :=
      div_mul_cancel₀ _ (hd c).ne'
    rw [hp]
    linear_combination h2

/-- **Sliding along the indifference direction** (Gilboa, p. 122). Every lottery is indifferent to
the lottery on the side from `(1, 0)` to `(0, 1)` that is reached by moving parallel to the
indifference curve of the middle outcome. -/
theorem claim_9_3_2_slide (h : VNMAxioms r) {t : Weight}
    (ht : Indifferent r (PureLottery 1) (Mix t (PureLottery 0) (PureLottery 2)))
    (P : SimpleLottery (Fin 3)) :
    ∃ c : Weight, c.val = P.weights 0 + t.val * P.weights 1 ∧
      Indifferent r P (Mix c (PureLottery 0) (PureLottery 2)) := by
  have h1 := geometric_total P
  have hp0 : 0 ≤ P.weights 0 := P.nonneg 0
  have hp1 : 0 ≤ P.weights 1 := P.nonneg 1
  have hp2 : 0 ≤ P.weights 2 := P.nonneg 2
  let c : Weight := ⟨P.weights 0 + t.val * P.weights 1,
    add_nonneg hp0 (mul_nonneg t.property.1 hp1), by nlinarith [t.property.2]⟩
  refine ⟨c, rfl, ?_⟩
  have key (x : Fin 3) : P.weights 1 * ((PureLottery (1 : Fin 3)).weights x -
      (Mix t (PureLottery (0 : Fin 3)) (PureLottery 2)).weights x) =
      1 * (P.weights x - (Mix c (PureLottery (0 : Fin 3)) (PureLottery 2)).weights x) := by
    rw [lottery_mix_weight, lottery_mix_weight]
    change _ = 1 * (_ - ((P.weights 0 + t.val * P.weights 1) * _ +
      (1 - (P.weights 0 + t.val * P.weights 1)) * _))
    fin_cases x
    · simp [PureLottery]
      ring
    · simp [PureLottery]
    · simp [PureLottery]
      linarith
  rcases eq_or_lt_of_le hp1 with h0 | h0
  · have he : P = Mix c (PureLottery 0) (PureLottery 2) := by
      apply StdSimplex.ext
      ext x
      have := key x
      rw [← h0] at this
      linarith
    rw [← he]
    exact proposition_1_9d h.1.1 P
  · refine ⟨(differences_rank h.2.2 h0 one_pos key).mp ht.1,
      (differences_rank h.2.2 h0 one_pos fun x => ?_).mp ht.2⟩
    linarith [key x]

/-- **Theorem 3 in the triangle** (Gilboa, p. 122). For `x₁ ≻ x₂ ≻ x₃` and V1-V3, there are
`a₁ > 0 > a₃` such that lotteries are ranked by `a₁ p₁ + a₃ p₃`. -/
theorem claim_9_3_2_linear_function (h : VNMAxioms r)
    (h12 : Strict r (PureLottery 0) (PureLottery 1))
    (h23 : Strict r (PureLottery 1) (PureLottery 2)) :
    ∃ a₁ a₃ : ℝ, a₃ < 0 ∧ 0 < a₁ ∧ ∀ P Q, r P Q ↔
      a₁ * (triPoint Q).1 + a₃ * (triPoint Q).2 ≤ a₁ * (triPoint P).1 + a₃ * (triPoint P).2 := by
  have h13 : Strict r (PureLottery 0) (PureLottery 2) := strict_weak_trans h.1.2 h12 h23.1
  obtain ⟨t, ht, _⟩ := claim_9_3_1_calibration h h13 h12.1 h23.1
  obtain ⟨h0, h1⟩ := geometric_weight_interior h12 h23 ht
  refine ⟨1 - t.val, -t.val, by linarith, by linarith, fun P Q => ?_⟩
  obtain ⟨c, hc, hP⟩ := claim_9_3_2_slide h ht P
  obtain ⟨d, hd, hQ⟩ := claim_9_3_2_slide h ht Q
  have h2 : r P Q ↔ d.val ≤ c.val := by
    rw [← ge_iff_le, ← fact_15 h.1 h.2.2 h13 c d]
    exact ⟨fun h3 => h.1.2 _ _ _ (h.1.2 _ _ _ hP.2 h3) hQ.1,
      fun h3 => h.1.2 _ _ _ (h.1.2 _ _ _ hP.1 h3) hQ.2⟩
  have h3 := geometric_total P
  have h4 := geometric_total Q
  rw [h2, hc, hd, show P.weights 1 = 1 - P.weights 0 - P.weights 2 by linarith,
    show Q.weights 1 = 1 - Q.weights 0 - Q.weights 2 by linarith]
  change _ ↔ (1 - t.val) * Q.weights 0 + -t.val * Q.weights 2 ≤
    (1 - t.val) * P.weights 0 + -t.val * P.weights 2
  constructor <;> intro h5 <;> linarith

/-- **All indifference curves are linear and parallel** (Gilboa, p. 122). Two lotteries are
indifferent if and only if their points lie on a common line `a₁ p₁ + a₃ p₃ = c`, with the same
`a₁ > 0 > a₃` for all curves. -/
theorem claim_9_3_2_curves_parallel (h : VNMAxioms r)
    (h12 : Strict r (PureLottery 0) (PureLottery 1))
    (h23 : Strict r (PureLottery 1) (PureLottery 2)) :
    ∃ a₁ a₃ : ℝ, a₃ < 0 ∧ 0 < a₁ ∧ ∀ P Q, Indifferent r P Q ↔
      a₁ * (triPoint P).1 + a₃ * (triPoint P).2 = a₁ * (triPoint Q).1 + a₃ * (triPoint Q).2 := by
  obtain ⟨a₁, a₃, h3, h1, hr⟩ := claim_9_3_2_linear_function h h12 h23
  refine ⟨a₁, a₃, h3, h1, fun P Q => ?_⟩
  rw [Indifferent, hr, hr]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

/-- **The expected-utility form** (Gilboa, p. 122): `u(x₁) = a₁`, `u(x₂) = 0`, `u(x₃) = a₃`. -/
theorem claim_9_3_2_expected_utility (h : VNMAxioms r)
    (h12 : Strict r (PureLottery 0) (PureLottery 1))
    (h23 : Strict r (PureLottery 1) (PureLottery 2)) :
    ∃ u : Fin 3 → ℝ, u 1 = 0 ∧ u 2 < 0 ∧ 0 < u 0 ∧ Represents (ExpectedUtility u) r := by
  obtain ⟨a₁, a₃, h3, h1, hr⟩ := claim_9_3_2_linear_function h h12 h23
  refine ⟨![a₁, 0, a₃], rfl, h3, h1, fun P Q => ?_⟩
  have he (R : SimpleLottery (Fin 3)) : ExpectedUtility ![a₁, 0, a₃] R =
      a₁ * (triPoint R).1 + a₃ * (triPoint R).2 := by
    rw [expectedUtility_eq_sum, Fin.sum_univ_three]
    change R.weights 0 * a₁ + R.weights 1 * 0 + R.weights 2 * a₃ =
      a₁ * R.weights 0 + a₃ * R.weights 2
    ring
  rw [he, he]
  exact hr P Q

/-- The index `(1 + p₁) / (1 + p₃)` of footnote 69. -/
noncomputable def FanIndex (P : SimpleLottery (Fin 3)) : ℝ :=
  (1 + P.weights 0) / (1 + P.weights 2)

/-- The preference of footnote 69, whose indifference curves fan out from `(-1, -1)`. -/
def FanPref (P Q : SimpleLottery (Fin 3)) : Prop := FanIndex Q ≤ FanIndex P

/-- The level sets of the index are the lines through `(-1, -1)`. -/
theorem geometric_fan_level (P : SimpleLottery (Fin 3)) (v : ℝ) :
    (v < FanIndex P ↔ 0 < ExpectedUtility ![2 - v, 1 - v, 1 - 2 * v] P) ∧
      (FanIndex P < v ↔ ExpectedUtility ![2 - v, 1 - v, 1 - 2 * v] P < 0) := by
  have h2 : 0 ≤ P.weights 2 := P.nonneg 2
  have hd : 0 < 1 + P.weights 2 := by linarith
  have h1 := geometric_total P
  have he : ExpectedUtility ![2 - v, 1 - v, 1 - 2 * v] P =
      1 + P.weights 0 - v * (1 + P.weights 2) := by
    rw [expectedUtility_eq_sum, Fin.sum_univ_three]
    change P.weights 0 * (2 - v) + P.weights 1 * (1 - v) + P.weights 2 * (1 - 2 * v) = _
    linear_combination (1 - v) * h1
  rw [he, FanIndex, lt_div_iff₀ hd, div_lt_iff₀ hd, sub_pos, sub_neg]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- **Footnote 69** (Gilboa, p. 121). There is a transitive and complete preference on the triangle
that ranks the three outcomes strictly, satisfies the continuity axiom, and has indifference
curves that are segments (every mixture of two indifferent lotteries is indifferent to them), but
not parallel ones: the lines that carry them meet at `(-1, -1)`, outside the triangle. It violates
independence. -/
theorem footnote_69 :
    Rational FanPref ∧ ArchimedeanMix FanPref ∧
      Strict FanPref (PureLottery 0) (PureLottery 1) ∧
      Strict FanPref (PureLottery 1) (PureLottery 2) ∧
      (∀ P Q, Indifferent FanPref P Q → ∀ a, Indifferent FanPref (Mix a P Q) P) ∧
      (∀ P Q, Indifferent FanPref P Q ↔ ((triPoint P).1 + 1) * ((triPoint Q).2 + 1) =
        ((triPoint Q).1 + 1) * ((triPoint P).2 + 1)) ∧
      ((-1, -1) : ℝ × ℝ) ∉ Triangle ∧
      (∃ P Q R S, Indifferent FanPref P Q ∧ Indifferent FanPref R S ∧
        ((triPoint Q).1 - (triPoint P).1) * ((triPoint S).2 - (triPoint R).2) ≠
          ((triPoint Q).2 - (triPoint P).2) * ((triPoint S).1 - (triPoint R).1)) ∧
      ¬ Independence FanPref := by
  have hs (P Q : SimpleLottery (Fin 3)) : Strict FanPref P Q ↔ FanIndex Q < FanIndex P := by
    rw [Strict, FanPref, FanPref, not_le]
    exact ⟨And.right, fun h => ⟨h.le, h⟩⟩
  have hind (P Q : SimpleLottery (Fin 3)) :
      Indifferent FanPref P Q ↔ FanIndex P = FanIndex Q :=
    ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩
  have hpos (P : SimpleLottery (Fin 3)) : 0 < 1 + P.weights 2 := by
    have : 0 ≤ P.weights 2 := P.nonneg 2
    linarith
  have hline (P Q : SimpleLottery (Fin 3)) : Indifferent FanPref P Q ↔
      ((triPoint P).1 + 1) * ((triPoint Q).2 + 1) =
        ((triPoint Q).1 + 1) * ((triPoint P).2 + 1) := by
    rw [hind, FanIndex, FanIndex, div_eq_div_iff (hpos P).ne' (hpos Q).ne']
    change _ ↔ (P.weights 0 + 1) * (Q.weights 2 + 1) = (Q.weights 0 + 1) * (P.weights 2 + 1)
    constructor <;> intro h <;> linarith
  have hrat : Rational FanPref := ⟨fun P Q => le_total _ _, fun P Q R h1 h2 => le_trans h2 h1⟩
  have hseg : ∀ P Q, Indifferent FanPref P Q → ∀ a, Indifferent FanPref (Mix a P Q) P := by
    intro P Q h a
    rw [hline] at h ⊢
    rw [geometric_point_mix]
    change (P.weights 0 + 1) * (Q.weights 2 + 1) = (Q.weights 0 + 1) * (P.weights 2 + 1) at h
    change (a.val * P.weights 0 + (1 - a.val) * Q.weights 0 + 1) * (P.weights 2 + 1) =
      (P.weights 0 + 1) * (a.val * P.weights 2 + (1 - a.val) * Q.weights 2 + 1)
    linear_combination -(1 - a.val) * h
  obtain ⟨P, _, hP⟩ := claim_9_3_2_triangle.surjOn
    (show ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ Triangle by norm_num [Triangle])
  obtain ⟨R, _, hR⟩ := claim_9_3_2_triangle.surjOn
    (show ((1 / 2, 0) : ℝ × ℝ) ∈ Triangle by norm_num [Triangle])
  obtain ⟨S, _, hS⟩ := claim_9_3_2_triangle.surjOn
    (show ((4 / 5, 1 / 5) : ℝ × ℝ) ∈ Triangle by norm_num [Triangle])
  have hO : triPoint (PureLottery 1) = (0, 0) := claim_9_3_2_corners.2.1
  have h1 : Indifferent FanPref (PureLottery 1) P := by
    rw [hline, hO, hP]
    norm_num
  have h2 : Indifferent FanPref R S := by
    rw [hline, hR, hS]
    norm_num
  refine ⟨hrat, ?_, ?_, ?_, hseg, hline, ?_, ⟨PureLottery 1, P, R, S, h1, h2, ?_⟩, ?_⟩
  · intro P Q R hPQ hQR
    rw [hs] at hPQ hQR
    have hQ : ExpectedUtility ![2 - FanIndex Q, 1 - FanIndex Q, 1 - 2 * FanIndex Q] Q = 0 :=
      le_antisymm
        (not_lt.mp fun h => lt_irrefl _ ((geometric_fan_level Q (FanIndex Q)).1.mpr h))
        (not_lt.mp fun h => lt_irrefl _ ((geometric_fan_level Q (FanIndex Q)).2.mpr h))
    have hsu (u : Fin 3 → ℝ) (P Q : SimpleLottery (Fin 3)) :
        Strict (fun P Q => ExpectedUtility u Q ≤ ExpectedUtility u P) P Q ↔
          ExpectedUtility u Q < ExpectedUtility u P := by
      rw [Strict, not_le]
      exact ⟨And.right, fun h => ⟨h.le, h⟩⟩
    obtain ⟨a, b, ha, hb, h3, h4⟩ := (theorem_3_necessity
      ![2 - FanIndex Q, 1 - FanIndex Q, 1 - 2 * FanIndex Q]).2.1 P Q R
      ((hsu _ _ _).mpr (by rw [hQ]; exact (geometric_fan_level P _).1.mp hPQ))
      ((hsu _ _ _).mpr (by rw [hQ]; exact (geometric_fan_level R _).2.mp hQR))
    rw [hsu, hQ] at h3 h4
    exact ⟨a, b, ha, hb, (hs _ _).mpr ((geometric_fan_level _ _).1.mpr h3),
      (hs _ _).mpr ((geometric_fan_level _ _).2.mpr h4)⟩
  · rw [hs]
    norm_num [FanIndex, PureLottery]
  · rw [hs]
    norm_num [FanIndex, PureLottery]
  · norm_num [Triangle]
  · rw [hO, hP, hR, hS]
    norm_num
  · intro hi
    obtain ⟨T, _, hT⟩ := claim_9_3_2_triangle.surjOn
      (show ((1, 0) : ℝ × ℝ) ∈ Triangle by norm_num [Triangle])
    let a : Weight := ⟨1 / 2, by norm_num, by norm_num⟩
    have ha0 : 0 < a.val := by norm_num [a]
    have ha1 : a.val < 1 := by norm_num [a]
    have h3 : Indifferent FanPref (Mix a (PureLottery 1) T) (Mix a P T) :=
      ⟨(hi _ _ T a ha0 ha1).mp h1.1, (hi _ _ T a ha0 ha1).mp h1.2⟩
    have hP0 : P.weights 0 = 1 / 2 := congrArg Prod.fst hP
    have hP2 : P.weights 2 = 1 / 2 := congrArg Prod.snd hP
    have hT0 : T.weights 0 = 1 := congrArg Prod.fst hT
    have hT2 : T.weights 2 = 0 := congrArg Prod.snd hT
    rw [hline, geometric_point_mix, geometric_point_mix, hP0, hP2, hT0, hT2] at h3
    norm_num [a, PureLottery] at h3

end Gilboa.LotteriesBets
