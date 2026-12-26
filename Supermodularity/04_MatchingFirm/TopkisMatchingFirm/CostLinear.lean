/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisMatchingFirm.FirmModel
import TopkisSupermodularFunctions.Algebra

/-!
# Linear production costs

Topkis, *Supermodularity and Complementarity*, Section 3.3.2, pp. 107, 117 and 120: what the
hypotheses of Theorems 3.3.1, 3.3.4 and 3.3.5 on the production cost mean when this cost is linear
in the level of production, with a unit cost that depends on the other variables. The results are
equivalences, for levels of production in `[0, ∞)`.

The lemmas `cost_linear_...` are for a unit cost on an arbitrary lattice; the book's statements are
in the modules of the three theorems.
-/

namespace Topkis.MatchingFirm

open Topkis.Lattices Topkis.SupermodularFunctions

/-- A linear cost `c(w) z` is submodular in `(z, w)` for `z ≥ 0` exactly when the unit cost is
decreasing and submodular. -/
theorem cost_linear_submodular_iff {L : Type*} [Lattice L] {W : Set L} (hW : IsSublattice W)
    {c : L → ℝ} :
    SubmodularOn (fun q : ℝ × L => c q.2 * q.1) (Set.Ici 0 ×ˢ W) ↔
      AntitoneOn c W ∧ SubmodularOn c W := by
  simp only [submodularOn_iff]
  constructor
  · intro h
    refine ⟨fun v hv w hw hvw => ?_, fun v hv w hw => ?_⟩
    · have h1 := h (x := ((1 : ℝ), v)) ⟨by simp, hv⟩ (y := ((0 : ℝ), w)) ⟨by simp, hw⟩
      simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 hvw, inf_eq_left.2 hvw,
        sup_eq_left.2 (zero_le_one' ℝ), inf_eq_right.2 (zero_le_one' ℝ)] at h1
      linarith
    · have h1 := h (x := ((1 : ℝ), v)) ⟨by simp, hv⟩ (y := ((1 : ℝ), w)) ⟨by simp, hw⟩
      simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_idem, inf_idem] at h1
      linarith
  · rintro ⟨h1, h2⟩ ⟨y, v⟩ ⟨hy, hv⟩ ⟨z, w⟩ ⟨hz, hw⟩
    simp only [Set.mem_Ici] at hy hz hv hw
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    have h3 := h2 hv hw
    have hj := hW.supClosed hv hw
    have h4 := h1 hv hj le_sup_left
    have h5 := h1 hw hj le_sup_right
    rcases le_total y z with h | h
    · rw [sup_eq_right.2 h, inf_eq_left.2 h]
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h5), mul_nonneg hy (sub_nonneg.2 h3)]
    · rw [sup_eq_left.2 h, inf_eq_right.2 h]
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h4), mul_nonneg hz (sub_nonneg.2 h3)]

/-- A linear cost `c(w) z` is submodular in `(-z, w)` for `z ≥ 0` exactly when the unit cost is
increasing and submodular. The first variable is `u = -z`. -/
theorem cost_linear_submodular_neg_iff {L : Type*} [Lattice L] {W : Set L} (hW : IsSublattice W)
    {c : L → ℝ} :
    SubmodularOn (fun q : ℝ × L => c q.2 * -q.1) (Set.Iic 0 ×ˢ W) ↔
      MonotoneOn c W ∧ SubmodularOn c W := by
  have h01 : (-1 : ℝ) ≤ 0 := by norm_num
  simp only [submodularOn_iff]
  constructor
  · intro h
    refine ⟨fun v hv w hw hvw => ?_, fun v hv w hw => ?_⟩
    · have h1 := h (x := ((0 : ℝ), v)) ⟨by simp, hv⟩ (y := ((-1 : ℝ), w)) ⟨by simp, hw⟩
      simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 hvw, inf_eq_left.2 hvw,
        sup_eq_left.2 h01, inf_eq_right.2 h01] at h1
      linarith
    · have h1 := h (x := ((-1 : ℝ), v)) ⟨by simp, hv⟩ (y := ((-1 : ℝ), w)) ⟨by simp, hw⟩
      simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_idem, inf_idem] at h1
      linarith
  · rintro ⟨h1, h2⟩ ⟨y, v⟩ ⟨hy, hv⟩ ⟨z, w⟩ ⟨hz, hw⟩
    simp only [Set.mem_Iic] at hy hz hv hw
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    have h3 := h2 hv hw
    have hj := hW.infClosed hv hw
    have h4 := h1 hj hv inf_le_left
    have h5 := h1 hj hw inf_le_right
    have hy' : 0 ≤ -y := neg_nonneg.2 hy
    have hz' : 0 ≤ -z := neg_nonneg.2 hz
    rcases le_total y z with h | h
    · rw [sup_eq_right.2 h, inf_eq_left.2 h]
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h4), mul_nonneg hz' (sub_nonneg.2 h3)]
    · rw [sup_eq_left.2 h, inf_eq_right.2 h]
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h5), mul_nonneg hy' (sub_nonneg.2 h3)]

/-- A linear cost `c(y) z` with `y` in a chain is supermodular in `(z, y)` for `z ≥ 0` exactly when
the unit cost is increasing. -/
theorem cost_linear_supermodular_iff {β : Type*} [Lattice β] {Y : Set β}
    (hY : IsChain (· ≤ ·) Y) {c : β → ℝ} :
    SupermodularOn (fun q : ℝ × β => c q.2 * q.1) (Set.Ici 0 ×ˢ Y) ↔ MonotoneOn c Y := by
  constructor
  · intro h v hv w hw hvw
    have h1 := h (x := ((1 : ℝ), v)) ⟨by simp, hv⟩ (y := ((0 : ℝ), w)) ⟨by simp, hw⟩
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 hvw, inf_eq_left.2 hvw,
      sup_eq_left.2 (zero_le_one' ℝ), inf_eq_right.2 (zero_le_one' ℝ)] at h1
    linarith
  · rintro h ⟨y, v⟩ ⟨hy, hv⟩ ⟨z, w⟩ ⟨hz, hw⟩
    simp only [Set.mem_Ici] at hy hz hv hw
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    rcases hY.total hv hw with h1 | h1 <;> rcases le_total y z with h2 | h2 <;>
      simp only [sup_eq_right.2 h1, inf_eq_left.2 h1, sup_eq_left.2 h1, inf_eq_right.2 h1,
        sup_eq_right.2 h2, inf_eq_left.2 h2, sup_eq_left.2 h2, inf_eq_right.2 h2] <;>
      nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 (h ‹_› ‹_› h1))]

/-- With a linear production cost the operating profit `p z - c z` is increasing in `z ≥ 0` exactly
when the price is at least the unit cost. -/
theorem cost_linear_margin_iff {p c : ℝ} :
    MonotoneOn (fun z => p * z - c * z) (Set.Ici 0) ↔ c ≤ p := by
  constructor
  · intro h
    have h1 := h (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (zero_le_one' ℝ)) zero_le_one
    simp only at h1
    linarith
  · intro h y _ z _ hyz
    simp only
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hyz)]

/-- A linear cost is concave and convex in the level of production. -/
theorem cost_linear_concave_convex (c : ℝ) {Z : Set ℝ} (hZ : Convex ℝ Z) :
    ConcaveOn ℝ Z (fun z => c * z) ∧ ConvexOn ℝ Z fun z => c * z :=
  ⟨⟨hZ, fun x _ y _ a b _ _ _ => by simp only [smul_eq_mul]; linarith⟩,
    ⟨hZ, fun x _ y _ a b _ _ _ => by simp only [smul_eq_mul]; linarith⟩⟩

end Topkis.MatchingFirm
