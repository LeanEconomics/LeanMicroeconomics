/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Algebra.Group.Subsemigroup.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Weights from betweenness

The core of the proof of Theorem 11 (Gilboa, p. 255). Let a function from a commutative semigroup to
a real vector space send every sum to a point strictly between the images of the two terms (or to
their common image). If the images do not all lie on one line, there are additive positive weights
such that the image of a sum is the weighted average of the images, and the weights are unique up to
a positive factor.

The ratio of the weights of two elements is read off from the position of the image of their sum.
For three elements whose images are not on one line, computing the image of the total sum in three
ways gives both the product rule for the ratios and their additivity. No continuity, no
approximation and no finiteness is used.
-/

namespace Gilboa.CaseBased

variable {M E : Type*} [AddCommSemigroup M] [AddCommGroup E] [Module ℝ E]

/-- The image of every sum lies strictly between the images of its terms. -/
def BetweenMap (p : M → E) : Prop :=
  ∀ x y, ∃ l : ℝ, 0 < l ∧ l < 1 ∧ p (x + y) = l • p x + (1 - l) • p y

/-- `c` is a ratio of the weight of `x` to the weight of `y`. -/
def RatioOf (p : M → E) (x y : M) (c : ℝ) : Prop :=
  0 < c ∧ (c + 1) • p (x + y) = c • p x + p y

/-- The images of three elements are not on one line. -/
def OffLine (p : M → E) (x y z : M) : Prop :=
  ∀ s t : ℝ, s • (p x - p z) + t • (p y - p z) = 0 → s = 0 ∧ t = 0

/-- Weights that turn sums into weighted averages. -/
structure IsWeight (p : M → E) (w : M → ℝ) : Prop where
  pos : ∀ x, 0 < w x
  add : ∀ x y, w (x + y) = w x + w y
  avg : ∀ x y, w (x + y) • p (x + y) = w x • p x + w y • p y

/-- Every pair has a ratio. -/
theorem ratio_exists {p : M → E} (hp : BetweenMap p) (x y : M) : ∃ c, RatioOf p x y c := by
  obtain ⟨l, h0, h1, h⟩ := hp x y
  have h2 : 0 < 1 - l := by linarith
  refine ⟨l / (1 - l), div_pos h0 h2, ?_⟩
  have h3 : l / (1 - l) + 1 = (1 - l)⁻¹ := by field_simp; ring
  rw [h3, h, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ h2.ne', one_smul, div_eq_inv_mul]

/-- The ratio is unique when the images differ. -/
theorem ratio_unique {p : M → E} {x y : M} (hxy : p x ≠ p y) {c d : ℝ} (hc : RatioOf p x y c)
    (hd : RatioOf p x y d) : c = d := by
  have h : (c - d) • (p x - p y) = 0 := by
    linear_combination (norm := module) (c + 1) • hd.2 - (d + 1) • hc.2
  rcases smul_eq_zero.mp h with h | h
  · linarith
  · exact absurd (sub_eq_zero.mp h) hxy

/-- Exchanging the elements inverts the ratio. -/
theorem ratio_symm {p : M → E} {x y : M} {c : ℝ} (hc : RatioOf p x y c) :
    RatioOf p y x c⁻¹ := by
  refine ⟨inv_pos.mpr hc.1, ?_⟩
  have h0 := hc.1.ne'
  have h := congrArg (fun v => c⁻¹ • v) hc.2
  simp only [smul_smul, smul_add, inv_mul_cancel₀ h0, one_smul] at h
  rw [add_comm y x, add_comm (c⁻¹ • p y), ← h]
  congr 1
  field_simp
  ring

omit [AddCommSemigroup M] in
/-- Points that are not on one line are distinct. -/
theorem OffLine.ne {p : M → E} {x y z : M} (h : OffLine p x y z) :
    p x ≠ p y ∧ p x ≠ p z ∧ p y ≠ p z := by
  refine ⟨fun h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩
  · have := (h 1 (-1) (by rw [h1]; module)).1
    norm_num at this
  · have := (h 1 0 (by rw [h1]; module)).1
    norm_num at this
  · have := (h 0 1 (by rw [h1]; module)).2
    norm_num at this

omit [AddCommSemigroup M] in
/-- Not being on one line does not depend on the order: exchange of the last two. -/
theorem OffLine.swap {p : M → E} {x y z : M} (h : OffLine p x y z) : OffLine p x z y := by
  intro s t hst
  have h1 := h s (-s - t) (by linear_combination (norm := module) hst)
  exact ⟨h1.1, by linarith [h1.1, h1.2]⟩

omit [AddCommSemigroup M] in
/-- Not being on one line does not depend on the order: exchange of the first two. -/
theorem OffLine.comm {p : M → E} {x y z : M} (h : OffLine p x y z) : OffLine p y x z := by
  intro s t hst
  have h1 := h t s (by rw [add_comm]; exact hst)
  exact ⟨h1.2, h1.1⟩

omit [AddCommSemigroup M] in
/-- Outside a line: if the images do not all lie on one line, then for two elements with different
images there is a third whose image is off the line through them. -/
theorem offLine_exists {p : M → E} (hp : ¬ Collinear ℝ (Set.range p)) {x y : M}
    (hxy : p x ≠ p y) : ∃ z, OffLine p x y z := by
  by_contra hc
  refine hp ?_
  rw [collinear_iff_of_mem (Set.mem_range_self x)]
  refine ⟨p y - p x, ?_⟩
  rintro _ ⟨z, rfl⟩
  have h1 : ¬ OffLine p x y z := fun h => hc ⟨z, h⟩
  simp only [OffLine, not_forall] at h1
  obtain ⟨s, t, hst, hne⟩ := h1
  have h2 : s + t ≠ 0 := by
    intro h
    have h3 : s • (p x - p y) = 0 := by
      have ht : t = -s := by linarith
      rw [ht] at hst
      linear_combination (norm := module) hst
    rcases smul_eq_zero.mp h3 with h4 | h4
    · exact hne ⟨h4, by linarith⟩
    · exact hxy (sub_eq_zero.mp h4)
  refine ⟨t / (s + t), ?_⟩
  have h3 : (s + t) • (p z - p x - (t / (s + t)) • (p y - p x)) = 0 := by
    rw [smul_sub, smul_smul, mul_div_cancel₀ _ h2]
    linear_combination (norm := module) -hst
  have h4 := (smul_eq_zero.mp h3).resolve_left h2
  rw [vadd_eq_add]
  linear_combination (norm := module) h4

/-- **Product and sum rules.** For three elements whose images are not on one line, the ratios
multiply, and the ratio of a sum is the sum of the ratios. -/
theorem ratio_rules {p : M → E} (hp : BetweenMap p) {x y z : M} (h : OffLine p x y z)
    {c d e f : ℝ} (hc : RatioOf p x y c) (hd : RatioOf p y z d) (he : RatioOf p x z e)
    (hf : RatioOf p (x + y) z f) : e = c * d ∧ f = e + d := by
  obtain ⟨g, hg⟩ := ratio_exists hp x (y + z)
  obtain ⟨k, hk⟩ := ratio_exists hp (x + z) y
  have hg2 := hg.2
  have hk2 := hk.2
  rw [← add_assoc] at hg2
  rw [show x + z + y = x + y + z by rw [add_assoc, add_comm z y, ← add_assoc]] at hk2
  have hc0 := hc.1
  have hd0 := hd.1
  have he0 := he.1
  have hf0 := hf.1
  have hg0 := hg.1
  have hk0 := hk.1
  -- the image of the total sum, computed in three ways
  have h1 : ((f + 1) * (c + 1)) • (p (x + y + z) - p z) =
      (f * c) • (p x - p z) + f • (p y - p z) := by
    linear_combination (norm := module) (c + 1) • hf.2 + f • hc.2
  have h2 : ((g + 1) * (d + 1)) • (p (x + y + z) - p z) =
      ((d + 1) * g) • (p x - p z) + d • (p y - p z) := by
    linear_combination (norm := module) (d + 1) • hg2 + hd.2
  have h3 : ((k + 1) * (e + 1)) • (p (x + y + z) - p z) =
      (k * e) • (p x - p z) + (e + 1) • (p y - p z) := by
    linear_combination (norm := module) (e + 1) • hk2 + k • he.2
  have hF : (0 : ℝ) < (f + 1) * (c + 1) := by positivity
  set a := f * c / ((f + 1) * (c + 1)) with ha
  set b := f / ((f + 1) * (c + 1)) with hb
  have ha' : (f + 1) * (c + 1) * a = f * c := by rw [ha]; field_simp
  have hb' : (f + 1) * (c + 1) * b = f := by rw [hb]; field_simp
  have hq : p (x + y + z) - p z = a • (p x - p z) + b • (p y - p z) := by
    have h4 : ((f + 1) * (c + 1)) •
        (p (x + y + z) - p z - (a • (p x - p z) + b • (p y - p z))) = 0 := by
      rw [smul_sub, h1, smul_add, smul_smul, smul_smul, ha', hb', sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h4).resolve_left hF.ne')
  rw [hq] at h2 h3
  have h5 := h ((g + 1) * (d + 1) * a - (d + 1) * g) ((g + 1) * (d + 1) * b - d)
    (by linear_combination (norm := module) h2)
  have h6 := h ((k + 1) * (e + 1) * a - k * e) ((k + 1) * (e + 1) * b - (e + 1))
    (by linear_combination (norm := module) h3)
  obtain ⟨h51, h52⟩ := h5
  obtain ⟨h61, h62⟩ := h6
  -- the remaining weight
  have r1 : (f + 1) * (1 - a - b) = 1 := by
    have : (c + 1) * ((f + 1) * (1 - a - b) - 1) = 0 := by linear_combination -ha' - hb'
    linarith [(mul_eq_zero.mp this).resolve_left (by positivity)]
  have hpos : 0 < 1 - a - b := by
    by_contra hc
    push Not at hc
    nlinarith
  have r2 : (g + 1) * (d + 1) * (1 - a - b) = 1 := by linear_combination -h51 - h52
  have r3 : (k + 1) * (e + 1) * (1 - a - b) = k := by linear_combination -h61 - h62
  have hbd : b = d * (1 - a - b) := by
    have : (g + 1) * (d + 1) * (b - d * (1 - a - b)) = 0 := by linear_combination h52 - d * r2
    linarith [(mul_eq_zero.mp this).resolve_left (by positivity)]
  have hae : a = e * (1 - a - b) := by
    have : (k + 1) * (e + 1) * (a - e * (1 - a - b)) = 0 := by linear_combination h61 - e * r3
    linarith [(mul_eq_zero.mp this).resolve_left (by positivity)]
  have hac : a = c * b := by
    have : (f + 1) * (c + 1) * (a - c * b) = 0 := by linear_combination ha' - c * hb'
    linarith [(mul_eq_zero.mp this).resolve_left (by positivity)]
  constructor
  · refine mul_right_cancel₀ hpos.ne' ?_
    linear_combination -hae + hac + c * hbd
  · refine mul_right_cancel₀ hpos.ne' ?_
    linear_combination r1 + hae + hbd

/-- The product rule for any three elements with distinct images. -/
theorem ratio_mul {p : M → E} (hp : BetweenMap p) (hn : ¬ Collinear ℝ (Set.range p)) {x y z : M}
    (hxy : p x ≠ p y) (hyz : p y ≠ p z) (hxz : p x ≠ p z) {c d e : ℝ}
    (hc : RatioOf p x y c) (hd : RatioOf p y z d) (he : RatioOf p x z e) : e = c * d := by
  obtain ⟨u, hu⟩ := offLine_exists hn hxz
  by_cases h : OffLine p x y z
  · obtain ⟨f, hf⟩ := ratio_exists hp (x + y) z
    exact (ratio_rules hp h hc hd he hf).1
  -- all three are on one line; use a fourth element off it
  have hmid : ∃ m : ℝ, p y = p x + m • (p z - p x) := by
    by_contra hcon
    refine h fun s t hst => ?_
    by_cases ht : t = 0
    · subst ht
      have h1 : s • (p x - p z) = 0 := by linear_combination (norm := module) hst
      exact ⟨(smul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr hxz), rfl⟩
    · refine absurd ⟨(s + t) / t, ?_⟩ hcon
      have h1 : t • (p y - p x - ((s + t) / t) • (p z - p x)) = 0 := by
        rw [smul_sub, smul_smul, mul_div_cancel₀ _ ht]
        linear_combination (norm := module) hst
      have h2 := (smul_eq_zero.mp h1).resolve_left ht
      linear_combination (norm := module) h2
  obtain ⟨m, hm⟩ := hmid
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hxy (by rw [hm]; module)
  have hm1 : m ≠ 1 := by
    rintro rfl
    exact hyz (by rw [hm]; module)
  have hxu : OffLine p x y u := by
    intro s t hst
    rw [hm] at hst
    have h1 := hu (s + t * (1 - m)) (t * m) (by linear_combination (norm := module) hst)
    have ht : t = 0 := (mul_eq_zero.mp h1.2).resolve_right hm0
    exact ⟨by rw [ht] at h1; linarith [h1.1], ht⟩
  have hyu : OffLine p y z u := by
    intro s t hst
    rw [hm] at hst
    have h1 := hu (s * (1 - m)) (s * m + t) (by linear_combination (norm := module) hst)
    have hs : s = 0 := (mul_eq_zero.mp h1.1).resolve_right (sub_ne_zero.mpr (Ne.symm hm1))
    exact ⟨hs, by rw [hs] at h1; linarith [h1.2]⟩
  obtain ⟨a, ha⟩ := ratio_exists hp x u
  obtain ⟨b, hb⟩ := ratio_exists hp y u
  obtain ⟨g, hg⟩ := ratio_exists hp z u
  obtain ⟨f, hf⟩ := ratio_exists hp (x + y) u
  obtain ⟨f', hf'⟩ := ratio_exists hp (y + z) u
  obtain ⟨f'', hf''⟩ := ratio_exists hp (x + z) u
  have r1 := (ratio_rules hp hxu hc hb ha hf).1
  have r2 := (ratio_rules hp hyu hd hg hb hf').1
  have r3 := (ratio_rules hp hu he hg ha hf'').1
  refine mul_right_cancel₀ hg.1.ne' ?_
  rw [← r3, r1, r2]
  ring

/-- Positive numbers whose quotients are the ratios. -/
theorem weight_exists {p : M → E} (hp : BetweenMap p) (hn : ¬ Collinear ℝ (Set.range p)) :
    ∃ w : M → ℝ, (∀ x, 0 < w x) ∧ ∀ x y, p x ≠ p y → RatioOf p x y (w x / w y) := by
  classical
  choose q hq using ratio_exists hp
  have hne : ∃ o a, p o ≠ p a := by
    by_contra hc
    push Not at hc
    refine hn ?_
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    by_cases hM : Nonempty M
    · obtain ⟨m⟩ := hM
      refine ⟨p m, 0, ?_⟩
      rintro _ ⟨x, rfl⟩
      exact ⟨0, by simp [hc x m]⟩
    · refine ⟨0, 0, ?_⟩
      rintro _ ⟨x, rfl⟩
      exact absurd ⟨x⟩ hM
  obtain ⟨o, a, hoa⟩ := hne
  have hmul : ∀ x y z, p x ≠ p y → p y ≠ p z → p x ≠ p z → q x z = q x y * q y z :=
    fun x y z h1 h2 h3 => ratio_mul hp hn h1 h2 h3 (hq _ _) (hq _ _) (hq _ _)
  have hinv : ∀ x y, p x ≠ p y → q y x = (q x y)⁻¹ := fun x y h =>
    ratio_unique h.symm (hq _ _) (ratio_symm (hq x y))
  -- the product along a path that returns to the image of the start
  have hpath : ∀ x b d, p x = p o → p b ≠ p o → p d ≠ p o → p b ≠ p d →
      q x b * q b o = q x d * q d o := by
    intro x b d hx hb hd hbd
    rw [hmul x d b (by rw [hx]; exact hd.symm) hbd.symm (by rw [hx]; exact hb.symm),
      hmul d b o hbd.symm hb hd]
    ring
  have hpath' : ∀ x b d, p x = p o → p b ≠ p o → p d ≠ p o →
      q x b * q b o = q x d * q d o := by
    intro x b d hx hb hd
    by_cases hbd : p b = p d
    · obtain ⟨t, ht⟩ := offLine_exists hn hb
      have h1 := ht.ne
      rw [hpath x b t hx hb h1.2.2.symm h1.2.1,
        hpath x t d hx h1.2.2.symm hd (by rw [← hbd]; exact h1.2.1.symm)]
    · exact hpath x b d hx hb hd hbd
  let w : M → ℝ := fun x => if p x = p o then q x a * q a o else q x o
  have hw0 : ∀ x, 0 < w x := by
    intro x
    simp only [w]
    split_ifs
    · exact mul_pos (hq _ _).1 (hq _ _).1
    · exact (hq _ _).1
  have hstart : ∀ x y, p x = p o → p y ≠ p o → q x y = w x / w y := by
    intro x y hx hy
    simp only [w, hx, hy, ↓reduceIte]
    rw [hpath' x a y hx hoa.symm hy, mul_div_cancel_right₀ _ (hq _ _).1.ne']
  refine ⟨w, hw0, fun x y hxy => ?_⟩
  suffices h : q x y = w x / w y by rw [← h]; exact hq x y
  by_cases hx : p x = p o
  · exact hstart x y hx (fun hy => hxy (hx.trans hy.symm))
  · by_cases hy : p y = p o
    · rw [hinv y x hxy.symm, hstart y x hy hx, inv_div]
    · simp only [w, hx, hy, ↓reduceIte]
      rw [hmul x y o hxy hy hx, mul_div_cancel_right₀ _ (hq _ _).1.ne']

/-- **Weights exist.** A map that sends sums strictly between the images of the terms, and whose
images are not all on one line, is a weighted average with additive positive weights. -/
theorem isWeight_exists {p : M → E} (hp : BetweenMap p) (hn : ¬ Collinear ℝ (Set.range p)) :
    ∃ w, IsWeight p w := by
  obtain ⟨w, hw0, hw⟩ := weight_exists hp hn
  have hsame : ∀ x y, p x = p y → p (x + y) = p x := by
    intro x y h
    obtain ⟨l, _, _, hl⟩ := hp x y
    rw [hl, ← h]
    module
  have hadd1 : ∀ x y, p x ≠ p y → w (x + y) = w x + w y := by
    intro x y hxy
    obtain ⟨z, hz⟩ := offLine_exists hn hxy
    have h1 := hz.ne
    obtain ⟨l, hl0, hl1, hl⟩ := hp x y
    have h2 : p (x + y) ≠ p z := by
      intro h
      have h3 := hz l (1 - l) (by rw [← h, hl]; module)
      linarith [h3.1]
    have h4 := (ratio_rules hp hz (hw x y hxy) (hw y z h1.2.2) (hw x z h1.2.1)
      (hw (x + y) z h2)).2
    have h5 := (hw0 z).ne'
    field_simp at h4
    linarith
  have hadd : ∀ x y, w (x + y) = w x + w y := by
    intro x y
    by_cases hxy : p x = p y
    · obtain ⟨z, hz⟩ : ∃ z, p x ≠ p z := by
        by_contra hc
        push Not at hc
        refine hn ?_
        rw [collinear_iff_of_mem (Set.mem_range_self x)]
        refine ⟨0, ?_⟩
        rintro _ ⟨z, rfl⟩
        exact ⟨0, by simp [hc z]⟩
      obtain ⟨l, hl0, hl1, hl⟩ := hp y z
      have h1 : p x ≠ p (y + z) := by
        intro h
        have h2 : (1 - l) • (p x - p z) = 0 := by
          rw [hl, ← hxy] at h
          linear_combination (norm := module) h
        rcases smul_eq_zero.mp h2 with h3 | h3
        · linarith
        · exact hz (sub_eq_zero.mp h3)
      have h2 := hadd1 x (y + z) h1
      have h3 := hadd1 y z (by rw [← hxy]; exact hz)
      have h4 := hadd1 (x + y) z (by rw [hsame x y hxy]; exact hz)
      rw [← add_assoc] at h2
      linarith
    · exact hadd1 x y hxy
  refine ⟨w, hw0, hadd, fun x y => ?_⟩
  by_cases hxy : p x = p y
  · rw [hadd, hsame x y hxy, ← hxy]
    module
  · have h1 := congrArg (fun v => w y • v) (hw x y hxy).2
    have h2 := (hw0 y).ne'
    simp only [smul_smul, smul_add] at h1
    rw [mul_div_cancel₀ _ h2, show w y * (w x / w y + 1) = w x + w y by field_simp] at h1
    rw [hadd, h1]

/-- The quotients of any weights are the ratios. -/
theorem IsWeight.ratio {p : M → E} {w : M → ℝ} (h : IsWeight p w) (x y : M) :
    RatioOf p x y (w x / w y) := by
  refine ⟨div_pos (h.pos x) (h.pos y), ?_⟩
  have h1 := congrArg (fun v => (w y)⁻¹ • v) (h.avg x y)
  have h2 := (h.pos y).ne'
  simp only [smul_smul, smul_add, h.add, inv_mul_cancel₀ h2, one_smul] at h1
  rw [div_eq_inv_mul, ← h1]
  congr 1
  field_simp

/-- **Weights are unique** up to a positive factor, as soon as the images are not all equal. -/
theorem isWeight_unique {p : M → E} {w w' : M → ℝ} (h : IsWeight p w) (h' : IsWeight p w')
    {o a : M} (hoa : p o ≠ p a) : ∃ l : ℝ, 0 < l ∧ ∀ x, w' x = l * w x := by
  have key : ∀ x y, p x ≠ p y → w' x * w y = w x * w' y := by
    intro x y hxy
    have h1 := ratio_unique hxy (h.ratio x y) (h'.ratio x y)
    rw [div_eq_div_iff (h.pos y).ne' (h'.pos y).ne'] at h1
    linarith
  have ho := (h.pos o).ne'
  refine ⟨w' o / w o, div_pos (h'.pos o) (h.pos o), fun x => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff ho]
  by_cases hx : p x = p o
  · have h1 := key x a (by rw [hx]; exact hoa)
    have h2 := key o a hoa
    refine mul_right_cancel₀ (h.pos a).ne' ?_
    have h3 : w' a * (w x * w o) = w' a * (w o * w x) := by ring
    linear_combination w o * h1 - w x * h2
  · linear_combination key x o hx

end Gilboa.CaseBased
