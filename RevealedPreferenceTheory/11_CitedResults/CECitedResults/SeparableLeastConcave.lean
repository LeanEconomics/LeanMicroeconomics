/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Continuous

/-!
# Least concave utility functions between two levels

An auxiliary module for Theorem 4.4 of Chambers and Echenique, *Revealed Preference Theory*, p. 64.
Let `F` be concave on a convex set `X`, continuous along segments, and let `F A < F B`. Among the
concave functions on `{x ∈ X : F A ≤ F x}` that are nondecreasing functions of `F`, are `0` at `A`
and `1` at `B`, and do not exceed `1`, there is a smallest one, `leastConcave` (compare Debreu,
1976, "Least concave utility functions").

* `leastConcave_strict`: it orders the points with levels up to `F B` as `F` does.
* `leastConcave_transform`: every other concave function that is nondecreasing in `F` is a concave
  function of it, between the two levels.
* `leastConcave_joint`: if `k (s, x)` is concave in `(s, x)` and nondecreasing in the level of `x`,
  then `k` is jointly concave in `s` and the least concave utility of `x`.
-/

namespace CE.CitedResults

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The point `(1 - t) x + t y`. -/
def segPoint (x y : E) (t : ℝ) : E := (1 - t) • x + t • y

theorem segPoint_zero (x y : E) : segPoint x y 0 = x := by simp [segPoint]

theorem segPoint_one (x y : E) : segPoint x y 1 = y := by simp [segPoint]

theorem segPoint_mem {X : Set E} (hX : Convex ℝ X) {x y : E} (hx : x ∈ X) (hy : y ∈ X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : segPoint x y t ∈ X :=
  hX hx hy (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)

theorem segPoint_comb (x y : E) (a b s t : ℝ) (hab : a + b = 1) :
    segPoint x y (a * s + b * t) = a • segPoint x y s + b • segPoint x y t := by
  obtain rfl : b = 1 - a := by linarith
  simp only [segPoint]
  module

theorem concaveOn_segPoint {X : Set E} {w : E → ℝ} (hw : ConcaveOn ℝ X w) {x y : E}
    (hx : x ∈ X) (hy : y ∈ X) : ConcaveOn ℝ (Set.Icc 0 1) fun t : ℝ => w (segPoint x y t) := by
  refine ⟨convex_Icc 0 1, fun s hs t ht a b ha hb hab => ?_⟩
  have h := hw.2 (segPoint_mem hw.1 hx hy hs) (segPoint_mem hw.1 hx hy ht) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  rwa [segPoint_comb x y a b s t hab]

/-- Concavity from the inequality along segments. -/
theorem concaveOn_of_segPoint {X : Set E} (hX : Convex ℝ X) {w : E → ℝ}
    (h : ∀ x ∈ X, ∀ y ∈ X, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) * w x + t * w y ≤ w (segPoint x y t)) : ConcaveOn ℝ X w := by
  refine ⟨hX, fun x hx y hy a b ha hb hab => ?_⟩
  obtain rfl : a = 1 - b := by linarith
  exact h x hx y hy b ⟨hb, by linarith⟩

/-- Replacing a concave function `v` by a smaller concave function `w` on the part of the unit
interval where `c ≤ φ ≤ d` keeps the concavity inequality with the end points, if `v = w` where
`φ = c` or `φ = d`. -/
theorem concave_patch {φ v w P : ℝ → ℝ} {c d : ℝ} (hv : ConcaveOn ℝ (Set.Icc 0 1) v)
    (hw : ConcaveOn ℝ (Set.Icc 0 1) w) (hφ : ContinuousOn φ (Set.Icc 0 1))
    (hin : ∀ t ∈ Set.Icc (0 : ℝ) 1, c ≤ φ t → φ t ≤ d → P t = w t ∧ w t ≤ v t)
    (hout : ∀ t ∈ Set.Icc (0 : ℝ) 1, ¬ (c ≤ φ t ∧ φ t ≤ d) → P t = v t)
    (hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ t = c ∨ φ t = d → w t = v t) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : (1 - t) * P 0 + t * P 1 ≤ P t := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hPv : ∀ s ∈ Set.Icc (0 : ℝ) 1, P s ≤ v s := fun s hs => by
    by_cases h : c ≤ φ s ∧ φ s ≤ d
    · obtain ⟨e, h'⟩ := hin s hs h.1 h.2
      exact e.trans_le h'
    · exact (hout s hs h).le
  have hlv : ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) * P 0 + s * P 1 ≤ v s := fun s hs => by
    have h := hv.2 h0 h1 (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at h
    have h2 := mul_le_mul_of_nonneg_left (hPv 0 h0) (sub_nonneg.2 hs.2)
    have h3 := mul_le_mul_of_nonneg_left (hPv 1 h1) hs.1
    linarith
  by_cases hT : c ≤ φ t ∧ φ t ≤ d
  swap
  · rw [hout t ht hT]
    exact hlv t ht
  -- from every end point one can move toward `t` to a point where `w` is above the chord
  have key : ∀ e ∈ Set.Icc (0 : ℝ) 1, P e = (1 - e) * P 0 + e * P 1 →
      ∃ s ∈ Set.uIcc e t, (1 - s) * P 0 + s * P 1 ≤ w s := by
    intro e he hPe
    have hsub : Set.uIcc e t ⊆ Set.Icc 0 1 := Set.uIcc_subset_Icc he ht
    by_cases hE : c ≤ φ e ∧ φ e ≤ d
    · exact ⟨e, Set.left_mem_uIcc, by rw [← hPe, (hin e he hE.1 hE.2).1]⟩
    · obtain ⟨r, hr, hr'⟩ : ∃ r, (r = c ∨ r = d) ∧ r ∈ Set.uIcc (φ e) (φ t) := by
        by_cases hc : c ≤ φ e
        · exact ⟨d, Or.inr rfl, Set.mem_uIcc.2 (Or.inr
            ⟨hT.2, (not_le.1 fun h => hE ⟨hc, h⟩).le⟩)⟩
        · exact ⟨c, Or.inl rfl, Set.mem_uIcc.2 (Or.inl ⟨(not_le.1 hc).le, hT.1⟩)⟩
      obtain ⟨s, hs, hs'⟩ := intermediate_value_uIcc (hφ.mono hsub) hr'
      refine ⟨s, hs, ?_⟩
      rw [hbd s (hsub hs) (hs' ▸ hr)]
      exact hlv s (hsub hs)
  obtain ⟨a, ha, ha'⟩ := key 0 h0 (by ring)
  obtain ⟨b, hb, hb'⟩ := key 1 h1 (by ring)
  rw [Set.uIcc_of_le ht.1] at ha
  rw [Set.uIcc_of_ge ht.2] at hb
  have hcon : ConcaveOn ℝ (Set.Icc 0 1) fun s => w s - ((1 - s) * P 0 + s * P 1) := by
    refine ⟨convex_Icc 0 1, fun x hx y hy p q hp hq hpq => ?_⟩
    have h := hw.2 hx hy hp hq hpq
    obtain rfl : p = 1 - q := by linarith
    simp only [smul_eq_mul] at h ⊢
    linarith
  have h := hcon.min_le_of_mem_Icc (x := a) (y := b) (z := t) ⟨ha.1, ha.2.trans ht.2⟩
    ⟨ht.1.trans hb.1, hb.2⟩ ⟨ha.2, hb.1⟩
  rw [(hin t ht hT.1 hT.2).1]
  have h2 : 0 ≤ min (w a - ((1 - a) * P 0 + a * P 1)) (w b - ((1 - b) * P 0 + b * P 1)) :=
    le_min (sub_nonneg.2 ha') (sub_nonneg.2 hb')
  linarith [h2.trans h]

/-! ### The least concave utility -/

/-- The normalized concave functions on `Y` that are nondecreasing functions of `F`. -/
structure NormalizedConcave (F : E → ℝ) (Y : Set E) (A B : E) (w : E → ℝ) : Prop where
  concave : ConcaveOn ℝ Y w
  mono : ∀ x ∈ Y, ∀ y ∈ Y, F x ≤ F y → w x ≤ w y
  zero : w A = 0
  one : w B = 1
  le_one : ∀ x ∈ Y, w x ≤ 1

/-- The points of `X` with level at least that of `A`. -/
def levelAbove (F : E → ℝ) (X : Set E) (A : E) : Set E := {x | x ∈ X ∧ F A ≤ F x}

/-- The smallest normalized concave function of the level. -/
noncomputable def leastConcave (F : E → ℝ) (X : Set E) (A B x : E) : ℝ :=
  sInf {r | ∃ w, NormalizedConcave F (levelAbove F X A) A B w ∧ w x = r}

/-- The data of the construction: `F` is concave on `X` and continuous along segments, and `A`, `B`
are points of `X` with `F A < F B`. -/
structure LevelPair (F : E → ℝ) (X : Set E) (A B : E) : Prop where
  concave : ConcaveOn ℝ X F
  cont : ∀ x ∈ X, ∀ y ∈ X, ContinuousOn (fun t : ℝ => F (segPoint x y t)) (Set.Icc 0 1)
  left_mem : A ∈ X
  right_mem : B ∈ X
  lt : F A < F B

/-- A concrete instance: `F x = x` on the real line with the levels `0` and `1`. -/
theorem levelPair_instance : LevelPair (fun x : ℝ => x) Set.univ 0 1 where
  concave := concaveOn_id convex_univ
  cont := fun x _ y _ => by unfold segPoint; fun_prop
  left_mem := Set.mem_univ _
  right_mem := Set.mem_univ _
  lt := one_pos

variable {F : E → ℝ} {X : Set E} {A B : E}

theorem LevelPair.convex_above (h : LevelPair F X A B) : Convex ℝ (levelAbove F X A) :=
  h.concave.convex_ge (F A)

theorem LevelPair.left_above (h : LevelPair F X A B) : A ∈ levelAbove F X A :=
  ⟨h.left_mem, le_rfl⟩

theorem LevelPair.right_above (h : LevelPair F X A B) : B ∈ levelAbove F X A :=
  ⟨h.right_mem, h.lt.le⟩

/-- The capped affine transformation of `F` is a normalized concave function. -/
theorem LevelPair.normalized (h : LevelPair F X A B) :
    NormalizedConcave F (levelAbove F X A) A B fun x => min ((F x - F A) / (F B - F A)) 1 := by
  have hd : 0 < F B - F A := sub_pos.2 h.lt
  refine ⟨?_, fun x _ y _ hxy => ?_, by simp, ?_, fun x _ => min_le_right _ _⟩
  · refine ConcaveOn.inf ?_ (concaveOn_const 1 h.convex_above)
    refine ⟨h.convex_above, fun x hx y hy a b ha hb hab => ?_⟩
    have h1 := h.concave.2 hx.1 hy.1 ha hb hab
    simp only [smul_eq_mul] at h1 ⊢
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hd.le
    obtain rfl : a = 1 - b := by linarith
    linarith
  · exact min_le_min_right _ (div_le_div_of_nonneg_right (by linarith) hd.le)
  · simp [div_self hd.ne']

theorem NormalizedConcave.nonneg {w : E → ℝ} {Y : Set E} (h : NormalizedConcave F Y A B w)
    (hA : A ∈ Y) {x : E} (hx : x ∈ Y) (hF : F A ≤ F x) : 0 ≤ w x :=
  h.zero ▸ h.mono A hA x hx hF

theorem LevelPair.least_le (h : LevelPair F X A B) {w : E → ℝ}
    (hw : NormalizedConcave F (levelAbove F X A) A B w) {x : E} (hx : x ∈ levelAbove F X A) :
    leastConcave F X A B x ≤ w x := by
  refine csInf_le ⟨0, ?_⟩ ⟨w, hw, rfl⟩
  rintro _ ⟨w', hw', rfl⟩
  exact hw'.nonneg h.left_above hx hx.2

theorem LevelPair.le_least (h : LevelPair F X A B) {x : E} {r : ℝ}
    (hr : ∀ w, NormalizedConcave F (levelAbove F X A) A B w → r ≤ w x) :
    r ≤ leastConcave F X A B x := by
  refine le_csInf ⟨_, _, h.normalized, rfl⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  exact hr w hw

/-- The least concave utility is itself normalized and concave. -/
theorem LevelPair.least_normalized (h : LevelPair F X A B) :
    NormalizedConcave F (levelAbove F X A) A B (leastConcave F X A B) := by
  refine ⟨⟨h.convex_above, fun x hx y hy a b ha hb hab => h.le_least fun w hw => ?_⟩,
    fun x hx y hy hxy => h.le_least fun w hw => (h.least_le hw hx).trans (hw.mono x hx y hy hxy),
    le_antisymm ?_ (h.le_least fun w hw => hw.zero.ge),
    le_antisymm ?_ (h.le_least fun w hw => hw.one.ge), fun x hx => ?_⟩
  · refine le_trans ?_ (hw.concave.2 hx hy ha hb hab)
    exact add_le_add (smul_le_smul_of_nonneg_left (h.least_le hw hx) ha)
      (smul_le_smul_of_nonneg_left (h.least_le hw hy) hb)
  · exact (h.least_le h.normalized h.left_above).trans h.normalized.zero.le
  · exact (h.least_le h.normalized h.right_above).trans h.normalized.one.le
  · exact (h.least_le h.normalized hx).trans (h.normalized.le_one x hx)

theorem LevelPair.least_lt_one (h : LevelPair F X A B) {x : E} (hx : x ∈ levelAbove F X A)
    (hxB : F x < F B) : leastConcave F X A B x < 1 := by
  refine (h.least_le h.normalized hx).trans_lt ((min_le_left _ _).trans_lt ?_)
  rw [div_lt_one (sub_pos.2 h.lt)]
  linarith

/-- The least concave utility is **strictly increasing in the level**, up to the level of `B`. -/
theorem leastConcave_strict (h : LevelPair F X A B) {x y : E} (hx : x ∈ levelAbove F X A)
    (hy : y ∈ levelAbove F X A) (hxy : F x < F y) (hxB : F x < F B) :
    leastConcave F X A B x < leastConcave F X A B y := by
  have hN := h.least_normalized
  have hc := h.cont x hx.1 B h.right_mem
  have hmem : min (F y) (F B) ∈
      Set.Icc (F (segPoint x B 0)) (F (segPoint x B 1)) := by
    rw [segPoint_zero, segPoint_one]
    exact ⟨le_min hxy.le hxB.le, min_le_right _ _⟩
  obtain ⟨t, ht, hFt⟩ := intermediate_value_Icc zero_le_one hc hmem
  simp only at hFt
  have ht0 : 0 < t := by
    refine lt_of_le_of_ne ht.1 fun h0 => ?_
    rw [← h0, segPoint_zero] at hFt
    exact (lt_min hxy hxB).ne hFt
  have h1 := (concaveOn_segPoint hN.concave hx h.right_above).2 (x := 0) ⟨le_rfl, zero_le_one⟩
    (y := 1) ⟨zero_le_one, le_rfl⟩ (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, segPoint_zero, segPoint_one, hN.one] at h1
  have h2 := h.least_lt_one hx hxB
  have h3 := hN.mono _ (segPoint_mem h.convex_above hx h.right_above ht) y hy
    (hFt.trans_le (min_le_left _ _))
  nlinarith

/-- On levels up to that of `B` the order of the least concave utility is the order of `F`. -/
theorem leastConcave_le_iff (h : LevelPair F X A B) {x y : E} (hx : x ∈ levelAbove F X A)
    (hxB : F x ≤ F B) (hy : y ∈ levelAbove F X A) :
    leastConcave F X A B x ≤ leastConcave F X A B y ↔ F x ≤ F y := by
  refine ⟨fun hle => not_lt.1 fun hlt => ?_, h.least_normalized.mono x hx y hy⟩
  exact (leastConcave_strict h hy hx hlt (hlt.trans_le hxB)).not_ge hle

/-- The ordered case of `leastConcave_transform`. -/
theorem leastConcave_transform_aux (h : LevelPair F X A B) {W : E → ℝ}
    (hW : ConcaveOn ℝ (levelAbove F X A) W)
    (hWm : ∀ x ∈ levelAbove F X A, ∀ y ∈ levelAbove F X A, F x ≤ F y → W x ≤ W y)
    {x y z : E} (hx : x ∈ levelAbove F X A) (hy : y ∈ levelAbove F X A)
    (hz : z ∈ levelAbove F X A) (hxz : F x ≤ F z) (hzy : F z ≤ F y) (hyB : F y ≤ F B) {t : ℝ}
    (hv : leastConcave F X A B z =
      (1 - t) * leastConcave F X A B x + t * leastConcave F X A B y) :
    (1 - t) * W x + t * W y ≤ W z := by
  classical
  have hN := h.least_normalized
  set v := leastConcave F X A B
  by_contra hcon
  push Not at hcon
  have hWx := hWm x hx z hz hxz
  have hWy := hWm z hz y hy hzy
  have hWlt : W x < W y := by
    refine lt_of_le_of_ne (hWx.trans hWy) fun he => ?_
    rw [← he] at hcon
    linarith
  have hFlt : F x < F y := not_le.1 fun hle => (hWm y hy x hx hle).not_gt hWlt
  have hvlt : v x < v y := leastConcave_strict h hx hy hFlt (hFlt.trans_le hyB)
  -- the affine transformation of `W` that agrees with `v` at the levels of `x` and `y`
  set r := (v y - v x) / (W y - W x) with hr
  have hd : 0 < W y - W x := sub_pos.2 hWlt
  have hr0 : 0 < r := div_pos (sub_pos.2 hvlt) hd
  have hrd : r * (W y - W x) = v y - v x := div_mul_cancel₀ _ hd.ne'
  set L : E → ℝ := fun p => v x + r * (W p - W x) with hL
  have hLc : ConcaveOn ℝ (levelAbove F X A) L := by
    refine ⟨h.convex_above, fun p hp q hq a b ha hb hab => ?_⟩
    have h1 := mul_le_mul_of_nonneg_left (hW.2 hp hq ha hb hab) hr0.le
    obtain rfl : a = 1 - b := by linarith
    simp only [smul_eq_mul, hL] at h1 ⊢
    linarith
  have hLm : ∀ p ∈ levelAbove F X A, ∀ q ∈ levelAbove F X A, F p ≤ F q → L p ≤ L q :=
    fun p hp q hq hpq => by
      have := mul_le_mul_of_nonneg_left (hWm p hp q hq hpq) hr0.le
      simp only [hL]
      linarith
  have hLx : L x = v x := by simp [hL]
  have hLy : L y = v y := by
    simp only [hL, hrd]
    ring
  set P : E → ℝ := fun p => if F x ≤ F p ∧ F p ≤ F y then min (v p) (L p) else v p with hP
  have hPin : ∀ p, F x ≤ F p → F p ≤ F y → P p = min (v p) (L p) := fun p h1 h2 => by
    simp only [hP, h1, h2, and_self, ↓reduceIte]
  have hPout : ∀ p, ¬ (F x ≤ F p ∧ F p ≤ F y) → P p = v p := fun p h1 => by
    simp only [hP, h1, ↓reduceIte]
  have hPle : ∀ p, P p ≤ v p := fun p => by
    by_cases h1 : F x ≤ F p ∧ F p ≤ F y
    · rw [hPin p h1.1 h1.2]
      exact min_le_left _ _
    · exact (hPout p h1).le
  have hbd : ∀ p ∈ levelAbove F X A, F p = F x ∨ F p = F y → min (v p) (L p) = v p := by
    intro p hp h1
    refine min_eq_left ?_
    rcases h1 with h1 | h1
    · have e1 := hN.mono p hp x hx h1.le
      have e2 := hLm x hx p hp h1.ge
      linarith
    · have e1 := hN.mono p hp y hy h1.le
      have e2 := hLm y hy p hp h1.ge
      linarith
  have hPbd : ∀ p ∈ levelAbove F X A, F p ≤ F x ∨ F y ≤ F p → P p = v p := by
    intro p hp h1
    by_cases h2 : F x ≤ F p ∧ F p ≤ F y
    · rw [hPin p h2.1 h2.2]
      exact hbd p hp (h1.imp (fun h => le_antisymm h h2.1) fun h => le_antisymm h2.2 h)
    · exact hPout p h2
  have hPN : NormalizedConcave F (levelAbove F X A) A B P := by
    refine ⟨concaveOn_of_segPoint h.convex_above fun p hp q hq s hs => ?_, fun p hp q hq hpq => ?_,
      ?_, ?_, fun p hp => (hPle p).trans (hN.le_one p hp)⟩
    · have hY : ∀ s ∈ Set.Icc (0 : ℝ) 1, segPoint p q s ∈ levelAbove F X A := fun s hs =>
        segPoint_mem h.convex_above hp hq hs
      have := concave_patch (φ := fun s => F (segPoint p q s)) (v := fun s => v (segPoint p q s))
        (w := fun s => min (v (segPoint p q s)) (L (segPoint p q s)))
        (P := fun s => P (segPoint p q s)) (c := F x) (d := F y)
        (concaveOn_segPoint hN.concave hp hq)
        ((concaveOn_segPoint hN.concave hp hq).inf (concaveOn_segPoint hLc hp hq))
        (h.cont p hp.1 q hq.1) (fun s _ h1 h2 => ⟨hPin _ h1 h2, min_le_left _ _⟩)
        (fun s _ h1 => hPout _ h1) (fun s hs h1 => hbd _ (hY s hs) h1) hs
      simpa only [segPoint_zero, segPoint_one] using this
    · by_cases h1 : F x ≤ F q ∧ F q ≤ F y
      · rw [hPin q h1.1 h1.2]
        refine le_min ((hPle p).trans (hN.mono p hp q hq hpq)) ?_
        by_cases h2 : F x ≤ F p
        · rw [hPin p h2 (hpq.trans h1.2)]
          exact (min_le_right _ _).trans (hLm p hp q hq hpq)
        · rw [hPout p fun h3 => h2 h3.1]
          exact ((hN.mono p hp x hx (not_le.1 h2).le).trans hLx.ge).trans (hLm x hx q hq h1.1)
      · rw [hPout q h1]
        exact (hPle p).trans (hN.mono p hp q hq hpq)
    · rw [hPbd A h.left_above (Or.inl hx.2)]
      exact hN.zero
    · rw [hPbd B h.right_above (Or.inr hyB)]
      exact hN.one
  have h1 := h.least_le hPN hz
  rw [hPin z hxz hzy] at h1
  have h2 : v z ≤ L z := h1.trans (min_le_right _ _)
  have h3 := mul_lt_mul_of_pos_left hcon hr0
  have h4 : r * W y = v y - v x + r * W x := by linarith
  simp only [hL] at h2
  have h5 : v z = v x + t * (v y - v x) := by rw [hv]; ring
  have h6 : r * ((1 - t) * W x + t * W y) = r * W x + t * (v y - v x) := by
    linear_combination t * h4
  linarith

/-- **Every concave function of the level is a concave function of the least concave utility**, at
the levels between those of `A` and `B`. -/
theorem leastConcave_transform (h : LevelPair F X A B) {W : E → ℝ}
    (hW : ConcaveOn ℝ (levelAbove F X A) W)
    (hWm : ∀ x ∈ levelAbove F X A, ∀ y ∈ levelAbove F X A, F x ≤ F y → W x ≤ W y)
    {x y z : E} (hx : x ∈ levelAbove F X A) (hxB : F x ≤ F B) (hy : y ∈ levelAbove F X A)
    (hyB : F y ≤ F B) (hz : z ∈ levelAbove F X A) (hzB : F z ≤ F B) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hv : leastConcave F X A B z =
      (1 - t) * leastConcave F X A B x + t * leastConcave F X A B y) :
    (1 - t) * W x + t * W y ≤ W z := by
  have ht' := sub_nonneg.2 ht.2
  rcases le_total (F x) (F y) with hxy | hxy
  · have h1 := h.least_normalized.mono x hx y hy hxy
    refine leastConcave_transform_aux h hW hWm hx hy hz ?_ ?_ hyB hv
    · refine (leastConcave_le_iff h hx hxB hz).1 ?_
      nlinarith [ht.1]
    · refine (leastConcave_le_iff h hz hzB hy).1 ?_
      nlinarith
  · have h1 := h.least_normalized.mono y hy x hx hxy
    have := leastConcave_transform_aux h hW hWm (t := 1 - t) hy hx hz ?_ ?_ hxB (by
      rw [hv]; ring)
    · linarith
    · refine (leastConcave_le_iff h hy hyB hz).1 ?_
      nlinarith
    · refine (leastConcave_le_iff h hz hzB hx).1 ?_
      nlinarith [ht.1]

/-- Between the levels of `A` and `B` the least concave utility takes all values in `[0, 1]`. -/
theorem leastConcave_surj (h : LevelPair F X A B) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ x ∈ levelAbove F X A, F x ≤ F B ∧ leastConcave F X A B x = r := by
  have hN := h.least_normalized
  rcases hr.1.eq_or_lt with rfl | hr0
  · exact ⟨A, h.left_above, h.lt.le, hN.zero⟩
  rcases hr.2.eq_or_lt with rfl | hr1
  · exact ⟨B, h.right_above, le_rfl, hN.one⟩
  set φ : ℝ → ℝ := fun t => leastConcave F X A B (segPoint A B t) with hφ
  have hφc : ConcaveOn ℝ (Set.Icc 0 1) φ := concaveOn_segPoint hN.concave h.left_above
    h.right_above
  have hφt : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ≤ φ t := fun t ht => by
    have h1 := hφc.2 (x := 0) ⟨le_rfl, zero_le_one⟩ (y := 1) ⟨zero_le_one, le_rfl⟩
      (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    simp only [hφ, smul_eq_mul, mul_zero, mul_one, zero_add, segPoint_zero, segPoint_one, hN.one,
      hN.zero] at h1
    exact h1
  have hcont : ContinuousOn φ (Set.Ioo 0 1) :=
    (hφc.subset Set.Ioo_subset_Icc_self (convex_Ioo 0 1)).continuousOn isOpen_Ioo
  -- a point near `A` with a small value
  have hFA := h.cont A h.left_mem B h.right_mem
  obtain ⟨a, ha, ha'⟩ : ∃ a ∈ Set.Ioo (0 : ℝ) r, φ a < r := by
    have h1 : Filter.Tendsto (fun t : ℝ => F (segPoint A B t))
        (nhdsWithin 0 (Set.Ioo 0 r)) (nhds (F A)) := by
      have := (hFA 0 ⟨le_rfl, zero_le_one⟩).mono (s := Set.Ioo 0 r)
        fun t ht => ⟨ht.1.le, (ht.2.trans hr1).le⟩
      simpa only [ContinuousWithinAt, segPoint_zero] using this
    have h2 : F A < F A + r * (F B - F A) := by
      have := mul_pos hr0 (sub_pos.2 h.lt)
      linarith
    have : (nhdsWithin (0 : ℝ) (Set.Ioo 0 r)).NeBot := left_nhdsWithin_Ioo_neBot hr0
    obtain ⟨a, h3, ha⟩ := ((h1.eventually (gt_mem_nhds h2)).and self_mem_nhdsWithin).exists
    have haI : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.1.le, (ha.2.trans hr1).le⟩
    refine ⟨a, ha, (h.least_le h.normalized
      (segPoint_mem h.convex_above h.left_above h.right_above haI)).trans_lt
      ((min_le_left _ _).trans_lt ?_)⟩
    rw [div_lt_iff₀ (sub_pos.2 h.lt)]
    linarith
  have hsub : Set.Icc a r ⊆ Set.Ioo 0 1 := fun t ht => ⟨ha.1.trans_le ht.1, ht.2.trans_lt hr1⟩
  obtain ⟨t, ht, hrt⟩ := intermediate_value_Icc ha.2.le (hcont.mono hsub)
    (show r ∈ Set.Icc (φ a) (φ r) from ⟨ha'.le, hφt r hr⟩)
  have htI := Set.Ioo_subset_Icc_self (hsub ht)
  have hmem := segPoint_mem h.convex_above h.left_above h.right_above htI
  refine ⟨_, hmem, not_lt.1 fun hlt => ?_, hrt⟩
  have h1 := hN.mono B h.right_above _ hmem hlt.le
  rw [hN.one] at h1
  have h2 : (1 : ℝ) ≤ r := h1.trans hrt.le
  linarith

/-- A concave function on the unit interval has a supergradient at interior points. -/
theorem exists_supergradient {k : ℝ → ℝ} (hk : ConcaveOn ℝ (Set.Icc 0 1) k) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ α, ∀ s ∈ Set.Icc (0 : ℝ) 1, k s ≤ k t + α * (s - t) := by
  have htI := Set.Ioo_subset_Icc_self ht
  set S := (fun s => (k s - k t) / (s - t)) '' Set.Ioc t 1 with hS
  have hup : ∀ r ∈ Set.Ico 0 t, ∀ s ∈ Set.Ioc t 1,
      (k s - k t) / (s - t) ≤ (k t - k r) / (t - r) := fun r hr s hs =>
    hk.slope_anti_adjacent ⟨hr.1, hr.2.le.trans ht.2.le⟩ ⟨ht.1.le.trans hs.1.le, hs.2⟩ hr.2 hs.1
  have hbdd : BddAbove S := ⟨(k t - k 0) / (t - 0), by
    rintro _ ⟨s, hs, rfl⟩
    exact hup 0 ⟨le_rfl, ht.1⟩ s hs⟩
  refine ⟨sSup S, fun s hs => ?_⟩
  rcases lt_trichotomy s t with h | rfl | h
  · have h1 : sSup S ≤ (k t - k s) / (t - s) := by
      refine csSup_le ⟨_, 1, ⟨ht.2, le_rfl⟩, rfl⟩ ?_
      rintro _ ⟨r, hr, rfl⟩
      exact hup s ⟨hs.1, h⟩ r hr
    rw [le_div_iff₀ (sub_pos.2 h)] at h1
    linarith
  · simp
  · have h1 : (k s - k t) / (s - t) ≤ sSup S := le_csSup hbdd ⟨s, ⟨h, hs.2⟩, rfl⟩
    rw [div_le_iff₀ (sub_pos.2 h)] at h1
    linarith

/-- **Joint concavity in the least concave utility.** Let `k s x` be concave in `(s, x)`, bounded in
`s` and nondecreasing in the level of `x`. If the least concave utility of `z` is the
average with weights `1 - t`, `t` of those of `x` and `y`, then
`(1 - t) k 0 x + t k 1 y ≤ k t z`. Proof: for a supergradient `α` of `k (·) z` at `t`, the maximum
over `s` of `k s x - α s` is concave in `x`, hence a concave function of the least concave
utility. -/
theorem leastConcave_joint (h : LevelPair F X A B) {k : ℝ → E → ℝ}
    (hk : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ levelAbove F X A,
      ∀ y ∈ levelAbove F X A, ∀ r ∈ Set.Icc (0 : ℝ) 1,
        (1 - r) * k s x + r * k s' y ≤ k ((1 - r) * s + r * s') (segPoint x y r))
    (hkm : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ levelAbove F X A, ∀ y ∈ levelAbove F X A,
      F x ≤ F y → k s x ≤ k s y)
    (hkb : ∀ x ∈ levelAbove F X A, ∃ M, ∀ s ∈ Set.Icc (0 : ℝ) 1, k s x ≤ M)
    {x y z : E} (hx : x ∈ levelAbove F X A) (hxB : F x ≤ F B) (hy : y ∈ levelAbove F X A)
    (hyB : F y ≤ F B) (hz : z ∈ levelAbove F X A) (hzB : F z ≤ F B) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hv : leastConcave F X A B z =
      (1 - t) * leastConcave F X A B x + t * leastConcave F X A B y) :
    (1 - t) * k 0 x + t * k 1 y ≤ k t z := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hself : ∀ (p : E) (r : ℝ), segPoint p p r = p := fun p r => by
    simp only [segPoint]
    module
  have hkz : ConcaveOn ℝ (Set.Icc 0 1) fun s => k s z := by
    refine ⟨convex_Icc 0 1, fun s hs s' hs' a b ha hb hab => ?_⟩
    obtain rfl : a = 1 - b := by linarith
    have := hk s hs s' hs' z hz z hz b ⟨hb, by linarith⟩
    rwa [hself] at this
  obtain ⟨α, hα⟩ := exists_supergradient hkz ht
  set W : E → ℝ := fun p => sSup ((fun s => k s p - α * s) '' Set.Icc 0 1) with hWdef
  have hbdd : ∀ p ∈ levelAbove F X A,
      BddAbove ((fun s => k s p - α * s) '' Set.Icc (0 : ℝ) 1) := by
    intro p hp
    obtain ⟨M, hM⟩ := hkb p hp
    refine ⟨M + |α|, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have h2 : -α * s ≤ |α| * 1 := by
      have h3 := mul_le_mul_of_nonneg_right (neg_le_abs α) hs.1
      have h4 := mul_le_mul_of_nonneg_left hs.2 (abs_nonneg α)
      linarith
    simp only
    linarith [hM s hs]
  have hle : ∀ p ∈ levelAbove F X A, ∀ s ∈ Set.Icc (0 : ℝ) 1, k s p - α * s ≤ W p :=
    fun p hp s hs => le_csSup (hbdd p hp) ⟨s, hs, rfl⟩
  have hne : ∀ p, ((fun s => k s p - α * s) '' Set.Icc (0 : ℝ) 1).Nonempty := fun p =>
    ⟨_, 0, h0, rfl⟩
  have hWc : ConcaveOn ℝ (levelAbove F X A) W := by
    refine concaveOn_of_segPoint h.convex_above fun p hp q hq r hr => ?_
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨_, ⟨s, hs, rfl⟩, h2⟩ := exists_lt_of_lt_csSup (hne p) (sub_lt_self (W p) hε)
    obtain ⟨_, ⟨s', hs', rfl⟩, h3⟩ := exists_lt_of_lt_csSup (hne q) (sub_lt_self (W q) hε)
    simp only at h2 h3
    have hr' := sub_nonneg.2 hr.2
    have hm : (1 - r) * s + r * s' ∈ Set.Icc (0 : ℝ) 1 := by
      have := (convex_Icc (0 : ℝ) 1) hs hs' hr' hr.1 (sub_add_cancel 1 r)
      simpa using this
    have h4 := hk s hs s' hs' p hp q hq r hr
    have h5 := hle _ (segPoint_mem h.convex_above hp hq hr) _ hm
    have h6 := mul_le_mul_of_nonneg_left h2.le hr'
    have h7 := mul_le_mul_of_nonneg_left h3.le hr.1
    linarith
  have hWm : ∀ p ∈ levelAbove F X A, ∀ q ∈ levelAbove F X A, F p ≤ F q → W p ≤ W q := by
    intro p hp q hq hpq
    refine csSup_le (hne p) ?_
    rintro _ ⟨s, hs, rfl⟩
    exact (sub_le_sub_right (hkm s hs p hp q hq hpq) _).trans (hle q hq s hs)
  have h2 := leastConcave_transform h hWc hWm hx hxB hy hyB hz hzB
    (Set.Ioo_subset_Icc_self ht) hv
  have h3 : W z ≤ k t z - α * t := by
    refine csSup_le (hne z) ?_
    rintro _ ⟨s, hs, rfl⟩
    have := hα s hs
    simp only at this ⊢
    linarith
  have h4 := mul_le_mul_of_nonneg_left (hle x hx 0 h0) (sub_nonneg.2 ht.2.le)
  have h5 := mul_le_mul_of_nonneg_left (hle y hy 1 h1) ht.1.le
  linarith

end CE.CitedResults
