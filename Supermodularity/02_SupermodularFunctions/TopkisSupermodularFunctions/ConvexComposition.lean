/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Convex.Continuous
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Module.Basic
import TopkisSupermodularFunctions.IncreasingDifferences

/-!
# Supermodular functions of a linear form

Topkis, *Supermodularity and Complementarity*, pp. 48 and 50-53: affine functions, Lemma 2.6.2 on
the function `g (∑ aᵢ xᵢ)`, the discussion before it, superadditive and additive functions, and
Example 2.6.4 (a discontinuous additive function).

* Lemma 2.6.2 is proved with weaker sign conditions: part (a) for `aᵢ ≥ 0`, parts (c), (d), (e) when
  two (three) of the coefficients have the stated signs. The printed parts are special cases, and
  this form gives the necessary and sufficient conditions announced on p. 50.
* `convexOn_of_midpoint` is the step "by continuity in the interior" of the book's proof: `g` may
  jump at an endpoint of its domain.
-/

namespace Topkis.SupermodularFunctions

/-! ### Convexity on the line -/

/-- For a convex function on the line the increment over a step of given length is increasing. -/
theorem convexOn_increment {φ : ℝ → ℝ} {Z : Set ℝ} (h : ConvexOn ℝ Z φ) {p q d : ℝ} (hp : p ∈ Z)
    (hq : q + d ∈ Z) (hpq : p ≤ q) (hd : 0 ≤ d) : φ (p + d) - φ p ≤ φ (q + d) - φ q := by
  rcases hpq.eq_or_lt with rfl | hpq
  · exact le_rfl
  have hL : 0 < q + d - p := by linarith
  have h1 := h.2 hp hq (show 0 ≤ (q - p) / (q + d - p) from div_nonneg (by linarith) hL.le)
    (show 0 ≤ d / (q + d - p) from div_nonneg hd hL.le) (by field_simp; ring)
  have h2 := h.2 hp hq (show 0 ≤ d / (q + d - p) from div_nonneg hd hL.le)
    (show 0 ≤ (q - p) / (q + d - p) from div_nonneg (by linarith) hL.le) (by field_simp; ring)
  simp only [smul_eq_mul] at h1 h2
  have e1 : (q - p) / (q + d - p) * p + d / (q + d - p) * (q + d) = p + d := by field_simp; ring
  have e2 : d / (q + d - p) * p + (q - p) / (q + d - p) * (q + d) = q := by field_simp; ring
  rw [e1] at h1
  rw [e2] at h2
  have e3 : (q - p) / (q + d - p) + d / (q + d - p) = 1 := by field_simp; ring
  have e4 : ((q - p) / (q + d - p) * φ p + d / (q + d - p) * φ (q + d)) +
      (d / (q + d - p) * φ p + (q - p) / (q + d - p) * φ (q + d)) = φ p + φ (q + d) := by
    linear_combination (φ p + φ (q + d)) * e3
  linarith

/-- A function on a convex set of real numbers that is midpoint convex, and continuous in the
interior, is convex. No continuity is assumed at the endpoints. -/
theorem convexOn_of_midpoint {g : ℝ → ℝ} {Y : Set ℝ} (hY : Convex ℝ Y)
    (hg : ContinuousOn g (interior Y))
    (hmid : ∀ y ∈ Y, ∀ z ∈ Y, y < z → 2 * g ((y + z) / 2) ≤ g y + g z) : ConvexOn ℝ Y g := by
  refine LinearOrder.convexOn_of_lt hY fun y hy z hz hyz a b ha hb hab => ?_
  -- the excess of `g` over the chord, as a function of the weight `t` of `z`
  set γ : ℝ → ℝ := fun t => (1 - t) * y + t * z with hγ
  set h : ℝ → ℝ := fun t => g (γ t) - ((1 - t) * g y + t * g z) with hh
  have hγmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Y := fun t ht => by
    have := hY hy hz (a := 1 - t) (b := t) (by linarith [ht.2]) ht.1 (by ring)
    simpa [hγ] using this
  set C : Set ℝ := {t | t ∈ Set.Icc (0 : ℝ) 1 ∧ h t ≤ 0} with hC
  have h0 : (0 : ℝ) ∈ C := ⟨by simp, by simp [hh, hγ]⟩
  have h1 : (1 : ℝ) ∈ C := ⟨by simp, by simp [hh, hγ]⟩
  have hclosed : IsClosed C := by
    refine isClosed_of_closure_subset fun t ht => ?_
    have htI : t ∈ Set.Icc (0 : ℝ) 1 :=
      closure_minimal (fun s hs => hs.1) isClosed_Icc ht
    rcases htI.1.eq_or_lt with rfl | h0t
    · exact h0
    rcases htI.2.eq_or_lt with rfl | ht1
    · exact h1
    refine ⟨htI, not_lt.1 fun hpos => ?_⟩
    have hint : γ t ∈ interior Y := by
      refine interior_maximal (fun w hw => ?_) isOpen_Ioo
        (show γ t ∈ Set.Ioo y z from ⟨?_, ?_⟩)
      · exact hY.ordConnected.out hy hz ⟨hw.1.le, hw.2.le⟩
      · have := mul_pos h0t (sub_pos.2 hyz)
        simp only [hγ]; linarith
      · have := mul_pos (sub_pos.2 ht1) (sub_pos.2 hyz)
        simp only [hγ]; linarith
    have hγc : Continuous γ := by simp only [hγ]; fun_prop
    have hcont : ContinuousAt h t := by
      have a1 : ContinuousAt (fun s => g (γ s)) t :=
        ContinuousAt.comp (hg.continuousAt (isOpen_interior.mem_nhds hint)) hγc.continuousAt
      exact a1.sub (by fun_prop)
    obtain ⟨s, hsC, hs⟩ := ((mem_closure_iff_frequently.1 ht).and_eventually
      (hcont.eventually (lt_mem_nhds hpos))).exists
    exact absurd hsC.2 (not_le.2 hs)
  have hmidC : ∀ s ∈ C, ∀ t ∈ C, s < t → (s + t) / 2 ∈ C := by
    intro s hs t ht hst
    refine ⟨⟨by linarith [hs.1.1, ht.1.1], by linarith [hs.1.2, ht.1.2]⟩, ?_⟩
    have e : γ ((s + t) / 2) = (γ s + γ t) / 2 := by simp only [hγ]; ring
    have hlt : γ s < γ t := by
      have := mul_pos (sub_pos.2 hst) (sub_pos.2 hyz)
      simp only [hγ]; linarith
    have := hmid _ (hγmem s hs.1) _ (hγmem t ht.1) hlt
    have a1 := hs.2
    have a2 := ht.2
    simp only [hh] at a1 a2 ⊢
    rw [e]
    linarith
  have hbC : b ∈ C := by
    by_contra hbC
    have hbI : 0 ≤ b ∧ b ≤ 1 := ⟨hb.le, by linarith⟩
    have k1 : sSup (C ∩ Set.Iic b) ∈ C ∩ Set.Iic b :=
      (hclosed.inter isClosed_Iic).csSup_mem ⟨0, h0, hbI.1⟩ ⟨b, fun s hs => hs.2⟩
    have k2 : sInf (C ∩ Set.Ici b) ∈ C ∩ Set.Ici b :=
      (hclosed.inter isClosed_Ici).csInf_mem ⟨1, h1, hbI.2⟩ ⟨b, fun s hs => hs.2⟩
    set s := sSup (C ∩ Set.Iic b)
    set t := sInf (C ∩ Set.Ici b)
    have hs : s < b := lt_of_le_of_ne k1.2 fun e => hbC (e ▸ k1.1)
    have ht : b < t := lt_of_le_of_ne k2.2 fun e => hbC (e ▸ k2.1)
    have hm := hmidC s k1.1 t k2.1 (hs.trans ht)
    rcases le_total ((s + t) / 2) b with hle | hle
    · have : (s + t) / 2 ≤ s := le_csSup ⟨b, fun s hs => hs.2⟩ ⟨hm, hle⟩
      linarith
    · have : t ≤ (s + t) / 2 := csInf_le ⟨b, fun s hs => hs.2⟩ ⟨hm, hle⟩
      linarith
  have := hbC.2
  simp only [hh, hγ, show 1 - b = a by linarith] at this
  simp only [smul_eq_mul]
  linarith

/-- A function on a set of real numbers is **affine** there: a linear function plus a constant
(Topkis, p. 48). -/
def IsAffineOn (g : ℝ → ℝ) (Y : Set ℝ) : Prop := ∃ c d : ℝ, ∀ y ∈ Y, g y = c * y + d

/-- A function that is both convex and concave on a set of real numbers is affine there. -/
theorem isAffineOn_of_convexOn_concaveOn {g : ℝ → ℝ} {Y : Set ℝ} (h1 : ConvexOn ℝ Y g)
    (h2 : ConcaveOn ℝ Y g) : IsAffineOn g Y := by
  have key : ∀ p ∈ Y, ∀ q, ∀ r ∈ Y, p ≤ q → q ≤ r →
      (r - p) * g q = (r - q) * g p + (q - p) * g r := by
    intro p hp q r hr hpq hqr
    rcases (hpq.trans hqr).eq_or_lt with rfl | hpr
    · obtain rfl := le_antisymm hpq hqr
      ring
    have hL : 0 < r - p := sub_pos.2 hpr
    have a1 := h1.2 hp hr (show 0 ≤ (r - q) / (r - p) from div_nonneg (by linarith) hL.le)
      (show 0 ≤ (q - p) / (r - p) from div_nonneg (by linarith) hL.le) (by field_simp; ring)
    have a2 := h2.2 hp hr (show 0 ≤ (r - q) / (r - p) from div_nonneg (by linarith) hL.le)
      (show 0 ≤ (q - p) / (r - p) from div_nonneg (by linarith) hL.le) (by field_simp; ring)
    have e : (r - q) / (r - p) * p + (q - p) / (r - p) * r = q := by field_simp; ring
    simp only [smul_eq_mul, e] at a1 a2
    have := le_antisymm a1 a2
    rw [this]
    field_simp
  by_cases hsub : Y.Subsingleton
  · rcases Y.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
    · exact ⟨0, 0, fun _ h => h.elim⟩
    · exact ⟨0, g y₀, fun y hy => by rw [hsub hy hy₀]; ring⟩
  obtain ⟨u, hu, v, hv, huv⟩ := Set.not_subsingleton_iff.1 hsub |>.exists_lt
  have hL : v - u ≠ 0 := (sub_pos.2 huv).ne'
  refine ⟨(g v - g u) / (v - u), g u - (g v - g u) / (v - u) * u, fun y hy => ?_⟩
  field_simp
  rcases le_total y u with h | h
  · have := key y hy u v hv h huv.le
    linarith
  rcases le_total y v with h' | h'
  · have := key u hu y v hv h h'
    linarith
  · have := key u hu v y hy huv.le h'
    linarith

/-- A function is both concave and convex on a real vector space, such as `ℝⁿ`, if and only if it is
affine: the sum of a linear function and a constant (Topkis, p. 48, text). -/
theorem claim_2_6_affine_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ℝ} :
    (ConcaveOn ℝ Set.univ f ∧ ConvexOn ℝ Set.univ f) ↔
      ∃ (l : E →ₗ[ℝ] ℝ) (c : ℝ), ∀ x, f x = l x + c := by
  constructor
  · rintro ⟨h1, h2⟩
    have h : ∀ x y : E, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        f (a • x + b • y) = a * f x + b * f y := fun x y a b ha hb hab =>
      le_antisymm (h2.2 trivial trivial ha hb hab) (h1.2 trivial trivial ha hb hab)
    set k : E → ℝ := fun x => f x - f 0 with hk
    have k1 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ x, k (t • x) = t * k x := by
      intro t h0 h1 x
      have := h x 0 t (1 - t) h0 (by linarith) (by ring)
      rw [smul_zero, add_zero] at this
      simp only [hk, this]
      ring
    have k2 : ∀ t : ℝ, 0 ≤ t → ∀ x, k (t • x) = t * k x := by
      intro t h0 x
      rcases le_total t 1 with h1 | h1
      · exact k1 t h0 h1 x
      · have ht : 0 < t := by linarith
        have := k1 t⁻¹ (inv_nonneg.2 h0) (inv_le_one_of_one_le₀ h1) (t • x)
        rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this
        rw [this, mul_inv_cancel_left₀ ht.ne']
    have k3 : ∀ x y, k (x + y) = k x + k y := by
      intro x y
      have a1 := h x y (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
      have a2 := k1 (1 / 2) (by norm_num) (by norm_num) (x + y)
      rw [smul_add] at a2
      simp only [hk] at a2 ⊢
      linarith
    have k4 : ∀ x, k (-x) = -k x := by
      intro x
      have := k3 x (-x)
      rw [add_neg_cancel] at this
      have h0 : k 0 = 0 := by simp [hk]
      linarith
    have k5 : ∀ (t : ℝ) x, k (t • x) = t * k x := by
      intro t x
      rcases le_total 0 t with h0 | h0
      · exact k2 t h0 x
      · have := k2 (-t) (by linarith) x
        rw [neg_smul, k4] at this
        linarith
    exact ⟨{ toFun := k, map_add' := k3, map_smul' := fun t x => k5 t x }, f 0,
      fun x => by simp [hk]⟩
  · rintro ⟨l, c, h⟩
    refine ⟨⟨convex_univ, fun x _ y _ a b _ _ hab => ?_⟩,
      ⟨convex_univ, fun x _ y _ a b _ _ hab => ?_⟩⟩ <;>
    · simp only [h, map_add, map_smul, smul_eq_mul]
      have : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      linarith

/-! ### Lemma 2.6.2 -/

/-- **Lemma 2.6.2(a)** (Topkis, p. 50): a convex function of a linear form with nonnegative
coefficients is supermodular, on every sublattice on which the linear form takes values in the
domain of `g`. The book has positive coefficients. -/
theorem lemma_2_6_2_a {ι : Type*} [Fintype ι] {a : ι → ℝ} {g : ℝ → ℝ} {X : Set (ι → ℝ)}
    {Y : Set ℝ} (hX : IsSublattice X) (hXY : ∀ x ∈ X, ∑ i, a i * x i ∈ Y) (ha : ∀ i, 0 ≤ a i)
    (hg : ConvexOn ℝ Y g) : SupermodularOn (fun x => g (∑ i, a i * x i)) X := by
  intro x hx y hy
  have hv := valuationOn_iff.1 (valuationOn_linear a X) hx hy
  have h1 : ∑ i, a i * (x ⊓ y) i ≤ ∑ i, a i * y i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left inf_le_right (ha i)
  have h2 : ∑ i, a i * (x ⊓ y) i ≤ ∑ i, a i * x i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left inf_le_left (ha i)
  have e : ∑ i, a i * y i + (∑ i, a i * x i - ∑ i, a i * (x ⊓ y) i) =
      ∑ i, a i * (x ⊔ y) i := by linarith
  have := convexOn_increment hg (d := ∑ i, a i * x i - ∑ i, a i * (x ⊓ y) i)
    (hXY _ (hX.infClosed hx hy)) (by rw [e]; exact hXY _ (hX.supClosed hx hy)) h1 (by linarith)
  rw [e, add_sub_cancel] at this
  simp only
  linarith

/-- Lemma 2.6.2(a) for nonpositive coefficients (Topkis, p. 50, text). -/
theorem lemma_2_6_2_a_nonpos {ι : Type*} [Fintype ι] {a : ι → ℝ} {g : ℝ → ℝ} {X : Set (ι → ℝ)}
    {Y : Set ℝ} (hX : IsSublattice X) (hXY : ∀ x ∈ X, ∑ i, a i * x i ∈ Y) (ha : ∀ i, a i ≤ 0)
    (hg : ConvexOn ℝ Y g) : SupermodularOn (fun x => g (∑ i, a i * x i)) X := by
  intro x hx y hy
  have hv := valuationOn_iff.1 (valuationOn_linear a X) hx hy
  have h1 : ∑ i, a i * (x ⊔ y) i ≤ ∑ i, a i * y i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonpos_left le_sup_right (ha i)
  have h2 : ∑ i, a i * (x ⊔ y) i ≤ ∑ i, a i * x i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonpos_left le_sup_left (ha i)
  have e : ∑ i, a i * y i + (∑ i, a i * x i - ∑ i, a i * (x ⊔ y) i) =
      ∑ i, a i * (x ⊓ y) i := by linarith
  have := convexOn_increment hg (d := ∑ i, a i * x i - ∑ i, a i * (x ⊔ y) i)
    (hXY _ (hX.supClosed hx hy)) (by rw [e]; exact hXY _ (hX.infClosed hx hy)) h1 (by linarith)
  rw [e, add_sub_cancel] at this
  simp only
  linarith

/-- Lemma 2.6.2(a) for concave functions: a concave function of a linear form with nonnegative
coefficients is submodular. -/
theorem lemma_2_6_2_a_concave {ι : Type*} [Fintype ι] {a : ι → ℝ} {g : ℝ → ℝ} {X : Set (ι → ℝ)}
    {Y : Set ℝ} (hX : IsSublattice X) (hXY : ∀ x ∈ X, ∑ i, a i * x i ∈ Y) (ha : ∀ i, 0 ≤ a i)
    (hg : ConcaveOn ℝ Y g) : SubmodularOn (fun x => g (∑ i, a i * x i)) X :=
  lemma_2_6_2_a (g := fun y => -g y) hX hXY ha hg.neg

/-- Lemma 2.6.2(b) for a linear form in which exactly two coefficients of opposite sign may be
nonzero (Topkis, p. 50, text): if `g` is concave, the composition is supermodular. The set `X` need
not be a sublattice here. -/
theorem lemma_2_6_2_b_general {ι : Type*} [Fintype ι] {a : ι → ℝ} {g : ℝ → ℝ} {X : Set (ι → ℝ)}
    {Y : Set ℝ} (hXY : ∀ x ∈ X, ∑ i, a i * x i ∈ Y) {i j : ι} (hij : i ≠ j)
    (hi : 0 ≤ a i) (hj : a j ≤ 0) (h0 : ∀ k, k ≠ i → k ≠ j → a k = 0) (hg : ConcaveOn ℝ Y g) :
    SupermodularOn (fun x => g (∑ i, a i * x i)) X := by
  classical
  have hsum : ∀ x : ι → ℝ, ∑ k, a k * x k = a i * x i + a j * x j := by
    intro x
    rw [← Finset.sum_pair (f := fun k => a k * x k) hij]
    refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [h0 k hk.1 hk.2, zero_mul]
  simp only [hsum] at hXY ⊢
  -- the case in which `x` is lower in coordinate `i` and higher in coordinate `j`
  have key : ∀ x ∈ X, ∀ y ∈ X, x i ≤ y i → y j ≤ x j →
      g (a i * x i + a j * x j) + g (a i * y i + a j * y j) ≤
        g (a i * y i + a j * x j) + g (a i * x i + a j * y j) := by
    intro x hx y hy h1 h2
    have d1 : 0 ≤ a i * (y i - x i) := mul_nonneg hi (by linarith)
    have d2 : 0 ≤ a j * (y j - x j) := mul_nonneg_of_nonpos_of_nonpos hj (by linarith)
    have := convexOn_increment hg.neg (p := a i * x i + a j * x j) (q := a i * x i + a j * y j)
      (d := a i * (y i - x i)) (hXY x hx) (by
        have := hXY y hy
        rwa [show a i * x i + a j * y j + a i * (y i - x i) = a i * y i + a j * y j by ring])
      (by linarith) d1
    rw [show a i * x i + a j * y j + a i * (y i - x i) = a i * y i + a j * y j by ring,
      show a i * x i + a j * x j + a i * (y i - x i) = a i * y i + a j * x j by ring] at this
    simp only [Pi.neg_apply] at this
    linarith
  intro x hx y hy
  simp only [Pi.sup_apply, Pi.inf_apply]
  rcases le_total (x i) (y i) with h1 | h1 <;> rcases le_total (x j) (y j) with h2 | h2
  · rw [sup_eq_right.2 h1, sup_eq_right.2 h2, inf_eq_left.2 h1, inf_eq_left.2 h2, add_comm]
  · rw [sup_eq_right.2 h1, sup_eq_left.2 h2, inf_eq_left.2 h1, inf_eq_right.2 h2]
    exact key x hx y hy h1 h2
  · rw [sup_eq_left.2 h1, sup_eq_right.2 h2, inf_eq_right.2 h1, inf_eq_left.2 h2, add_comm]
    exact key y hy x hx h1 h2
  · rw [sup_eq_left.2 h1, sup_eq_left.2 h2, inf_eq_right.2 h1, inf_eq_right.2 h2]

/-- **Lemma 2.6.2(b)** (Topkis, p. 50): for `n = 2`, `a₁ > 0`, `a₂ < 0` and `g` concave, the
function `g (a₁ x₁ + a₂ x₂)` is supermodular. -/
theorem lemma_2_6_2_b {a : Fin 2 → ℝ} {g : ℝ → ℝ} {X : Set (Fin 2 → ℝ)} {Y : Set ℝ}
    (hXY : ∀ x ∈ X, ∑ i, a i * x i ∈ Y) (h0 : 0 < a 0) (h1 : a 1 < 0)
    (hg : ConcaveOn ℝ Y g) : SupermodularOn (fun x => g (∑ i, a i * x i)) X :=
  lemma_2_6_2_b_general hXY (i := 0) (j := 1) (by simp) h0.le h1.le
    (fun k h h' => by omega) hg

/-- The inequality behind the necessity parts of Lemma 2.6.2: raise two different coordinates of a
point of an increasing set. -/
theorem linearForm_two_steps {ι : Type*} [Fintype ι] {a : ι → ℝ} {g : ℝ → ℝ} {X : Set (ι → ℝ)}
    (hX : IsUpperSet X) (hf : SupermodularOn (fun x => g (∑ i, a i * x i)) X) {i j : ι}
    (hij : i ≠ j) {x : ι → ℝ} (hx : x ∈ X) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    g (∑ k, a k * x k + a i * ε) + g (∑ k, a k * x k + a j * δ) ≤
      g (∑ k, a k * x k + a i * ε + a j * δ) + g (∑ k, a k * x k) := by
  classical
  have hs : ∀ (y : ι → ℝ) (k : ι) (c : ℝ),
      ∑ l, a l * (y + Pi.single k c : ι → ℝ) l = ∑ l, a l * y l + a k * c := by
    intro y k c
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single k (fun l _ hl => by simp [hl]) (by simp)]
    simp
  have h1 : x ≤ x + Pi.single i ε := le_add_of_nonneg_right (Pi.single_nonneg.2 hε)
  have h2 : x ≤ x + Pi.single j δ := le_add_of_nonneg_right (Pi.single_nonneg.2 hδ)
  have := hf (hX h1 hx) (hX h2 hx)
  have e1 : (x + Pi.single i ε) ⊔ (x + Pi.single j δ) = x + Pi.single i ε + Pi.single j δ := by
    funext k
    by_cases hki : k = i
    · subst hki; simp [hij, hε]
    · by_cases hkj : k = j
      · subst hkj; simp [hki, hδ]
      · simp [hki, hkj]
  have e2 : (x + Pi.single i ε) ⊓ (x + Pi.single j δ) = x := by
    funext k
    by_cases hki : k = i
    · subst hki; simp [hij, hε]
    · by_cases hkj : k = j
      · subst hkj; simp [hki, hδ]
      · simp [hki, hkj]
  simp only [e1, e2, hs] at this
  exact this

/-- **Lemma 2.6.2(c)** with two positive coefficients, the others being arbitrary: on an increasing
set, if `g (∑ aᵢ xᵢ)` is supermodular then `g` is convex. -/
theorem lemma_2_6_2_c_general {ι : Type*} [Fintype ι] {a : ι → ℝ} {g : ℝ → ℝ} {X : Set (ι → ℝ)}
    {Y : Set ℝ} (hY : Convex ℝ Y) (hX : IsUpperSet X)
    (hXY : Y = (fun x : ι → ℝ => ∑ i, a i * x i) '' X) (hg : ContinuousOn g (interior Y)) {i j : ι}
    (hij : i ≠ j) (hi : 0 < a i) (hj : 0 < a j)
    (hf : SupermodularOn (fun x => g (∑ i, a i * x i)) X) : ConvexOn ℝ Y g := by
  refine convexOn_of_midpoint hY hg fun y hy z hz hyz => ?_
  rw [hXY] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  simp only at hyz ⊢
  set s := ∑ k, a k * x k
  have := linearForm_two_steps hX hf hij hx (ε := (z - s) / (2 * a i)) (δ := (z - s) / (2 * a j))
    (div_nonneg (by linarith) (by linarith)) (div_nonneg (by linarith) (by linarith))
  rw [show a i * ((z - s) / (2 * a i)) = (z - s) / 2 by field_simp,
    show a j * ((z - s) / (2 * a j)) = (z - s) / 2 by field_simp] at this
  have e1 : s + (z - s) / 2 = (s + z) / 2 := by ring
  have e2 : s + (z - s) / 2 + (z - s) / 2 = z := by ring
  change g (s + (z - s) / 2) + g (s + (z - s) / 2) ≤ g (s + (z - s) / 2 + (z - s) / 2) + g s
    at this
  rw [e2, e1] at this
  linarith

/-- Lemma 2.6.2(c) with two negative coefficients (Topkis, p. 50, text). -/
theorem lemma_2_6_2_c_neg {ι : Type*} [Fintype ι] {a : ι → ℝ} {g : ℝ → ℝ} {X : Set (ι → ℝ)}
    {Y : Set ℝ} (hY : Convex ℝ Y) (hX : IsUpperSet X)
    (hXY : Y = (fun x : ι → ℝ => ∑ i, a i * x i) '' X) (hg : ContinuousOn g (interior Y)) {i j : ι}
    (hij : i ≠ j) (hi : a i < 0) (hj : a j < 0)
    (hf : SupermodularOn (fun x => g (∑ i, a i * x i)) X) : ConvexOn ℝ Y g := by
  refine convexOn_of_midpoint hY hg fun y hy z hz hyz => ?_
  rw [hXY] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  simp only at hyz ⊢
  set s := ∑ k, a k * x k
  have := linearForm_two_steps hX hf hij hx (ε := (y - s) / (2 * a i)) (δ := (y - s) / (2 * a j))
    (div_nonneg_of_nonpos (by linarith) (by linarith))
    (div_nonneg_of_nonpos (by linarith) (by linarith))
  rw [show a i * ((y - s) / (2 * a i)) = (y - s) / 2 by field_simp [hi.ne],
    show a j * ((y - s) / (2 * a j)) = (y - s) / 2 by field_simp [hj.ne]] at this
  have e1 : s + (y - s) / 2 = (y + s) / 2 := by ring
  have e2 : s + (y - s) / 2 + (y - s) / 2 = y := by ring
  change g (s + (y - s) / 2) + g (s + (y - s) / 2) ≤ g (s + (y - s) / 2 + (y - s) / 2) + g s
    at this
  rw [e2, e1] at this
  linarith

/-- **Lemma 2.6.2(d)** with one positive and one negative coefficient, the others being arbitrary:
on an increasing set, if `g (∑ aᵢ xᵢ)` is supermodular then `g` is concave. -/
theorem lemma_2_6_2_d_general {ι : Type*} [Fintype ι] {a : ι → ℝ} {g : ℝ → ℝ} {X : Set (ι → ℝ)}
    {Y : Set ℝ} (hY : Convex ℝ Y) (hX : IsUpperSet X)
    (hXY : Y = (fun x : ι → ℝ => ∑ i, a i * x i) '' X) (hg : ContinuousOn g (interior Y)) {i j : ι}
    (hi : 0 < a i) (hj : a j < 0)
    (hf : SupermodularOn (fun x => g (∑ i, a i * x i)) X) : ConcaveOn ℝ Y g := by
  have hij : i ≠ j := fun e => by rw [e] at hi; linarith
  refine neg_convexOn_iff.1 (convexOn_of_midpoint hY hg.neg fun y hy z hz hyz => ?_)
  have hm : (y + z) / 2 ∈ Y := by
    have := hY hy hz (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    simp only [smul_eq_mul] at this
    rwa [show 1 / 2 * y + 1 / 2 * z = (y + z) / 2 by ring] at this
  rw [hXY] at hm
  obtain ⟨x, hx, hs⟩ := hm
  simp only at hs
  have := linearForm_two_steps hX hf hij hx (ε := (z - y) / (2 * a i)) (δ := (y - z) / (2 * a j))
    (div_nonneg (by linarith) (by linarith))
    (div_nonneg_of_nonpos (by linarith) (by linarith))
  rw [show a i * ((z - y) / (2 * a i)) = (z - y) / 2 by field_simp,
    show a j * ((y - z) / (2 * a j)) = (y - z) / 2 by field_simp [hj.ne], hs] at this
  rw [show (y + z) / 2 + (z - y) / 2 = z by ring, show (y + z) / 2 + (y - z) / 2 = y by ring,
    show z + (y - z) / 2 = (y + z) / 2 by ring] at this
  simp only [Pi.neg_apply]
  linarith

/-- **Lemma 2.6.2(c)** (Topkis, p. 51): for `n ≥ 2` and `aᵢ > 0`, if `g (∑ aᵢ xᵢ)` is supermodular
on the increasing set `X`, and `g` is continuous in the interior of `Y = {∑ aᵢ xᵢ : x ∈ X}`, then
`g` is convex on `Y`. -/
theorem lemma_2_6_2_c {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℝ} {g : ℝ → ℝ} {X : Set (Fin n → ℝ)}
    {Y : Set ℝ} (hY : Convex ℝ Y) (hX : IsUpperSet X)
    (hXY : Y = (fun x : Fin n → ℝ => ∑ i, a i * x i) '' X) (hg : ContinuousOn g (interior Y))
    (ha : ∀ i, 0 < a i) (hf : SupermodularOn (fun x => g (∑ i, a i * x i)) X) : ConvexOn ℝ Y g :=
  lemma_2_6_2_c_general hY hX hXY hg (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
    (by simp) (ha _) (ha _) hf

/-- **Lemma 2.6.2(d)** (Topkis, p. 51): for `n = 2`, `a₁ > 0` and `a₂ < 0`, if `g (a₁ x₁ + a₂ x₂)`
is supermodular on the increasing set `X` then `g` is concave on `Y`. -/
theorem lemma_2_6_2_d {a : Fin 2 → ℝ} {g : ℝ → ℝ} {X : Set (Fin 2 → ℝ)} {Y : Set ℝ}
    (hY : Convex ℝ Y) (hX : IsUpperSet X)
    (hXY : Y = (fun x : Fin 2 → ℝ => ∑ i, a i * x i) '' X) (hg : ContinuousOn g (interior Y))
    (h0 : 0 < a 0) (h1 : a 1 < 0) (hf : SupermodularOn (fun x => g (∑ i, a i * x i)) X) :
    ConcaveOn ℝ Y g := lemma_2_6_2_d_general hY hX hXY hg h0 h1 hf

/-- **Lemma 2.6.2(e)** (Topkis, p. 51): for `n ≥ 3`, `a₁ > 0`, `a₂ > 0` and `a₃ < 0`, if
`g (∑ aᵢ xᵢ)` is supermodular on the increasing set `X` then `g` is affine on `Y`. The other
coefficients are arbitrary. -/
theorem lemma_2_6_2_e {n : ℕ} (hn : 3 ≤ n) {a : Fin n → ℝ} {g : ℝ → ℝ} {X : Set (Fin n → ℝ)}
    {Y : Set ℝ} (hY : Convex ℝ Y) (hX : IsUpperSet X)
    (hXY : Y = (fun x : Fin n → ℝ => ∑ i, a i * x i) '' X) (hg : ContinuousOn g (interior Y))
    (h0 : 0 < a ⟨0, by omega⟩) (h1 : 0 < a ⟨1, by omega⟩) (h2 : a ⟨2, by omega⟩ < 0)
    (hf : SupermodularOn (fun x => g (∑ i, a i * x i)) X) : IsAffineOn g Y :=
  isAffineOn_of_convexOn_concaveOn (lemma_2_6_2_c_general hY hX hXY hg (by simp) h0 h1 hf)
    (lemma_2_6_2_d_general hY hX hXY hg h0 h2 hf)

/-- The characterisation of p. 50 when the nonzero coefficients have one sign and at least two are
nonzero: `g (∑ aᵢ xᵢ)` is supermodular if and only if `g` is convex. -/
theorem claim_2_6_same_sign_iff {ι : Type*} [Fintype ι] {a : ι → ℝ} {g : ℝ → ℝ}
    {X : Set (ι → ℝ)} {Y : Set ℝ} (hY : Convex ℝ Y) (hXs : IsSublattice X) (hX : IsUpperSet X)
    (hXY : Y = (fun x : ι → ℝ => ∑ i, a i * x i) '' X) (hg : ContinuousOn g (interior Y))
    (ha : (∀ i, 0 ≤ a i) ∨ ∀ i, a i ≤ 0) {i j : ι} (hij : i ≠ j) (hi : a i ≠ 0) (hj : a j ≠ 0) :
    SupermodularOn (fun x => g (∑ i, a i * x i)) X ↔ ConvexOn ℝ Y g := by
  have hmem : ∀ x ∈ X, ∑ i, a i * x i ∈ Y := fun x hx => hXY ▸ Set.mem_image_of_mem _ hx
  rcases ha with ha | ha
  · exact ⟨lemma_2_6_2_c_general hY hX hXY hg hij (lt_of_le_of_ne (ha i) hi.symm)
      (lt_of_le_of_ne (ha j) hj.symm), lemma_2_6_2_a hXs hmem ha⟩
  · exact ⟨lemma_2_6_2_c_neg hY hX hXY hg hij (lt_of_le_of_ne (ha i) hi)
      (lt_of_le_of_ne (ha j) hj), lemma_2_6_2_a_nonpos hXs hmem ha⟩

/-- The characterisation of p. 50 when exactly two coefficients are nonzero and they have different
signs: `g (∑ aᵢ xᵢ)` is supermodular if and only if `g` is concave. -/
theorem claim_2_6_opposite_sign_iff {ι : Type*} [Fintype ι] {a : ι → ℝ} {g : ℝ → ℝ}
    {X : Set (ι → ℝ)} {Y : Set ℝ} (hY : Convex ℝ Y) (hX : IsUpperSet X)
    (hXY : Y = (fun x : ι → ℝ => ∑ i, a i * x i) '' X) (hg : ContinuousOn g (interior Y)) {i j : ι}
    (hi : 0 < a i) (hj : a j < 0) (h0 : ∀ k, k ≠ i → k ≠ j → a k = 0) :
    SupermodularOn (fun x => g (∑ i, a i * x i)) X ↔ ConcaveOn ℝ Y g :=
  ⟨lemma_2_6_2_d_general hY hX hXY hg hi hj, lemma_2_6_2_b_general
    (fun x hx => hXY ▸ Set.mem_image_of_mem _ hx) (fun e => by rw [e] at hi; linarith) hi.le hj.le
    h0⟩

/-- The necessary condition of p. 50: if `g (∑ aᵢ xᵢ)` is supermodular and `g` is not affine, then
all the nonzero coefficients have the same sign, or exactly two are nonzero and these have different
signs. -/
theorem claim_2_6_sign_necessary {ι : Type*} [Fintype ι] {a : ι → ℝ} {g : ℝ → ℝ}
    {X : Set (ι → ℝ)} {Y : Set ℝ} (hY : Convex ℝ Y) (hX : IsUpperSet X)
    (hXY : Y = (fun x : ι → ℝ => ∑ i, a i * x i) '' X) (hg : ContinuousOn g (interior Y))
    (hf : SupermodularOn (fun x => g (∑ i, a i * x i)) X) (hna : ¬ IsAffineOn g Y) :
    (∀ i, 0 ≤ a i) ∨ (∀ i, a i ≤ 0) ∨
      ∃ i j, 0 < a i ∧ a j < 0 ∧ ∀ k, k ≠ i → k ≠ j → a k = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨j, hj⟩, ⟨i, hi⟩, h⟩ := hcon
  obtain ⟨k, hki, hkj, hk⟩ := h i j hi hj
  refine hna (isAffineOn_of_convexOn_concaveOn ?_ (lemma_2_6_2_d_general hY hX hXY hg hi hj hf))
  rcases lt_or_gt_of_ne hk with hk | hk
  · exact lemma_2_6_2_c_neg hY hX hXY hg hkj hk hj hf
  · exact lemma_2_6_2_c_general hY hX hXY hg hki hk hi hf

/-! ### Additive functions and Example 2.6.4 -/

/-- `f` is **superadditive** on `S` (Topkis, p. 52). The book takes `S` to be closed under
addition. -/
def SuperadditiveOn {α : Type*} [Add α] (f : α → ℝ) (S : Set α) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → f x + f y ≤ f (x + y)

/-- `f` is **subadditive** on `S` when `-f` is superadditive (Topkis, p. 52). -/
def SubadditiveOn {α : Type*} [Add α] (f : α → ℝ) (S : Set α) : Prop :=
  SuperadditiveOn (fun x => -f x) S

/-- `f` is **additive** on `S` when it is superadditive and subadditive (Topkis, p. 52). -/
def AdditiveOn {α : Type*} [Add α] (f : α → ℝ) (S : Set α) : Prop :=
  SuperadditiveOn f S ∧ SubadditiveOn f S

/-- Subadditivity without the minus sign. -/
theorem subadditiveOn_iff {α : Type*} [Add α] {f : α → ℝ} {S : Set α} :
    SubadditiveOn f S ↔ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → f (x + y) ≤ f x + f y :=
  ⟨fun h x hx y hy => by have := h hx hy; linarith,
    fun h x hx y hy => by have := h hx hy; linarith⟩

/-- Additivity as an equation. -/
theorem additiveOn_iff {α : Type*} [Add α] {f : α → ℝ} {S : Set α} :
    AdditiveOn f S ↔ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → f (x + y) = f x + f y :=
  ⟨fun h _ hx _ hy => le_antisymm (subadditiveOn_iff.1 h.2 hx hy) (h.1 hx hy),
    fun h => ⟨fun _ hx _ hy => (h hx hy).ge,
      subadditiveOn_iff.2 fun _ hx _ hy => (h hx hy).le⟩⟩

/-- There is an additive function on the line that is continuous at no point (Topkis, p. 52, from
Hardy, Littlewood and Pólya). It is a projection of `ℝ`, as a vector space over the rational
numbers, onto the line spanned by `1`. -/
theorem exists_additive_nowhere_continuous :
    ∃ g : ℝ →+ ℝ, ∀ x, ¬ ContinuousAt g x := by
  obtain ⟨p, hp⟩ := (Submodule.span ℚ {(1 : ℝ)}).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  set g : ℝ →+ ℝ := ((Submodule.span ℚ {(1 : ℝ)}).subtype.comp p).toAddMonoidHom with hgdef
  have hg1 : g 1 = 1 := by
    have h1 : (1 : ℝ) ∈ Submodule.span ℚ {(1 : ℝ)} := Submodule.mem_span_singleton_self 1
    have := LinearMap.congr_fun hp ⟨1, h1⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.id_apply] at this
    change ((p 1 : Submodule.span ℚ {(1 : ℝ)}) : ℝ) = 1
    rw [this]
  have hgrat : ∀ x, ∃ q : ℚ, g x = q := by
    intro x
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.1 (p x).2
    exact ⟨q, by
      change ((p x : Submodule.span ℚ {(1 : ℝ)}) : ℝ) = q
      rw [← hq, Rat.smul_def, mul_one]⟩
  refine ⟨g, fun x hx => ?_⟩
  have h0 : ContinuousAt g 0 := by
    have h1 : ContinuousAt (fun y : ℝ => g (y + x)) 0 :=
      ContinuousAt.comp (f := fun y : ℝ => y + x) (g := g) (by simpa using hx) (by fun_prop)
    have h2 := h1.sub (continuousAt_const (y := g x))
    refine h2.congr (Filter.Eventually.of_forall fun y => ?_)
    simp
  have hc : Continuous g := continuous_of_continuousAt_zero g h0
  have h3 : g (Real.sqrt 2) = Real.sqrt 2 := by
    have := map_real_smul g hc (Real.sqrt 2) 1
    rwa [smul_eq_mul, mul_one, hg1, smul_eq_mul, mul_one] at this
  obtain ⟨q, hq⟩ := hgrat (Real.sqrt 2)
  exact irrational_sqrt_two ⟨q, by rw [← hq, h3]⟩

/-- An additive function of a linear form is a valuation (Topkis, p. 53). -/
theorem valuationOn_additive_comp {ι : Type*} [Fintype ι] (g : ℝ →+ ℝ) (a : ι → ℝ)
    (S : Set (ι → ℝ)) : ValuationOn (fun x => g (∑ i, a i * x i)) S := by
  rw [valuationOn_iff]
  intro x hx y hy
  rw [← map_add, ← map_add, valuationOn_iff.1 (valuationOn_linear a S) hx hy]

/-- A function on the line that is continuous at no point is not convex on a set with nonempty
interior. -/
theorem not_convexOn_of_nowhere_continuous {g : ℝ → ℝ} (h : ∀ x, ¬ ContinuousAt g x) {Y : Set ℝ}
    (hY : (interior Y).Nonempty) : ¬ ConvexOn ℝ Y g := by
  obtain ⟨y, hy⟩ := hY
  intro hc
  have := (hc.subset interior_subset hc.1.interior).continuousOn isOpen_interior
  exact h y (this.continuousAt (isOpen_interior.mem_nhds hy))

/-- A function on the line that is continuous at no point is not concave on a set with nonempty
interior. -/
theorem not_concaveOn_of_nowhere_continuous {g : ℝ → ℝ} (h : ∀ x, ¬ ContinuousAt g x) {Y : Set ℝ}
    (hY : (interior Y).Nonempty) : ¬ ConcaveOn ℝ Y g := fun hc =>
  not_convexOn_of_nowhere_continuous (g := -g)
    (fun x hx => h x (by simpa using hx.neg)) hY hc.neg

/-- **Example 2.6.4** (Topkis, pp. 52-53): there is an additive function `g` on the line that is
nowhere continuous. It is neither convex nor concave nor affine, but `g (∑ aᵢ xᵢ)` is a valuation on
`ℝⁿ` for all coefficients. So continuity cannot be dropped in parts (c), (d) and (e) of
Lemma 2.6.2. -/
theorem example_2_6_4 : ∃ g : ℝ → ℝ, AdditiveOn g Set.univ ∧ (∀ x, ¬ ContinuousAt g x) ∧
    ¬ ConvexOn ℝ Set.univ g ∧ ¬ ConcaveOn ℝ Set.univ g ∧ ¬ IsAffineOn g Set.univ ∧
    ∀ (n : ℕ) (a : Fin n → ℝ), ValuationOn (fun x : Fin n → ℝ => g (∑ i, a i * x i)) Set.univ := by
  obtain ⟨g, hg⟩ := exists_additive_nowhere_continuous
  refine ⟨g, additiveOn_iff.2 fun x _ y _ => map_add g x y, hg,
    not_convexOn_of_nowhere_continuous hg (by simp),
    not_concaveOn_of_nowhere_continuous hg (by simp), ?_, fun n a =>
      valuationOn_additive_comp g a _⟩
  rintro ⟨c, d, h⟩
  have : (g : ℝ → ℝ) = fun y => c * y + d := funext fun y => h y trivial
  exact hg 0 (by rw [this]; fun_prop)

end Topkis.SupermodularFunctions
