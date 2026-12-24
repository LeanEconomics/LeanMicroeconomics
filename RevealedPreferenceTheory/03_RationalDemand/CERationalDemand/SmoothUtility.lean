/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.Supergradients
import CERationalDemand.SmoothMinimum

/-!
# Smooth strong rationalization

Chambers and Echenique, *Revealed Preference Theory*, §3.2.1, p. 50: Theorem 3.13 (Chiappori and
Rochet), which the book states without proof.

As printed the theorem asks that equal prices go with equal bundles and conversely. This is not
necessary: incomes may differ (`theorem_3_13_printed_false`), and at the boundary of the consumption
space different normalised prices are compatible with the same bundle
(`theorem_3_13_printed_false_boundary`). For bundles in the interior the condition is that equal
bundles go with proportional prices (`theorem_3_13`). With incomes normalised to one this is the
printed condition (`theorem_3_13_normalized`).

Smooth means infinitely differentiable. The utility constructed is smooth, strictly concave and
strictly increasing on all of `ℝⁿ`: a smoothed minimum of affine functions minus a multiple of
`strongPert`, with slopes chosen so that the gradient at each observed bundle is a multiple of the
observed prices.
-/

namespace CE.RationalDemand

open CE.Foundations
open Filter Topology
open scoped ContDiff

variable {κ ι : Type*} [Fintype ι] {X : Set (ι → ℝ)}

/-! ### Sufficiency -/

/-- The construction, for observations with different bundles. -/
theorem smooth_utility_of_numbers [Finite κ] [Nonempty κ] (D : Dataset κ X) {U lam : κ → ℝ}
    (hlam : ∀ k, 0 < lam k)
    (hlt : ∀ l k, k ≠ l → U k < U l + lam l * (D.p l ⬝ᵥ (D.x k - D.x l))) :
    ∃ u : (ι → ℝ) → ℝ, ContDiff ℝ ∞ u ∧ StrictConcaveOn ℝ Set.univ u ∧ StrictMono u ∧
      ∀ k y, D.p k ⬝ᵥ y ≤ D.p k ⬝ᵥ D.x k → y ≠ D.x k → u y < u (D.x k) := by
  let q : ℝ → κ → ι → ℝ := fun e l => lam l • D.p l + e • strongGrad (D.x l)
  obtain ⟨e, ⟨he1, he2⟩, he0⟩ : ∃ e : ℝ, ((∀ l k, k ≠ l →
      U k < U l + q e l ⬝ᵥ (D.x k - D.x l)) ∧ ∀ k i, 3 * e < lam k * D.p k i) ∧ 0 < e := by
    have h1 : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ l k, k ≠ l → U k < U l + q e l ⬝ᵥ (D.x k - D.x l) := by
      refine eventually_all.2 fun l => eventually_all.2 fun k => ?_
      by_cases h : k = l
      · exact Eventually.of_forall fun _ h' => absurd h h'
      · have he : ∀ e, U l + q e l ⬝ᵥ (D.x k - D.x l) = U l + lam l * (D.p l ⬝ᵥ (D.x k - D.x l)) +
            e * (strongGrad (D.x l) ⬝ᵥ (D.x k - D.x l)) := by
          intro e
          simp only [q, add_dotProduct, smul_dotProduct, smul_eq_mul]
          ring
        have hc : Continuous fun e : ℝ => U l + q e l ⬝ᵥ (D.x k - D.x l) := by
          simp only [he]
          fun_prop
        have h2 := (hc.tendsto 0).eventually (lt_mem_nhds (a := U k)
          (by simp only [he, zero_mul, add_zero]; exact hlt l k h))
        filter_upwards [mem_nhdsWithin_of_mem_nhds h2] with e he _ using he
    have h2 : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ k i, 3 * e < lam k * D.p k i := by
      refine eventually_all.2 fun k => eventually_all.2 fun i => ?_
      have hpos : 0 < lam k * D.p k i / 3 :=
        div_pos (mul_pos (hlam k) (D.price_pos k i)) (by norm_num)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hpos)] with e he
      have : e < lam k * D.p k i / 3 := he
      linarith
    exact ((h1.and h2).and self_mem_nhdsWithin).exists
  obtain ⟨R, hmin, hR⟩ : ∃ R : ℝ, (∀ k, ∀ y ∈ Metric.ball (D.x k) R, ∀ l,
      U k + q e k ⬝ᵥ (y - D.x k) ≤ U l + q e l ⬝ᵥ (y - D.x l)) ∧ 0 < R := by
    have h : ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ k, ∀ y ∈ Metric.ball (D.x k) R, ∀ l,
        U k + q e k ⬝ᵥ (y - D.x k) ≤ U l + q e l ⬝ᵥ (y - D.x l) := by
      refine eventually_all.2 fun k => ?_
      have h1 : ∀ᶠ y in 𝓝 (D.x k), ∀ l,
          U k + q e k ⬝ᵥ (y - D.x k) ≤ U l + q e l ⬝ᵥ (y - D.x l) := by
        refine eventually_all.2 fun l => ?_
        by_cases hkl : k = l
        · exact Eventually.of_forall fun y => by rw [hkl]
        · have hc : ∀ j, Continuous fun y => U j + q e j ⬝ᵥ (y - D.x j) := fun j =>
            continuous_const.add (Continuous.dotProduct continuous_const
              (continuous_id.sub continuous_const))
          have h2 := (hc k).continuousAt.eventually_lt (hc l).continuousAt (x₀ := D.x k)
            (by simpa using he1 l k hkl)
          exact h2.mono fun y hy => hy.le
      obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 h1
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with R hR y hy
      exact hb y (Metric.ball_subset_ball (le_of_lt hR) hy)
    exact (h.and self_mem_nhdsWithin).exists
  have hq : ∀ k i, 2 * e ≤ q e k i := by
    intro k i
    have h1 := (abs_lt.1 (strongGrad_abs_lt (D.x k) i)).1
    have h2 := mul_lt_mul_of_pos_left h1 he0
    have h3 := he2 k i
    simp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  obtain ⟨S, h1, h2, h3, h4, h5⟩ := smooth_min_affine D.x (q e) U hR hq hmin
  refine ⟨fun y => S y - e * strongPert y, h1.sub (contDiff_const.mul strongPert_contDiff),
    ⟨convex_univ, fun y _ z _ hyz a b ha hb hab => ?_⟩, fun y z hyz => ?_, fun k y hy hne => ?_⟩
  · have g1 := h2.2 (Set.mem_univ y) (Set.mem_univ z) ha.le hb.le hab
    have g2 := mul_lt_mul_of_pos_left
      (strongPert_strictConvex.2 (Set.mem_univ y) (Set.mem_univ z) hyz ha hb hab) he0
    simp only [smul_eq_mul] at g1 g2 ⊢
    linarith
  · obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 hyz
    have hs : 0 < ∑ i, (z i - y i) := Finset.sum_pos' (fun j _ => sub_nonneg.2 (hle j))
      ⟨i, Finset.mem_univ i, sub_pos.2 hi⟩
    have g1 := h5 y z hle
    have g2 := mul_le_mul_of_nonneg_left (strongPert_sub_le hle) he0.le
    have g3 := mul_pos he0 hs
    simp only
    linarith
  · have g1 := h3 k y
    have g2 := mul_lt_mul_of_pos_left (strongPert_tangent hne) he0
    have g3 : lam k * (D.p k ⬝ᵥ (y - D.x k)) ≤ 0 := by
      rw [dotProduct_sub]
      exact mul_nonpos_of_nonneg_of_nonpos (hlam k).le (sub_nonpos.2 hy)
    simp only [q, add_dotProduct, smul_dotProduct, smul_eq_mul] at g1
    simp only [h4 k]
    linarith

/-- The dataset of the observations `s b`, `b ∈ T`. -/
def smoothSub (D : Dataset κ X) {T : Type*} (s : T → κ) : Dataset T X where
  x b := D.x (s b)
  p b := D.p (s b)
  mem b := D.mem (s b)
  price_pos b := D.price_pos (s b)

theorem smoothSub_sarp {D : Dataset κ X} (h : D.SARP) {T : Type*} (s : T → κ) :
    (smoothSub D s).SARP :=
  h.of_extends ⟨fun _ _ ⟨k, hk, hy⟩ => ⟨s k, hk, hy⟩,
    fun _ _ ⟨⟨k, hk, hy⟩, hne⟩ => ⟨⟨s k, hk, hy⟩, hne⟩⟩

/-- Sufficiency in Theorem 3.13: a finite dataset that satisfies SARP, and in which equal bundles
are bought at proportional prices, is strongly rationalized by a function that is infinitely
differentiable, strictly concave and strictly increasing on all of `ℝⁿ`. Nothing is assumed about
`X` or the position of the bundles. -/
theorem theorem_3_13_sufficiency [Finite κ] [Nonempty κ] (D : Dataset κ X) (h : D.SARP)
    (hprop : ∀ k l, D.x k = D.x l → ∃ c : ℝ, 0 < c ∧ D.p k = c • D.p l) :
    ∃ u : (ι → ℝ) → ℝ, ContDiff ℝ ∞ u ∧ StrictConcaveOn ℝ Set.univ u ∧ StrictMono u ∧
      ∀ k y, D.p k ⬝ᵥ y ≤ D.p k ⬝ᵥ D.x k → y ≠ D.x k → u y < u (D.x k) := by
  let s : Set.range D.x → κ := fun b => b.2.choose
  have hs : ∀ b, D.x (s b) = b := fun b => b.2.choose_spec
  have : Finite (Set.range D.x) := Set.finite_range D.x
  have : Nonempty (Set.range D.x) := (Set.range_nonempty D.x).to_subtype
  obtain ⟨U, lam, -, hlam, hn⟩ := strong_afriat_numbers (smoothSub_sarp h s)
  obtain ⟨u, h1, h2, h3, h4⟩ := smooth_utility_of_numbers (smoothSub D s) hlam fun l k hkl =>
    (hn l k).2 fun he => hkl (Subtype.ext ((hs k).symm.trans (he.trans (hs l))))
  refine ⟨u, h1, h2, h3, fun k y hy hne => ?_⟩
  have hb := hs ⟨D.x k, k, rfl⟩
  have h5 := h4 ⟨D.x k, k, rfl⟩ y
  simp only [smoothSub] at h5
  obtain ⟨c, hc, he⟩ := hprop k _ hb.symm
  rw [hb] at h5
  refine h5 ?_ hne
  rw [he, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hy
  exact le_of_mul_le_mul_left hy hc

/-! ### Necessity -/

/-- If a concave, strictly increasing utility is differentiable at an interior bundle that is best
in its budget, then its gradient is strictly positive and proportional to the prices. -/
theorem smooth_gradient [DecidableEq ι] {u : (ι → ℝ) → ℝ} (hu : ConcaveOn ℝ X u)
    (hm : StrictMonoOn u X) {x p : ι → ℝ} (hx : x ∈ interior X) (hd : DifferentiableAt ℝ u x)
    (hbest : ∀ y ∈ X, p ⬝ᵥ y ≤ p ⬝ᵥ x → u y ≤ u x) :
    (∀ i, 0 < fderiv ℝ u x (Pi.single i 1)) ∧
      ∀ i j, fderiv ℝ u x (Pi.single i 1) * p j = fderiv ℝ u x (Pi.single j 1) * p i := by
  have hline : ∀ v : ι → ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), x + t • v ∈ X := by
    intro v
    have hc : Continuous fun t : ℝ => x + t • v := by fun_prop
    have h0 : X ∈ 𝓝 (x + (0 : ℝ) • v) := by simpa using mem_interior_iff_mem_nhds.1 hx
    exact (hc.tendsto 0).eventually h0
  constructor
  · intro i
    have hg : (fun i => fderiv ℝ u x (Pi.single i 1)) ∈ superdifferential X u x := by
      rw [claim_1_4_superdifferential_differentiable hu hx hd]
      rfl
    obtain ⟨t, ht, ht0⟩ : ∃ t : ℝ, x + t • Pi.single i (1 : ℝ) ∈ X ∧ 0 < t :=
      (((hline (Pi.single i 1)).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))).exists
    have hlt : x < x + t • Pi.single i (1 : ℝ) := by
      refine lt_add_of_pos_right x (Pi.lt_def.2 ⟨fun j => ?_, i, by simpa using ht0⟩)
      by_cases hj : j = i
      · subst hj
        simpa using ht0.le
      · simp [hj]
    have h1 := hm (interior_subset hx) ht hlt
    have h2 := hg _ ht
    rw [add_sub_cancel_left, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul] at h2
    exact pos_of_mul_pos_right (by linarith) ht0.le
  · intro i j
    set v : ι → ℝ := p j • Pi.single i 1 - p i • Pi.single j 1 with hv
    have hpv : p ⬝ᵥ v = 0 := by
      rw [hv, dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_single,
        dotProduct_single, smul_eq_mul, smul_eq_mul]
      ring
    have hder : HasDerivAt (fun t : ℝ => u (x + t • v)) (fderiv ℝ u x v) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have h2 : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • v) := by
        simpa using hd.hasFDerivAt
      exact h2.comp_hasDerivAt 0 h1
    have hmax : IsLocalMax (fun t : ℝ => u (x + t • v)) 0 := by
      filter_upwards [hline v] with t ht
      simp only [zero_smul, add_zero]
      refine hbest _ ht ?_
      rw [dotProduct_add, dotProduct_smul, hpv, smul_zero, add_zero]
    have h0 := hmax.hasDerivAt_eq_zero hder
    rw [hv, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h0
    linarith

/-- Necessity in Theorem 3.13: under a concave, strictly increasing utility that is differentiable
at the observed bundles, equal interior bundles are bought at proportional prices. Weak
rationalization suffices. -/
theorem theorem_3_13_necessity (D : Dataset κ X) {u : (ι → ℝ) → ℝ} (hu : ConcaveOn ℝ X u)
    (hm : StrictMonoOn u X) (hr : D.UtilityRationalizes u) {k l : κ} (hk : D.x k ∈ interior X)
    (hd : DifferentiableAt ℝ u (D.x k)) (hkl : D.x k = D.x l) :
    ∃ c : ℝ, 0 < c ∧ D.p k = c • D.p l := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨j⟩⟩
  · exact ⟨1, one_pos, Subsingleton.elim _ _⟩
  obtain ⟨hpos, h1⟩ := smooth_gradient hu hm hk hd (hr k)
  obtain ⟨-, h2⟩ := smooth_gradient hu hm hk hd (p := D.p l) (by rw [hkl]; exact hr l)
  refine ⟨D.p k j / D.p l j, div_pos (D.price_pos k j) (D.price_pos l j), funext fun i => ?_⟩
  have hl := D.price_pos l j
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hl.ne']
  refine mul_left_cancel₀ (hpos j).ne' ?_
  linear_combination (-D.p l j) * h1 i j + D.p k j * h2 i j

/-! ### Theorem 3.13 -/

/-- **Theorem 3.13** (Chiappori and Rochet; Chambers-Echenique, p. 50), corrected. Let `X` be convex
and let the observed bundles be interior points of `X`. A finite dataset is strongly rationalizable
by a smooth, strictly monotonic and strictly concave utility iff it satisfies SARP and equal bundles
are bought at proportional prices. -/
theorem theorem_3_13 [Finite κ] [Nonempty κ] (hX : Convex ℝ X) (D : Dataset κ X)
    (hint : ∀ k, D.x k ∈ interior X) :
    (∃ u : (ι → ℝ) → ℝ, ContDiff ℝ ∞ u ∧ StrictMonoOn u X ∧ StrictConcaveOn ℝ X u ∧
      D.UtilityStronglyRationalizes u) ↔
      D.SARP ∧ ∀ k l, D.x k = D.x l → ∃ c : ℝ, 0 < c ∧ D.p k = c • D.p l := by
  constructor
  · rintro ⟨u, h1, h2, h3, h4⟩
    refine ⟨h4.sarp, fun k l hkl => ?_⟩
    exact theorem_3_13_necessity D h3.concaveOn h2
      ((claim_3_2_strictQuasiconcave_strong D (strong_strictQuasiconcaveOn h3)).2 h4) (hint k)
      (h1.differentiable (by simp)).differentiableAt hkl
  · rintro ⟨h, hprop⟩
    obtain ⟨u, h1, h2, h3, h4⟩ := theorem_3_13_sufficiency D h hprop
    exact ⟨u, h1, h3.strictMonoOn X, h2.subset (Set.subset_univ X) hX, fun k y _ => h4 k y⟩

/-- Under SARP, equal prices and equal incomes give equal bundles. -/
theorem smooth_equal_bundles {D : Dataset κ X} (h : D.SARP) {k l : κ} (hp : D.p k = D.p l)
    (hm : D.p k ⬝ᵥ D.x k = D.p l ⬝ᵥ D.x l) : D.x k = D.x l := by
  by_contra hne
  refine h (D.x k) (D.x l) (Relation.ReflTransGen.single ⟨k, rfl, ?_⟩) ⟨⟨l, rfl, ?_⟩, Ne.symm hne⟩
  · rw [hm, hp]
  · rw [← hm, hp]

/-- **Theorem 3.13** (Chambers-Echenique, p. 50) with the printed condition (2), for incomes
normalised to one and interior bundles. -/
theorem theorem_3_13_normalized [Finite κ] [Nonempty κ] (hX : Convex ℝ X) (D : Dataset κ X)
    (hint : ∀ k, D.x k ∈ interior X) (hinc : ∀ k, D.p k ⬝ᵥ D.x k = 1) :
    (∃ u : (ι → ℝ) → ℝ, ContDiff ℝ ∞ u ∧ StrictMonoOn u X ∧ StrictConcaveOn ℝ X u ∧
      D.UtilityStronglyRationalizes u) ↔
      D.SARP ∧ ∀ k l, D.x k = D.x l ↔ D.p k = D.p l := by
  rw [theorem_3_13 hX D hint]
  refine and_congr_right fun h => ⟨fun hprop k l => ⟨fun hkl => ?_, fun hp => ?_⟩,
    fun h2 k l hkl => ⟨1, one_pos, by rw [one_smul]; exact (h2 k l).1 hkl⟩⟩
  · obtain ⟨c, -, hc⟩ := hprop k l hkl
    have h1 := hinc k
    rw [hc, hkl, smul_dotProduct, hinc l, smul_eq_mul, mul_one] at h1
    rw [hc, h1, one_smul]
  · exact smooth_equal_bundles h hp ((hinc k).trans (hinc l).symm)

/-- The "if" part of Theorem 3.13 holds as printed: neither normalised incomes nor interior bundles
are needed. -/
theorem theorem_3_13_if [Finite κ] [Nonempty κ] (hX : Convex ℝ X) (D : Dataset κ X) (h : D.SARP)
    (h2 : ∀ k l, D.x k = D.x l ↔ D.p k = D.p l) :
    ∃ u : (ι → ℝ) → ℝ, ContDiff ℝ ∞ u ∧ StrictMonoOn u X ∧ StrictConcaveOn ℝ X u ∧
      D.UtilityStronglyRationalizes u := by
  obtain ⟨u, h1, h2, h3, h4⟩ := theorem_3_13_sufficiency D h fun k l hkl =>
    ⟨1, one_pos, by rw [one_smul]; exact (h2 k l).1 hkl⟩
  exact ⟨u, h1, h3.strictMonoOn X, h2.subset (Set.subset_univ X) hX, fun k y _ => h4 k y⟩

/-! ### Counterexamples to the printed condition -/

/-- The utility `A · y - ∑ (√(1 + yᵢ²) - 1)`. -/
noncomputable def smoothExample (A y : ι → ℝ) : ℝ := A ⬝ᵥ y - strongPert y

theorem smoothExample_contDiff (A : ι → ℝ) : ContDiff ℝ ∞ (smoothExample A) :=
  (ContDiff.sum fun i _ => contDiff_const.mul (contDiff_apply ℝ ℝ i)).sub strongPert_contDiff

theorem smoothExample_strictConcave (A : ι → ℝ) :
    StrictConcaveOn ℝ Set.univ (smoothExample A) := by
  refine ⟨convex_univ, fun y _ z _ hyz a b ha hb hab => ?_⟩
  have h := strongPert_strictConvex.2 (Set.mem_univ y) (Set.mem_univ z) hyz ha hb hab
  simp only [smoothExample, dotProduct_add, dotProduct_smul, smul_eq_mul] at h ⊢
  linarith

theorem smoothExample_strictMono {A : ι → ℝ} (hA : ∀ i, 1 < A i) :
    StrictMono (smoothExample A) := by
  intro y z hyz
  obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 hyz
  have h1 := strongPert_sub_le hle
  have h2 : ∑ i, (z i - y i) < A ⬝ᵥ (z - y) :=
    Finset.sum_lt_sum (fun j _ => by
      have := mul_le_mul_of_nonneg_right (hA j).le (sub_nonneg.2 (hle j))
      simpa using this)
      ⟨i, Finset.mem_univ i, by
        have := mul_lt_mul_of_pos_right (hA i) (sub_pos.2 hi)
        simpa using this⟩
  rw [dotProduct_sub] at h2
  simp only [smoothExample]
  linarith

theorem smoothExample_tangent (A : ι → ℝ) {x y : ι → ℝ} (h : y ≠ x) :
    smoothExample A y < smoothExample A x + (A - strongGrad x) ⬝ᵥ (y - x) := by
  have h1 := strongPert_tangent h
  rw [sub_dotProduct, dotProduct_sub A]
  simp only [smoothExample]
  linarith

/-- Two observations at the prices `(1, 1)`: the bundles `(1, 1)` and `(2, 2)`. -/
def smoothIncomeData : Dataset (Fin 2) (Set.Ici (0 : Fin 2 → ℝ)) where
  x k := if k = 0 then ![1, 1] else ![2, 2]
  p _ := ![1, 1]
  mem k := by
    refine Set.mem_Ici.2 fun i => ?_
    fin_cases k <;> fin_cases i <;> norm_num
  price_pos k i := by fin_cases i <;> norm_num

/-- **Theorem 3.13 is false as printed**: the same prices can go with different bundles when incomes
differ. The bundles are interior points of `ℝ²₊`. -/
theorem theorem_3_13_printed_false :
    ∃ D : Dataset (Fin 2) (Set.Ici (0 : Fin 2 → ℝ)), (∀ k, D.x k ∈ interior (Set.Ici 0)) ∧
      (∃ u : (Fin 2 → ℝ) → ℝ, ContDiff ℝ ∞ u ∧ StrictMonoOn u (Set.Ici 0) ∧
        StrictConcaveOn ℝ (Set.Ici 0) u ∧ D.UtilityStronglyRationalizes u) ∧
      ¬ (D.SARP ∧ ∀ k l, D.x k = D.x l ↔ D.p k = D.p l) := by
  refine ⟨smoothIncomeData, fun k => ?_, ⟨smoothExample fun _ => 2, smoothExample_contDiff _,
    (smoothExample_strictMono fun _ => by norm_num).strictMonoOn _,
    (smoothExample_strictConcave _).subset (Set.subset_univ _) (convex_Ici 0), ?_⟩, ?_⟩
  · rw [mem_interior_iff_mem_nhds]
    refine Filter.mem_of_superset (set_pi_mem_nhds (s := fun _ : Fin 2 => Set.Ioi (0 : ℝ))
      Set.finite_univ fun i _ => Ioi_mem_nhds ?_) fun y hy => fun i => le_of_lt (hy i trivial)
    fin_cases k <;> fin_cases i <;> norm_num [smoothIncomeData]
  · intro k y _ hle hne
    refine (smoothExample_tangent _ hne).trans_le ?_
    have hc : ∀ c : ℝ, c < 1 → (y 0 - smoothIncomeData.x k 0) + (y 1 - smoothIncomeData.x k 1) ≤ 0 →
        (2 - c) * (y 0 - smoothIncomeData.x k 0) + (2 - c) * (y 1 - smoothIncomeData.x k 1) ≤ 0 :=
      fun c h1 h2 => by nlinarith
    have hsum : (y 0 - smoothIncomeData.x k 0) + (y 1 - smoothIncomeData.x k 1) ≤ 0 := by
      simp only [smoothIncomeData, dotProduct, Fin.sum_univ_two] at hle ⊢
      norm_num at hle
      linarith
    have h01 : smoothIncomeData.x k 0 = smoothIncomeData.x k 1 := by
      fin_cases k <;> norm_num [smoothIncomeData]
    have h1 := (abs_lt.1 (strongGrad_abs_lt (smoothIncomeData.x k) 1)).2
    have h2 := hc _ h1 hsum
    have h3 : strongGrad (smoothIncomeData.x k) 0 = strongGrad (smoothIncomeData.x k) 1 := by
      simp only [strongGrad, h01]
    simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply, h3]
    linarith
  · rintro ⟨-, h⟩
    have := congrFun ((h 0 1).2 rfl) 0
    norm_num [smoothIncomeData] at this

/-- Two observations of the bundle `(1, 0)`, at the prices `(1, 1)` and `(1, 2)`; both incomes are
one. -/
def smoothBoundaryData : Dataset (Fin 2) (Set.Ici (0 : Fin 2 → ℝ)) where
  x _ := ![1, 0]
  p k := if k = 0 then ![1, 1] else ![1, 2]
  mem _ := Set.mem_Ici.2 fun i => by fin_cases i <;> norm_num
  price_pos k i := by fin_cases k <;> fin_cases i <;> norm_num

/-- With incomes normalised to one the printed condition is still not necessary when bundles may lie
on the boundary of the consumption space. -/
theorem theorem_3_13_printed_false_boundary :
    ∃ D : Dataset (Fin 2) (Set.Ici (0 : Fin 2 → ℝ)), (∀ k, D.p k ⬝ᵥ D.x k = 1) ∧
      (∃ u : (Fin 2 → ℝ) → ℝ, ContDiff ℝ ∞ u ∧ StrictMonoOn u (Set.Ici 0) ∧
        StrictConcaveOn ℝ (Set.Ici 0) u ∧ D.UtilityStronglyRationalizes u) ∧
      ¬ (D.SARP ∧ ∀ k l, D.x k = D.x l ↔ D.p k = D.p l) := by
  refine ⟨smoothBoundaryData, fun k => ?_, ⟨smoothExample ![3, 2], smoothExample_contDiff _,
    (smoothExample_strictMono fun i => by fin_cases i <;> norm_num).strictMonoOn _,
    (smoothExample_strictConcave _).subset (Set.subset_univ _) (convex_Ici 0), ?_⟩, ?_⟩
  · fin_cases k <;> norm_num [smoothBoundaryData, dotProduct, Fin.sum_univ_two]
  · intro k y hy hle hne
    refine (smoothExample_tangent _ hne).trans_le ?_
    have h0 : 0 ≤ y 1 := hy 1
    have hsum : y 0 + y 1 ≤ 1 := by
      fin_cases k <;> norm_num [smoothBoundaryData, dotProduct, Fin.sum_univ_two] at hle <;>
        linarith
    have h1 := (abs_lt.1 (strongGrad_abs_lt (smoothBoundaryData.x k) 0)).2
    have h2 : strongGrad (smoothBoundaryData.x k) 1 = 0 := by
      simp [strongGrad, smoothBoundaryData]
    have h3 : smoothBoundaryData.x k 0 = 1 := by simp [smoothBoundaryData]
    have h4 : smoothBoundaryData.x k 1 = 0 := by simp [smoothBoundaryData]
    simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply, h2, h3, h4, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    nlinarith
  · rintro ⟨-, h⟩
    have := congrFun ((h 0 1).1 rfl) 1
    norm_num [smoothBoundaryData] at this

/-- The data of Figure 3.4(a): the bundle `(1, 1)` is bought at the prices `(1, 2)` and `(2, 1)`. -/
def smoothKinkData : Dataset (Fin 2) (Set.Ici (0 : Fin 2 → ℝ)) where
  x _ := ![1, 1]
  p k := if k = 0 then ![1, 2] else ![2, 1]
  mem _ := Set.mem_Ici.2 fun i => by fin_cases i <;> norm_num
  price_pos k i := by fin_cases k <;> fin_cases i <;> norm_num

/-- Figure 3.4(a), p. 50: the data are strongly rationalized by a strictly concave and strictly
increasing utility, but any concave and strictly increasing utility that rationalizes them has a
kink at the observed bundle. -/
theorem claim_3_2_1_kink :
    (∃ u : (Fin 2 → ℝ) → ℝ, Continuous u ∧ StrictConcaveOn ℝ Set.univ u ∧ StrictMono u ∧
      smoothKinkData.UtilityStronglyRationalizes u) ∧
    ∀ u : (Fin 2 → ℝ) → ℝ, ConcaveOn ℝ (Set.Ici 0) u → StrictMonoOn u (Set.Ici 0) →
      smoothKinkData.UtilityRationalizes u → ¬ DifferentiableAt ℝ u ![1, 1] := by
  constructor
  · have h : smoothKinkData.SARP := by
      rintro x y hxy ⟨⟨k, rfl, -⟩, hne⟩
      rcases Relation.ReflTransGen.cases_head hxy with rfl | ⟨c, ⟨j, rfl, -⟩, -⟩
      · exact hne rfl
      · exact hne rfl
    obtain ⟨u, h1, h2, h3, h4⟩ := theorem_3_12_whole_space smoothKinkData h
    exact ⟨u, h1, h2, h3, fun k y _ => h4 k y⟩
  · intro u hu hm hr hd
    have hint : smoothKinkData.x 0 ∈ interior (Set.Ici (0 : Fin 2 → ℝ)) := by
      rw [mem_interior_iff_mem_nhds]
      refine Filter.mem_of_superset (set_pi_mem_nhds (s := fun _ : Fin 2 => Set.Ioi (0 : ℝ))
        Set.finite_univ fun i _ => Ioi_mem_nhds ?_) fun y hy => fun i => le_of_lt (hy i trivial)
      fin_cases i <;> norm_num [smoothKinkData]
    obtain ⟨c, -, hc⟩ :=
      theorem_3_13_necessity smoothKinkData hu hm hr (k := 0) (l := 1) hint hd rfl
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    norm_num [smoothKinkData] at h0 h1
    linarith

/-- Two observations with different bundles, prices `(1, 2) / 4` and `(2, 1) / 4` and incomes one:
an instance of the hypotheses of Theorems 3.12 and 3.13. -/
noncomputable def smoothInstanceData : Dataset (Fin 2) (Set.Ici (0 : Fin 2 → ℝ)) where
  x k := if k = 0 then ![2, 1] else ![1, 2]
  p k := if k = 0 then ![1 / 4, 1 / 2] else ![1 / 2, 1 / 4]
  mem k := by
    refine Set.mem_Ici.2 fun i => ?_
    fin_cases k <;> fin_cases i <;> norm_num
  price_pos k i := by fin_cases k <;> fin_cases i <;> norm_num

/-- The assumptions of Theorems 3.12 and 3.13 hold together for data with two different bundles. -/
theorem smooth_instance :
    IsConsumptionSpace (Set.Ici (0 : Fin 2 → ℝ)) ∧ Convex ℝ (Set.Ici (0 : Fin 2 → ℝ)) ∧
      (∀ k, smoothInstanceData.x k ∈ interior (Set.Ici 0)) ∧
      (∀ k, smoothInstanceData.p k ⬝ᵥ smoothInstanceData.x k = 1) ∧
      smoothInstanceData.x 0 ≠ smoothInstanceData.x 1 ∧ smoothInstanceData.SARP ∧
      ∀ k l, smoothInstanceData.x k = smoothInstanceData.x l ↔
        smoothInstanceData.p k = smoothInstanceData.p l := by
  have hx : smoothInstanceData.x 0 ≠ smoothInstanceData.x 1 := fun h => by
    have := congrFun h 0
    norm_num [smoothInstanceData] at this
  have hp : smoothInstanceData.p 0 ≠ smoothInstanceData.p 1 := fun h => by
    have := congrFun h 0
    norm_num [smoothInstanceData] at this
  have hkl : ∀ k l, smoothInstanceData.p k ⬝ᵥ smoothInstanceData.x l ≤
      smoothInstanceData.p k ⬝ᵥ smoothInstanceData.x k → k = l := by
    intro k l h
    fin_cases k <;> fin_cases l <;>
      first | rfl | norm_num [smoothInstanceData, dotProduct, Fin.sum_univ_two] at h
  refine ⟨strong_orthant _, convex_Ici 0, fun k => ?_, fun k => ?_, hx, ?_, fun k l => ?_⟩
  · rw [mem_interior_iff_mem_nhds]
    refine Filter.mem_of_superset (set_pi_mem_nhds (s := fun _ : Fin 2 => Set.Ioi (0 : ℝ))
      Set.finite_univ fun i _ => Ioi_mem_nhds ?_) fun y hy => fun i => le_of_lt (hy i trivial)
    fin_cases k <;> fin_cases i <;> norm_num [smoothInstanceData]
  · fin_cases k <;> norm_num [smoothInstanceData, dotProduct, Fin.sum_univ_two]
  · rintro x y hxy ⟨⟨k, rfl, hk⟩, hne⟩
    rcases Relation.ReflTransGen.cases_head hxy with rfl | ⟨c, ⟨j, rfl, -⟩, -⟩
    · exact hne rfl
    · exact hne (by rw [hkl k j hk])
  · fin_cases k <;> fin_cases l <;> simp [hx, hp, hx.symm, hp.symm]

end CE.RationalDemand
