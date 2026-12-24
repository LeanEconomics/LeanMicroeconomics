/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CERationalDemand.StrongRationalization
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.List.TFAE

/-!
# Strictly concave strong rationalization

Chambers and Echenique, *Revealed Preference Theory*, Theorem 3.12, pp. 48-50.

The strict inequalities of statement (III) are first solved for an arbitrary finite matrix
(`strong_matrix_iff`). Instead of the theorem of the alternative of the book, the solution is
written down from a ranking `r` of the observations: `U = 2 - ε ^ r`, `λ = c ε ^ r` with `c` large
and `ε` small.

The perturbation is `strongPert v = ∑ (√(1 + vᵢ²) - 1)`, which is infinitely differentiable. The
book's example `∑ (|vᵢ| - ln (|vᵢ| + 1))` in the footnote on p. 49 is checked in
`claim_3_2_footnote_5`.
-/

namespace CE.RationalDemand

open CE.Foundations
open Relation (ReflTransGen)
open Filter Topology

/-! ### Strict inequalities for a matrix -/

/-- The solution of the strict inequalities, given a ranking `r`: `r k < r l` whenever `a l k ≤ 0`
and `l`, `k` are not in the relation `E` (which stands for equal bundles). -/
theorem strong_matrix_numbers {κ : Type*} [Finite κ] (a : κ → κ → ℝ) (E : κ → κ → Prop)
    (r : κ → ℕ) (hE : ∀ l k, E l k → a l k = 0 ∧ r k = r l)
    (hr : ∀ l k, ¬ E l k → a l k ≤ 0 → r k < r l) :
    ∃ U lam : κ → ℝ, (∀ k, 0 < U k) ∧ (∀ k, 0 < lam k) ∧
      (∀ k l, r k = r l → U k = U l ∧ lam k = lam l) ∧
      ∀ l k, U k ≤ U l + lam l * a l k ∧ (¬ E l k → U k < U l + lam l * a l k) := by
  obtain ⟨m, hm, hm0⟩ : ∃ m : ℝ, (∀ l k, 0 < a l k → m < a l k) ∧ 0 < m := by
    have h : ∀ᶠ m in 𝓝[>] (0 : ℝ), ∀ l k, 0 < a l k → m < a l k := by
      refine eventually_all.2 fun l => eventually_all.2 fun k => ?_
      by_cases h : 0 < a l k
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with m hm _ using hm
      · exact Eventually.of_forall fun _ h' => absurd h' h
    exact (h.and self_mem_nhdsWithin).exists
  obtain ⟨M, hM, hM0⟩ : ∃ M : ℝ, (∀ l k, -M < a l k) ∧ 0 < M := by
    have h : ∀ᶠ M in atTop, ∀ l k, -M < a l k := by
      refine eventually_all.2 fun l => eventually_all.2 fun k => ?_
      filter_upwards [eventually_gt_atTop (-a l k)] with M hM
      linarith
    exact (h.and (eventually_gt_atTop 0)).exists
  set c : ℝ := 2 / m with hc
  have hc0 : 0 < c := div_pos two_pos hm0
  have hcm : c * m = 2 := div_mul_cancel₀ _ hm0.ne'
  set e : ℝ := 1 / (2 + c * M) with he
  have hden : 0 < 2 + c * M := by positivity
  have he0 : 0 < e := one_div_pos.2 hden
  have he1 : e * (2 + c * M) = 1 := one_div_mul_cancel hden.ne'
  have hlt1 : e ≤ 1 := by nlinarith [mul_pos hc0 hM0]
  have hpos : ∀ n : ℕ, 0 < e ^ n := fun n => pow_pos he0 n
  have hle1 : ∀ n : ℕ, e ^ n ≤ 1 := fun n => pow_le_one₀ he0.le hlt1
  have hstrict : ∀ l k, ¬ E l k → 2 - e ^ r k < 2 - e ^ r l + c * e ^ r l * a l k := by
    intro l k hn
    by_cases hlt : r k < r l
    · have h1 : e ^ r l ≤ e ^ r k * e := by
        rw [← pow_succ]
        exact pow_le_pow_of_le_one he0.le hlt1 hlt
      have h2 : c * e ^ r l * (-M) ≤ c * e ^ r l * a l k :=
        mul_le_mul_of_nonneg_left (hM l k).le (mul_pos hc0 (hpos _)).le
      have h3 : e ^ r l * (1 + c * M) ≤ e ^ r k * e * (1 + c * M) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have h4 : e ^ r k * e * (1 + c * M) = e ^ r k - e ^ r k * e := by
        linear_combination e ^ r k * he1
      have h5 := mul_pos (hpos (r k)) he0
      nlinarith
    · have ha : 0 < a l k := by
        by_contra h
        exact hlt (hr l k hn (not_lt.1 h))
      have h1 : c * e ^ r l * m ≤ c * e ^ r l * a l k :=
        mul_le_mul_of_nonneg_left (hm l k ha).le (mul_pos hc0 (hpos _)).le
      have h2 : c * e ^ r l * m = 2 * e ^ r l := by linear_combination e ^ r l * hcm
      nlinarith [hpos (r l), hpos (r k)]
  refine ⟨fun k => 2 - e ^ r k, fun k => c * e ^ r k, fun k => by linarith [hle1 (r k)],
    fun k => mul_pos hc0 (hpos _), fun k l h => by simp only [h, and_self],
    fun l k => ⟨?_, hstrict l k⟩⟩
  by_cases h : E l k
  · obtain ⟨h1, h2⟩ := hE l k h
    simp only [h1, h2, mul_zero, add_zero, le_refl]
  · exact (hstrict l k h).le

/-- A real ranking of a finite set can be replaced by an integer one. -/
theorem strong_rank {κ : Type*} [Finite κ] (v : κ → ℝ) :
    ∃ r : κ → ℕ, (∀ k l, v k < v l → r k < r l) ∧ ∀ k l, v k = v l → r k = r l := by
  refine ⟨fun k => {j | v j < v k}.ncard, fun k l h => ?_, fun k l h => by simp only [h]⟩
  exact Set.ncard_lt_ncard ⟨fun j hj => lt_trans hj h, fun hs => lt_irrefl (v k) (hs h)⟩
    (Set.toFinite _)

/-- The inequalities of Theorem 3.12 (III) for an arbitrary finite matrix `a`. Here `E` stands for
"the two bundles are equal". The system is solvable iff the order pair
`⟨a l k ≤ 0, a l k ≤ 0 and not E l k⟩` is acyclic. -/
theorem strong_matrix_iff {κ : Type*} [Finite κ] (a : κ → κ → ℝ) (E : κ → κ → Prop)
    (hsymm : ∀ l k, E l k → E k l) (hE : ∀ l k, E l k → a l k = 0) :
    AcyclicPair (fun l k => a l k ≤ 0) (fun l k => a l k ≤ 0 ∧ ¬ E l k) ↔
      ∃ U lam : κ → ℝ, (∀ k, 0 < U k) ∧ (∀ k, 0 < lam k) ∧
        ∀ l k, U k ≤ U l + lam l * a l k ∧ (¬ E l k → U k < U l + lam l * a l k) := by
  have hop : IsOrderPair (fun l k => a l k ≤ 0) (fun l k => a l k ≤ 0 ∧ ¬ E l k) :=
    fun _ _ h => h.1
  rw [acyclicPair_iff_exists_utility hop]
  constructor
  · rintro ⟨v, h1, h2⟩
    obtain ⟨r, hr1, hr2⟩ := strong_rank v
    obtain ⟨U, lam, hU, hlam, -, h⟩ := strong_matrix_numbers a E r
      (fun l k h => ⟨hE l k h, hr2 _ _ (le_antisymm (h1 l k (hE l k h).le)
        (h1 k l (hE k l (hsymm l k h)).le))⟩)
      fun l k hn ha => hr1 _ _ (h2 l k ⟨ha, hn⟩)
    exact ⟨U, lam, hU, hlam, h⟩
  · rintro ⟨U, lam, -, hlam, h⟩
    refine ⟨U, fun l k ha => ?_, fun l k ha => ?_⟩
    · nlinarith [(h l k).1, mul_nonneg (hlam l).le (neg_nonneg.2 ha)]
    · nlinarith [(h l k).2 ha.2, mul_nonneg (hlam l).le (neg_nonneg.2 ha.1)]

/-! ### The perturbation -/

/-- The function `√(1 + t²)`. -/
noncomputable def strongCurve (t : ℝ) : ℝ := √(1 + t ^ 2)

theorem strongCurve_pos (t : ℝ) : 0 < strongCurve t := Real.sqrt_pos.2 (by positivity)

theorem strongCurve_sq (t : ℝ) : strongCurve t ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)

theorem strongCurve_abs_lt (t : ℝ) : |t| < strongCurve t :=
  abs_lt_of_sq_lt_sq (by rw [strongCurve_sq]; linarith) (strongCurve_pos t).le

/-- The curve lies strictly above its tangents. -/
theorem strongCurve_tangent {s t : ℝ} (h : t ≠ s) :
    strongCurve s + s / strongCurve s * (t - s) < strongCurve t := by
  have hs := strongCurve_pos s
  have ht := strongCurve_pos t
  have hkey : 1 + s * t < strongCurve s * strongCurve t := by
    refine lt_of_abs_lt (abs_lt_of_sq_lt_sq ?_ (mul_pos hs ht).le)
    rw [mul_pow, strongCurve_sq, strongCurve_sq]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.2 h)]
  have he : strongCurve s + s / strongCurve s * (t - s) = (1 + s * t) / strongCurve s := by
    field_simp
    rw [strongCurve_sq]
    ring
  rw [he, div_lt_iff₀ hs]
  linarith

theorem strongCurve_sub_le (s t : ℝ) : strongCurve t - strongCurve s ≤ |t - s| := by
  rcases eq_or_ne s t with rfl | h
  · simp
  have h1 := strongCurve_tangent h
  have h2 : |t / strongCurve t| ≤ 1 := by
    rw [abs_div, abs_of_pos (strongCurve_pos t)]
    exact (div_lt_one (strongCurve_pos t)).2 (strongCurve_abs_lt t) |>.le
  have h3 : t / strongCurve t * (t - s) ≤ |t - s| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) h2
  have h4 : t / strongCurve t * (s - t) = -(t / strongCurve t * (t - s)) := by ring
  linarith

variable {ι : Type*} [Fintype ι]

/-- The perturbation `∑ (√(1 + vᵢ²) - 1)`: strictly convex, zero only at `0`, with partial
derivatives between `-1` and `1`. -/
noncomputable def strongPert (v : ι → ℝ) : ℝ := ∑ i, (strongCurve (v i) - 1)

/-- The gradient of `strongPert`. -/
noncomputable def strongGrad (v : ι → ℝ) (i : ι) : ℝ := v i / strongCurve (v i)

theorem strongPert_zero : strongPert (0 : ι → ℝ) = 0 := by
  simp [strongPert, strongCurve]

omit [Fintype ι] in
theorem strongGrad_zero : strongGrad (0 : ι → ℝ) = 0 := by
  ext i
  simp [strongGrad]

omit [Fintype ι] in
theorem strongGrad_abs_lt (v : ι → ℝ) (i : ι) : |strongGrad v i| < 1 := by
  rw [strongGrad, abs_div, abs_of_pos (strongCurve_pos _)]
  exact (div_lt_one (strongCurve_pos _)).2 (strongCurve_abs_lt _)

theorem strongPert_tangent {v w : ι → ℝ} (h : w ≠ v) :
    strongPert v + strongGrad v ⬝ᵥ (w - v) < strongPert w := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  rw [strongPert, strongPert, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
  · rcases eq_or_ne (w i) (v i) with he | hne
    · simp [he]
    · have := strongCurve_tangent hne
      simp only [strongGrad, Pi.sub_apply]
      linarith
  · have := strongCurve_tangent hj
    simp only [strongGrad, Pi.sub_apply]
    linarith

theorem strongPert_pos {v : ι → ℝ} (h : v ≠ 0) : 0 < strongPert v := by
  simpa [strongPert_zero, strongGrad_zero] using strongPert_tangent h

theorem strongPert_nonneg (v : ι → ℝ) : 0 ≤ strongPert v := by
  rcases eq_or_ne v 0 with rfl | h
  · exact strongPert_zero.ge
  · exact (strongPert_pos h).le

/-- A function that lies strictly above a tangent plane at every point is strictly convex. -/
theorem strong_strictConvex_of_tangent {f : (ι → ℝ) → ℝ} {g : (ι → ℝ) → ι → ℝ}
    (h : ∀ v w, w ≠ v → f v + g v ⬝ᵥ (w - v) < f w) : StrictConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  obtain rfl : b = 1 - a := by linarith
  set w := a • x + (1 - a) • y with hw
  have h1 : x - w = (1 - a) • (x - y) := by rw [hw]; module
  have h2 : y - w = (-a) • (x - y) := by rw [hw]; module
  have hne := sub_ne_zero.2 hxy
  have hx := h w x fun he => (smul_ne_zero hb.ne' hne) (h1.symm.trans (sub_eq_zero.2 he))
  have hy := h w y fun he => (smul_ne_zero (neg_ne_zero.2 ha.ne') hne)
    (h2.symm.trans (sub_eq_zero.2 he))
  rw [h1, dotProduct_smul, smul_eq_mul] at hx
  rw [h2, dotProduct_smul, smul_eq_mul] at hy
  rw [smul_eq_mul, smul_eq_mul]
  nlinarith [mul_lt_mul_of_pos_left hx ha, mul_lt_mul_of_pos_left hy hb]

theorem strongPert_strictConvex : StrictConvexOn ℝ Set.univ (strongPert : (ι → ℝ) → ℝ) :=
  strong_strictConvex_of_tangent fun _ _ => strongPert_tangent

theorem strongPert_sub_le {v w : ι → ℝ} (h : v ≤ w) :
    strongPert w - strongPert v ≤ ∑ i, (w i - v i) := by
  rw [strongPert, strongPert, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have := strongCurve_sub_le (v i) (w i)
  rw [abs_of_nonneg (sub_nonneg.2 (h i))] at this
  linarith

theorem strongCurve_contDiff {n : WithTop ℕ∞} : ContDiff ℝ n strongCurve :=
  (contDiff_const.add (contDiff_id.pow 2)).sqrt fun t => by
    have := sq_nonneg t
    simp only [id]
    positivity

theorem strongPert_contDiff {n : WithTop ℕ∞} : ContDiff ℝ n (strongPert : (ι → ℝ) → ℝ) :=
  ContDiff.sum fun i _ => (strongCurve_contDiff.comp (contDiff_apply ℝ ℝ i)).sub contDiff_const

theorem strongPert_continuous : Continuous (strongPert : (ι → ℝ) → ℝ) :=
  (strongPert_contDiff (n := 0)).continuous

/-! ### The minimum of perturbed functions -/

/-- The construction in the proof of (III) ⟹ (IV), p. 49, for budget functions `G k` that need not
be linear. `G k` is concave, continuous and increases at least at the rate `m` in every good, and
`G k ≤ 0` describes the budget of observation `k`. -/
theorem strong_min_utility {κ : Type*} [Finite κ] [Nonempty κ] (x : κ → ι → ℝ)
    (G : κ → (ι → ℝ) → ℝ) (U lam : κ → ℝ) (hlam : ∀ k, 0 < lam k)
    (hconc : ∀ k, ConcaveOn ℝ Set.univ (G k)) (hcont : ∀ k, Continuous (G k)) {m : ℝ}
    (hm : 0 < m) (hmono : ∀ k y y', y ≤ y' → m * ∑ i, (y' i - y i) ≤ G k y' - G k y)
    (h0 : ∀ k, G k (x k) = 0) (hle : ∀ l k, U k ≤ U l + lam l * G l (x k))
    (hlt : ∀ l k, x k ≠ x l → U k < U l + lam l * G l (x k)) :
    ∃ u : (ι → ℝ) → ℝ, Continuous u ∧ StrictConcaveOn ℝ Set.univ u ∧ StrictMono u ∧
      (∀ k, u (x k) = U k) ∧ ∀ k y, G k y ≤ 0 → y ≠ x k → u y < u (x k) := by
  cases nonempty_fintype κ
  obtain ⟨e, ⟨he1, he2⟩, he0⟩ : ∃ e : ℝ, ((∀ l k, x k ≠ x l →
      U k < U l + lam l * G l (x k) - e * strongPert (x k - x l)) ∧ ∀ k, e < lam k * m) ∧
      0 < e := by
    have h1 : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ l k, x k ≠ x l →
        U k < U l + lam l * G l (x k) - e * strongPert (x k - x l) := by
      refine eventually_all.2 fun l => eventually_all.2 fun k => ?_
      by_cases h : x k = x l
      · exact Eventually.of_forall fun _ h' => absurd h h'
      · have hc : Continuous fun e : ℝ =>
            U l + lam l * G l (x k) - e * strongPert (x k - x l) := by fun_prop
        have h2 := (hc.tendsto 0).eventually (lt_mem_nhds (a := U k)
          (by simpa using hlt l k h))
        filter_upwards [mem_nhdsWithin_of_mem_nhds h2] with e he _ using he
    have h2 : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ k, e < lam k * m := eventually_all.2 fun k =>
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (mul_pos (hlam k) hm))
    exact ((h1.and h2).and self_mem_nhdsWithin).exists
  let f : κ → (ι → ℝ) → ℝ := fun k y => U k + lam k * G k y - e * strongPert (y - x k)
  have hfx : ∀ k, f k (x k) = U k := fun k => by simp [f, h0 k, strongPert_zero]
  have hfc : ∀ k, Continuous (f k) := fun k =>
    ((continuous_const.add (continuous_const.mul (hcont k))).sub
      (continuous_const.mul (strongPert_continuous.comp (continuous_id.sub continuous_const))))
  have hfs : ∀ k, StrictConcaveOn ℝ Set.univ (f k) := by
    intro k
    refine ⟨convex_univ, fun y _ z _ hyz a b ha hb hab => ?_⟩
    have h1 := (hconc k).2 (Set.mem_univ y) (Set.mem_univ z) ha.le hb.le hab
    have h2 := strongPert_strictConvex.2 (Set.mem_univ (y - x k)) (Set.mem_univ (z - x k))
      (fun h => hyz (sub_left_injective h)) ha hb hab
    have h3 : a • (y - x k) + b • (z - x k) = a • y + b • z - x k := by
      obtain rfl : b = 1 - a := by linarith
      module
    rw [h3] at h2
    simp only [smul_eq_mul] at h1 h2 ⊢
    have h4 := mul_le_mul_of_nonneg_left h1 (hlam k).le
    have h5 := mul_lt_mul_of_pos_left h2 he0
    obtain rfl : b = 1 - a := by linarith
    simp only [f]
    nlinarith
  have hfm : ∀ k, StrictMono (f k) := by
    intro k y z hyz
    obtain ⟨hle', i, hi⟩ := Pi.lt_def.1 hyz
    have hs : 0 < ∑ i, (z i - y i) := Finset.sum_pos' (fun j _ => sub_nonneg.2 (hle' j))
      ⟨i, Finset.mem_univ i, sub_pos.2 hi⟩
    have h1 := mul_le_mul_of_nonneg_left (hmono k y z hle') (hlam k).le
    have h2 := strongPert_sub_le (sub_le_sub_right hle' (x k))
    simp only [Pi.sub_apply, sub_sub_sub_cancel_right] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 he0.le
    have h4 := mul_lt_mul_of_pos_right (he2 k) hs
    simp only [f]
    nlinarith
  let u : (ι → ℝ) → ℝ := fun y => Finset.univ.inf' Finset.univ_nonempty fun k => f k y
  have hule : ∀ k y, u y ≤ f k y := fun k y => Finset.inf'_le _ (Finset.mem_univ k)
  have hex : ∀ y, ∃ k, u y = f k y := fun y =>
    let ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun k => f k y
    ⟨k, hk⟩
  have hux : ∀ k, u (x k) = U k := by
    refine fun k => le_antisymm ((hule k _).trans (hfx k).le) (Finset.le_inf' _ _ fun l _ => ?_)
    rcases eq_or_ne (x k) (x l) with h | h
    · have := hle l k
      simpa [f, h, strongPert_zero] using this
    · exact (he1 l k h).le
  refine ⟨u, Continuous.finset_inf'_apply _ fun k _ => hfc k, ⟨convex_univ, ?_⟩, ?_, hux, ?_⟩
  · intro y _ z _ hyz a b ha hb hab
    obtain ⟨k, hk⟩ := hex (a • y + b • z)
    rw [hk]
    refine lt_of_le_of_lt ?_ ((hfs k).2 (Set.mem_univ y) (Set.mem_univ z) hyz ha hb hab)
    exact add_le_add (mul_le_mul_of_nonneg_left (hule k y) ha.le)
      (mul_le_mul_of_nonneg_left (hule k z) hb.le)
  · intro y z hyz
    obtain ⟨k, hk⟩ := hex z
    rw [hk]
    exact (hule k y).trans_lt (hfm k hyz)
  · intro k y hy hne
    rw [hux]
    refine (hule k y).trans_lt ?_
    have h1 := mul_pos he0 (strongPert_pos (sub_ne_zero.2 hne))
    have h2 := mul_nonneg (hlam k).le (neg_nonneg.2 hy)
    simp only [f]
    linarith

/-! ### Theorem 3.12 -/

variable {κ : Type*} {X : Set (ι → ℝ)}

/-- SARP in terms of the observations: the pair on the index set with
`p l · (x k - x l) ≤ 0`, strict when the two bundles differ, is acyclic. -/
theorem strong_index_acyclic {D : Dataset κ X} (h : D.SARP) :
    AcyclicPair (fun l k => D.p l ⬝ᵥ (D.x k - D.x l) ≤ 0)
      (fun l k => D.p l ⬝ᵥ (D.x k - D.x l) ≤ 0 ∧ ¬ D.x k = D.x l) := by
  have hR : ∀ l k, D.p l ⬝ᵥ (D.x k - D.x l) ≤ 0 → D.Revealed (D.x l) (D.x k) := by
    intro l k hlk
    rw [dotProduct_sub, sub_nonpos] at hlk
    exact ⟨l, rfl, hlk⟩
  exact fun l k hlk ⟨h1, h2⟩ => h (D.x l) (D.x k) (ReflTransGen.lift D.x hR _ _ hlk)
    ⟨hR _ _ h1, fun he => h2 he.symm⟩

/-- (II) ⟹ (III) of Theorem 3.12. -/
theorem strong_afriat_numbers [Finite κ] {D : Dataset κ X} (h : D.SARP) :
    ∃ U lam : κ → ℝ, (∀ k, 0 < U k) ∧ (∀ k, 0 < lam k) ∧ ∀ l k,
      U k ≤ U l + lam l * (D.p l ⬝ᵥ (D.x k - D.x l)) ∧
        (D.x k ≠ D.x l → U k < U l + lam l * (D.p l ⬝ᵥ (D.x k - D.x l))) :=
  (strong_matrix_iff (fun l k => D.p l ⬝ᵥ (D.x k - D.x l)) (fun l k => D.x k = D.x l)
    (fun _ _ h => h.symm) fun l k h => by simp [h]).1 (strong_index_acyclic h)

/-- (III) ⟹ (IV) of Theorem 3.12, with a utility on all of `ℝⁿ`. No assumption on `X` is used. -/
theorem strong_utility_of_numbers [Finite κ] [Nonempty κ] (D : Dataset κ X) {U lam : κ → ℝ}
    (hlam : ∀ k, 0 < lam k) (hle : ∀ l k, U k ≤ U l + lam l * (D.p l ⬝ᵥ (D.x k - D.x l)))
    (hlt : ∀ l k, D.x k ≠ D.x l → U k < U l + lam l * (D.p l ⬝ᵥ (D.x k - D.x l))) :
    ∃ u : (ι → ℝ) → ℝ, Continuous u ∧ StrictConcaveOn ℝ Set.univ u ∧ StrictMono u ∧
      (∀ k, u (D.x k) = U k) ∧
      ∀ k y, D.p k ⬝ᵥ y ≤ D.p k ⬝ᵥ D.x k → y ≠ D.x k → u y < u (D.x k) := by
  obtain ⟨m, hm, hm0⟩ : ∃ m : ℝ, (∀ k i, m < D.p k i) ∧ 0 < m := by
    have h : ∀ᶠ m in 𝓝[>] (0 : ℝ), ∀ k i, m < D.p k i := eventually_all.2 fun k =>
      eventually_all.2 fun i => mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (D.price_pos k i))
    exact (h.and self_mem_nhdsWithin).exists
  have hconc : ∀ k, ConcaveOn ℝ Set.univ fun y => D.p k ⬝ᵥ (y - D.x k) := by
    refine fun k => ⟨convex_univ, fun y _ z _ a b _ _ hab => le_of_eq ?_⟩
    obtain rfl : b = 1 - a := by linarith
    simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  have hcont : ∀ k, Continuous fun y => D.p k ⬝ᵥ (y - D.x k) := fun k =>
    Continuous.dotProduct continuous_const (continuous_id.sub continuous_const)
  have hmono : ∀ k (y z : ι → ℝ), y ≤ z →
      m * ∑ i, (z i - y i) ≤ D.p k ⬝ᵥ (z - D.x k) - D.p k ⬝ᵥ (y - D.x k) := by
    intro k y z h
    rw [← dotProduct_sub, sub_sub_sub_cancel_right, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hm k i).le (sub_nonneg.2 (h i))
  obtain ⟨u, h1, h2, h3, h4, h5⟩ := strong_min_utility D.x
    (fun k y => D.p k ⬝ᵥ (y - D.x k)) U lam hlam hconc hcont hm0 hmono (fun k => by simp) hle hlt
  refine ⟨u, h1, h2, h3, h4, fun k y hy => h5 k y ?_⟩
  rwa [dotProduct_sub, sub_nonpos]

/-- Sharper form of (II) ⟹ (IV): the utility is defined, continuous, strictly concave and strictly
increasing on all of `ℝⁿ`, and each observed bundle is best among all bundles of `ℝⁿ` in its budget.
Neither convexity of `X` nor the consumption-space property is needed. -/
theorem theorem_3_12_whole_space [Finite κ] [Nonempty κ] (D : Dataset κ X) (h : D.SARP) :
    ∃ u : (ι → ℝ) → ℝ, Continuous u ∧ StrictConcaveOn ℝ Set.univ u ∧ StrictMono u ∧
      ∀ k y, D.p k ⬝ᵥ y ≤ D.p k ⬝ᵥ D.x k → y ≠ D.x k → u y < u (D.x k) := by
  obtain ⟨U, lam, -, hlam, hn⟩ := strong_afriat_numbers h
  obtain ⟨u, h1, h2, h3, -, h5⟩ := strong_utility_of_numbers D hlam (fun l k => (hn l k).1)
    fun l k => (hn l k).2
  exact ⟨u, h1, h2, h3, h5⟩

/-- **Theorem 3.12** (Chambers-Echenique, p. 48): for a convex consumption space with at least one
good and finitely many observations the following are equivalent: a locally nonsatiated strong
rationalization, SARP, the strict Afriat inequalities, and a continuous, strictly concave and
strictly monotonic strong rationalization. -/
theorem theorem_3_12 [Finite κ] [Nonempty κ] [Nonempty ι] (hX : IsConsumptionSpace X)
    (hconv : Convex ℝ X) (D : Dataset κ X) :
    [∃ R : X → X → Prop, IsPreference R ∧ LocallyNonsatiated R ∧ D.StronglyRationalizes R,
      D.SARP,
      ∃ U lam : κ → ℝ, (∀ k, 0 < U k) ∧ (∀ k, 0 < lam k) ∧ ∀ k l,
        U k ≤ U l + lam l * (D.p l ⬝ᵥ (D.x k - D.x l)) ∧
          (D.x k ≠ D.x l → U k < U l + lam l * (D.p l ⬝ᵥ (D.x k - D.x l))),
      ∃ u : (ι → ℝ) → ℝ, ContinuousOn u X ∧ StrictConcaveOn ℝ X u ∧ StrictMonoOn u X ∧
        D.UtilityStronglyRationalizes u].TFAE := by
  tfae_have 1 → 2 := fun ⟨R, hR, _, h⟩ => h.sarp hR
  tfae_have 2 → 3 := fun h =>
    let ⟨U, lam, hU, hlam, hn⟩ := strong_afriat_numbers h
    ⟨U, lam, hU, hlam, fun k l => hn l k⟩
  tfae_have 3 → 4 := fun ⟨U, lam, _, hlam, hn⟩ =>
    let ⟨u, h1, h2, h3, _, h5⟩ := strong_utility_of_numbers D hlam (fun l k => (hn k l).1)
      fun l k => (hn k l).2
    ⟨u, h1.continuousOn, h2.subset (Set.subset_univ X) hconv, h3.strictMonoOn X,
      fun k y _ => h5 k y⟩
  tfae_have 4 → 1 := by
    rintro ⟨u, -, -, hm, h⟩
    have hu := represents_self (fun y : X => u y)
    exact ⟨_, hu.isPreference, strong_locallyNonsatiated hX fun x y hxy =>
      hu.strict_iff.2 (hm y.2 x.2 hxy), h.preference⟩
  tfae_finish

/-! ### The function of the footnote -/

/-- The derivative of `|t| - log (|t| + 1)`. -/
theorem strong_footnote_deriv (t : ℝ) :
    HasDerivAt (fun t : ℝ => |t| - Real.log (|t| + 1)) (t / (|t| + 1)) t := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · have h1 : HasDerivAt (fun t : ℝ => |t|) (-1) t := hasDerivAt_abs_neg h
    have h2 := h1.sub ((h1.add_const 1).log (by positivity))
    convert h2 using 1
    rw [abs_of_neg h]
    have : -t + 1 ≠ 0 := by linarith
    field_simp
    ring
  · rw [zero_div]
    refine HasDerivAt.of_isLittleO ?_
    simp only [abs_zero, zero_add, Real.log_one, sub_zero, smul_zero]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun t : ℝ => t ^ 2) ?_ ?_
    · refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
      have h0 := abs_nonneg t
      have h1 := Real.log_le_sub_one_of_pos (show 0 < |t| + 1 by positivity)
      have h2 := Real.one_sub_inv_le_log_of_pos (show 0 < |t| + 1 by positivity)
      have h3 : |t| - (1 - (|t| + 1)⁻¹) ≤ |t| ^ 2 := by
        have h4 : |t| - (1 - (|t| + 1)⁻¹) = |t| ^ 2 / (|t| + 1) := by
          field_simp
          ring
        rw [h4]
        exact div_le_self (by positivity) (by linarith)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith), one_mul,
        abs_of_nonneg (sq_nonneg t), ← sq_abs t]
      linarith
    · simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℝ) one_lt_two
  · have h1 : HasDerivAt (fun t : ℝ => |t|) 1 t := hasDerivAt_abs_pos h
    have h2 := h1.sub ((h1.add_const 1).log (by positivity))
    convert h2 using 1
    rw [abs_of_pos h]
    have : t + 1 ≠ 0 := by linarith
    field_simp
    ring

theorem strong_footnote_deriv_mono : StrictMono fun t : ℝ => t / (|t| + 1) := by
  intro s t hst
  have hs := abs_nonneg s
  have ht := abs_nonneg t
  simp only
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  rcases le_total 0 s with h1 | h1
  · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans hst.le)]
    nlinarith
  · rcases le_total 0 t with h2 | h2
    · rw [abs_of_nonpos h1, abs_of_nonneg h2]
      nlinarith [mul_nonneg (neg_nonneg.2 h1) h2]
    · rw [abs_of_nonpos h1, abs_of_nonpos h2]
      nlinarith

/-- The function `h(x) = ∑ (|xᵢ| - ln (|xᵢ| + 1))` of the footnote on p. 49 has the properties the
proof asks for: it is strictly convex, differentiable, zero only at `0` and otherwise positive, and
its partial derivatives stay strictly between `-1` and `1`. -/
theorem claim_3_2_footnote_5 (h : (ι → ℝ) → ℝ)
    (hh : ∀ x, h x = ∑ i, (|x i| - Real.log (|x i| + 1))) :
    StrictConvexOn ℝ Set.univ h ∧ Differentiable ℝ h ∧ (∀ x, 0 ≤ h x) ∧ (∀ x, h x = 0 ↔ x = 0) ∧
      ∀ x v, fderiv ℝ h x v = (fun i => x i / (|x i| + 1)) ⬝ᵥ v ∧
        ∀ i, |x i / (|x i| + 1)| < 1 := by
  have h1 : StrictConvexOn ℝ Set.univ fun t : ℝ => |t| - Real.log (|t| + 1) := by
    refine StrictMono.strictConvexOn_univ_of_deriv ?_ ?_
    · exact continuous_iff_continuousAt.2 fun t => (strong_footnote_deriv t).continuousAt
    · rw [funext fun t => (strong_footnote_deriv t).deriv]
      exact strong_footnote_deriv_mono
  have h0 : ∀ t : ℝ, 0 ≤ |t| - Real.log (|t| + 1) := fun t => by
    have := Real.log_le_sub_one_of_pos (show 0 < |t| + 1 by positivity)
    linarith
  have h00 : ∀ t : ℝ, |t| - Real.log (|t| + 1) = 0 → t = 0 := by
    intro t ht
    by_contra hne
    have := Real.log_lt_sub_one_of_pos (show 0 < |t| + 1 by positivity)
      (by simpa using hne)
    linarith
  have hd : ∀ x, HasFDerivAt h (∑ i, (x i / (|x i| + 1)) •
      (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) x := by
    intro x
    rw [funext hh]
    refine HasFDerivAt.fun_sum fun i _ => ?_
    have h2 : HasFDerivAt (fun y : ι → ℝ => y i)
        (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ) x := hasFDerivAt_apply i x
    exact (strong_footnote_deriv (x i)).comp_hasFDerivAt x h2
  refine ⟨⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩, fun x => (hd x).differentiableAt,
    fun x => ?_, fun x => ⟨fun hx => ?_, fun hx => ?_⟩, fun x v => ⟨?_, fun i => ?_⟩⟩
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hxy
    rw [hh, hh, hh, smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
    · exact h1.convexOn.2 (Set.mem_univ (x i)) (Set.mem_univ (y i)) ha.le hb.le hab
    · exact h1.2 (Set.mem_univ (x j)) (Set.mem_univ (y j)) hj ha hb hab
  · rw [hh]
    exact Finset.sum_nonneg fun i _ => h0 _
  · rw [hh, Finset.sum_eq_zero_iff_of_nonneg fun i _ => h0 _] at hx
    exact funext fun i => h00 _ (hx i (Finset.mem_univ i))
  · simp [hh, hx]
  · rw [(hd x).fderiv]
    simp [dotProduct]
  · rw [abs_div, abs_of_pos (show 0 < |x i| + 1 by positivity), div_lt_one (by positivity)]
    linarith

end CE.RationalDemand
