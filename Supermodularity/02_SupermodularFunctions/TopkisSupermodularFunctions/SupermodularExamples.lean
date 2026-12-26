/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TopkisSupermodularFunctions.GeneralizedComposition

/-!
# Examples of supermodular functions

Topkis, *Supermodularity and Complementarity*, Example 2.6.2, parts (c)-(h) (pp. 46-47), the remark
on continuity (p. 47), Example 2.6.3 (p. 50) and Example 2.6.5 (p. 58).

* Part (a) is `example_2_6_2_a` in `Algebra`; parts (b), (i) and the set function of (f) are in
  `SetFunctions`.
* In the Cobb-Douglas function of part (e) a zero exponent gives the factor `1`, also at `0`.
* A pair `(x, t)` of vectors is an element of `(ι → ℝ) × (ι → ℝ)`.
-/

namespace Topkis.SupermodularFunctions

/-! ### Functions of one coordinate, products and inner products -/

/-- A function of one coordinate that lies in a chain is a valuation on every subset of a
product. -/
theorem valuationOn_apply {ι : Type*} {X : ι → Type*} [∀ i, Lattice (X i)] {β : Type*}
    [LinearOrder β] (i : ι) (e : X i → β) (he : ∀ a b, e (a ⊔ b) = e a ⊔ e b ∧
      e (a ⊓ b) = e a ⊓ e b) (g : β → ℝ) (S : Set (∀ i, X i)) :
    ValuationOn (fun x => g (e (x i))) S := by
  rw [valuationOn_iff]
  intro x _ y _
  simp only [Pi.sup_apply, Pi.inf_apply, he]
  exact valuationOn_iff.1 (example_2_6_2_a g Set.univ) (Set.mem_univ _) (Set.mem_univ _)

/-- A real function of one real coordinate is a valuation on every subset of `ℝⁿ`. -/
theorem valuationOn_coord {ι : Type*} (i : ι) (g : ℝ → ℝ) (S : Set (ι → ℝ)) :
    ValuationOn (fun x => g (x i)) S :=
  valuationOn_apply i (fun a => a) (fun _ _ => ⟨rfl, rfl⟩) g S

/-- The scalar inequality behind the supermodularity of the product of two variables. -/
theorem mul_add_mul_le_sup_inf (a b c d : ℝ) :
    a * b + c * d ≤ (a ⊔ c) * (b ⊔ d) + (a ⊓ c) * (b ⊓ d) := by
  rcases le_total a c with h1 | h1 <;> rcases le_total b d with h2 | h2
  · rw [sup_eq_right.2 h1, sup_eq_right.2 h2, inf_eq_left.2 h1, inf_eq_left.2 h2]; linarith
  · rw [sup_eq_right.2 h1, sup_eq_left.2 h2, inf_eq_left.2 h1, inf_eq_right.2 h2]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  · rw [sup_eq_left.2 h1, sup_eq_right.2 h2, inf_eq_right.2 h1, inf_eq_left.2 h2]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  · rw [sup_eq_left.2 h1, sup_eq_left.2 h2, inf_eq_right.2 h1, inf_eq_right.2 h2]

/-- **Example 2.6.2(c)** (Topkis, p. 46): `x₁ x₂` is supermodular on `ℝ²`. -/
theorem example_2_6_2_c : SupermodularOn (fun x : Fin 2 → ℝ => x 0 * x 1) Set.univ :=
  fun x _ y _ => mul_add_mul_le_sup_inf (x 0) (x 1) (y 0) (y 1)

/-- **Example 2.6.2(c)** on `ℝ × ℝ`. -/
theorem example_2_6_2_c_prod : SupermodularOn (fun x : ℝ × ℝ => x.1 * x.2) Set.univ :=
  fun x _ y _ => mul_add_mul_le_sup_inf x.1 x.2 y.1 y.2

/-- **Example 2.6.2(d)** (Topkis, p. 46): the inner product `x · t` is supermodular in `(x, t)`. -/
theorem example_2_6_2_d {ι : Type*} [Fintype ι] :
    SupermodularOn (fun p : (ι → ℝ) × (ι → ℝ) => ∑ i, p.1 i * p.2 i) Set.univ :=
  supermodularOn_sum Finset.univ fun i _ p _ q _ =>
    mul_add_mul_le_sup_inf (p.1 i) (p.2 i) (q.1 i) (q.2 i)

/-- **Example 2.6.2(e)** (Topkis, p. 46): the Cobb-Douglas function `∏ xᵢ ^ αᵢ` with exponents
`αᵢ ≥ 0` is supermodular on the nonnegative orthant. -/
theorem example_2_6_2_e {ι : Type*} [Fintype ι] {α : ι → ℝ} (hα : ∀ i, 0 ≤ α i) :
    SupermodularOn (fun x : ι → ℝ => ∏ i, x i ^ α i) {x | 0 ≤ x} := by
  refine (corollary_2_6_3 (X := {x : ι → ℝ | 0 ≤ x}) (f := fun i x => x i ^ α i) ?_ Finset.univ
    (fun i _ x hx => Real.rpow_nonneg (hx i) _)
    (fun i _ x hx y _ hxy => Real.rpow_le_rpow (hx i) (Pi.le_def.1 hxy i) (hα i))
    fun i _ => (valuationOn_coord i (fun a => a ^ α i) _).1).2.2
  exact ⟨fun x hx y _ => (show (0 : ι → ℝ) ≤ x ⊔ y from le_sup_of_le_left hx),
    fun x hx y hy => (show (0 : ι → ℝ) ≤ x ⊓ y from le_inf hx hy)⟩

/-! ### Minima -/

/-- **Example 2.6.2(f)**, general form (Topkis, p. 46): the minimum of finitely many increasing
(all of them decreasing) functions `fᵢ` of the single coordinates is supermodular. The coordinates
may lie in any chains. -/
theorem example_2_6_2_f {ι : Type*} [Fintype ι] [Nonempty ι] {X : ι → Type*}
    [∀ i, LinearOrder (X i)] {f : ∀ i, X i → ℝ} (h : (∀ i, Monotone (f i)) ∨ ∀ i, Antitone (f i)) :
    SupermodularOn (fun x : ∀ i, X i => Finset.univ.inf' Finset.univ_nonempty fun i => f i (x i))
      Set.univ := by
  set F : (∀ i, X i) → ℝ := fun x => Finset.univ.inf' Finset.univ_nonempty fun i => f i (x i)
    with hF
  have hle : ∀ x i, F x ≤ f i (x i) := fun x i =>
    Finset.inf'_le (fun i => f i (x i)) (Finset.mem_univ i)
  rcases h with h | h
  · have hmono : Monotone F := fun x y hxy => Finset.le_inf' _ _ fun i _ =>
      (hle x i).trans (h i (hxy i))
    intro x _ y _
    have h1 : F x ⊓ F y ≤ F (x ⊓ y) := by
      refine Finset.le_inf' _ _ fun i _ => ?_
      rw [Pi.inf_apply, (h i).map_inf]
      exact inf_le_inf (hle x i) (hle y i)
    have h2 := sup_le (hmono (le_sup_left : x ≤ x ⊔ y)) (hmono (le_sup_right : y ≤ x ⊔ y))
    have h3 : F x ⊓ F y + F x ⊔ F y = F x + F y := min_add_max _ _
    linarith
  · have hanti : Antitone F := fun x y hxy => Finset.le_inf' _ _ fun i _ =>
      (hle y i).trans (h i (hxy i))
    intro x _ y _
    have h1 : F x ⊓ F y ≤ F (x ⊔ y) := by
      refine Finset.le_inf' _ _ fun i _ => ?_
      rw [Pi.sup_apply, (h i).map_sup]
      exact inf_le_inf (hle x i) (hle y i)
    have h2 := sup_le (hanti (inf_le_left : x ⊓ y ≤ x)) (hanti (inf_le_right : x ⊓ y ≤ y))
    have h3 : F x ⊓ F y + F x ⊔ F y = F x + F y := min_add_max _ _
    linarith

/-- **Example 2.6.2(f)** (Topkis, p. 46): the utility function for perfect complements,
`min {αᵢ xᵢ}` with all `αᵢ ≥ 0` (all `αᵢ ≤ 0`), is supermodular on `ℝⁿ`, for `n ≥ 1`. -/
theorem example_2_6_2_f_perfect_complements {ι : Type*} [Fintype ι] [Nonempty ι] {α : ι → ℝ}
    (h : (∀ i, 0 ≤ α i) ∨ ∀ i, α i ≤ 0) : SupermodularOn
      (fun x : ι → ℝ => Finset.univ.inf' Finset.univ_nonempty fun i => α i * x i) Set.univ :=
  example_2_6_2_f (f := fun i a => α i * a) (h.imp
    (fun h i _ _ hab => mul_le_mul_of_nonneg_left hab (h i))
    fun h i _ _ hab => mul_le_mul_of_nonpos_left hab (h i))

/-! ### Distances -/

/-- A concave function of the difference of two real variables satisfies the supermodular
inequality. -/
theorem concave_sub_le_sup_inf {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) (a b c d : ℝ) :
    φ (a - b) + φ (c - d) ≤ φ (a ⊔ c - b ⊔ d) + φ (a ⊓ c - b ⊓ d) := by
  have key : ∀ a b c d : ℝ, a ≤ c → d ≤ b → φ (a - b) + φ (c - d) ≤ φ (c - b) + φ (a - d) := by
    intro a b c d h1 h2
    have := convexOn_increment hφ.neg (p := a - b) (q := a - d) (d := c - a) trivial trivial
      (by linarith) (by linarith)
    rw [show a - b + (c - a) = c - b by ring, show a - d + (c - a) = c - d by ring] at this
    simp only [Pi.neg_apply] at this
    linarith
  rcases le_total a c with h1 | h1 <;> rcases le_total b d with h2 | h2
  · rw [sup_eq_right.2 h1, sup_eq_right.2 h2, inf_eq_left.2 h1, inf_eq_left.2 h2]; linarith
  · rw [sup_eq_right.2 h1, sup_eq_left.2 h2, inf_eq_left.2 h1, inf_eq_right.2 h2]
    exact key a b c d h1 h2
  · rw [sup_eq_left.2 h1, sup_eq_right.2 h2, inf_eq_right.2 h1, inf_eq_left.2 h2]
    linarith [key c d a b h1 h2]
  · rw [sup_eq_left.2 h1, sup_eq_left.2 h2, inf_eq_right.2 h1, inf_eq_right.2 h2]

/-- For concave `φᵢ`, the function `∑ φᵢ (xᵢ - zᵢ)` is supermodular in `(x, z)`. -/
theorem supermodularOn_sum_concave_sub {ι : Type*} [Fintype ι] {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, ConcaveOn ℝ Set.univ (φ i)) :
    SupermodularOn (fun p : (ι → ℝ) × (ι → ℝ) => ∑ i, φ i (p.1 i - p.2 i)) Set.univ :=
  supermodularOn_sum Finset.univ fun i _ p _ q _ =>
    concave_sub_le_sup_inf (hφ i) (p.1 i) (p.2 i) (q.1 i) (q.2 i)

/-- **Example 2.6.2(g)** (Topkis, p. 46): `-∑ |xᵢ - zᵢ|` is supermodular in `(x, z)`. -/
theorem example_2_6_2_g {ι : Type*} [Fintype ι] :
    SupermodularOn (fun p : (ι → ℝ) × (ι → ℝ) => -∑ i, |p.1 i - p.2 i|) Set.univ := by
  have h : ConcaveOn ℝ Set.univ fun a : ℝ => -|a| := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
    have := abs_add_le (a * x) (b * y)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at this
    simp only [smul_eq_mul]
    linarith
  simpa using supermodularOn_sum_concave_sub (φ := fun _ : ι => fun a => -|a|) fun _ => h

/-- **Example 2.6.2(h)** (Topkis, p. 46): `-|x - z|² = -∑ (xᵢ - zᵢ)²` is supermodular in
`(x, z)`. -/
theorem example_2_6_2_h {ι : Type*} [Fintype ι] :
    SupermodularOn (fun p : (ι → ℝ) × (ι → ℝ) => -∑ i, (p.1 i - p.2 i) ^ 2) Set.univ := by
  have h : ConcaveOn ℝ Set.univ fun a : ℝ => -a ^ 2 := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have e : a = 1 - b := by linarith
    subst e
    simp only [smul_eq_mul]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  simpa using supermodularOn_sum_concave_sub (φ := fun _ : ι => fun a => -a ^ 2) fun _ => h

/-- **Example 2.6.2(h)**, the remark in parentheses (Topkis, p. 46): for `n ≥ 2` the negative of the
Euclidean distance, `-(∑ (xᵢ - zᵢ)²)^(1/2)`, is not supermodular in `(x, z)`. -/
theorem example_2_6_2_h_distance {n : ℕ} (hn : 2 ≤ n) : ¬ SupermodularOn
    (fun p : (Fin n → ℝ) × (Fin n → ℝ) => -Real.sqrt (∑ i, (p.1 i - p.2 i) ^ 2)) Set.univ := by
  intro h
  set i : Fin n := ⟨0, by omega⟩
  set j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  -- compare the points `uⁱ` and `-uʲ`, with `z = 0`; one of the four distances is `0`
  have hs : ∀ (k : Fin n) (c : ℝ),
      ∑ l, ((Pi.single k c : Fin n → ℝ) l - (0 : Fin n → ℝ) l) ^ 2 = c ^ 2 := by
    intro k c
    rw [Finset.sum_eq_single k (fun l _ hl => by simp [hl]) (by simp)]
    simp
  have h1 := h (Set.mem_univ ((Pi.single i 1 + Pi.single j (-1) : Fin n → ℝ), (0 : Fin n → ℝ)))
    (Set.mem_univ ((0 : Fin n → ℝ), (0 : Fin n → ℝ)))
  have e1 : (Pi.single i 1 + Pi.single j (-1) : Fin n → ℝ) ⊔ 0 = Pi.single i 1 := by
    funext k
    by_cases hki : k = i
    · subst hki; simp [hij]
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
      · simp [hki, hkj]
  have e2 : (Pi.single i 1 + Pi.single j (-1) : Fin n → ℝ) ⊓ 0 = Pi.single j (-1) := by
    funext k
    by_cases hki : k = i
    · subst hki; simp [hij]
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
      · simp [hki, hkj]
  have e3 : ∑ l, ((Pi.single i 1 + Pi.single j (-1) : Fin n → ℝ) l - (0 : Fin n → ℝ) l) ^ 2 =
      2 := by
    rw [← Finset.sum_subset (Finset.subset_univ {i, j}) (fun l _ hl => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      simp [hl.1, hl.2]), Finset.sum_pair hij]
    simp [hij, hij.symm]
    norm_num
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, e1, e2, e3, hs, sup_idem, inf_idem] at h1
  have e4 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  simp at h1
  linarith

/-- Supermodular functions on `ℝⁿ` need not have any regularity (Topkis, p. 47, text): for `n ≥ 1`
there is one that is continuous at no point. -/
theorem claim_2_6_no_regularity {n : ℕ} (hn : 1 ≤ n) :
    ∃ f : (Fin n → ℝ) → ℝ, SupermodularOn f Set.univ ∧ ∀ x, ¬ ContinuousAt f x := by
  obtain ⟨g, hg⟩ := exists_additive_nowhere_continuous
  set i : Fin n := ⟨0, by omega⟩
  refine ⟨fun x => g (x i), (valuationOn_coord i g _).1, fun x hx => hg (x i) ?_⟩
  have h1 : ContinuousAt (fun a : ℝ => Function.update x i a) (x i) := by fun_prop
  have h2 : ContinuousAt (fun a : ℝ => g (Function.update x i a i)) (x i) :=
    ContinuousAt.comp (f := fun a : ℝ => Function.update x i a)
      (g := fun x : Fin n → ℝ => g (x i))
      (by rw [Function.update_eq_self]; exact hx) h1
  simpa using h2

/-! ### Example 2.6.3 -/

/-- **Example 2.6.3** (Topkis, p. 50): if the consumer's utility `f` is supermodular on the
sublattice `X` of `ℝⁿ`, then with `t = -p` the net value `f x + t · x` is supermodular in `(x, t)`
on `X × ℝⁿ`. -/
theorem example_2_6_3 {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hf : SupermodularOn f X) : SupermodularOn
      (fun p : (ι → ℝ) × (ι → ℝ) => f p.1 + ∑ i, p.2 i * p.1 i) (X ×ˢ Set.univ) := by
  refine lemma_2_6_1_b (fun p hp q hq => hf hp.1 hq.1) ?_
  have := (example_2_6_2_d (ι := ι)).mono (Set.subset_univ (X ×ˢ Set.univ))
  simpa only [mul_comm] using this

/-- The remaining claims of **Example 2.6.3** (Topkis, p. 50): the products are complementary, and
at each price vector `p` the net value `f x - p · x` is supermodular in `x`. -/
theorem example_2_6_3_net_value {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    {X : Set (ι → ℝ)} (hf : SupermodularOn f X) (p : ι → ℝ) :
    IncreasingDiffPiOn f X ∧ SupermodularOn (fun x => f x - ∑ i, p i * x i) X :=
  ⟨theorem_2_6_1 hf, hf.sub (valuationOn_linear p X).2⟩

/-! ### Example 2.6.5 -/

/-- **Example 2.6.5** (Topkis, p. 58): on `X = [1, ∞) × [1, ∞)` the function `f x = x₁ + x₂` is
strictly increasing and supermodular, and `log` is strictly increasing on the positive numbers, but
`h x = log (x₁ + x₂)` is not supermodular on `X`. Indeed it is strictly submodular. -/
theorem example_2_6_5 : StrictMono (fun x : ℝ × ℝ => x.1 + x.2) ∧
    SupermodularOn (fun x : ℝ × ℝ => x.1 + x.2) (Set.Ici 1 ×ˢ Set.Ici 1) ∧
    StrictMonoOn Real.log (Set.Ioi 0) ∧
    StrictSubmodularOn (fun x : ℝ × ℝ => Real.log (x.1 + x.2)) (Set.Ici 1 ×ˢ Set.Ici 1) ∧
    ¬ SupermodularOn (fun x : ℝ × ℝ => Real.log (x.1 + x.2)) (Set.Ici 1 ×ˢ Set.Ici 1) := by
  have hstrict : StrictSubmodularOn (fun x : ℝ × ℝ => Real.log (x.1 + x.2))
      (Set.Ici 1 ×ˢ Set.Ici 1) := by
    refine (corollary_2_6_1_prod_strictSubmodular (f := fun a b => Real.log (a + b))).2 ?_
    rw [strictDecreasingDiffOn_iff]
    rintro x y s t hxy hst ⟨hx, hs⟩ ⟨hy, _⟩ ⟨_, ht⟩ _
    simp only [Set.mem_Ici] at hx hs hy ht
    have h1 : Real.log ((y + t) * (x + s)) < Real.log ((x + t) * (y + s)) :=
      Real.log_lt_log (by positivity) (by nlinarith [mul_pos (sub_pos.2 hxy) (sub_pos.2 hst)])
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at h1
    linarith
  refine ⟨fun x y hxy => ?_, fun x _ y _ => ?_, Real.strictMonoOn_log, hstrict, fun h => ?_⟩
  · rcases Prod.lt_iff.1 hxy with h | h
    · exact add_lt_add_of_lt_of_le h.1 h.2
    · exact add_lt_add_of_le_of_lt h.1 h.2
  · have h1 : x.1 ⊔ y.1 + x.1 ⊓ y.1 = x.1 + y.1 := max_add_min _ _
    have h2 : x.2 ⊔ y.2 + x.2 ⊓ y.2 = x.2 + y.2 := max_add_min _ _
    simp only [Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf]
    linarith
  · have a1 : ((2 : ℝ), (1 : ℝ)) ∈ Set.Ici (1 : ℝ) ×ˢ Set.Ici (1 : ℝ) := by
      constructor <;> norm_num
    have a2 : ((1 : ℝ), (2 : ℝ)) ∈ Set.Ici (1 : ℝ) ×ˢ Set.Ici (1 : ℝ) := by
      constructor <;> norm_num
    have h1 := h a1 a2
    have h2 := strictSubmodularOn_iff.1 hstrict a1 a2 (by simp) (by simp)
    linarith

/-- The derivative used in **Example 2.6.5** (Topkis, p. 58):
`∂² log (x₁ + x₂) / ∂x₁ ∂x₂ = -1 / (x₁ + x₂)²`, which is negative. -/
theorem example_2_6_5_deriv {x₁ x₂ : ℝ} (h₁ : 1 ≤ x₁) (h₂ : 1 ≤ x₂) :
    deriv (fun b => deriv (fun a => Real.log (a + b)) x₁) x₂ = -1 / (x₁ + x₂) ^ 2 ∧
      -1 / (x₁ + x₂) ^ 2 < 0 := by
  have hpos : 0 < x₁ + x₂ := by linarith
  refine ⟨?_, div_neg_of_neg_of_pos (by norm_num) (by positivity)⟩
  have h1 : ∀ᶠ b in nhds x₂, deriv (fun a => Real.log (a + b)) x₁ = (x₁ + b)⁻¹ := by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < x₂ by linarith)] with b hb
    have h := ((hasDerivAt_id x₁).add_const b).log (by simp only [id]; linarith)
    simpa using h.deriv
  rw [Filter.EventuallyEq.deriv_eq h1]
  have h : HasDerivAt (fun b => (x₁ + b)⁻¹) (-1 / (x₁ + x₂) ^ 2) x₂ :=
    ((hasDerivAt_id x₂).const_add x₁).inv (by simp only [id]; exact hpos.ne')
  exact h.deriv

end Topkis.SupermodularFunctions
