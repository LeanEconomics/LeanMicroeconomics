/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersScreening.MonotoneCompactness
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Extreme points of the set of increasing allocations

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 2.2 (pp. 16-17).

* `definition_2_4`: the book's definition of an extreme point agrees with Mathlib's
  `Set.extremePoints`; `claim_2_2_triangle`, `claim_2_2_circle`: the two examples of p. 16.
* `proposition_2_4`: the extreme point theorem, from the Krein-Milman lemma applied to the set of
  maximisers; `proposition_2_4_general` for locally convex spaces.
* `lemma_2_7`: the extreme points of `M` in `L¹` are the classes of increasing functions with values
  in `{0, 1}` almost everywhere; `lemma_2_7_general` for every finite measure.

Departure: Lemma 2.7 is printed for functions, with "almost all" in the characterisation. For
functions, as opposed to classes, that is false (`lemma_2_7_printed_false`): the extreme points of
the set of increasing functions are those with values in `{0, 1}` everywhere
(`lemma_2_7_functions`).
-/

namespace Borgers.Screening

open MeasureTheory

/-! ### Extreme points -/

/-- **Definition 2.4** (Börgers, p. 16) agrees with Mathlib's: `x` is an extreme point of the
convex set `C` iff `x ∈ C` and for every `y ≠ 0` one of `x + y` and `x - y` is not in `C`. -/
theorem definition_2_4 {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E} (hC : Convex ℝ C)
    (x : E) : x ∈ C.extremePoints ℝ ↔ x ∈ C ∧ ∀ y : E, y ≠ 0 → x + y ∉ C ∨ x - y ∉ C := by
  rw [mem_extremePoints]
  refine and_congr_right fun hx => ⟨fun h y hy => ?_, fun h x₁ h₁ x₂ h₂ hs => ?_⟩
  · by_contra hc
    push Not at hc
    have hs : x ∈ openSegment ℝ (x + y) (x - y) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
    exact hy (by simpa using (h _ hc.1 _ hc.2 hs).1)
  · obtain ⟨a, b, ha, hb, hab, rfl⟩ := hs
    by_cases he : x₁ = x₂
    · rw [he, ← add_smul, hab, one_smul]
      exact ⟨rfl, rfl⟩
    · exfalso
      have hm : 0 < min a b := lt_min ha hb
      have hy : min a b • (x₁ - x₂) ≠ 0 := smul_ne_zero hm.ne' (sub_ne_zero.2 he)
      have e1 : a • x₁ + b • x₂ + min a b • (x₁ - x₂) =
          (a + min a b) • x₁ + (b - min a b) • x₂ := by module
      have e2 : a • x₁ + b • x₂ - min a b • (x₁ - x₂) =
          (a - min a b) • x₁ + (b + min a b) • x₂ := by module
      rcases h _ hy with h3 | h3
      · refine h3 ?_
        rw [e1]
        exact hC h₁ h₂ (by linarith) (sub_nonneg.2 (min_le_right _ _)) (by linarith)
      · refine h3 ?_
        rw [e2]
        exact hC h₁ h₂ (sub_nonneg.2 (min_le_left _ _)) (by linarith) (by linarith)

/-- Börgers, p. 16: the corners of a triangle are its extreme points. -/
theorem claim_2_2_triangle {p : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hp : AffineIndependent ℝ p) :
    (convexHull ℝ (Set.range p)).extremePoints ℝ = Set.range p := by
  refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨i, rfl⟩
  have hfin : (Set.range p).Finite := Set.finite_range p
  have hc : p i ∉ convexHull ℝ (Set.range p \ {p i}) := by
    refine fun h => hp.notMem_affineSpan_sdiff i Set.univ (affineSpan_mono ℝ ?_
      (convexHull_subset_affineSpan _ h))
    rintro _ ⟨⟨j, rfl⟩, hj⟩
    exact ⟨j, ⟨Set.mem_univ _, fun h => hj (by rw [h]; rfl)⟩, rfl⟩
  by_contra hne
  refine hc ?_
  have h1 : p i ∈ closure (convexHull ℝ ((convexHull ℝ (Set.range p)).extremePoints ℝ)) := by
    rw [closure_convexHull_extremePoints (hfin.isCompact_convexHull (𝕜 := ℝ))
      (convex_convexHull ℝ _)]
    exact subset_convexHull ℝ _ ⟨i, rfl⟩
  refine closure_minimal (convexHull_mono fun x hx => ?_)
    ((hfin.sdiff (t := {p i})).isClosed_convexHull (𝕜 := ℝ)) h1
  exact ⟨extremePoints_convexHull_subset hx, fun h => hne (h ▸ hx)⟩

/-- Börgers, p. 16: the extreme points of a disc are the points of its circumference. -/
theorem claim_2_2_circle (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    (Metric.closedBall x r).extremePoints ℝ = Metric.sphere x r :=
  StrictConvexSpace.extremePoints_closedBall_eq_sphere

/-- **Proposition 2.4 (Extreme Point Theorem)** (Börgers, p. 16) in a locally convex space: a
nonempty compact set has extreme points, and a continuous linear function on it attains its maximum
at one of them. -/
theorem proposition_2_4_general {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {X : Set E} (hX : IsCompact X) (hne : X.Nonempty) (f : E →L[ℝ] ℝ) :
    ∃ e ∈ X.extremePoints ℝ, ∀ x ∈ X, f x ≤ f e := by
  have hF : IsExposed ℝ X (f.toExposed X) := ContinuousLinearMap.toExposed.isExposed
  have hFne : (f.toExposed X).Nonempty := by
    obtain ⟨x, hx, hmax⟩ := hX.exists_isMaxOn hne f.continuous.continuousOn
    exact ⟨x, hx, fun y hy => hmax hy⟩
  obtain ⟨e, he⟩ := (hF.isCompact hX).extremePoints_nonempty hFne
  exact ⟨e, hF.isExtreme.extremePoints_subset_extremePoints he, he.1.2⟩

/-- **Proposition 2.4 (Extreme Point Theorem)** (Börgers, p. 16). Let `X` be a nonempty compact
convex subset of a normed space and `f` a continuous linear function. The set of extreme points of
`X` is nonempty, and some extreme point maximises `f` over `X`. (Convexity is not needed. The book
leaves `X ≠ ∅` implicit.) -/
theorem proposition_2_4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E}
    (hX : IsCompact X) (_hconv : Convex ℝ X) (hne : X.Nonempty) (f : E →L[ℝ] ℝ) :
    (X.extremePoints ℝ).Nonempty ∧ ∃ e ∈ X.extremePoints ℝ, ∀ x ∈ X, f x ≤ f e := by
  obtain ⟨e, he, h⟩ := proposition_2_4_general hX hne f
  exact ⟨⟨e, he⟩, e, he, h⟩

/-- Börgers, p. 17: an extreme point that maximises `f` among the extreme points of `X` maximises
`f` over `X`. -/
theorem claim_2_2_extreme_points_suffice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} (hX : IsCompact X) {f : E →L[ℝ] ℝ} {e : E}
    (he : ∀ x ∈ X.extremePoints ℝ, f x ≤ f e) : ∀ x ∈ X, f x ≤ f e := by
  intro x hx
  obtain ⟨e', he', h⟩ := proposition_2_4_general hX ⟨x, hx⟩ f
  exact (h x hx).trans (he e' he')

/-! ### Extreme points of the set of increasing allocations -/

/-- The perturbation in the proof of Lemma 2.7 (Börgers, p. 17): `q` where `q ≤ 1/2`, and `1 - q`
where `q > 1/2`. -/
noncomputable def perturbation (r : ℝ) : ℝ := if r ≤ 1 / 2 then r else 1 - r

theorem perturbation_add (r : ℝ) : r + perturbation r = min (2 * r) 1 := by
  unfold perturbation
  split_ifs with h
  · rw [min_eq_left (by linarith)]; ring
  · rw [min_eq_right (by linarith)]; ring

theorem perturbation_sub (r : ℝ) : r - perturbation r = max 0 (2 * r - 1) := by
  unfold perturbation
  split_ifs with h
  · rw [max_eq_left (by linarith)]; ring
  · rw [max_eq_right (by linarith)]; ring

theorem perturbation_eq_zero {r : ℝ} (h : perturbation r = 0) : r = 0 ∨ r = 1 := by
  unfold perturbation at h
  split_ifs at h with h1
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- Adding and subtracting the perturbation stays in the set `M`. -/
theorem perturbation_mem {lo hi : ℝ} {q : ℝ → ℝ} (hq : q ∈ IncreasingRules lo hi) :
    (fun θ => q θ + perturbation (q θ)) ∈ IncreasingRules lo hi ∧
      (fun θ => q θ - perturbation (q θ)) ∈ IncreasingRules lo hi := by
  simp only [perturbation_add, perturbation_sub]
  refine ⟨⟨fun x hx y hy hxy => ?_, fun x hx => ?_⟩, ⟨fun x hx y hy hxy => ?_, fun x hx => ?_⟩⟩
  · have := hq.1 hx hy hxy
    exact min_le_min_right _ (by linarith)
  · have := hq.2 x hx
    exact ⟨le_min (by linarith [this.1]) zero_le_one, min_le_right _ _⟩
  · have := hq.1 hx hy hxy
    exact max_le_max_left _ (by linarith)
  · have := hq.2 x hx
    exact ⟨le_max_left _ _, max_le zero_le_one (by linarith [this.2])⟩

/-- At a value `0` or `1` no nonzero change can be both added and subtracted within `[0, 1]`. -/
theorem eq_zero_of_add_sub_mem {r y : ℝ} (hr : r = 0 ∨ r = 1) (h1 : r + y ∈ Set.Icc (0 : ℝ) 1)
    (h2 : r - y ∈ Set.Icc (0 : ℝ) 1) : y = 0 := by
  rcases hr with rfl | rfl <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **Lemma 2.7** (Börgers, p. 17) for every finite measure `m` on `[lo, hi]`. A class `f ∈ M` is an
extreme point of `M` iff its values are `0` or `1` almost everywhere. -/
theorem lemma_2_7_general {m : Measure ℝ} [IsFiniteMeasure m] {lo hi : ℝ} (hle : lo ≤ hi)
    (hm : m (Set.Icc lo hi)ᶜ = 0) {f : Lp ℝ 1 m} (hf : f ∈ increasingClasses m lo hi) :
    f ∈ (increasingClasses m lo hi).extremePoints ℝ ↔ ∀ᵐ θ ∂m, f θ = 0 ∨ f θ = 1 := by
  rw [definition_2_4 (lemma_2_6_general hle hm).2.1]
  have hmem : ∀ᵐ θ ∂m, θ ∈ Set.Icc lo hi := mem_ae_iff.2 hm
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨q, hq, hfq⟩ := hf
    obtain ⟨h1, h2⟩ := perturbation_mem hq
    have hi1 : Integrable (fun θ => perturbation (q θ)) m := by
      have := (integrable_of_mem_increasingRules hm h1).sub
        (integrable_of_mem_increasingRules hm hq)
      refine this.congr (Filter.Eventually.of_forall fun θ => ?_)
      simp
    have hL := memLp_one_iff_integrable.2 hi1
    have hy : hL.toLp _ = 0 := by
      by_contra hne
      rcases h _ hne with h3 | h3
      · refine h3 ⟨_, h1, ?_⟩
        filter_upwards [hfq, Lp.coeFn_add f (hL.toLp _), hL.coeFn_toLp] with θ e1 e2 e3
        rw [e2, Pi.add_apply, e1, e3]
      · refine h3 ⟨_, h2, ?_⟩
        filter_upwards [hfq, Lp.coeFn_sub f (hL.toLp _), hL.coeFn_toLp] with θ e1 e2 e3
        rw [e2, Pi.sub_apply, e1, e3]
    filter_upwards [hfq, hL.coeFn_toLp, (Lp.eq_zero_iff_ae_eq_zero).1 hy] with θ e1 e2 e3
    rw [e1]
    exact perturbation_eq_zero (by rw [← e2, e3]; rfl)
  · refine fun h => ⟨hf, fun y hy => ?_⟩
    by_contra hc
    push Not at hc
    obtain ⟨⟨p₁, hp₁, h1⟩, p₂, hp₂, h2⟩ := hc
    refine hy ((Lp.eq_zero_iff_ae_eq_zero).2 ?_)
    filter_upwards [h, h1, h2, Lp.coeFn_add f y, Lp.coeFn_sub f y, hmem] with θ e0 e1 e2 e3 e4 hθ
    refine eq_zero_of_add_sub_mem e0 ?_ ?_
    · rw [← Pi.add_apply, ← e3, e1]
      exact hp₁.2 θ hθ
    · rw [← Pi.sub_apply, ← e4, e2]
      exact hp₂.2 θ hθ

/-- **Lemma 2.7** (Börgers, p. 17), with "almost all" for Lebesgue measure (endnotes 4-6): an
element of `M` is an extreme point of `M` iff it is `0` or `1` at almost all types. -/
theorem lemma_2_7 {lo hi : ℝ} (hle : lo ≤ hi) {f : Lp ℝ 1 (volume.restrict (Set.Icc lo hi))}
    (hf : f ∈ increasingClasses (volume.restrict (Set.Icc lo hi)) lo hi) :
    f ∈ (increasingClasses (volume.restrict (Set.Icc lo hi)) lo hi).extremePoints ℝ ↔
      ∀ᵐ θ ∂(volume.restrict (Set.Icc lo hi)), f θ = 0 ∨ f θ = 1 :=
  lemma_2_7_general hle (by rw [Measure.restrict_apply measurableSet_Icc.compl]; simp) hf

/-- The set `M` as a set of functions on `[lo, hi]`, without identifying functions that agree
almost everywhere. -/
def increasingFunctions (lo hi : ℝ) : Set (Set.Icc lo hi → ℝ) :=
  {f | Monotone f ∧ ∀ θ, f θ ∈ Set.Icc (0 : ℝ) 1}

theorem convex_increasingFunctions (lo hi : ℝ) : Convex ℝ (increasingFunctions lo hi) := by
  intro f hf g hg a b ha hb hab
  refine ⟨fun x y hxy => ?_, fun x => convex_Icc (0 : ℝ) 1 (hf.2 x) (hg.2 x) ha hb hab⟩
  exact add_le_add (mul_le_mul_of_nonneg_left (hf.1 hxy) ha)
    (mul_le_mul_of_nonneg_left (hg.1 hxy) hb)

/-- **Lemma 2.7 for functions** (Börgers, p. 17). In the vector space of functions on `[lo, hi]`, a
function in `M` is an extreme point of `M` iff it is `0` or `1` at every type. -/
theorem lemma_2_7_functions {lo hi : ℝ} {f : Set.Icc lo hi → ℝ}
    (hf : f ∈ increasingFunctions lo hi) :
    f ∈ (increasingFunctions lo hi).extremePoints ℝ ↔ ∀ θ, f θ = 0 ∨ f θ = 1 := by
  rw [definition_2_4 (convex_increasingFunctions lo hi)]
  constructor
  · rintro ⟨-, h⟩ θ
    have h0 : (fun θ => perturbation (f θ)) = 0 := by
      by_contra hne
      rcases h _ hne with h3 | h3
      · refine h3 ⟨fun x y hxy => ?_, fun x => ?_⟩
        · simp only [Pi.add_apply, perturbation_add]
          exact min_le_min_right _ (by linarith [hf.1 hxy])
        · simp only [Pi.add_apply, perturbation_add]
          exact ⟨le_min (by linarith [(hf.2 x).1]) zero_le_one, min_le_right _ _⟩
      · refine h3 ⟨fun x y hxy => ?_, fun x => ?_⟩
        · simp only [Pi.sub_apply, perturbation_sub]
          exact max_le_max_left _ (by linarith [hf.1 hxy])
        · simp only [Pi.sub_apply, perturbation_sub]
          exact ⟨le_max_left _ _, max_le zero_le_one (by linarith [(hf.2 x).2])⟩
    exact perturbation_eq_zero (congrFun h0 θ)
  · refine fun h => ⟨hf, fun y hy => ?_⟩
    by_contra hc
    push Not at hc
    exact hy (funext fun θ => eq_zero_of_add_sub_mem (h θ) (hc.1.2 θ) (hc.2.2 θ))

/-- **Lemma 2.7 as printed is false for functions** (Börgers, p. 17). The increasing function on
`[0, 1]` that is `0` below `1/2`, `1` above `1/2` and `1/2` at `1/2` has values in `{0, 1}` at
almost all types, but it is not an extreme point of the set of increasing functions. In `L¹`, where
functions that agree almost everywhere are identified, the lemma is correct (`lemma_2_7`). -/
theorem lemma_2_7_printed_false : ∃ f ∈ increasingFunctions 0 1,
    (∀ θ : Set.Icc (0 : ℝ) 1, (θ : ℝ) ≠ 1 / 2 → f θ = 0 ∨ f θ = 1) ∧
      f ∉ (increasingFunctions 0 1).extremePoints ℝ := by
  let f : Set.Icc (0 : ℝ) 1 → ℝ := fun θ =>
    if (θ : ℝ) < 1 / 2 then 0 else if (θ : ℝ) = 1 / 2 then 1 / 2 else 1
  have hf : f ∈ increasingFunctions 0 1 := by
    refine ⟨fun x y hxy => ?_, fun x => ?_⟩
    · have h : (x : ℝ) ≤ y := hxy
      simp only [f]
      split_ifs <;> first | (norm_num; done) | (exfalso; grind)
    · simp only [f]
      split_ifs <;> norm_num
  refine ⟨f, hf, fun θ hθ => ?_, fun h => ?_⟩
  · simp only [f, hθ, ↓reduceIte]
    split_ifs <;> simp
  · have := (lemma_2_7_functions hf).1 h ⟨1 / 2, by norm_num, by norm_num⟩
    simp only [f] at this
    norm_num at this

end Borgers.Screening
