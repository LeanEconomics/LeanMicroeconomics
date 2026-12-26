/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisSupermodularFunctions.Preservation

/-!
# Complementary products under optimization

Topkis, *Supermodularity and Complementarity*, Section 2.7.2, pp. 71-73: Examples 2.7.1-2.7.3 and
Corollaries 2.7.2-2.7.4, which apply Theorem 2.7.6 to the three consumption models of Examples
2.1.1-2.1.3 (pp. 8-9). Products are complements when the utility function has increasing differences
in the consumption levels, `IncreasingDiffPiOn`.

* `optimizedUtility f X I`: utility after optimizing over the products in `I` (Example 2.7.1).
* `netValue f X p`: the optimal value of `f x - p · x` over `X` at prices `p` (Example 2.7.2).
* `availableUtility f X I`: optimal utility when only the products in `I` are available (Example
  2.7.3).

The set of products is any type `ι`, finite only where a sum over the products is taken.
-/

namespace Topkis.SupermodularFunctions

open Topkis.Lattices

/-- A supermodular function on a subset of a product has increasing differences. This is the step
from supermodularity to complementarity that Examples 2.7.1-2.7.3 use. -/
theorem complementary_increasingDiff {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ i, Lattice (X i)] {f : (∀ i, X i) → ℝ} {S : Set (∀ i, X i)} (hf : SupermodularOn f S) :
    IncreasingDiffPiOn f S := by
  intro i j hij z x y s t hxy hst _ hys hxt _
  have hsup : Function.update (Function.update z i x) j t ⊔
      Function.update (Function.update z i y) j s =
      Function.update (Function.update z i y) j t := by
    funext k
    by_cases hk : k = j
    · subst hk
      simp [sup_eq_left.2 hst]
    · by_cases hk' : k = i
      · subst hk'
        simp [hk, sup_eq_right.2 hxy]
      · simp [hk, hk']
  have hinf : Function.update (Function.update z i x) j t ⊓
      Function.update (Function.update z i y) j s =
      Function.update (Function.update z i x) j s := by
    funext k
    by_cases hk : k = j
    · subst hk
      simp [inf_eq_right.2 hst]
    · by_cases hk' : k = i
      · subst hk'
        simp [hk, inf_eq_left.2 hxy]
      · simp [hk, hk']
  have h := hf hxt hys
  rw [hsup, hinf] at h
  simp only
  linarith

/-! ### Optimizing over some of the products: Example 2.7.1 and Corollary 2.7.2 -/

/-- The projection of a vector on the coordinates in `J`. -/
def coordProj {ι : Type*} (J : Set ι) (x : ι → ℝ) : J → ℝ := fun i => x i

/-- The utility that remains after optimizing over the products in `I` (Topkis, p. 71): the supremum
of `f x` over the vectors `x` in `X` whose coordinates outside `I` are given by `y`. -/
noncomputable def optimizedUtility {ι : Type*} (f : (ι → ℝ) → ℝ) (X : Set (ι → ℝ)) (I : Set ι)
    (y : ↥Iᶜ → ℝ) : ℝ :=
  sSup (f '' {x | x ∈ X ∧ coordProj Iᶜ x = y})

/-- **Corollary 2.7.2** (Topkis, p. 71): if `f` is supermodular and bounded above on a sublattice
`X` of `ℝⁿ`, then its supremum over the coordinates in `I` is supermodular in the other coordinates,
on the projection of `X`. The book takes `I` nonempty and different from the set of all indices;
this is not needed. -/
theorem corollary_2_7_2 {ι : Type*} {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)} (hX : IsSublattice X)
    (hf : SupermodularOn f X) (hb : BddAbove (f '' X)) (I : Set ι) :
    SupermodularOn (optimizedUtility f X I) (coordProj Iᶜ '' X) :=
  preservation_map hX hf (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) fun y hy => by
    obtain ⟨x, hx, hxy⟩ := hy
    exact isLUB_csSup ⟨f x, x, ⟨hx, hxy⟩, rfl⟩
      (hb.mono (Set.image_mono fun _ h => h.1))

/-- **Example 2.7.1** (Topkis, p. 71): if utility `f` is supermodular and bounded above on a
sublattice `X` of `ℝⁿ`, then the products are complements, the utility that remains after optimizing
over the products in `I` is supermodular, and the other products remain complements. -/
theorem example_2_7_1 {ι : Type*} [DecidableEq ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X) (hf : SupermodularOn f X) (hb : BddAbove (f '' X)) (I : Set ι) :
    IncreasingDiffPiOn f X ∧ SupermodularOn (optimizedUtility f X I) (coordProj Iᶜ '' X) ∧
      IncreasingDiffPiOn (optimizedUtility f X I) (coordProj Iᶜ '' X) :=
  have h := corollary_2_7_2 hX hf hb I
  ⟨complementary_increasingDiff hf, h, complementary_increasingDiff h⟩

/-! ### Prices: Example 2.7.2 and Corollary 2.7.3 -/

/-- The optimal net value at prices `p` (Topkis, p. 72): the supremum of `f x - p · x` over `X`. -/
noncomputable def netValue {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ) (X : Set (ι → ℝ))
    (p : ι → ℝ) : ℝ :=
  sSup ((fun x => f x - ∑ i, p i * x i) '' X)

/-- The product `a b` is supermodular on the plane. -/
theorem complementary_mul_supermodular (a b c d : ℝ) :
    a * b + c * d ≤ max a c * max b d + min a c * min b d := by
  rcases le_total a c with h1 | h1 <;> rcases le_total b d with h2 | h2 <;>
    simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, h1, h2] <;>
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

/-- **Example 2.7.2**, first step (Topkis, p. 72): if `f` is supermodular on `X`, then `f x + t · x`
is supermodular in `(x, t)` on `X × ℝⁿ`. -/
theorem example_2_7_2_joint {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hf : SupermodularOn f X) :
    SupermodularOn (fun q : (ι → ℝ) × (ι → ℝ) => f q.1 + ∑ i, q.2 i * q.1 i)
      (X ×ˢ Set.univ) := by
  intro p hp q hq
  have h1 := hf hp.1 hq.1
  have h2 : ∑ i, p.2 i * p.1 i + ∑ i, q.2 i * q.1 i ≤
      ∑ i, (p ⊔ q).2 i * (p ⊔ q).1 i + ∑ i, (p ⊓ q).2 i * (p ⊓ q).1 i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => complementary_mul_supermodular _ _ _ _
  have h3 : f (p.1 ⊔ q.1) = f (p ⊔ q).1 := rfl
  have h4 : f (p.1 ⊓ q.1) = f (p ⊓ q).1 := rfl
  simp only
  linarith

/-- **Example 2.7.2**, second step (Topkis, p. 72): if `f x + t · x` is bounded above on `X` for
each `t`, then its supremum over `X` is supermodular in `t`. -/
theorem example_2_7_2_supermodular {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X) (hne : X.Nonempty) (hf : SupermodularOn f X)
    (hb : ∀ t : ι → ℝ, BddAbove ((fun x => f x + ∑ i, t i * x i) '' X)) :
    SupermodularOn (fun t : ι → ℝ => sSup ((fun x => f x + ∑ i, t i * x i) '' X)) Set.univ :=
  theorem_2_7_6_prod (f := fun q : (ι → ℝ) × (ι → ℝ) => f q.1 + ∑ i, q.2 i * q.1 i) hX
    ⟨fun _ _ _ _ => Set.mem_univ _, fun _ _ _ _ => Set.mem_univ _⟩ hne (example_2_7_2_joint hf)
    fun t _ => hb t

/-- The net value at prices `p` is the value of the problem of Example 2.7.2 at `t = -p`. -/
theorem complementary_netValue_eq {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ) (X : Set (ι → ℝ))
    (p : ι → ℝ) :
    netValue f X p = sSup ((fun x => f x + ∑ i, (-p) i * x i) '' X) := by
  simp only [netValue, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- **Corollary 2.7.3** (Topkis, p. 72): if `f` is supermodular on a sublattice `X` of `ℝⁿ` and the
supremum `h p` of `f x - p · x` over `X` is finite for each `p`, then `h` is supermodular. Finite
means that `X` is nonempty and `f x - p · x` is bounded above. -/
theorem corollary_2_7_3 {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X) (hne : X.Nonempty) (hf : SupermodularOn f X)
    (hb : ∀ p : ι → ℝ, BddAbove ((fun x => f x - ∑ i, p i * x i) '' X)) :
    SupermodularOn (netValue f X) Set.univ := by
  have h := example_2_7_2_supermodular hX hne hf fun t => by
    have h1 := hb (-t)
    simpa only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add] using h1
  intro p _ q _
  have h1 := h (Set.mem_univ (-p)) (Set.mem_univ (-q))
  rw [← neg_inf, ← neg_sup] at h1
  simp only [complementary_netValue_eq]
  linarith

/-- **Example 2.7.2**, convexity (Topkis, p. 72): the optimal net value is convex in prices. -/
theorem example_2_7_2_convex {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hne : X.Nonempty) (hb : ∀ p : ι → ℝ, BddAbove ((fun x => f x - ∑ i, p i * x i) '' X)) :
    ConvexOn ℝ Set.univ (netValue f X) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb' hab => ?_⟩
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  have h1 := mul_le_mul_of_nonneg_left (le_csSup (hb p) ⟨x, hx, rfl⟩) ha
  have h2 := mul_le_mul_of_nonneg_left (le_csSup (hb q) ⟨x, hx, rfl⟩) hb'
  have h3 : ∑ i, (a • p + b • q) i * x i = a * ∑ i, p i * x i + b * ∑ i, q i * x i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h4 : f x = a * f x + b * f x := by rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul, netValue] at h1 h2 ⊢
  rw [h3]
  linarith

/-- **Example 2.7.2**, conclusion (Topkis, p. 72): the increase `h (p - ε uⁱ) - h p` in the optimal
net value from lowering the price of product `i` by `ε > 0` is a decreasing function of the initial
price vector `p`, its component `i` included. The book also takes `ε ≤ pᵢ`; this is not needed. -/
theorem example_2_7_2 {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    {X : Set (ι → ℝ)} (hX : IsSublattice X) (hne : X.Nonempty) (hf : SupermodularOn f X)
    (hb : ∀ p : ι → ℝ, BddAbove ((fun x => f x - ∑ i, p i * x i) '' X)) (i : ι) {ε : ℝ}
    (hε : 0 < ε) :
    Antitone fun p : ι → ℝ => netValue f X (p - Pi.single i ε) - netValue f X p := by
  have hsm := corollary_2_7_3 hX hne hf hb
  have hcv := example_2_7_2_convex hne hb
  set h := netValue f X with hh
  intro p q hpq
  -- raise the other prices first, then the price of product `i`
  have step1 : h (Function.update q i (p i) - Pi.single i ε) - h (Function.update q i (p i)) ≤
      h (p - Pi.single i ε) - h p := by
    have h1 := hsm (Set.mem_univ p) (Set.mem_univ (Function.update q i (p i) - Pi.single i ε))
    have h2 : p ⊔ (Function.update q i (p i) - Pi.single i ε) = Function.update q i (p i) := by
      funext k
      by_cases hk : k = i
      · subst hk
        simp [hε.le]
      · simp [hk, hpq k]
    have h3 : p ⊓ (Function.update q i (p i) - Pi.single i ε) = p - Pi.single i ε := by
      funext k
      by_cases hk : k = i
      · subst hk
        simp [hε.le]
      · simp [hk, hpq k]
    rw [h2, h3] at h1
    linarith
  have step2 : h (q - Pi.single i ε) - h q ≤
      h (Function.update q i (p i) - Pi.single i ε) - h (Function.update q i (p i)) := by
    have hδ : 0 ≤ q i - p i := sub_nonneg.2 (hpq i)
    have hs : 0 < q i - p i + ε := by linarith
    have hab : ε / (q i - p i + ε) + (q i - p i) / (q i - p i + ε) = 1 := by
      rw [← add_div, add_comm ε, div_self hs.ne']
    have ha : 0 ≤ ε / (q i - p i + ε) := div_nonneg hε.le hs.le
    have hb' : 0 ≤ (q i - p i) / (q i - p i + ε) := div_nonneg hδ hs.le
    have h1 := hcv.2 (Set.mem_univ (Function.update q i (p i) - Pi.single i ε)) (Set.mem_univ q)
      ha hb' hab
    have h2 := hcv.2 (Set.mem_univ q) (Set.mem_univ (Function.update q i (p i) - Pi.single i ε))
      ha hb' hab
    have e1 : (ε / (q i - p i + ε)) • (Function.update q i (p i) - Pi.single i ε) +
        ((q i - p i) / (q i - p i + ε)) • q = q - Pi.single i ε := by
      funext k
      by_cases hk : k = i
      · subst hk
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Function.update_self,
          Pi.single_eq_same, smul_eq_mul]
        field_simp
        ring
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Function.update_of_ne hk,
          Pi.single_eq_of_ne hk, smul_eq_mul, sub_zero]
        rw [← add_mul, hab, one_mul]
    have e2 : (ε / (q i - p i + ε)) • q + ((q i - p i) / (q i - p i + ε)) •
        (Function.update q i (p i) - Pi.single i ε) = Function.update q i (p i) := by
      funext k
      by_cases hk : k = i
      · subst hk
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Function.update_self,
          Pi.single_eq_same, smul_eq_mul]
        field_simp
        ring
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Function.update_of_ne hk,
          Pi.single_eq_of_ne hk, smul_eq_mul, sub_zero]
        rw [← add_mul, hab, one_mul]
    rw [e1] at h1
    rw [e2] at h2
    simp only [smul_eq_mul] at h1 h2
    have h3 : ∀ A B : ℝ, (ε / (q i - p i + ε) * A + (q i - p i) / (q i - p i + ε) * B) +
        (ε / (q i - p i + ε) * B + (q i - p i) / (q i - p i + ε) * A) = A + B := fun A B => by
      linear_combination (A + B) * hab
    linarith [h3 (h (Function.update q i (p i) - Pi.single i ε)) (h q)]
  exact step2.trans step1

/-! ### Available products: Example 2.7.3 and Corollary 2.7.4 -/

/-- The optimal utility when only the products in `I` are available (Topkis, p. 72): the supremum of
`f x` over the vectors `x` in `X` whose coordinates outside `I` are zero. -/
noncomputable def availableUtility {ι : Type*} (f : (ι → ℝ) → ℝ) (X : Set (ι → ℝ))
    (I : Set ι) : ℝ :=
  sSup (f '' {x | x ∈ X ∧ ∀ i ∉ I, x i = 0})

/-- **Example 2.7.3**, feasible pairs (Topkis, p. 72): for a sublattice `X` of nonnegative vectors,
the pairs `(x, I)` with `x` in `X` and `x i = 0` for each `i` outside `I` form a sublattice of
`ℝⁿ × 𝒫(N)`. -/
theorem example_2_7_3_sublattice {ι : Type*} {X : Set (ι → ℝ)} (hX : IsSublattice X)
    (hnn : ∀ x ∈ X, 0 ≤ x) :
    IsSublattice {q : (ι → ℝ) × Set ι | q.1 ∈ X ∧ ∀ i ∉ q.2, q.1 i = 0} := by
  constructor
  · rintro ⟨x, I⟩ ⟨hx, hxI⟩ ⟨y, J⟩ ⟨hy, hyJ⟩
    refine ⟨hX.supClosed hx hy, fun i hi => ?_⟩
    have h1 : x i = 0 := hxI i fun h => hi (Or.inl h)
    have h2 : y i = 0 := hyJ i fun h => hi (Or.inr h)
    exact (congrArg₂ max h1 h2).trans (max_self 0)
  · rintro ⟨x, I⟩ ⟨hx, hxI⟩ ⟨y, J⟩ ⟨hy, hyJ⟩
    refine ⟨hX.infClosed hx hy, fun i hi => ?_⟩
    by_cases h : i ∈ I
    · have h2 : y i = 0 := hyJ i fun h' => hi ⟨h, h'⟩
      exact (congrArg (min (x i)) h2).trans (min_eq_right (hnn x hx i))
    · exact (congrArg (min · (y i)) (hxI i h)).trans (min_eq_left (hnn y hy i))

/-- **Corollary 2.7.4** (Topkis, p. 73): let `X` be a sublattice of `ℝⁿ` that contains `0` and
consists of nonnegative vectors, and let `f` be supermodular and bounded above on `X`. Then the
optimal utility is supermodular in the set `I` of available products, on the power set. -/
theorem corollary_2_7_4 {ι : Type*} {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)} (hX : IsSublattice X)
    (h0 : 0 ∈ X) (hnn : ∀ x ∈ X, 0 ≤ x) (hf : SupermodularOn f X) (hb : BddAbove (f '' X)) :
    SupermodularOn (availableUtility f X) (Set.univ : Set (Set ι)) := by
  have h := theorem_2_7_6_isLUB (f := fun q : (ι → ℝ) × Set ι => f q.1)
    (g := availableUtility f X) (example_2_7_3_sublattice hX hnn)
    (fun p hp q hq => hf hp.1 hq.1) fun I _ =>
      isLUB_csSup ⟨f 0, 0, ⟨h0, fun _ _ => rfl⟩, rfl⟩ (hb.mono (Set.image_mono fun _ h => h.1))
  exact fun I _ J _ => h ⟨(0, I), ⟨h0, fun _ _ => rfl⟩, rfl⟩ ⟨(0, J), ⟨h0, fun _ _ => rfl⟩, rfl⟩

/-- **Corollary 2.7.4** (Topkis, p. 73) with the available products given as a `Finset`. -/
theorem corollary_2_7_4_finset {ι : Type*} [DecidableEq ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X) (h0 : 0 ∈ X) (hnn : ∀ x ∈ X, 0 ≤ x) (hf : SupermodularOn f X)
    (hb : BddAbove (f '' X)) :
    SupermodularOn (fun I : Finset ι => availableUtility f X I) Set.univ := by
  intro I _ J _
  have h := corollary_2_7_4 hX h0 hnn hf hb (Set.mem_univ (I : Set ι)) (Set.mem_univ (J : Set ι))
  simp only [Finset.sup_eq_union, Finset.inf_eq_inter, Finset.coe_union, Finset.coe_inter]
  exact h

/-- **Example 2.7.3** (Topkis, p. 72): under the hypotheses of Corollary 2.7.4 the products are
complements, and the additional utility from having one more product `i` available is an increasing
function of the set of products already available. -/
theorem example_2_7_3 {ι : Type*} [DecidableEq ι] {f : (ι → ℝ) → ℝ} {X : Set (ι → ℝ)}
    (hX : IsSublattice X) (h0 : 0 ∈ X) (hnn : ∀ x ∈ X, 0 ≤ x) (hf : SupermodularOn f X)
    (hb : BddAbove (f '' X)) :
    IncreasingDiffPiOn f X ∧ ∀ (i : ι) (I J : Set ι), I ⊆ J → i ∉ J →
      availableUtility f X (insert i I) - availableUtility f X I ≤
        availableUtility f X (insert i J) - availableUtility f X J := by
  refine ⟨complementary_increasingDiff hf, fun i I J hIJ hi => ?_⟩
  have h := corollary_2_7_4 hX h0 hnn hf hb (Set.mem_univ (insert i I)) (Set.mem_univ J)
  have h1 : insert i I ⊔ J = insert i J := by
    exact Set.insert_union.trans (by rw [Set.union_eq_self_of_subset_left hIJ])
  have h2 : insert i I ⊓ J = I := by
    exact (Set.insert_inter_of_notMem hi).trans (Set.inter_eq_left.2 hIJ)
  rw [h1, h2] at h
  linarith

end Topkis.SupermodularFunctions
