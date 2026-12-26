/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.LinearCombination
import TopkisMatchingFirm.MatchingExchange
import TopkisSupermodularFunctions.IncreasingDifferences

/-!
# Increasing and ordered optimal matchings

Topkis, *Supermodularity and Complementarity*, Section 3.2, pp. 97-101.

* `theorem_3_2_3`, `theorem_3_2_3_tight`: if `f x j` is supermodular in `(x, j)` there is an
  increasing optimal matching, and in a tight labour market every increasing matching is optimal.
* `theorem_3_2_4`: if `f x j` is also strictly supermodular in `x`, every optimal matching is
  ordered.
* `theorem_3_2_5`, `claim_3_2_tight_optimal_iff_increasing`: if `f x j` is strictly supermodular in
  `(x, j)`, every optimal matching is increasing; in a tight labour market these are the same.
* Homogeneous firms: the earlier results of Becker (`claim_3_2_becker`), Lin
  (`claim_3_2_lin_ordered_optimal`, `claim_3_2_lin_optimal_ordered`) and Kremer
  (`claim_3_2_kremer`).

The proof of Theorem 3.2.3 uses the book's exchange of workers between two firms. It is stopped by
the increase of `∑ⱼ j ∑ᵢ xʲᵢ` instead of the lexicographic choice; the lexicographic step itself is
`claim_3_2_exchange_lexicographic`.
-/

namespace Topkis.MatchingFirm

open Topkis.Lattices Topkis.SupermodularFunctions

/-- **Theorem 3.2.3**, first part (Topkis, p. 99). Let there be at least `m` workers of each type.
If `f x j` is supermodular in `(x, j)` on `(×ᵢ Xᵢ) × {1, …, m}`, there is an increasing optimal
matching. -/
theorem theorem_3_2_3 {ι : Type*} [Finite ι] {m : ℕ} {X : ι → Multiset ℝ}
    {f : (ι → ℝ) → Fin m → ℝ} (hX : ∀ i, m ≤ (X i).card)
    (hf : SupermodularOn (fun p : (ι → ℝ) × Fin m => f p.1 p.2) (qualityBox X ×ˢ Set.univ)) :
    ∃ x ∈ optimalMatchings X f, IsIncreasingMatching X x := by
  obtain ⟨x, hx⟩ := claim_3_2_optimal_exists hX f
  obtain ⟨y, hy, _, hxy⟩ := claim_3_2_exchange_algorithm hf hx.1
  exact ⟨y, ⟨hy.1, fun z hz => (hx.2 z hz).trans hxy⟩, hy⟩

/-- **Theorem 3.2.3**, second part (Topkis, p. 99). If in addition the labour market is tight, every
increasing matching is optimal. -/
theorem theorem_3_2_3_tight {ι : Type*} [Finite ι] {m : ℕ} {X : ι → Multiset ℝ}
    {f : (ι → ℝ) → Fin m → ℝ} (hT : IsTight m X)
    (hf : SupermodularOn (fun p : (ι → ℝ) × Fin m => f p.1 p.2) (qualityBox X ×ˢ Set.univ))
    {x : Fin m → ι → ℝ} (hx : IsIncreasingMatching X x) : x ∈ optimalMatchings X f := by
  obtain ⟨y, hy, hy'⟩ := theorem_3_2_3 hT.le_card hf
  rwa [(claim_3_2_tight_increasing_unique hT).unique hx hy']

/-- **Theorem 3.2.4** (Topkis, p. 100). If `f x j` is supermodular in `(x, j)` on
`(×ᵢ Xᵢ) × {1, …, m}` and strictly supermodular in `x` on `×ᵢ Xᵢ` for each `j`, every optimal
matching is ordered. -/
theorem theorem_3_2_4 {ι : Type*} {m : ℕ} {X : ι → Multiset ℝ} {f : (ι → ℝ) → Fin m → ℝ}
    (hf : SupermodularOn (fun p : (ι → ℝ) × Fin m => f p.1 p.2) (qualityBox X ×ˢ Set.univ))
    (hs : ∀ j, StrictSupermodularOn (fun x => f x j) (qualityBox X))
    {x : Fin m → ι → ℝ} (hx : x ∈ optimalMatchings X f) : IsOrderedMatching X x := by
  have key : ∀ j k, j < k → x j ≤ x k ∨ x k ≤ x j := fun j k hjk => by
    by_contra hc
    rw [not_or] at hc
    exact not_le.2 (exchange_totalProfit_lt_unordered (qualityBox_isSublattice X) hf hs
      (IsMatching.mem_box hx.1) hjk hc.1 hc.2) (hx.2 _ (IsMatching.exchange hx.1 hjk.ne))
  refine ⟨hx.1, fun j k hjk => ?_⟩
  rcases lt_or_gt_of_ne hjk with h | h
  · exact key j k h
  · exact (key k j h).symm

/-- **Theorem 3.2.5** (Topkis, p. 101). If `f x j` is strictly supermodular in `(x, j)` on
`(×ᵢ Xᵢ) × {1, …, m}`, every optimal matching is increasing. -/
theorem theorem_3_2_5 {ι : Type*} {m : ℕ} {X : ι → Multiset ℝ} {f : (ι → ℝ) → Fin m → ℝ}
    (hf : StrictSupermodularOn (fun p : (ι → ℝ) × Fin m => f p.1 p.2)
      (qualityBox X ×ˢ Set.univ))
    {x : Fin m → ι → ℝ} (hx : x ∈ optimalMatchings X f) : IsIncreasingMatching X x := by
  refine ⟨hx.1, exchange_monotone_of_no_step ?_⟩
  rintro y ⟨j, k, hjk, hc, rfl⟩
  exact not_le.2 (exchange_totalProfit_lt hf (IsMatching.mem_box hx.1) hjk hc)
    (hx.2 _ (IsMatching.exchange hx.1 hjk.ne))

/-- Under the hypotheses of Theorem 3.2.5 a matching in a tight labour market is optimal if and only
if it is increasing (Topkis, p. 101). -/
theorem claim_3_2_tight_optimal_iff_increasing {ι : Type*} [Finite ι] {m : ℕ}
    {X : ι → Multiset ℝ} {f : (ι → ℝ) → Fin m → ℝ} (hT : IsTight m X)
    (hf : StrictSupermodularOn (fun p : (ι → ℝ) × Fin m => f p.1 p.2)
      (qualityBox X ×ˢ Set.univ))
    {x : Fin m → ι → ℝ} : x ∈ optimalMatchings X f ↔ IsIncreasingMatching X x :=
  ⟨theorem_3_2_5 hf, theorem_3_2_3_tight hT hf.supermodularOn⟩

/-! ### Homogeneous firms -/

/-- The firms are **homogeneous** when `f x j` does not depend on `j` (Topkis, p. 97), here for
vectors `x` in a set `A`. -/
def HomogeneousOn {ι : Type*} {m : ℕ} (f : (ι → ℝ) → Fin m → ℝ) (A : Set (ι → ℝ)) : Prop :=
  ∀ x ∈ A, ∀ j k, f x j = f x k

/-- With homogeneous firms supermodularity in `x` is supermodularity in `(x, j)`. -/
theorem HomogeneousOn.supermodularOn {ι : Type*} {m : ℕ} {f : (ι → ℝ) → Fin m → ℝ}
    {A : Set (ι → ℝ)} (hA : IsSublattice A) (h : HomogeneousOn f A)
    (hf : ∀ j, SupermodularOn (fun x => f x j) A) :
    SupermodularOn (fun p : (ι → ℝ) × Fin m => f p.1 p.2) (A ×ˢ Set.univ) := by
  rintro ⟨x, j⟩ hx ⟨y, k⟩ hy
  have h1 := hf j hx.1 hy.1
  have h2 := h y hy.1 j k
  have h3 := h (x ⊔ y) (hA.supClosed hx.1 hy.1) j (j ⊔ k)
  have h4 := h (x ⊓ y) (hA.infClosed hx.1 hy.1) j (j ⊓ k)
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk] at h1 ⊢
  linarith

/-- With homogeneous firms the total profit does not change when the firms are permuted. -/
theorem HomogeneousOn.totalProfit_perm {ι : Type*} {m : ℕ} {f : (ι → ℝ) → Fin m → ℝ}
    {A : Set (ι → ℝ)} (h : HomogeneousOn f A) {x : Fin m → ι → ℝ} (hx : ∀ j, x j ∈ A)
    (σ : Equiv.Perm (Fin m)) : totalProfit f (x ∘ σ) = totalProfit f x := by
  rw [totalProfit, totalProfit, ← Equiv.sum_comp σ fun j => f (x j) j]
  exact Finset.sum_congr rfl fun j _ => h _ (hx (σ j)) j (σ j)

/-- The result of Lin (1992), first part (Topkis, pp. 97-98): with homogeneous firms, a tight labour
market and `f x j` supermodular in `x`, every ordered matching is optimal. -/
theorem claim_3_2_lin_ordered_optimal {ι : Type*} [Finite ι] {m : ℕ} {X : ι → Multiset ℝ}
    {f : (ι → ℝ) → Fin m → ℝ} (hT : IsTight m X) (hh : HomogeneousOn f (qualityBox X))
    (hf : ∀ j, SupermodularOn (fun x => f x j) (qualityBox X)) {x : Fin m → ι → ℝ}
    (hx : IsOrderedMatching X x) : x ∈ optimalMatchings X f := by
  obtain ⟨σ, hσ⟩ := claim_3_2_ordered_permutation.1 hx
  have h1 := theorem_3_2_3_tight hT (hh.supermodularOn (qualityBox_isSublattice X) hf) hσ
  exact ⟨hx.1, fun y hy => (h1.2 y hy).trans (hh.totalProfit_perm hx.1.mem_box σ).le⟩

/-- The result of Lin (1992), second part (Topkis, p. 98): with homogeneous firms and `f x j`
strictly supermodular in `x`, every optimal matching is ordered. The labour market need not be
tight. -/
theorem claim_3_2_lin_optimal_ordered {ι : Type*} {m : ℕ} {X : ι → Multiset ℝ}
    {f : (ι → ℝ) → Fin m → ℝ} (hh : HomogeneousOn f (qualityBox X))
    (hf : ∀ j, StrictSupermodularOn (fun x => f x j) (qualityBox X)) {x : Fin m → ι → ℝ}
    (hx : x ∈ optimalMatchings X f) : IsOrderedMatching X x :=
  theorem_3_2_4 (hh.supermodularOn (qualityBox_isSublattice X) fun j => (hf j).supermodularOn)
    hf hx

/-- With homogeneous firms, a tight labour market and `f x j` strictly supermodular in `x`, the
optimal matchings are the ordered matchings. -/
theorem claim_3_2_lin_optimal_iff_ordered {ι : Type*} [Finite ι] {m : ℕ} {X : ι → Multiset ℝ}
    {f : (ι → ℝ) → Fin m → ℝ} (hT : IsTight m X) (hh : HomogeneousOn f (qualityBox X))
    (hf : ∀ j, StrictSupermodularOn (fun x => f x j) (qualityBox X)) {x : Fin m → ι → ℝ} :
    x ∈ optimalMatchings X f ↔ IsOrderedMatching X x :=
  ⟨claim_3_2_lin_optimal_ordered hh hf,
    claim_3_2_lin_ordered_optimal hT hh fun j => (hf j).supermodularOn⟩

/-- Assortative matching, the result of Becker (1973) and Brock (Topkis, p. 97): with two types of
workers, homogeneous firms, a tight labour market and `f x j` strictly supermodular in `x`, every
optimal matching is ordered, and some numbering `σ` of the firms gives the `j`-th best worker of the
first type and the `j`-th best worker of the second type to the same firm `σ j`. -/
theorem claim_3_2_becker {m : ℕ} {X : Fin 2 → Multiset ℝ} {f : (Fin 2 → ℝ) → Fin m → ℝ}
    (hT : IsTight m X) (hh : HomogeneousOn f (qualityBox X))
    (hf : ∀ j, StrictSupermodularOn (fun x => f x j) (qualityBox X)) {x : Fin m → Fin 2 → ℝ}
    (hx : x ∈ optimalMatchings X f) : IsOrderedMatching X x ∧
      ∃ σ : Equiv.Perm (Fin m), List.ofFn (fun j => x (σ j) 0) = (X 0).sort (· ≥ ·) ∧
        List.ofFn (fun j => x (σ j) 1) = (X 1).sort (· ≥ ·) := by
  have h1 := claim_3_2_lin_optimal_ordered hh hf hx
  obtain ⟨σ, hσ⟩ := claim_3_2_tight_ordered_jth_best hT h1
  exact ⟨h1, σ, hσ 0, hσ 1⟩

/-! ### The production function of Kremer -/

/-- The product of the components is strictly increasing on the vectors with positive
components. -/
theorem prod_strictMonoOn {ι : Type*} [Fintype ι] :
    StrictMonoOn (fun x : ι → ℝ => ∏ i, x i) {x | ∀ i, 0 < x i} := fun x hx y _ hxy => by
  obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 hxy
  exact Finset.prod_lt_prod₀ (fun i _ => hx i) (fun i _ => hle i) ⟨i, Finset.mem_univ i, hi⟩

/-- The Cobb-Douglas function with all exponents equal to `1` is strictly supermodular on the
vectors with positive components. -/
theorem prod_strictSupermodularOn {ι : Type*} [Fintype ι] :
    StrictSupermodularOn (fun x : ι → ℝ => ∏ i, x i) {x | ∀ i, 0 < x i} := by
  intro x hx y hy h1 h2
  have hm : ∀ i, 0 < (x ⊓ y) i := fun i => lt_inf_iff.2 ⟨hx i, hy i⟩
  have h3 : ∏ i, (x ⊓ y) i < ∏ i, x i := prod_strictMonoOn hm hx (inf_lt_left.2 h1)
  have h4 : ∏ i, (x ⊓ y) i < ∏ i, y i := prod_strictMonoOn hm hy (inf_lt_right.2 h2)
  have h5 : (∏ i, (x ⊓ y) i) * ∏ i, (x ⊔ y) i = (∏ i, x i) * ∏ i, y i := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => min_mul_max (x i) (y i)
  have h6 : 0 < ∏ i, (x ⊓ y) i := Finset.prod_pos fun i _ => hm i
  have h7 := mul_pos (sub_pos.2 h3) (sub_pos.2 h4)
  have h8 : 0 < (∏ i, (x ⊓ y) i) *
      (∏ i, (x ⊔ y) i + ∏ i, (x ⊓ y) i - ∏ i, x i - ∏ i, y i) := by
    linear_combination h7 - h5
  have h9 := pos_of_mul_pos_right h8 h6.le
  dsimp only
  linarith

/-- The result of Kremer (1993) (Topkis, p. 98). All firms have the Cobb-Douglas production function
`c ∏ᵢ xᵢ` with exponents `1` and `c > 0`, and pay the wage `w i z` to a worker of type `i` with
quality `z`. If all qualities are positive, every optimal matching is ordered. Kremer has a loose
labour market; this is not needed. -/
theorem claim_3_2_kremer {ι : Type*} [Fintype ι] {m : ℕ} {X : ι → Multiset ℝ}
    (hX : ∀ i, ∀ z ∈ X i, 0 < z) {c : ℝ} (hc : 0 < c) (w : ι → ℝ → ℝ) {x : Fin m → ι → ℝ}
    (hx : x ∈ optimalMatchings X fun x _ => c * ∏ i, x i - ∑ i, w i (x i)) :
    IsOrderedMatching X x := by
  refine claim_3_2_lin_optimal_ordered (fun _ _ _ _ => rfl) (fun _ => ?_) hx
  intro x hx y hy h1 h2
  have h3 := mul_lt_mul_of_pos_left (prod_strictSupermodularOn
    (fun i => hX i _ (mem_qualityBox.1 hx i)) (fun i => hX i _ (mem_qualityBox.1 hy i)) h1 h2) hc
  have h4 : ∑ i, w i ((x ⊔ y) i) + ∑ i, w i ((x ⊓ y) i) = ∑ i, w i (x i) + ∑ i, w i (y i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total (x i) (y i) with h | h
    · simp [h, add_comm]
    · simp [h]
  dsimp only at h3 ⊢
  linarith

end Topkis.MatchingFirm
