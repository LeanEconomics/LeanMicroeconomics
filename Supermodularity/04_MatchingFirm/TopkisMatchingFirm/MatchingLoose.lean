/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisComparativeStatics.IncreasingSelections
import TopkisMatchingFirm.MatchingComplementarity
import TopkisMatchingFirm.MatchingExchange
import TopkisSupermodularFunctions.MaximizerConverses

/-!
# Loose labour markets and wages

Topkis, *Supermodularity and Complementarity*, Section 3.2, pp. 98-99.

* `claim_3_2_loose_optimal_iff`: in a loose labour market a matching is optimal exactly when each
  firm maximizes its own profit, problem (3.2.2).
* `theorem_3_2_1`: if `f x j` is supermodular in `(x, j)`, the sets of optimal hiring decisions are
  increasing in `j` for the induced set order, and there is an increasing optimal matching.
* `theorem_3_2_2`: if the sets of optimal hiring decisions are increasing in `j` for all wage
  functions, the profit before wages is supermodular in `(x, j)`; `claim_3_2_wages_iff` has both
  directions.

Departure: p. 99 adds the wages to the profit, `f x j = g x j + ∑ᵢ wᵢ (xᵢ)`. For all real functions
`wᵢ` the sign does not matter. `theorem_3_2_2_net` subtracts them, and nonnegative wages suffice.
-/

namespace Topkis.MatchingFirm

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

/-- The set of optimal hiring decisions of firm `j` when it can choose from the entire labour
market, the solutions of problem (3.2.2) (Topkis, p. 98). -/
def hiringDecisions {ι : Type*} {m : ℕ} (X : ι → Multiset ℝ) (f : (ι → ℝ) → Fin m → ℝ)
    (j : Fin m) : Set (ι → ℝ) :=
  argmaxOn (fun x => f x j) (qualityBox X)

/-- In a loose labour market a matching is optimal if and only if the workers of each firm `j` are
an optimal solution of the problem (3.2.2) of this firm (Topkis, p. 98). -/
theorem claim_3_2_loose_optimal_iff {ι : Type*} {m : ℕ} {X : ι → Multiset ℝ}
    {f : (ι → ℝ) → Fin m → ℝ} (hL : IsLoose m X) {x : Fin m → ι → ℝ} :
    x ∈ optimalMatchings X f ↔ ∀ j, x j ∈ hiringDecisions X f j := by
  constructor
  · intro hx j
    refine ⟨IsMatching.mem_box hx.1 j, fun y hy => not_lt.1 fun hlt => ?_⟩
    have h1 : IsMatching X (Function.update x j y) :=
      (claim_3_2_loose_matching_iff hL).2 fun k => by
        by_cases hk : k = j
        · rw [hk, Function.update_self]
          exact hy
        · rw [Function.update_of_ne hk]
          exact IsMatching.mem_box hx.1 k
    refine not_le.2 ?_ (hx.2 _ h1)
    refine Finset.sum_lt_sum (fun k _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
    · by_cases hk : k = j
      · rw [hk, Function.update_self]
        exact hlt.le
      · rw [Function.update_of_ne hk]
    · rw [Function.update_self]
      exact hlt
  · intro h
    exact ⟨(claim_3_2_loose_matching_iff hL).2 fun j => (h j).1, fun y hy =>
      Finset.sum_le_sum fun j _ => (h j).2 _ (IsMatching.mem_box hy j)⟩

/-- If `f x j` is supermodular in `(x, j)`, the sets of optimal hiring decisions of problem (3.2.2)
are increasing in `j`, whatever the labour market. -/
theorem hiringDecisions_increasing {ι : Type*} {m : ℕ} {X : ι → Multiset ℝ}
    {f : (ι → ℝ) → Fin m → ℝ}
    (hf : SupermodularOn (fun p : (ι → ℝ) × Fin m => f p.1 p.2) (qualityBox X ×ˢ Set.univ)) :
    IncreasingCorrOn (hiringDecisions X f) Set.univ := by
  have hS := qualityBox_isSublattice X
  intro s _ t _ hst a ha b hb
  exact theorem_2_8_1 (S := fun _ : Fin m => qualityBox X) (D := Set.univ)
    (fun _ _ _ _ _ a ha b hb => ⟨hS.infClosed ha hb, hS.supClosed ha hb⟩)
    (fun _ _ => subset_rfl) (fun j hj => complementarity_section_left hf hj)
    (theorem_2_6_1_prod hf) ⟨trivial, a, ha⟩ ⟨trivial, b, hb⟩ hst ha hb

/-- **Theorem 3.2.1** (Topkis, p. 98). Let the labour market be loose, with at least `m` workers of
each type. If `f x j` is supermodular in `(x, j)` on `(×ᵢ Xᵢ) × {1, …, m}`, the set of optimal
hiring decisions of firm `j` is increasing in `j` for the induced set order, and there is an
increasing optimal matching. -/
theorem theorem_3_2_1 {ι : Type*} [Finite ι] {m : ℕ} {X : ι → Multiset ℝ}
    {f : (ι → ℝ) → Fin m → ℝ} (hL : IsLoose m X) (hX : ∀ i, m ≤ (X i).card)
    (hf : SupermodularOn (fun p : (ι → ℝ) × Fin m => f p.1 p.2) (qualityBox X ×ˢ Set.univ)) :
    IncreasingCorrOn (hiringDecisions X f) Set.univ ∧
      ∃ x ∈ optimalMatchings X f, IsIncreasingMatching X x := by
  have h1 := hiringDecisions_increasing hf
  have hne : ∀ j : Fin m, (qualityBox X).Nonempty := fun j =>
    let ⟨x, hx⟩ := claim_3_2_matching_exists hX
    ⟨x j, IsMatching.mem_box hx j⟩
  have h2 := extremes_of_finite (f := f) (S := fun _ => qualityBox X) (D := Set.univ)
    (h1.mono fun _ _ => trivial) (fun j _ => hne j) fun _ _ => qualityBox_finite X
  choose x hx using fun j => h2.exists_isGreatest j trivial
  have h3 : x ∈ optimalMatchings X f := (claim_3_2_loose_optimal_iff hL).2 fun j => (hx j).1
  exact ⟨h1, x, h3, h3.1, fun j k hjk =>
    h2.monotone_greatest x (fun j _ => hx j) trivial trivial hjk⟩

/-! ### Wages -/

/-- Wages that make only the vectors `x` with component `i` equal to `a` or `b` attractive: `0` for
the quality `a` of type `i`, `-c` for its quality `b`, and a large loss `-K` for the qualities of
other types that differ from `x`, and for the other qualities of type `i`. -/
theorem wages_confine {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (i : ι) {a b : ℝ}
    (hab : a ≠ b) (c : ℝ) {K : ℝ} (hK : 0 ≤ K) : ∃ w : ι → ℝ → ℝ,
      ∑ k, w k (Function.update x i a k) = 0 ∧ ∑ k, w k (Function.update x i b k) = -c ∧
        ∀ y, y ≠ Function.update x i a → y ≠ Function.update x i b →
          ∑ k, w k (y k) ≤ |c| - K := by
  let w : ι → ℝ → ℝ := fun k z =>
    if k = i then (if z = a then 0 else if z = b then -c else -K) else if z = x k then 0 else -K
  have hw : ∀ d, ∑ k, w k (Function.update x i d k) = w i d := fun d => by
    rw [Finset.sum_eq_single i]
    · rw [Function.update_self]
    · intro k _ hk
      simp [w, hk]
    · simp
  refine ⟨w, ?_, ?_, fun y h1 h2 => ?_⟩
  · rw [hw]
    simp [w]
  · rw [hw]
    simp [w, hab.symm]
  · have h3 : ∃ k₀, w k₀ (y k₀) = -K := by
      by_contra hc
      rw [not_exists] at hc
      have h4 : ∀ k, k ≠ i → y k = x k := fun k hk => by
        by_contra hk'
        exact hc k (by simp [w, hk, hk'])
      have h5 : y i = a ∨ y i = b := by
        by_contra hi
        rw [not_or] at hi
        exact hc i (by simp [w, hi.1, hi.2])
      rcases h5 with h5 | h5
      · exact h1 (Function.eq_update_iff.2 ⟨h5, h4⟩)
      · exact h2 (Function.eq_update_iff.2 ⟨h5, h4⟩)
    obtain ⟨k₀, hk₀⟩ := h3
    have h6 : ∀ k ∈ Finset.univ,
        w k (y k) ≤ (if k = k₀ then -K else 0) + if k = i then |c| else 0 := fun k _ => by
      have h7 := abs_nonneg c
      have h8 := neg_abs_le c
      by_cases hk : k = k₀
      · rw [hk, hk₀]
        split_ifs <;> linarith
      · by_cases hi : k = i
        · subst hi
          simp only [w, hk, ↓reduceIte]
          split_ifs <;> linarith
        · simp only [w, hk, hi, ↓reduceIte]
          split_ifs <;> linarith
    refine (Finset.sum_le_sum h6).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    ring

/-- **Theorem 3.2.2** (Topkis, p. 99). Let `g x j` be the profit of firm `j` before wages and let
the profit with the wage functions `w` be `f x j = g x j + ∑ᵢ wᵢ (xᵢ)`. If for every `w` the set of
optimal hiring decisions, the maximizers of `f x j` over `×ᵢ Xᵢ`, is increasing in `j` for the
induced set order, then `g x j` is supermodular in `(x, j)` on `(×ᵢ Xᵢ) × {1, …, m}`. The book
states this for a loose labour market, where these sets describe the optimal matchings; the
implication holds for every labour market. -/
theorem theorem_3_2_2 {ι : Type*} [Fintype ι] {m : ℕ} {X : ι → Multiset ℝ}
    {g : (ι → ℝ) → Fin m → ℝ}
    (h : ∀ w : ι → ℝ → ℝ,
      IncreasingCorrOn (hiringDecisions X fun x j => g x j + ∑ i, w i (x i)) Set.univ) :
    SupermodularOn (fun p : (ι → ℝ) × Fin m => g p.1 p.2) (qualityBox X ×ˢ Set.univ) := by
  classical
  have hbd : ∀ j, ∃ M, ∀ x ∈ qualityBox X, |g x j| ≤ M := fun j => by
    obtain ⟨M, hM⟩ := ((qualityBox_finite X).image fun x => |g x j|).bddAbove
    exact ⟨M, fun x hx => hM ⟨x, hx, rfl⟩⟩
  refine theorem_2_6_2_prod (qualityBox_isSublattice X)
    ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩ (complementarity_diff_iff.2 ?_) ?_
    fun x _ => (strictSupermodularOn_of_linearOrder _ _).supermodularOn
  · intro i x hx a b s t hab hst h1 h2 _ _
    rcases hab.eq_or_lt with rfl | hab
    · exact le_rfl
    by_contra hcon
    rw [not_le] at hcon
    dsimp only at hcon
    obtain ⟨M, hM⟩ := hbd s
    obtain ⟨N, hN⟩ := hbd t
    have hu : Function.update x i a ∈ qualityBox X := update_mem_box hx h1.1
    have hv : Function.update x i b ∈ qualityBox X := update_mem_box hx h2.1
    have hle : Function.update x i a ≤ Function.update x i b := Function.update_mono hab.le
    generalize hc : (g (Function.update x i b) s - g (Function.update x i a) s +
      (g (Function.update x i b) t - g (Function.update x i a) t)) / 2 = c
    have hM0 := (abs_nonneg _).trans (hM _ hu)
    have hN0 := (abs_nonneg _).trans (hN _ hu)
    have hc0 := abs_nonneg c
    obtain ⟨w, hw1, hw2, hw3⟩ := wages_confine x i hab.ne c
      (K := 2 * M + 2 * N + 2 * |c|) (by linarith)
    have hc1 := le_abs_self c
    have hus := abs_le.1 (hM _ hu)
    have hvs := abs_le.1 (hM _ hv)
    have hut := abs_le.1 (hN _ hu)
    have hvt := abs_le.1 (hN _ hv)
    have h3 : Function.update x i b ∈
        hiringDecisions X (fun x j => g x j + ∑ i, w i (x i)) s := by
      refine ⟨hv, fun y hy => ?_⟩
      dsimp only
      by_cases hy1 : y = Function.update x i a
      · rw [hy1, hw1, hw2]
        linarith
      by_cases hy2 : y = Function.update x i b
      · rw [hy2]
      · have h4 := hw3 y hy1 hy2
        have h5 := abs_le.1 (hM _ hy)
        rw [hw2]
        linarith [h5.2, hvs.1]
    have h4 : Function.update x i a ∈
        hiringDecisions X (fun x j => g x j + ∑ i, w i (x i)) t := by
      refine ⟨hu, fun y hy => ?_⟩
      dsimp only
      by_cases hy1 : y = Function.update x i a
      · rw [hy1]
      by_cases hy2 : y = Function.update x i b
      · rw [hy2, hw1, hw2]
        linarith
      · have h4 := hw3 y hy1 hy2
        have h5 := abs_le.1 (hN _ hy)
        rw [hw1]
        linarith [h5.2, hut.1]
    have h5 := (h w trivial trivial hst h3 h4).2
    rw [sup_eq_left.2 hle] at h5
    have h6 := h5.2 _ hu
    dsimp only at h6
    rw [hw1, hw2] at h6
    linarith
  · intro j _
    obtain ⟨M, hM⟩ := hbd j
    refine theorem_2_7_4 (qualityBox_isSublattice X) ⟨4 * M + 2, fun x hx y hy => ?_⟩ ?_
    · have h1 := abs_le.1 (hM x hx)
      have h2 := abs_le.1 (hM y hy)
      linarith [h1.1, h2.2]
    · rintro w ⟨w', hw⟩
      have h1 := (h w').isSublattice (Set.mem_univ j)
      simpa only [hiringDecisions, ← hw] using h1

/-- **Theorem 3.2.2** with the wages subtracted from the profit, `f x j = g x j - ∑ᵢ wᵢ (xᵢ)`. It is
enough that the sets of optimal hiring decisions are increasing for nonnegative wage functions. -/
theorem theorem_3_2_2_net {ι : Type*} [Fintype ι] {m : ℕ} {X : ι → Multiset ℝ}
    {g : (ι → ℝ) → Fin m → ℝ}
    (h : ∀ w : ι → ℝ → ℝ, (∀ i z, 0 ≤ w i z) →
      IncreasingCorrOn (hiringDecisions X fun x j => g x j - ∑ i, w i (x i)) Set.univ) :
    SupermodularOn (fun p : (ι → ℝ) × Fin m => g p.1 p.2) (qualityBox X ×ˢ Set.univ) := by
  refine theorem_3_2_2 fun w => ?_
  have hbd : ∀ i, ∃ M, ∀ z ∈ X i, w i z ≤ M := fun i => by
    obtain ⟨M, hM⟩ := ((X i).finite_toSet.image (w i)).bddAbove
    exact ⟨M, fun z hz => hM ⟨z, hz, rfl⟩⟩
  choose M hM using hbd
  have h1 : ∀ x ∈ qualityBox X,
      ∑ i, |M i - w i (x i)| = ∑ i, M i - ∑ i, w i (x i) := fun x hx => by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ =>
      abs_of_nonneg (sub_nonneg.2 (hM i _ (mem_qualityBox.1 hx i)))
  have h2 : (hiringDecisions X fun x j => g x j + ∑ i, w i (x i)) =
      hiringDecisions X fun x j => g x j - ∑ i, |M i - w i (x i)| := by
    funext j
    ext x
    refine and_congr_right fun hx => forall₂_congr fun y hy => ?_
    dsimp only
    rw [h1 x hx, h1 y hy]
    constructor <;> intro h3 <;> linarith
  rw [h2]
  exact h (fun i z => |M i - w i z|) fun i z => abs_nonneg _

/-- Theorems 3.2.1 and 3.2.2 together (Topkis, pp. 98-99): the profit `g x j` before wages is
supermodular in `(x, j)` exactly when the sets of optimal hiring decisions are increasing in `j` for
all wage functions. -/
theorem claim_3_2_wages_iff {ι : Type*} [Fintype ι] {m : ℕ} {X : ι → Multiset ℝ}
    {g : (ι → ℝ) → Fin m → ℝ} :
    SupermodularOn (fun p : (ι → ℝ) × Fin m => g p.1 p.2) (qualityBox X ×ˢ Set.univ) ↔
      ∀ w : ι → ℝ → ℝ,
        IncreasingCorrOn (hiringDecisions X fun x j => g x j + ∑ i, w i (x i)) Set.univ := by
  refine ⟨fun h w => hiringDecisions_increasing ?_, theorem_3_2_2⟩
  rintro ⟨x, s⟩ hx ⟨y, t⟩ hy
  have h1 := h hx hy
  have h2 := converses_separable_eq (X := fun _ : ι => ℝ) (w := fun x => ∑ i, w i (x i))
    ⟨w, fun _ => rfl⟩ x y
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk] at h1 ⊢
  linarith

end Topkis.MatchingFirm
