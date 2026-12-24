/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TopkisMatchingFirm.MatchingMarket
import TopkisSupermodularFunctions.Maximizers

/-!
# Exchanges of workers between two firms

Topkis, *Supermodularity and Complementarity*, Section 3.2, pp. 97 and 99-101: the matching problem
(3.2.1) and the exchange used in the proofs of Theorems 3.2.3-3.2.5. For firms `j < k` the exchange
gives the better worker of each type to firm `k` and the other one to firm `j`.

* `totalProfit`, `optimalMatchings`, `claim_3_2_optimal_exists`: problem (3.2.1) has a solution.
* `exchange_totalProfit_le`: an exchange does not lower the total profit if `f x j` is supermodular
  in `(x, j)`; `exchange_totalProfit_lt_unordered`, `exchange_totalProfit_lt`: strict versions.
* `claim_3_2_exchange_lexicographic`: the step of the book's proof of Theorem 3.2.3. An exchange at
  the lexicographically greatest pair (firm, type) that violates monotonicity makes the pair
  smaller.
* `claim_3_2_exchange_algorithm`: finitely many exchanges turn any matching into an increasing
  matching, and the total profit never falls. Theorem 3.2.3 follows from this.

The general lemmas are for a set `M` of assignments that is closed under exchanges, which also
covers models where several types of workers come from one pool.
-/

namespace Topkis.MatchingFirm

open Topkis.Lattices Topkis.SupermodularFunctions

/-- The total profit of the `m` firms when firm `j` hires workers with the qualities `x j`, the
objective of (3.2.1) (Topkis, p. 97). -/
def totalProfit {ι : Type*} {m : ℕ} (f : (ι → ℝ) → Fin m → ℝ) (x : Fin m → ι → ℝ) : ℝ :=
  ∑ j, f (x j) j

/-- The **optimal** matchings, the solutions of the matching problem (3.2.1) (Topkis, p. 97). -/
def optimalMatchings {ι : Type*} {m : ℕ} (X : ι → Multiset ℝ) (f : (ι → ℝ) → Fin m → ℝ) :
    Set (Fin m → ι → ℝ) :=
  argmaxOn (totalProfit f) {x | IsMatching X x}

/-- An optimal matching exists, because there are finitely many matchings and at least one
(Topkis, p. 97). -/
theorem claim_3_2_optimal_exists {ι : Type*} [Finite ι] {m : ℕ} {X : ι → Multiset ℝ}
    (hX : ∀ i, m ≤ (X i).card) (f : (ι → ℝ) → Fin m → ℝ) : (optimalMatchings X f).Nonempty :=
  maximizers_nonempty_of_finite (claim_3_2_finitely_many X) (claim_3_2_matching_exists hX)

/-- The exchange between the firms `j` and `k`: firm `k` gets the better worker of each type and
firm `j` the other one (Topkis, p. 99). -/
def exchange {ι : Type*} {m : ℕ} (x : Fin m → ι → ℝ) (j k : Fin m) : Fin m → ι → ℝ :=
  Function.update (Function.update x j (x j ⊓ x k)) k (x j ⊔ x k)

/-- The firm that gets the better workers. -/
theorem exchange_right {ι : Type*} {m : ℕ} (x : Fin m → ι → ℝ) (j k : Fin m) :
    exchange x j k k = x j ⊔ x k := by simp [exchange]

/-- The firm that gets the other workers. -/
theorem exchange_left {ι : Type*} {m : ℕ} (x : Fin m → ι → ℝ) {j k : Fin m} (h : j ≠ k) :
    exchange x j k j = x j ⊓ x k := by simp [exchange, h]

/-- The other firms keep their workers. -/
theorem exchange_of_ne {ι : Type*} {m : ℕ} (x : Fin m → ι → ℝ) {j k l : Fin m} (hj : l ≠ j)
    (hk : l ≠ k) : exchange x j k l = x l := by simp [exchange, hj, hk]

/-- Type by type an exchange does nothing or swaps the workers of the two firms. -/
theorem exchange_apply_cases {ι : Type*} {m : ℕ} (x : Fin m → ι → ℝ) {j k : Fin m} (h : j ≠ k)
    (i : ι) : (∀ l, exchange x j k l i = x l i) ∨
      ∀ l, exchange x j k l i = x (Equiv.swap j k l) i := by
  rcases le_total (x j i) (x k i) with hi | hi
  · refine Or.inl fun l => ?_
    by_cases hk : l = k
    · rw [hk, exchange_right, Pi.sup_apply, sup_eq_right.2 hi]
    by_cases hj : l = j
    · rw [hj, exchange_left x h, Pi.inf_apply, inf_eq_left.2 hi]
    · rw [exchange_of_ne x hj hk]
  · refine Or.inr fun l => ?_
    by_cases hk : l = k
    · rw [hk, exchange_right, Pi.sup_apply, sup_eq_left.2 hi, Equiv.swap_apply_right]
    by_cases hj : l = j
    · rw [hj, exchange_left x h, Pi.inf_apply, inf_eq_right.2 hi, Equiv.swap_apply_left]
    · rw [exchange_of_ne x hj hk, Equiv.swap_apply_of_ne_of_ne hj hk]

/-- An exchange does not change the hired workers of any type. -/
theorem exchange_map_eq {ι : Type*} {m : ℕ} (x : Fin m → ι → ℝ) {j k : Fin m} (h : j ≠ k)
    (i : ι) : (Finset.univ.val.map fun l => exchange x j k l i) =
      Finset.univ.val.map fun l => x l i := by
  rcases exchange_apply_cases x h i with h1 | h1
  · simp only [h1]
  · simp only [h1]
    conv_rhs => rw [← Multiset.map_univ_val_equiv (Equiv.swap j k), Multiset.map_map]
    rfl

/-- An exchange in a matching gives a matching. -/
theorem IsMatching.exchange {ι : Type*} {m : ℕ} {X : ι → Multiset ℝ} {x : Fin m → ι → ℝ}
    (hx : IsMatching X x) {j k : Fin m} (h : j ≠ k) : IsMatching X (exchange x j k) := fun i =>
  (exchange_map_eq x h i).trans_le (hx i)

/-- The change of a sum over the firms by an exchange. -/
theorem exchange_sum_sub {ι : Type*} {m : ℕ} (F : (ι → ℝ) → Fin m → ℝ) (x : Fin m → ι → ℝ)
    {j k : Fin m} (h : j ≠ k) : totalProfit F (exchange x j k) - totalProfit F x =
      F (x j ⊓ x k) j + F (x j ⊔ x k) k - F (x j) j - F (x k) k := by
  have h1 : ∑ l, (F (exchange x j k l) l - F (x l) l) =
      ∑ l ∈ {j, k}, (F (exchange x j k l) l - F (x l) l) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    rw [exchange_of_ne x hl.1 hl.2, sub_self]
  rw [totalProfit, totalProfit, ← Finset.sum_sub_distrib, h1, Finset.sum_pair h,
    exchange_right, exchange_left x h]
  ring

/-- If `f x j` is supermodular in `(x, j)`, an exchange that gives the better workers to the firm
with the larger index does not lower the total profit, inequality (3.2.3) (Topkis, p. 100). -/
theorem exchange_totalProfit_le {ι : Type*} {m : ℕ} {f : (ι → ℝ) → Fin m → ℝ} {A : Set (ι → ℝ)}
    (hf : SupermodularOn (fun p : (ι → ℝ) × Fin m => f p.1 p.2) (A ×ˢ Set.univ))
    {x : Fin m → ι → ℝ} (hx : ∀ j, x j ∈ A) {j k : Fin m} (h : j < k) :
    totalProfit f x ≤ totalProfit f (exchange x j k) := by
  have h1 := exchange_sum_sub f x h.ne
  have h2 := @hf (x j, j) ⟨hx j, trivial⟩ (x k, k) ⟨hx k, trivial⟩
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 h.le, inf_eq_left.2 h.le] at h2
  linarith

/-- If moreover `f x j` is strictly supermodular in `x`, an exchange between firms with unordered
workers raises the total profit (Topkis, p. 100). -/
theorem exchange_totalProfit_lt_unordered {ι : Type*} {m : ℕ} {f : (ι → ℝ) → Fin m → ℝ}
    {A : Set (ι → ℝ)} (hA : IsSublattice A)
    (hf : SupermodularOn (fun p : (ι → ℝ) × Fin m => f p.1 p.2) (A ×ˢ Set.univ))
    (hs : ∀ j, StrictSupermodularOn (fun x => f x j) A)
    {x : Fin m → ι → ℝ} (hx : ∀ j, x j ∈ A) {j k : Fin m} (h : j < k) (h1 : ¬x j ≤ x k)
    (h2 : ¬x k ≤ x j) : totalProfit f x < totalProfit f (exchange x j k) := by
  have h3 := exchange_sum_sub f x h.ne
  have h4 := hs j (hx j) (hx k) h1 h2
  have h5 := @hf (x k, k) ⟨hx k, trivial⟩ (x j ⊔ x k, j) ⟨hA.supClosed (hx j) (hx k), trivial⟩
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 h.le, inf_eq_right.2 h.le,
    sup_eq_right.2 (le_sup_right : x k ≤ x j ⊔ x k),
    inf_eq_left.2 (le_sup_right : x k ≤ x j ⊔ x k)] at h5
  dsimp only at h4
  linarith

/-- If `f x j` is strictly supermodular in `(x, j)`, an exchange raises the total profit whenever
the workers of the firm with the larger index are not already the better ones (Topkis, p. 101). -/
theorem exchange_totalProfit_lt {ι : Type*} {m : ℕ} {f : (ι → ℝ) → Fin m → ℝ} {A : Set (ι → ℝ)}
    (hf : StrictSupermodularOn (fun p : (ι → ℝ) × Fin m => f p.1 p.2) (A ×ˢ Set.univ))
    {x : Fin m → ι → ℝ} (hx : ∀ j, x j ∈ A) {j k : Fin m} (h : j < k) (h1 : ¬x j ≤ x k) :
    totalProfit f x < totalProfit f (exchange x j k) := by
  have h3 := exchange_sum_sub f x h.ne
  have h2 := @hf (x j, j) ⟨hx j, trivial⟩ (x k, k) ⟨hx k, trivial⟩ (fun e => h1 e.1)
    fun e => not_le.2 h e.2
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 h.le, inf_eq_left.2 h.le] at h2
  linarith

/-! ### Exchanges lead to an increasing matching -/

/-- The assignment `y` comes from `x` by one exchange between firms `j < k` for which `xʲ ≤ xᵏ`
fails. -/
def ExchangeStep {ι : Type*} {m : ℕ} (x y : Fin m → ι → ℝ) : Prop :=
  ∃ j k, j < k ∧ ¬x j ≤ x k ∧ y = exchange x j k

/-- An assignment without a possible exchange is increasing. -/
theorem exchange_monotone_of_no_step {ι : Type*} {m : ℕ} {x : Fin m → ι → ℝ}
    (h : ∀ y, ¬ExchangeStep x y) : Monotone x := fun j k hjk => by
  rcases hjk.eq_or_lt with rfl | hlt
  · exact le_rfl
  · by_contra hc
    exact h _ ⟨j, k, hlt, hc, rfl⟩

/-- An exchange raises `∑ⱼ j ∑ᵢ xʲᵢ`. -/
theorem exchange_potential_lt {ι : Type*} [Fintype ι] {m : ℕ} {x y : Fin m → ι → ℝ}
    (h : ExchangeStep x y) : totalProfit (fun z j => (j : ℝ) * ∑ i, z i) x <
      totalProfit (fun z j => (j : ℝ) * ∑ i, z i) y := by
  obtain ⟨j, k, hjk, hc, rfl⟩ := h
  have h1 := exchange_sum_sub (fun z j => ((j : Fin m) : ℝ) * ∑ i, z i) x hjk.ne
  have h2 : ∑ i, (x j ⊓ x k) i + ∑ i, (x j ⊔ x k) i = ∑ i, x j i + ∑ i, x k i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => inf_add_sup (x j i) (x k i)
  have h3 : ∑ i, x k i < ∑ i, (x j ⊔ x k) i := by
    obtain ⟨i, hi⟩ := not_forall.1 hc
    exact Finset.sum_lt_sum (fun i _ => le_sup_right) ⟨i, Finset.mem_univ i, by
      rw [Pi.sup_apply]
      exact lt_sup_of_lt_left (not_le.1 hi)⟩
  have h4 : (j : ℝ) < k := by exact_mod_cast hjk
  have h5 := mul_pos (sub_pos.2 h4) (sub_pos.2 h3)
  have h6 : ∑ i, (x j ⊓ x k) i = ∑ i, x j i + ∑ i, x k i - ∑ i, (x j ⊔ x k) i := by linarith
  rw [h6] at h1
  linarith

/-- In a finite set `M` of assignments that is closed under exchanges, finitely many exchanges lead
from any `x` to an increasing assignment. -/
theorem exchange_reaches_monotone {ι : Type*} [Finite ι] {m : ℕ} {M : Set (Fin m → ι → ℝ)}
    (hfin : M.Finite) (hM : ∀ x ∈ M, ∀ y, ExchangeStep x y → y ∈ M) {x : Fin m → ι → ℝ}
    (hx : x ∈ M) : ∃ y ∈ M, Relation.ReflTransGen ExchangeStep x y ∧ Monotone y := by
  have := Fintype.ofFinite ι
  obtain ⟨y, ⟨hy, hxy⟩, hmax⟩ := maximizers_nonempty_of_finite
    (f := totalProfit fun z j => (j : ℝ) * ∑ i, z i)
    (S := {y | y ∈ M ∧ Relation.ReflTransGen ExchangeStep x y})
    (hfin.subset fun _ h => h.1) ⟨x, hx, .refl⟩
  refine ⟨y, hy, hxy, exchange_monotone_of_no_step fun z hz => ?_⟩
  exact not_le.2 (exchange_potential_lt hz) (hmax z ⟨hM y hy z hz, hxy.tail hz⟩)

/-- Exchanges do not lower the total profit if `f x j` is supermodular in `(x, j)`. -/
theorem exchange_totalProfit_le_of_reaches {ι : Type*} {m : ℕ} {f : (ι → ℝ) → Fin m → ℝ}
    {A : Set (ι → ℝ)} (hA : IsSublattice A)
    (hf : SupermodularOn (fun p : (ι → ℝ) × Fin m => f p.1 p.2) (A ×ˢ Set.univ))
    {x y : Fin m → ι → ℝ} (hx : ∀ j, x j ∈ A) (h : Relation.ReflTransGen ExchangeStep x y) :
    (∀ j, y j ∈ A) ∧ totalProfit f x ≤ totalProfit f y := by
  induction h with
  | refl => exact ⟨hx, le_rfl⟩
  | tail _ h2 ih =>
    obtain ⟨j, k, hjk, _, rfl⟩ := h2
    refine ⟨fun l => ?_, ih.2.trans (exchange_totalProfit_le hf ih.1 hjk)⟩
    by_cases hk : l = k
    · rw [hk, exchange_right]
      exact hA.supClosed (ih.1 j) (ih.1 k)
    by_cases hj : l = j
    · rw [hj, exchange_left _ hjk.ne]
      exact hA.infClosed (ih.1 j) (ih.1 k)
    · rw [exchange_of_ne _ hj hk]
      exact ih.1 l

/-- The exchange argument as an algorithm (Topkis, pp. 99-100). Starting from any matching, finitely
many exchanges between two firms lead to an increasing matching. If `f x j` is supermodular in
`(x, j)`, the total profit at the end is at least the total profit at the start. -/
theorem claim_3_2_exchange_algorithm {ι : Type*} [Finite ι] {m : ℕ} {X : ι → Multiset ℝ}
    {f : (ι → ℝ) → Fin m → ℝ}
    (hf : SupermodularOn (fun p : (ι → ℝ) × Fin m => f p.1 p.2) (qualityBox X ×ˢ Set.univ))
    {x : Fin m → ι → ℝ} (hx : IsMatching X x) :
    ∃ y, IsIncreasingMatching X y ∧ Relation.ReflTransGen ExchangeStep x y ∧
      totalProfit f x ≤ totalProfit f y := by
  obtain ⟨y, hy, hxy, hmono⟩ := exchange_reaches_monotone (claim_3_2_finitely_many X)
    (fun z hz w ⟨j, k, hjk, _, hw⟩ => hw ▸ IsMatching.exchange hz hjk.ne) hx
  exact ⟨y, ⟨hy, hmono⟩, hxy,
    (exchange_totalProfit_le_of_reaches (qualityBox_isSublattice X) hf hx.mem_box hxy).2⟩

/-! ### The lexicographic argument -/

/-- The pair of firm `j` and type `i` **violates** monotonicity when a firm with a smaller index has
a better worker of type `i`, that is, `xʲᵢ < max_{k < j} xᵏᵢ` (Topkis, p. 99). -/
def ViolatesAt {ι : Type*} {m : ℕ} (x : Fin m → ι → ℝ) (j : Fin m) (i : ι) : Prop :=
  ∃ k < j, x j i < x k i

/-- An assignment is increasing exactly when there is no violating pair. -/
theorem claim_3_2_monotone_iff_no_violation {ι : Type*} {m : ℕ} {x : Fin m → ι → ℝ} :
    Monotone x ↔ ∀ j i, ¬ViolatesAt x j i := by
  constructor
  · rintro h j i ⟨k, hk, hlt⟩
    exact not_le.2 hlt (h hk.le i)
  · intro h k j hkj i
    rcases hkj.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact not_lt.1 fun hc => h j i ⟨k, hlt, hc⟩

/-- The step of the proof of Theorem 3.2.3 (Topkis, pp. 99-100). Order the types of workers. Let
`(j, i)` be the lexicographically greatest pair that violates monotonicity, and let firm `k < j`
have the best worker of type `i` among the firms before `j`. After the exchange between `k` and `j`
every violating pair is lexicographically smaller than `(j, i)`. -/
theorem claim_3_2_exchange_lexicographic {ι : Type*} [LinearOrder ι] {m : ℕ}
    {x : Fin m → ι → ℝ} {j k : Fin m} {i : ι} (hkj : k < j)
    (hk : ∀ l < j, x l i ≤ x k i)
    (hmax : ∀ j' i', ViolatesAt x j' i' → j' < j ∨ j' = j ∧ i' ≤ i) :
    ∀ j' i', ViolatesAt (exchange x k j) j' i' → j' < j ∨ j' = j ∧ i' < i := by
  rintro j' i' ⟨l, hl, hlt⟩
  rcases lt_trichotomy j' j with h | rfl | h
  · exact Or.inl h
  · refine Or.inr ⟨rfl, not_le.1 fun hi => ?_⟩
    rw [exchange_right, Pi.sup_apply] at hlt
    have h1 : exchange x k j' l i' ≤ x l i' := by
      by_cases hlk : l = k
      · rw [hlk, exchange_left x hkj.ne]
        exact inf_le_left
      · rw [exchange_of_ne x hlk hl.ne]
    have h2 : x l i' ≤ x k i' ⊔ x j' i' := by
      rcases hi.eq_or_lt with rfl | hi
      · exact (hk l hl).trans le_sup_left
      · refine le_sup_of_le_right (not_lt.1 fun hc => ?_)
        rcases hmax j' i' ⟨l, hl, hc⟩ with h3 | h3
        · exact lt_irrefl _ h3
        · exact not_le.2 hi h3.2
    exact not_le.2 hlt (h1.trans h2)
  · exfalso
    have h0 : ∀ l' < j', x l' i' ≤ x j' i' := fun l' hl' => not_lt.1 fun hc => by
      rcases hmax j' i' ⟨l', hl', hc⟩ with h3 | h3
      · exact lt_asymm h h3
      · exact h.ne' h3.1
    rw [exchange_of_ne x (hkj.trans h).ne' h.ne'] at hlt
    refine not_le.2 hlt ?_
    rcases exchange_apply_cases x hkj.ne i' with h1 | h1
    · rw [h1]
      exact h0 l hl
    · rw [h1]
      refine h0 _ ?_
      by_cases hlk : l = k
      · rw [hlk, Equiv.swap_apply_left]
        exact h
      by_cases hlj : l = j
      · rw [hlj, Equiv.swap_apply_right]
        exact hkj.trans h
      · rwa [Equiv.swap_apply_of_ne_of_ne hlk hlj]

end Topkis.MatchingFirm
