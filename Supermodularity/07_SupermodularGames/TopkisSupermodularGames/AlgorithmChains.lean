/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card
import Mathlib.Order.Height
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TopkisSupermodularGames.Definitions

/-!
# The number of elements of a chain, and the iteration bounds of Section 4.3

Topkis, *Supermodularity and Complementarity*, pp. 187-188 and 193. The bounds on the number of
iterations of Algorithms 4.3.1 and 4.3.2 use an upper bound `q` on the number of elements of the
chains in a set (`ChainBound`); the smallest such `q` is `IsChainNumber`.

* The chains in a product: `claim_4_3_product_chainBound`, `claim_4_3_product_chainNumber`.
* The bounds and what happens to them when one element is added to `Sᵢ`.
* The remark on p. 188 that `q ^ n` bounds the number of feasible joint strategies is false if `q`
  bounds the chains in `Sᵢ` only: `claim_4_3_1_strategies_bound_printed_false`.
-/

namespace Topkis.SupermodularGames

/-- `q` is an upper bound on the number of elements in any chain contained in `A`. -/
def ChainBound {α : Type*} [LE α] (A : Set α) (q : ℕ) : Prop :=
  ∀ C ⊆ A, IsChain (· ≤ ·) C → C.encard ≤ q

/-- `q` is the largest number of elements of a chain contained in `A`. -/
def IsChainNumber {α : Type*} [LE α] (A : Set α) (q : ℕ) : Prop :=
  ChainBound A q ∧ ∃ C ⊆ A, IsChain (· ≤ ·) C ∧ C.encard = q

/-- A chain bound holds for subsets. -/
theorem ChainBound.mono {α : Type*} [LE α] {A B : Set α} {q : ℕ} (h : ChainBound B q)
    (hAB : A ⊆ B) : ChainBound A q := fun C hC => h C (hC.trans hAB)

/-- The number of elements of a set bounds the number of elements of its chains. -/
theorem chainBound_of_encard_le {α : Type*} [LE α] {A : Set α} {q : ℕ} (h : A.encard ≤ q) :
    ChainBound A q := fun _ hC _ => (Set.encard_le_encard hC).trans h

/-- A chain bound of a nonempty set is positive. -/
theorem ChainBound.pos {α : Type*} [Preorder α] {A : Set α} {q : ℕ} (h : ChainBound A q)
    (hA : A.Nonempty) : 1 ≤ q := by
  obtain ⟨a, ha⟩ := hA
  have := h {a} (Set.singleton_subset_iff.2 ha) (Set.subsingleton_singleton.isChain)
  rw [Set.encard_singleton] at this
  exact_mod_cast this

/-- A finite set has a chain number. -/
theorem exists_isChainNumber {α : Type*} [LE α] {A : Set α} (hA : A.Finite) :
    ∃ q, IsChainNumber A q := by
  obtain ⟨C, hC, h1, h2⟩ := Set.exists_eq_chainHeight_of_finite A (· ≤ ·) hA
  have h3 := (hA.subset hC).cast_ncard_eq
  refine ⟨C.ncard, fun D hD hD' => ?_, C, hC, h2, h3.symm⟩
  rw [h3, h1]
  exact Set.encard_le_chainHeight_of_isChain A D hD hD'

/-- The chain number is the least chain bound. -/
theorem IsChainNumber.le {α : Type*} [LE α] {A : Set α} {q r : ℕ} (h : IsChainNumber A q)
    (hr : ChainBound A r) : q ≤ r := by
  obtain ⟨C, hC, h1, h2⟩ := h.2
  have := hr C hC h1
  rw [h2] at this
  exact_mod_cast this

/-- If the chains in each `Aᵢ` have at most `qᵢ` elements, then the chains in the direct product
have at most `∑ᵢ (qᵢ - 1) + 1` elements (Topkis, p. 193). -/
theorem claim_4_3_product_chainBound {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PartialOrder (X i)] {A : ∀ i, Set (X i)} {q : ι → ℕ} (h : ∀ i, ChainBound (A i) (q i)) :
    ChainBound (Set.univ.pi A) (∑ i, (q i - 1) + 1) := by
  classical
  intro C hC hch
  rcases C.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · simp
  let P : ∀ i, Set (X i) := fun i => (fun x => x i) '' C
  have hP : ∀ i, (P i).Finite ∧ (P i).ncard ≤ q i := fun i => by
    refine Set.encard_le_coe_iff_finite_ncard_le.1 (h i _ ?_ ?_)
    · rintro _ ⟨x, hx, rfl⟩
      exact hC hx i trivial
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _
      rcases hch.total hx hy with h | h
      · exact Or.inl (h i)
      · exact Or.inr (h i)
  let r : (∀ i, X i) → ℕ := fun x => ∑ i, (P i ∩ {b | b < x i}).ncard
  have hlt : ∀ x ∈ C, ∀ y ∈ C, x < y → r x < r y := by
    intro x hx y _ hxy
    obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 hxy
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · exact Set.ncard_le_ncard (fun b hb => ⟨hb.1, lt_of_lt_of_le hb.2 (hle j)⟩)
        ((hP j).1.subset Set.inter_subset_left)
    · refine Set.ncard_lt_ncard ⟨fun b hb => ⟨hb.1, lt_trans hb.2 hi⟩, fun hs => ?_⟩
        ((hP i).1.subset Set.inter_subset_left)
      exact lt_irrefl _ (hs (⟨⟨x, hx, rfl⟩, hi⟩ : x i ∈ P i ∩ {b | b < y i})).2
  have hr : ∀ x ∈ C, r x ≤ ∑ i, (q i - 1) := fun x hx => by
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : (P i ∩ {b | b < x i}).ncard < (P i).ncard := by
      refine Set.ncard_lt_ncard ⟨Set.inter_subset_left, fun hs => ?_⟩ (hP i).1
      exact lt_irrefl _ (hs (⟨x, hx, rfl⟩ : x i ∈ P i)).2
    have h2 := (hP i).2
    omega
  have hinj : Set.InjOn r C := by
    intro x hx y hy hxy
    by_contra hne
    rcases hch.total hx hy with h | h
    · exact (hlt x hx y hy (lt_of_le_of_ne h hne)).ne hxy
    · exact (hlt y hy x hx (lt_of_le_of_ne h (Ne.symm hne))).ne' hxy
  have := Set.encard_le_encard_of_injOn (t := ↑(Finset.range (∑ i, (q i - 1) + 1)))
    (fun x hx => by simpa [Nat.lt_succ_iff] using hr x hx) hinj
  rwa [Set.encard_coe_eq_coe_finsetCard, Finset.card_range] at this

/-- Finite nonempty chains `Cᵢ` give a chain with `∑ᵢ (|Cᵢ| - 1) + 1` elements in their product. -/
theorem chain_exists_product {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, PartialOrder (X i)]
    (n : ℕ) : ∀ C : ∀ i, Finset (X i), (∀ i, (C i).Nonempty) →
      (∀ i, IsChain (· ≤ ·) (C i : Set (X i))) → ∑ i, ((C i).card - 1) = n →
      ∃ D : Finset (∀ i, X i), (∀ x ∈ D, ∀ i, x i ∈ C i) ∧
        IsChain (· ≤ ·) (D : Set (∀ i, X i)) ∧ D.card = n + 1 := by
  classical
  induction n with
  | zero =>
    intro C hne _ _
    choose c hc using hne
    refine ⟨{c}, fun x hx => ?_, ?_, by simp⟩
    · rw [Finset.mem_singleton.1 hx]; exact hc
    · rw [Finset.coe_singleton]; exact Set.subsingleton_singleton.isChain
  | succ n ih =>
    intro C hne hch hsum
    have htop : ∀ i, ∃ t ∈ C i, ∀ x ∈ C i, x ≤ t := fun i => by
      obtain ⟨t, ht⟩ := (C i).exists_maximal (hne i)
      refine ⟨t, ht.1, fun x hx => ?_⟩
      rcases (hch i).total (Finset.mem_coe.2 hx) (Finset.mem_coe.2 ht.1) with h | h
      · exact h
      · exact ht.2 hx h
    choose t ht htop using htop
    obtain ⟨i, hi⟩ : ∃ i, 0 < (C i).card - 1 := by
      by_contra hcon
      push Not at hcon
      have : ∑ i, ((C i).card - 1) = 0 :=
        Finset.sum_eq_zero fun i _ => Nat.le_zero.1 (hcon i)
      omega
    have hcard : ((C i).erase (t i)).card = (C i).card - 1 := Finset.card_erase_of_mem (ht i)
    have hsub : ∀ j, Function.update C i ((C i).erase (t i)) j ⊆ C j := fun j => by
      by_cases hj : j = i
      · subst hj; simpa using Finset.erase_subset _ _
      · simp [hj]
    obtain ⟨D, hD, hDch, hDcard⟩ := ih (Function.update C i ((C i).erase (t i))) (fun j => by
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self, ← Finset.card_pos]
          omega
        · simpa [hj] using hne j) (fun j => (hch j).mono (Finset.coe_subset.2 (hsub j))) (by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum ⊢
        have : ∑ j ∈ Finset.univ.erase i,
            ((Function.update C i ((C i).erase (t i)) j).card - 1) =
            ∑ j ∈ Finset.univ.erase i, ((C j).card - 1) :=
          Finset.sum_congr rfl fun j hj => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [this, Function.update_self]
        omega)
    have hle : ∀ x ∈ D, x ≤ t := fun x hx j => htop j _ (hsub j (hD x hx j))
    have hnot : t ∉ D := fun h => by simpa using hD t h i
    refine ⟨insert t D, fun x hx j => ?_, ?_, by rw [Finset.card_insert_of_notMem hnot, hDcard]⟩
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ht j
      · exact hsub j (hD x hx j)
    · rw [Finset.coe_insert]
      exact hDch.insert fun x hx _ => Or.inr (hle x hx)

/-- The bound `∑ᵢ (qᵢ - 1) + 1` is attained: it is the largest number of elements of a chain in the
direct product if each `qᵢ` is that of the nonempty set `Aᵢ`. -/
theorem claim_4_3_product_chainNumber {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PartialOrder (X i)] {A : ∀ i, Set (X i)} {q : ι → ℕ} (hA : ∀ i, (A i).Nonempty)
    (h : ∀ i, IsChainNumber (A i) (q i)) :
    IsChainNumber (Set.univ.pi A) (∑ i, (q i - 1) + 1) := by
  classical
  refine ⟨claim_4_3_product_chainBound fun i => (h i).1, ?_⟩
  choose C hC hch hq using fun i => (h i).2
  have hfin : ∀ i, (C i).Finite := fun i => Set.finite_of_encard_eq_coe (hq i)
  have hcard : ∀ i, (hfin i).toFinset.card = q i := fun i => by
    have := (hfin i).encard_eq_coe_toFinset_card
    rw [hq i] at this
    exact_mod_cast this.symm
  obtain ⟨D, hD, hDch, hDcard⟩ := chain_exists_product (∑ i, (q i - 1))
    (fun i => (hfin i).toFinset) (fun i => by
      rw [← Finset.card_pos, hcard i]
      exact (h i).1.pos (hA i))
    (fun i => by simpa using hch i) (by simp only [hcard])
  refine ⟨D, fun x hx i _ => hC i ((hfin i).mem_toFinset.1 (hD x hx i)), hDch, ?_⟩
  rw [Set.encard_coe_eq_coe_finsetCard, hDcard]

/-- Adding one element to a set increases its chain number by `0` or `1`. -/
theorem claim_4_3_chainNumber_insert {α : Type*} [LE α] {A : Set α} {a : α} {q r : ℕ}
    (hq : IsChainNumber A q) (hr : IsChainNumber (insert a A) r) : r = q ∨ r = q + 1 := by
  have h1 : q ≤ r := hq.le (hr.1.mono (Set.subset_insert a A))
  have h2 : r ≤ q + 1 := by
    obtain ⟨C, hC, hch, hc⟩ := hr.2
    have h3 := hq.1 (C \ {a}) (fun x hx => (hC hx.1).resolve_left hx.2) (hch.mono Set.sdiff_subset)
    have h4 : C.encard ≤ (C \ {a}).encard + 1 :=
      (Set.encard_le_encard fun x hx => (em (x = a)).imp id fun h => ⟨hx, h⟩).trans
        (Set.encard_insert_le _ a)
    rw [hc] at h4
    have h5 := h4.trans (add_le_add_left h3 1)
    exact_mod_cast h5
  omega

/-- The bound of Theorem 4.3.1(d) on the number of iterations of step (b) of Algorithm 4.3.1. -/
def roundRobinBound (n : ℕ) (q : Fin n → ℕ) : ℤ :=
  ((n : ℤ) - 1) * (∑ i, (q i : ℤ)) - (n : ℤ) ^ 2 + n + 1

/-- The two forms of the bound: `(n - 1) ∑ᵢ (qᵢ - 1) + 1` (Topkis, p. 188). -/
theorem claim_4_3_1_bound_forms (n : ℕ) (q : Fin n → ℕ) :
    roundRobinBound n q = ((n : ℤ) - 1) * (∑ i, ((q i : ℤ) - 1)) + 1 := by
  rw [roundRobinBound, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

/-- If `qᵢ = q` for each player, then the bound is `(n² - n) (q - 1) + 1` (Topkis, p. 188). -/
theorem claim_4_3_1_bound_const (n q : ℕ) :
    roundRobinBound n (fun _ => q) = ((n : ℤ) ^ 2 - n) * ((q : ℤ) - 1) + 1 := by
  rw [claim_4_3_1_bound_forms]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Adding one element to `Sₕ` adds `∏_{i ≠ h} |Sᵢ|` elements to the finite set `S = ×ᵢ Sᵢ`
(Topkis, pp. 188 and 193). -/
theorem claim_4_3_add_element_card {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    {A : ∀ i, Set (X i)} (hA : ∀ i, (A i).Finite) {h : ι} {a : X h} (ha : a ∉ A h) :
    (Set.univ.pi (Function.update A h (insert a (A h)))).ncard =
      (Set.univ.pi A).ncard + ∏ i ∈ Finset.univ.erase h, (A i).ncard := by
  have key : ∀ B : ∀ i, Set (X i), (Set.univ.pi B).ncard = ∏ i, (B i).ncard := fun B => by
    simp only [Set.ncard_def, Set.encard_pi_eq_prod_encard]
    exact map_prod ENat.toNatHom _ _
  rw [key, key, ← Finset.mul_prod_erase _ _ (Finset.mem_univ h),
    ← Finset.mul_prod_erase (a := h) Finset.univ (fun i => (A i).ncard) (Finset.mem_univ h)]
  have : ∏ i ∈ Finset.univ.erase h, (Function.update A h (insert a (A h)) i).ncard =
      ∏ i ∈ Finset.univ.erase h, (A i).ncard :=
    Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [this, Function.update_self, Set.ncard_insert_of_notMem ha (hA h)]
  ring

/-- Adding one element to `Sₕ` increases the bound of Theorem 4.3.1(d) by `n - 1` or by `0`
(Topkis, p. 188). Here `qᵢ` is the largest number of elements of a chain in `Sᵢ`. -/
theorem claim_4_3_1_bound_add_element {n : ℕ} {X : Fin n → Type*} [∀ i, LE (X i)]
    {A : ∀ i, Set (X i)} {q : Fin n → ℕ} {h : Fin n} {a : X h} {r : ℕ}
    (hq : IsChainNumber (A h) (q h)) (hr : IsChainNumber (insert a (A h)) r) :
    roundRobinBound n (Function.update q h r) = roundRobinBound n q + ((n : ℤ) - 1) ∨
      roundRobinBound n (Function.update q h r) = roundRobinBound n q := by
  have hs : ∑ i, ((Function.update q h r i : ℕ) : ℤ) = (∑ i, (q i : ℤ)) - q h + r := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h),
      ← Finset.add_sum_erase (a := h) Finset.univ (fun i => (q i : ℤ)) (Finset.mem_univ h)]
    have : ∑ i ∈ Finset.univ.erase h, ((Function.update q h r i : ℕ) : ℤ) =
        ∑ i ∈ Finset.univ.erase h, (q i : ℤ) :=
      Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [this, Function.update_self]
    ring
  unfold roundRobinBound
  rw [hs]
  rcases claim_4_3_chainNumber_insert hq hr with h1 | h1
  · right; rw [h1]; ring
  · left; rw [h1]; push_cast; ring

/-- Adding one element to `Sₕ` increases the bound `q - 1` of Theorem 4.3.3(d) by `0` or by `1`
(Topkis, p. 193). Here `q` is the largest number of elements of a chain in `S = ×ᵢ Sᵢ`. -/
theorem claim_4_3_3_bound_add_element {ι : Type*} [Finite ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, PartialOrder (X i)] {A : ∀ i, Set (X i)} (hA : ∀ i, (A i).Finite)
    (hne : ∀ i, (A i).Nonempty) {h : ι} {a : X h} {q r : ℕ}
    (hq : IsChainNumber (Set.univ.pi A) q)
    (hr : IsChainNumber (Set.univ.pi (Function.update A h (insert a (A h)))) r) :
    r - 1 = q - 1 ∨ r - 1 = q - 1 + 1 := by
  cases nonempty_fintype ι
  choose c hc using fun i => exists_isChainNumber (hA i)
  obtain ⟨d, hd⟩ := exists_isChainNumber ((hA h).insert a)
  have h1 := claim_4_3_product_chainNumber hne hc
  have h2 : IsChainNumber (Set.univ.pi (Function.update A h (insert a (A h))))
      (∑ i, (Function.update c h d i - 1) + 1) := by
    refine claim_4_3_product_chainNumber (fun i => ?_) fun i => ?_
    · by_cases hi : i = h
      · subst hi; simp
      · simpa [hi] using hne i
    · by_cases hi : i = h
      · subst hi; simpa using hd
      · simpa [hi] using hc i
  have h3 : q = ∑ i, (c i - 1) + 1 := le_antisymm (hq.le h1.1) (h1.le hq.1)
  have h4 : r = ∑ i, (Function.update c h d i - 1) + 1 := le_antisymm (hr.le h2.1) (h2.le hr.1)
  have h5 : ∑ i ∈ Finset.univ.erase h, (Function.update c h d i - 1) =
      ∑ i ∈ Finset.univ.erase h, (c i - 1) :=
    Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h), h5, Function.update_self] at h4
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h)] at h3
  have h6 := (hc h).1.pos (hne h)
  rcases claim_4_3_chainNumber_insert (hc h) hd with h7 | h7 <;> omega

/-- Both cases occur: adding `1` to `{0}` increases the largest number of elements of a chain, and
adding `(0, 1)` to `{(0, 0), (1, 0), (1, 1)}` does not. All four sets are sublattices. -/
theorem claim_4_3_add_element_cases :
    (IsChainNumber ({0} : Set ℝ) 1 ∧ IsChainNumber (insert 1 {0} : Set ℝ) 2) ∧
    IsChainNumber ({(0, 0), (1, 0), (1, 1)} : Set (ℝ × ℝ)) 3 ∧
      IsChainNumber (insert (0, 1) {(0, 0), (1, 0), (1, 1)} : Set (ℝ × ℝ)) 3 := by
  have hch : IsChain (· ≤ ·) ({(0, 0), (1, 0), (1, 1)} : Set (ℝ × ℝ)) := by
    rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) _ <;> simp
  have hcard : ({(0, 0), (1, 0), (1, 1)} : Set (ℝ × ℝ)).encard = 3 := by
    rw [Set.encard_insert_of_notMem (by simp), Set.encard_pair (by simp)]
    norm_num
  have h01 : ((insert 1 {0} : Set ℝ)).encard = 2 := Set.encard_pair one_ne_zero
  refine ⟨⟨⟨chainBound_of_encard_le (by simp), _, subset_rfl,
    Set.subsingleton_singleton.isChain, by simp⟩, chainBound_of_encard_le h01.le, _, subset_rfl,
    fun x _ y _ _ => le_total x y, h01⟩, ⟨chainBound_of_encard_le hcard.le, _, subset_rfl, hch,
    hcard⟩, fun C hC hC' => ?_, _, Set.subset_insert _ _, hch, hcard⟩
  by_cases h : ((0, 1) : ℝ × ℝ) ∈ C
  · have h2 : C ⊆ {(0, 1), (0, 0), (1, 1)} := fun x hx => by
      rcases hC hx with rfl | rfl | rfl | rfl
      · simp
      · simp
      · exfalso
        rcases hC'.total h hx with h3 | h3
        · exact absurd h3.2 (by norm_num)
        · exact absurd h3.1 (by norm_num)
      · simp
    refine (Set.encard_le_encard h2).trans ?_
    rw [Set.encard_insert_of_notMem (by simp), Set.encard_pair (by simp)]
    norm_num
  · exact (Set.encard_le_encard fun x hx => (hC hx).resolve_left fun h' => h (h' ▸ hx)).trans
      hcard.le

/-- If each `Sᵢ` has at most `q` elements, then `S` has at most `q ^ n` elements: the corrected
remark on p. 188 of Topkis. -/
theorem claim_4_3_1_strategies_bound {n : ℕ} {X : Fin n → Type*} {S : Set (∀ i, X i)} {q : ℕ}
    (h : ∀ i, ((fun x : ∀ i, X i => x i) '' S).encard ≤ q) : S.encard ≤ q ^ n := by
  have h1 : S ⊆ Set.univ.pi fun i => (fun x : ∀ i, X i => x i) '' S := fun x hx i _ => ⟨x, hx, rfl⟩
  refine (Set.encard_le_encard h1).trans ?_
  rw [Set.encard_pi_eq_prod_encard]
  refine (Finset.prod_le_prod fun i _ => h i).trans ?_
  simp

/-- The two-element set `{0, 1}` has chain number `2`. -/
theorem chain_zero_one : IsChainNumber ({0, 1} : Set ℝ) 2 :=
  ⟨chainBound_of_encard_le (Set.encard_pair zero_ne_one).le, _, subset_rfl,
    fun x _ y _ _ => le_total x y, Set.encard_pair zero_ne_one⟩

/-- On p. 188 `q ^ n` is called an upper bound on the number of feasible joint strategies when `q`
bounds the number of elements of the chains in each `Sᵢ` and `S = ×ᵢ Sᵢ` is finite. This is false:
for `Sᵢ = {0, 1}²` the chains have at most `q = 3` elements, but `S` has `4 ^ n` elements. -/
theorem claim_4_3_1_strategies_bound_printed_false (n : ℕ) (hn : 1 ≤ n) :
    ∃ A : Fin n → Set (Fin 2 → ℝ), (∀ i, ChainBound (A i) 3) ∧ (Set.univ.pi A).encard = 4 ^ n ∧
      (3 : ℕ∞) ^ n < (Set.univ.pi A).encard := by
  have h1 : (Set.univ.pi fun _ : Fin 2 => ({0, 1} : Set ℝ)).encard = 4 := by
    rw [Set.encard_pi_eq_prod_encard, Fin.prod_univ_two, Set.encard_pair zero_ne_one]
    norm_num
  have h2 : (Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin 2 => ({0, 1} : Set ℝ)).encard =
      4 ^ n := by
    rw [Set.encard_pi_eq_prod_encard]
    simp [h1]
  refine ⟨fun _ => Set.univ.pi fun _ : Fin 2 => {0, 1}, fun _ => ?_, h2, ?_⟩
  · simpa using claim_4_3_product_chainBound (ι := Fin 2) fun _ => chain_zero_one.1
  · rw [h2]
    exact_mod_cast Nat.pow_lt_pow_left (by norm_num : 3 < 4) (by omega)

/-- The bound `∑ᵢ (qᵢ - 1)` on the number of iterations of Algorithm 4.3.2 is proportional to the
number of players if `qᵢ = q` for each `i` (Topkis, p. 193). -/
theorem claim_4_3_3_bound_const (n q : ℕ) : ∑ _i : Fin n, (q - 1) = n * (q - 1) := by simp

/-- If `S` is a set of integer vectors `z` with `aⱼ ≤ zⱼ ≤ bⱼ`, then each chain in `S` has at most
`∑ⱼ (bⱼ - aⱼ) + 1` elements, and `S` can have as many as `∏ⱼ (bⱼ - aⱼ + 1)` elements: the set of all
such vectors does, and no other such `S` has more (Topkis, p. 193). -/
theorem claim_4_3_integer_box {m : ℕ} {a b : Fin m → ℤ} (hab : a ≤ b) :
    let B : Set (Fin m → ℝ) := {z | ∀ j, ∃ w : ℤ, z j = w ∧ a j ≤ w ∧ w ≤ b j}
    (∀ S ⊆ B, ∀ C ⊆ S, IsChain (· ≤ ·) C →
      C.Finite ∧ (C.ncard : ℤ) ≤ ∑ j, (b j - a j) + 1) ∧
    (B.ncard : ℤ) = ∏ j, (b j - a j + 1) ∧ ∀ S ⊆ B, S.ncard ≤ B.ncard := by
  intro B
  let A : Fin m → Set ℝ := fun j => (fun w : ℤ => (w : ℝ)) '' (Finset.Icc (a j) (b j) : Set ℤ)
  have hB : B = Set.univ.pi A := by
    ext z
    simp only [B, A, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_image, Finset.coe_Icc,
      Set.mem_Icc]
    exact forall_congr' fun j => exists_congr fun w =>
      ⟨fun h => ⟨h.2, h.1.symm⟩, fun h => ⟨h.2.symm, h.1⟩⟩
  have hA : ∀ j, (A j).encard = ((b j + 1 - a j).toNat : ℕ) := fun j => by
    rw [Set.InjOn.encard_image Int.cast_injective.injOn, Set.encard_coe_eq_coe_finsetCard,
      Int.card_Icc]
  have hz : ∀ j, (((b j + 1 - a j).toNat : ℕ) : ℤ) = b j - a j + 1 := fun j => by
    have := hab j
    rw [Int.toNat_of_nonneg (by linarith)]
    ring
  have hcard : B.encard = ((∏ j, (b j + 1 - a j).toNat : ℕ) : ℕ∞) := by
    rw [hB, Set.encard_pi_eq_prod_encard]
    simp only [hA]
    exact (map_prod (Nat.castRingHom ℕ∞) _ _).symm
  have hfin : B.Finite := Set.finite_of_encard_eq_coe hcard
  refine ⟨fun S hS C hC hch => ⟨hfin.subset (hC.trans hS), ?_⟩, ?_, fun S hS =>
    Set.ncard_le_ncard hS hfin⟩
  · have h1 := claim_4_3_product_chainBound (fun j => chainBound_of_encard_le (hA j).le) C
      (by rw [← hB]; exact hC.trans hS) hch
    have h2 := (Set.encard_le_coe_iff_finite_ncard_le.1 h1).2
    have h3 : ((∑ j, ((b j + 1 - a j).toNat - 1) + 1 : ℕ) : ℤ) = ∑ j, (b j - a j) + 1 := by
      rw [Nat.cast_add, Nat.cast_sum, Nat.cast_one]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have h4 : a j ≤ b j := hab j
      omega
    rw [← h3]
    exact_mod_cast h2
  · rw [Set.ncard_def, hcard, ENat.toNat_natCast, Nat.cast_prod]
    exact Finset.prod_congr rfl fun j _ => hz j

end Topkis.SupermodularGames
