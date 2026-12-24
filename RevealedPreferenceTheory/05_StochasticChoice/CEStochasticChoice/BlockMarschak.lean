/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEStochasticChoice.StochasticPreferences
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block-Marschak polynomials

Chambers and Echenique, *Revealed Preference Theory*, §7.1, pp. 97-101: the Block-Marschak
polynomials, Lemma 7.4, Proposition 7.3 with its equation (7.1), and footnote 2.

Lemma 7.4 (II) fails for `A = ∅` and for `A = X` (`lemma_7_4_II_printed_false`). It holds for all
other `A` (`lemma_7_4_II`), and `lemma_7_4_II_empty` and `lemma_7_4_II_univ` give the two sides in
the exceptional cases.
-/

namespace CE.StochasticChoice

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The **Block-Marschak polynomial** `K_{x,A}` (Chambers-Echenique, p. 97). -/
def blockMarschak (P : Finset X → X → ℝ) (x : X) (A : Finset X) : ℝ :=
  ∑ i ∈ Finset.range (A.card + 1), (-1) ^ (A.card - i) * ∑ C ∈ A.powersetCard i, P Cᶜ x

/-- The Block-Marschak polynomial as one alternating sum over the subsets of `A`. -/
theorem blockMarschak_eq_sum_powerset (P : Finset X → X → ℝ) (x : X) (A : Finset X) :
    blockMarschak P x A = ∑ C ∈ A.powerset, (-1) ^ (A.card - C.card) * P Cᶜ x := by
  rw [Finset.sum_powerset, blockMarschak]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun C hC => by rw [(Finset.mem_powersetCard.1 hC).2]

/-- `K_{x,∅} = P_X(x)`. -/
theorem blockMarschak_empty (P : Finset X → X → ℝ) (x : X) :
    blockMarschak P x ∅ = P Finset.univ x := by
  simp [blockMarschak_eq_sum_powerset]

/-- **The polynomial of a singleton** (p. 97): `K_{x,{y}} = P_{X \ {y}}(x) - P_X(x)`. -/
theorem claim_7_1_blockMarschak_singleton (P : Finset X → X → ℝ) (x y : X) :
    blockMarschak P x {y} = P (Finset.univ \ {y}) x - P Finset.univ x := by
  have h : ({y} : Finset X).powerset = {∅, {y}} := by
    ext C
    simp [Finset.subset_singleton_iff]
  rw [blockMarschak_eq_sum_powerset, h, Finset.sum_pair (Finset.singleton_ne_empty y).symm]
  simp [Finset.compl_eq_univ_sdiff]
  ring

/-- **Observation 7.1 as a statement on polynomials** (p. 97): for a rationalizable system
`K_{x,{y}} ≥ 0` for `x ≠ y`. -/
theorem claim_7_1_blockMarschak_singleton_nonneg {C : ChoiceProbabilities X}
    (h : C.Rationalizable) {x y : X} (hxy : x ≠ y) : 0 ≤ blockMarschak C.P x {y} := by
  rw [claim_7_1_blockMarschak_singleton, sub_nonneg]
  exact observation_7_1 h _ _ (Finset.subset_univ _) x (by simp [hxy])

/-! ### Möbius inversion -/

omit [Fintype X] in
/-- Splitting off the whole set from a sum over subsets. -/
theorem sum_powerset_eq_add_ssubsets (f : Finset X → ℝ) (A : Finset X) :
    ∑ C ∈ A.powerset, f C = f A + ∑ C ∈ A.ssubsets, f C :=
  (Finset.add_sum_erase A.powerset f (Finset.mem_powerset_self A)).symm

omit [Fintype X] in
/-- Removing one element from the index of an alternating sum. -/
theorem moebius_insert (f : Finset X → ℝ) {a : X} {A : Finset X} (ha : a ∉ A) :
    ∑ C ∈ (insert a A).powerset, (-1) ^ ((insert a A).card - C.card) * f C =
      ∑ C ∈ A.powerset, (-1) ^ (A.card - C.card) * f (insert a C) -
        ∑ C ∈ A.powerset, (-1) ^ (A.card - C.card) * f C := by
  rw [Finset.sum_powerset_insert ha, Finset.card_insert_of_notMem ha, add_comm, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun C hC => ?_
    rw [Finset.card_insert_of_notMem fun h => ha (Finset.mem_powerset.1 hC h),
      Nat.add_sub_add_right]
  · refine Finset.sum_congr rfl fun C hC => ?_
    rw [Nat.succ_sub (Finset.card_le_card (Finset.mem_powerset.1 hC)), pow_succ]
    ring

omit [Fintype X] [DecidableEq X] in
/-- **Möbius inversion** on the lattice of finite sets: summing the alternating sums over all
subsets recovers the function. -/
theorem moebius_sum (A : Finset X) : ∀ f : Finset X → ℝ,
    ∑ C ∈ A.powerset, ∑ D ∈ C.powerset, (-1) ^ (C.card - D.card) * f D = f A := by
  classical
  induction A using Finset.induction_on with
  | empty => intro f; simp
  | insert a A ha ih =>
    intro f
    rw [Finset.sum_powerset_insert ha, ← ih fun C => f (insert a C), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun C hC => ?_
    rw [moebius_insert f fun h => ha (Finset.mem_powerset.1 hC h)]
    ring

/-- The polynomials `K_{x,C}` with `C ⊆ A` sum to `P_{Aᶜ}(x)`. -/
theorem sum_blockMarschak (P : Finset X → X → ℝ) (x : X) (A : Finset X) :
    ∑ C ∈ A.powerset, blockMarschak P x C = P Aᶜ x := by
  simp only [blockMarschak_eq_sum_powerset]
  exact moebius_sum A fun C => P Cᶜ x

/-- **Lemma 7.4 (I)** (Chambers-Echenique, p. 98): the recursive form of the Block-Marschak
polynomials. (It holds for `x ∈ A` too.) -/
theorem lemma_7_4_I (P : Finset X → X → ℝ) (x : X) (A : Finset X) :
    blockMarschak P x A = P Aᶜ x - ∑ C ∈ A.ssubsets, blockMarschak P x C := by
  rw [← sum_blockMarschak P x A, sum_powerset_eq_add_ssubsets _ A]
  ring

/-- The alternating sum over the subsets of a nonempty set vanishes. -/
theorem alternating_sum_eq_zero {Y : Type*} {A : Finset Y} (hA : A.Nonempty) :
    ∑ C ∈ A.powerset, (-1 : ℝ) ^ (A.card - C.card) = 0 := by
  classical
  obtain ⟨a, ha⟩ := hA
  have h := moebius_insert (fun _ => (1 : ℝ)) (Finset.notMem_erase a A)
  simpa [Finset.insert_erase ha] using h

/-- The difference of the two sides of Lemma 7.4 (II) for any function `P`. -/
theorem sum_blockMarschak_compl (P : Finset X → X → ℝ) (A : Finset X) :
    ∑ x ∈ Aᶜ, blockMarschak P x A = ∑ x ∈ A, blockMarschak P x (A \ {x}) +
      ∑ C ∈ A.powerset, (-1) ^ (A.card - C.card) * ∑ x ∈ Cᶜ, P Cᶜ x := by
  have h1 : ∑ x ∈ A, blockMarschak P x (A \ {x}) =
      -∑ C ∈ A.powerset, (-1) ^ (A.card - C.card) * ∑ x ∈ A \ C, P Cᶜ x := by
    have : ∀ x ∈ A, blockMarschak P x (A \ {x}) =
        -∑ C ∈ A.powerset, if x ∈ C then 0 else (-1) ^ (A.card - C.card) * P Cᶜ x := by
      intro x hx
      rw [blockMarschak_eq_sum_powerset, ← Finset.sum_neg_distrib]
      refine Finset.sum_subset_zero_on_sdiff
        (Finset.powerset_mono.2 Finset.sdiff_subset) (fun C hC => ?_) fun C hC => ?_
      · rw [Finset.mem_sdiff, Finset.mem_powerset, Finset.mem_powerset] at hC
        have : x ∈ C := by
          by_contra hxC
          exact hC.2 fun y hy => Finset.mem_sdiff.2 ⟨hC.1 hy, fun h =>
            hxC (Finset.mem_singleton.1 h ▸ hy)⟩
        rw [ite_eq_left this, neg_zero]
      · have hsub := Finset.mem_powerset.1 hC
        have hxC : x ∉ C := fun h => (Finset.mem_sdiff.1 (hsub h)).2 (Finset.mem_singleton_self x)
        have hcard := Finset.card_le_card hsub
        have h2 : (A \ {x}).card + 1 = A.card := by
          rw [Finset.sdiff_singleton_eq_erase]
          exact Finset.card_erase_add_one hx
        rw [ite_eq_right hxC, ← h2, Nat.succ_sub hcard, pow_succ]
        ring
    rw [Finset.sum_congr rfl this, Finset.sum_neg_distrib, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [Finset.mul_sum, Finset.sdiff_eq_filter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp_all
  have h2 : ∑ x ∈ Aᶜ, blockMarschak P x A =
      ∑ C ∈ A.powerset, (-1) ^ (A.card - C.card) * ∑ x ∈ Aᶜ, P Cᶜ x := by
    simp only [blockMarschak_eq_sum_powerset, Finset.mul_sum]
    exact Finset.sum_comm
  rw [h1, h2, neg_add_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun C hC => ?_
  have h3 : Cᶜ = Aᶜ ∪ A \ C := by
    ext x
    have : x ∈ C → x ∈ A := fun h => Finset.mem_powerset.1 hC h
    simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have h4 : Disjoint Aᶜ (A \ C) :=
    Finset.disjoint_left.2 fun x h h' => Finset.mem_compl.1 h (Finset.mem_sdiff.1 h').1
  have h5 : ∑ x ∈ Cᶜ, P Cᶜ x = ∑ x ∈ Aᶜ, P Cᶜ x + ∑ x ∈ A \ C, P Cᶜ x := by
    conv_lhs => rw [show ∑ x ∈ Cᶜ, P Cᶜ x = ∑ x ∈ Aᶜ ∪ A \ C, P Cᶜ x from by rw [← h3]]
    exact Finset.sum_union h4
  rw [h5]
  ring

/-- **Lemma 7.4 (II)** (Chambers-Echenique, p. 98), for `A` nonempty and different from `X`. -/
theorem lemma_7_4_II (C : ChoiceProbabilities X) {A : Finset X} (hA : A.Nonempty)
    (hA' : A ≠ Finset.univ) :
    ∑ x ∈ Aᶜ, blockMarschak C.P x A = ∑ x ∈ A, blockMarschak C.P x (A \ {x}) := by
  rw [sum_blockMarschak_compl, add_eq_left, ← alternating_sum_eq_zero hA]
  refine Finset.sum_congr rfl fun D hD => ?_
  rw [C.sum_eq_one, mul_one]
  rw [Finset.nonempty_iff_ne_empty, Ne, Finset.compl_eq_empty_iff]
  rintro rfl
  exact hA' (Finset.univ_subset_iff.1 (Finset.mem_powerset.1 hD))

/-- For `A = ∅` the left-hand side of Lemma 7.4 (II) is one; the right-hand side is an empty
sum. -/
theorem lemma_7_4_II_empty [Nonempty X] (C : ChoiceProbabilities X) :
    ∑ x ∈ (∅ : Finset X)ᶜ, blockMarschak C.P x ∅ = 1 ∧
      ∑ x ∈ (∅ : Finset X), blockMarschak C.P x (∅ \ {x}) = 0 := by
  refine ⟨?_, Finset.sum_empty⟩
  simp only [blockMarschak_empty, Finset.compl_empty]
  exact C.sum_eq_one _ Finset.univ_nonempty

/-- For `A = X` the right-hand side of Lemma 7.4 (II) is one; the left-hand side is an empty
sum. -/
theorem lemma_7_4_II_univ [Nonempty X] (C : ChoiceProbabilities X) :
    ∑ x ∈ (Finset.univ : Finset X)ᶜ, blockMarschak C.P x Finset.univ = 0 ∧
      ∑ x : X, blockMarschak C.P x (Finset.univ \ {x}) = 1 := by
  have h0 : ∑ x ∈ (Finset.univ : Finset X)ᶜ, blockMarschak C.P x Finset.univ = 0 := by simp
  refine ⟨h0, ?_⟩
  have h := sum_blockMarschak_compl C.P Finset.univ
  have h1 := alternating_sum_eq_zero (Finset.univ_nonempty (α := X))
  rw [sum_powerset_eq_add_ssubsets] at h h1
  rw [h0] at h
  have h2 : ∑ D ∈ (Finset.univ : Finset X).ssubsets,
      (-1 : ℝ) ^ ((Finset.univ : Finset X).card - D.card) * ∑ x ∈ Dᶜ, C.P Dᶜ x =
      ∑ D ∈ (Finset.univ : Finset X).ssubsets,
        (-1 : ℝ) ^ ((Finset.univ : Finset X).card - D.card) := by
    refine Finset.sum_congr rfl fun D hD => ?_
    rw [C.sum_eq_one, mul_one]
    rw [Finset.nonempty_iff_ne_empty, Ne, Finset.compl_eq_empty_iff]
    exact (Finset.mem_ssubsets.1 hD).ne
  rw [h2] at h
  simp only [Nat.sub_self, pow_zero, Finset.compl_univ, Finset.sum_empty, mul_zero,
    zero_add] at h h1
  linarith

/-- **Lemma 7.4 (II) is false as printed** (p. 98), where it is stated for all `A ⊆ X`: on every
nonempty `X` and for every system of choice probabilities it fails for `A = ∅` and for `A = X`. -/
theorem lemma_7_4_II_printed_false [Nonempty X] (C : ChoiceProbabilities X) :
    ∑ x ∈ (∅ : Finset X)ᶜ, blockMarschak C.P x ∅ ≠
        ∑ x ∈ (∅ : Finset X), blockMarschak C.P x (∅ \ {x}) ∧
      ∑ x ∈ (Finset.univ : Finset X)ᶜ, blockMarschak C.P x Finset.univ ≠
        ∑ x : X, blockMarschak C.P x (Finset.univ \ {x}) := by
  obtain ⟨h1, h2⟩ := lemma_7_4_II_empty C
  obtain ⟨h3, h4⟩ := lemma_7_4_II_univ C
  rw [h1, h2, h3, h4]
  norm_num

/-! ### Proposition 7.3 -/

/-- The set `M_{x,A}` (p. 98) of strict preferences that rank all of `A` above `x` and `x` at the
top of the complement of `A`. -/
def rankedAfter (x : X) (A : Finset X) : Finset (StrictUtility X) :=
  Finset.univ.filter fun ω => (∀ y ∈ A, ω x < ω y) ∧ ∀ y ∈ Aᶜ, ω y ≤ ω x

/-- The strict upper contour set of `x` for the utility `π`. -/
def strictlyAbove (ω : StrictUtility X) (x : X) : Finset X := Finset.univ.filter fun y => ω x < ω y

/-- `M_{x,A}` consists of the preferences whose strict upper contour set at `x` is exactly `A`
(p. 98). -/
theorem mem_rankedAfter_iff {x : X} {A : Finset X} {ω : StrictUtility X} :
    ω ∈ rankedAfter x A ↔ strictlyAbove ω x = A := by
  simp only [rankedAfter, strictlyAbove, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.ext_iff, Finset.mem_compl]
  refine ⟨fun h y => ⟨fun hy => ?_, h.1 y⟩, fun h => ⟨fun y => (h y).2, fun y hy =>
    not_lt.1 fun hlt => hy ((h y).1 hlt)⟩⟩
  by_contra hyA
  exact absurd (h.2 y hyA) (not_le.2 hy)

/-- `x` is best in `Aᶜ` iff everything strictly above `x` is in `A` (p. 98). -/
theorem best_compl_iff {x : X} {A : Finset X} {ω : StrictUtility X} :
    (∀ y ∈ Aᶜ, ω y ≤ ω x) ↔ strictlyAbove ω x ⊆ A := by
  simp only [strictlyAbove, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_compl]
  exact forall_congr' fun y => by rw [← not_lt, not_imp_not]

/-- **Equation (7.1)**, right-hand side (p. 98): the `ν`-probability that `x` is best in `Aᶜ` is the
sum over `B ⊆ A` of the probabilities of `M_{x,B}`. -/
theorem sum_best_eq_sum_rankedAfter (ν : StrictUtility X → ℝ) (x : X) (A : Finset X) :
    ∑ ω : StrictUtility X with ∀ y ∈ Aᶜ, ω y ≤ ω x, ν ω =
      ∑ D ∈ A.powerset, ∑ ω ∈ rankedAfter x D, ν ω := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun ω => strictlyAbove ω x) (t := A.powerset)
    fun ω hω => Finset.mem_powerset.2 (best_compl_iff.1 (Finset.mem_filter.1 hω).2)]
  refine Finset.sum_congr rfl fun D hD => Finset.sum_congr ?_ fun _ _ => rfl
  ext ω
  rw [Finset.mem_filter, Finset.mem_filter, mem_rankedAfter_iff, best_compl_iff]
  exact ⟨fun h => h.2, fun h => ⟨⟨Finset.mem_univ _, h ▸ Finset.mem_powerset.1 hD⟩, h⟩⟩

/-- **Equation (7.1)** (p. 98): `ν` rationalizes the system iff `P_{Aᶜ}(x) = ∑_{B ⊆ A} ν(M_{x,B})`
for all `A` and `x ∉ A`. -/
theorem equation_7_1 {C : ChoiceProbabilities X} {ν : StrictUtility X → ℝ}
    (hν : IsPreferenceDistribution ν) :
    Rationalizes Set.univ C.P ν ↔ ∀ A : Finset X, ∀ x ∈ Aᶜ,
      C.P Aᶜ x = ∑ D ∈ A.powerset, ∑ ω ∈ rankedAfter x D, ν ω := by
  constructor
  · intro h A x hx
    rw [h.2 Aᶜ trivial x hx, sum_best_eq_sum_rankedAfter]
  · refine fun h => ⟨hν, fun A _ x hx => ?_⟩
    have := h Aᶜ x (by simpa using hx)
    rw [← sum_best_eq_sum_rankedAfter, compl_compl] at this
    exact this

/-- **Proposition 7.3** (Chambers-Echenique, p. 98): a distribution `ν` over strict preferences
rationalizes the system of choice probabilities iff `K_{x,A} = ν(M_{x,A})` for all `A` and
`x ∉ A`. -/
theorem proposition_7_3 (C : ChoiceProbabilities X) {ν : StrictUtility X → ℝ}
    (hν : IsPreferenceDistribution ν) :
    Rationalizes Set.univ C.P ν ↔ ∀ A : Finset X, ∀ x ∈ Aᶜ,
      blockMarschak C.P x A = ∑ ω ∈ rankedAfter x A, ν ω := by
  rw [equation_7_1 hν]
  constructor
  · intro h A
    induction A using Finset.strongInduction with
    | H A ih =>
      intro x hx
      have h1 := h A x hx
      rw [sum_powerset_eq_add_ssubsets] at h1
      rw [lemma_7_4_I, h1, Finset.sum_congr rfl fun D hD => ih D (Finset.mem_ssubsets.1 hD) x
        (Finset.mem_compl.2 fun hxD =>
          Finset.mem_compl.1 hx ((Finset.mem_ssubsets.1 hD).subset hxD))]
      ring
  · intro h A x hx
    rw [← sum_blockMarschak C.P]
    exact Finset.sum_congr rfl fun D hD => h D x (Finset.mem_compl.2 fun hxD =>
      Finset.mem_compl.1 hx (Finset.mem_powerset.1 hD hxD))

/-! ### Footnote 2 -/

/-- **Footnote 2** (Chambers-Echenique, p. 101), the binomial identity. -/
theorem footnote_2_binomial {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ Finset.range n, (-1 : ℝ) ^ (n - i) * (n.choose i : ℝ) = -1 := by
  have h := (add_pow (1 : ℝ) (-1) n).symm
  rw [add_neg_cancel, zero_pow hn.ne', Finset.sum_range_succ] at h
  simp only [one_pow, one_mul, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one] at h
  linarith

/-- **Footnote 2** (Chambers-Echenique, p. 101): if `K_{x,A} = ν(M_{x,A})`, then the total mass of
`ν` is one. (The sum over `ν` is the sum of `K_{x, X \ {x}}`, the probabilities that `x` is ranked
last.) -/
theorem footnote_2 [Nonempty X] (C : ChoiceProbabilities X) {ν : StrictUtility X → ℝ}
    (h : ∀ x, blockMarschak C.P x (Finset.univ \ {x}) =
      ∑ ω ∈ rankedAfter x (Finset.univ \ {x}), ν ω) :
    (-1) * ∑ ω, ν ω = ∑ i ∈ Finset.range (Fintype.card X),
        (-1 : ℝ) ^ (Fintype.card X - i) * ((Fintype.card X).choose i : ℝ) ∧ ∑ ω, ν ω = 1 := by
  have h1 : ∑ ω, ν ω = 1 := by
    rw [← (lemma_7_4_II_univ C).2, Finset.sum_congr rfl fun x _ => h x]
    let z : Fin (Fintype.card X) := ⟨0, Fintype.card_pos⟩
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun ω : StrictUtility X => ω.symm z)
      (t := Finset.univ) fun _ _ => Finset.mem_univ _]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr ?_ fun _ _ => rfl
    ext ω
    have hz : ∀ i : Fin (Fintype.card X), z ≤ i := fun i => Nat.zero_le _
    simp only [rankedAfter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_singleton, Finset.mem_compl, not_not, forall_eq, le_refl, and_true]
    rw [Equiv.symm_apply_eq]
    refine ⟨fun hx y hy => hx ▸ lt_of_le_of_ne (hz _) fun he => hy (ω.injective
      (he.symm.trans hx)), fun hx => ?_⟩
    by_contra hne
    have := hx (ω.symm z) fun he => hne (by rw [← he, Equiv.apply_symm_apply])
    rw [Equiv.apply_symm_apply] at this
    exact absurd (hz (ω x)) (not_le.2 this)
  exact ⟨by rw [footnote_2_binomial Fintype.card_pos, h1, mul_one], h1⟩

end CE.StochasticChoice
