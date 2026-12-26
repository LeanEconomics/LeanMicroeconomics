/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaNonidenticalObjects.Packages
import Mathlib.Order.Partition.Finpartition

/-!
# Bundling

Krishna, *Auction Theory*, §16.4, pp. 231-232.

The seller partitions the objects into bundles, `P : Finpartition Finset.univ`. The bundled economy
is the economy whose objects are the parts of `P`, with the values `x(⋃ T)` for a set `T` of
bundles, so the VCG mechanism for bundles is the VCG mechanism of that economy.

* `claim_16_constrained_efficient`: the VCG mechanism for bundles maximises welfare subject to the
  bundling constraint.
* `claim_16_second_price`: if there is only one bundle, the VCG mechanism is a second-price auction.
* `proposition_16_3`: with two buyers no bundling raises more revenue than the single bundle, for
  all value vectors; `proposition_16_3_strict` says when the inequality is strict, and
  `proposition_16_3_printed_false` that "exceeds" cannot be read strictly in general.
-/

namespace Krishna.NonidenticalObjects

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K]

/-! ### The bundled economy -/

/-- Krishna, p. 231: the value of a set of bundles is the value of the union of the bundles. -/
def bundleValue (P : Finpartition (Finset.univ : Finset K)) (x : PackageValue K) :
    PackageValue P.parts :=
  fun T => x (T.biUnion Subtype.val)

/-- The values of sets of bundles satisfy the standing assumptions. -/
theorem isPackageValue_bundle (P : Finpartition (Finset.univ : Finset K)) {x : PackageValue K}
    (hx : IsPackageValue x) : IsPackageValue (bundleValue P x) :=
  ⟨by simp [bundleValue, hx.empty],
    fun _ _ hST => hx.mono _ _ (Finset.biUnion_subset_biUnion_of_subset_left _ hST)⟩

/-- Every object belongs to some bundle. -/
theorem exists_bundle (P : Finpartition (Finset.univ : Finset K)) (a : K) :
    ∃ B : P.parts, a ∈ B.1 := by
  obtain ⟨B, hB, ha⟩ := P.exists_mem (Finset.mem_univ a)
  exact ⟨⟨B, hB⟩, ha⟩

/-- Bundles that share an object are equal. -/
theorem bundle_unique (P : Finpartition (Finset.univ : Finset K)) {B C : P.parts} {a : K}
    (hB : a ∈ B.1) (hC : a ∈ C.1) : B = C :=
  Subtype.ext (P.eq_of_mem_parts B.2 C.2 hB hC)

/-- The union of all bundles is the set of all objects. -/
theorem bundleValue_univ (P : Finpartition (Finset.univ : Finset K)) (x : PackageValue K) :
    bundleValue P x Finset.univ = x Finset.univ := by
  unfold bundleValue
  congr 1
  ext a
  obtain ⟨B, hB⟩ := exists_bundle P a
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  exact ⟨B, hB⟩

/-- The allocation of the objects that results from an allocation of the bundles. -/
def unbundle (P : Finpartition (Finset.univ : Finset K)) (A : Allocation ι P.parts) :
    Allocation ι K :=
  ⟨fun i => (A.1 i).biUnion Subtype.val, by
    constructor
    · ext a
      obtain ⟨B, hB⟩ := exists_bundle P a
      obtain ⟨i, hi⟩ := exists_owner A B
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      exact ⟨i, B, hi, hB⟩
    · intro i j hij
      refine Finset.disjoint_left.2 fun a hi hj => ?_
      obtain ⟨B, hB, haB⟩ := Finset.mem_biUnion.1 hi
      obtain ⟨C, hC, haC⟩ := Finset.mem_biUnion.1 hj
      obtain rfl := bundle_unique P haB haC
      exact Finset.disjoint_left.1 (A.2.disj i j hij) hB hC⟩

/-- Krishna, p. 231: an allocation of the objects satisfies the bundling constraint if the package
of every buyer is a union of bundles. -/
def IsBundled (P : Finpartition (Finset.univ : Finset K)) (A : Allocation ι K) : Prop :=
  ∀ i, ∃ T : Finset P.parts, A.1 i = T.biUnion Subtype.val

omit [DecidableEq ι] in
/-- The allocations that satisfy the bundling constraint are those that come from an allocation of
the bundles. -/
theorem isBundled_iff (P : Finpartition (Finset.univ : Finset K)) (A : Allocation ι K) :
    IsBundled P A ↔ ∃ A' : Allocation ι P.parts, unbundle P A' = A := by
  constructor
  · intro h
    choose T hT using h
    refine ⟨⟨T, ?_, ?_⟩, Subtype.ext (funext fun i => (hT i).symm)⟩
    · ext B
      obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts B.2
      obtain ⟨i, hi⟩ := exists_owner A a
      rw [hT i] at hi
      obtain ⟨C, hC, haC⟩ := Finset.mem_biUnion.1 hi
      obtain rfl := bundle_unique P ha haC
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      exact ⟨i, hC⟩
    · intro i j hij
      refine Finset.disjoint_left.2 fun B hi hj => ?_
      obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts B.2
      have h1 : a ∈ A.1 i := by rw [hT i]; exact Finset.mem_biUnion.2 ⟨B, hi, ha⟩
      have h2 : a ∈ A.1 j := by rw [hT j]; exact Finset.mem_biUnion.2 ⟨B, hj, ha⟩
      exact Finset.disjoint_left.1 (A.2.disj i j hij) h1 h2
  · rintro ⟨A', rfl⟩ i
    exact ⟨A'.1 i, rfl⟩

omit [DecidableEq ι] in
/-- The welfare from an allocation of the bundles is that from the resulting allocation of the
objects. -/
theorem welfare_unbundle (P : Finpartition (Finset.univ : Finset K)) (x : ι → PackageValue K)
    (A : Allocation ι P.parts) :
    welfare (fun i => bundleValue P (x i)) A.1 = welfare x (unbundle P A).1 := rfl

omit [DecidableEq ι] in
/-- **Claim** (Krishna, pp. 231-232): an allocation of the bundles is efficient in the bundled
economy iff the resulting allocation of the objects maximises welfare subject to the bundling
constraint. So the VCG mechanism for the bundles is constrained efficient. -/
theorem claim_16_constrained_efficient (P : Finpartition (Finset.univ : Finset K))
    (x : ι → PackageValue K) (A : Allocation ι P.parts) :
    IsEfficient (fun i => bundleValue P (x i)) A ↔
      IsBundled P (unbundle P A) ∧
        ∀ B : Allocation ι K, IsBundled P B → welfare x B.1 ≤ welfare x (unbundle P A).1 := by
  constructor
  · refine fun h => ⟨(isBundled_iff P _).2 ⟨A, rfl⟩, fun B hB => ?_⟩
    obtain ⟨B', rfl⟩ := (isBundled_iff P B).1 hB
    exact h B'
  · exact fun h B => h.2 _ ((isBundled_iff P _).2 ⟨B, rfl⟩)

omit [DecidableEq ι] in
/-- Krishna, p. 231: bundling cannot raise the maximal welfare. -/
theorem maxWelfare_bundle_le [Nonempty ι] (P : Finpartition (Finset.univ : Finset K))
    (x : ι → PackageValue K) :
    maxWelfare (fun i => bundleValue P (x i)) ≤ maxWelfare x :=
  maxWelfare_le fun A => welfare_le_max x (unbundle P A)

omit [Fintype ι] in
/-- Bundling commutes with replacing a buyer's value vector by `0`. -/
theorem bundle_update_zero (P : Finpartition (Finset.univ : Finset K)) (x : ι → PackageValue K)
    (i : ι) : Function.update (fun j => bundleValue P (x j)) i 0 =
      fun j => bundleValue P (Function.update x i 0 j) := by
  funext j
  by_cases hj : j = i
  · subst hj
    funext T
    simp [bundleValue]
  · simp [Function.update_of_ne hj]

omit [DecidableEq ι] in
/-- Krishna, p. 232: the case `L = |K|`. If every object is a bundle of its own, the maximal welfare
is that of the original economy. -/
theorem maxWelfare_discrete [Nonempty ι] (x : ι → PackageValue K) :
    maxWelfare (fun i => bundleValue (⊥ : Finpartition (Finset.univ : Finset K)) (x i)) =
      maxWelfare x := by
  refine le_antisymm (maxWelfare_bundle_le _ x) (maxWelfare_le fun A => ?_)
  have hA : IsBundled (⊥ : Finpartition (Finset.univ : Finset K)) A := fun i => by
    refine ⟨Finset.univ.filter fun B => B.1 ⊆ A.1 i, ?_⟩
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun ha => ⟨⟨{a}, Finpartition.mem_bot_iff.2 ⟨a, Finset.mem_univ a, rfl⟩⟩,
        by simpa using ha, by simp⟩
    · rintro ⟨B, hB, ha⟩; exact hB ha
  obtain ⟨A', rfl⟩ := (isBundled_iff _ A).1 hA
  exact welfare_le_max (fun i => bundleValue ⊥ (x i)) A'

/-- Krishna, p. 232: selling the objects individually is the case of bundles with one object each.
The VCG mechanism then raises the same revenue as in the original economy. -/
theorem revenue_discrete [Nonempty ι] {x : ι → PackageValue K} (hx : ∀ i, IsPackageValue (x i))
    {S : AllocationRule ι K} (hS : EfficientOn (fun _ => {y | IsPackageValue y}) S)
    {S' : AllocationRule ι (⊥ : Finpartition (Finset.univ : Finset K)).parts}
    (hS' : EfficientOn (fun _ => {y | IsPackageValue y}) S') :
    vcgRevenue S' (fun i => bundleValue ⊥ (x i)) = vcgRevenue S x := by
  rw [vcgRevenue_eq hS (fun _ => isPackageValue_zero) hx,
    vcgRevenue_eq hS' (fun _ => isPackageValue_zero) fun i => isPackageValue_bundle ⊥ (hx i),
    maxWelfare_discrete]
  simp only [bundle_update_zero, maxWelfare_discrete]

/-! ### One bundle: the second-price auction -/

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- If there is only one object, every allocation gives it to some buyer. -/
theorem alloc_eq_giveAll [Subsingleton L] [Nonempty L] (A : Allocation ι L) (l : L) :
    A = giveAll (owner A l) := by
  refine Subtype.ext (funext fun i => Finset.ext fun a => ?_)
  rw [mem_alloc_iff, Subsingleton.elim a l, giveAll, mem_ofAssign]

/-- The welfare when everything goes to one buyer. -/
theorem welfare_giveAll {y : ι → PackageValue L} (hy : ∀ i, IsPackageValue (y i)) (k : ι) :
    welfare y (giveAll k : Allocation ι L).1 = y k Finset.univ := by
  rw [welfare, Finset.sum_eq_single k, giveAll_self]
  · intro j _ hj; rw [giveAll_of_ne hj, (hy j).empty]
  · intro h; exact absurd (Finset.mem_univ k) h

/-- **Claim** (Krishna, p. 232): if there is only one object, or one bundle, the VCG mechanism is a
second-price auction. A buyer with the highest value wins, the losers pay nothing, and the winner
pays the highest value among the other buyers. -/
theorem claim_16_second_price [Subsingleton L] [Nonempty L] {y : ι → PackageValue L}
    (hy : ∀ i, IsPackageValue (y i)) {S : AllocationRule ι L}
    (hS : EfficientOn (fun _ => {z | IsPackageValue z}) S) (hN : 1 < Fintype.card ι) :
    ∃ w, S y = giveAll w ∧ (∀ j, y j Finset.univ ≤ y w Finset.univ) ∧
      (∀ i, i ≠ w → vcgPay S y i = 0) ∧
      IsGreatest {p | ∃ j, j ≠ w ∧ y j Finset.univ = p} (vcgPay S y w) := by
  have h0 : ∀ _ : ι, (0 : PackageValue L) ∈ {z : PackageValue L | IsPackageValue z} :=
    fun _ => isPackageValue_zero
  obtain ⟨l⟩ := ‹Nonempty L›
  set w := owner (S y) l with hw
  have hA : S y = giveAll w := alloc_eq_giveAll _ l
  have hE := hS y hy
  have hmax : ∀ j, y j Finset.univ ≤ y w Finset.univ := fun j => by
    have := hE (giveAll j)
    rwa [hA, welfare_giveAll hy, welfare_giveAll hy] at this
  refine ⟨w, hA, hmax, fun i hi => ?_, ?_⟩
  · exact claim_16_empty_pays_zero hS h0 hy (hy i) (by rw [hA, giveAll_of_ne hi])
  · have hpay : vcgPay S y w = maxWelfare (Function.update y w 0) := by
      rw [equation_16_4 hS h0 hy, sub_eq_self, othersWelfare, hA]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [giveAll_of_ne (Finset.ne_of_mem_erase hj), (hy j).empty]
    have hyw : ∀ i, IsPackageValue (Function.update y w 0 i) :=
      update_mem (X := fun _ => {z | IsPackageValue z}) hy (h0 w)
    obtain ⟨j₀, hj₀⟩ := Fintype.exists_ne_of_one_lt_card hN w
    rw [hpay]
    constructor
    · have h1 := equation_16_2 (hS _ hyw)
      rw [alloc_eq_giveAll (S (Function.update y w 0)) l, welfare_giveAll hyw] at h1
      set k := owner (S (Function.update y w 0)) l
      by_cases hk : k = w
      · refine ⟨j₀, hj₀, le_antisymm ?_ ?_⟩
        · have := welfare_le_max (Function.update y w 0) (giveAll j₀ : Allocation ι L)
          rwa [welfare_giveAll hyw, Function.update_of_ne hj₀] at this
        · rw [h1, hk, Function.update_self]; exact (hy j₀).nonneg _
      · exact ⟨k, hk, by rw [h1, Function.update_of_ne hk]⟩
    · rintro p ⟨j, hj, rfl⟩
      have := welfare_le_max (Function.update y w 0) (giveAll j : Allocation ι L)
      rwa [welfare_giveAll hyw, Function.update_of_ne hj] at this

variable (K) in
/-- Krishna, p. 232: the partition with the single bundle `K`. -/
def singleBundle [Nonempty K] : Finpartition (Finset.univ : Finset K) :=
  Finpartition.indiscrete (Finset.univ_nonempty (α := K)).ne_empty

/-- There is exactly one bundle in `singleBundle K`. -/
theorem singleBundle_parts [Nonempty K] :
    Subsingleton (singleBundle K).parts ∧ Nonempty (singleBundle K).parts := by
  have h : (singleBundle K).parts = {Finset.univ} := rfl
  refine ⟨⟨fun B C => Subtype.ext ?_⟩, ⟨⟨Finset.univ, by rw [h]; simp⟩⟩⟩
  have key : ∀ D ∈ (singleBundle K).parts, D = Finset.univ := by
    rw [h]; exact fun D hD => Finset.mem_singleton.1 hD
  exact (key _ B.2).trans (key _ C.2).symm

/-! ### Two buyers -/

/-- With two buyers, without one of them all objects go to the other (Krishna, p. 233). -/
theorem two_buyers_absent {y : Fin 2 → PackageValue L} (hy : ∀ i, IsPackageValue (y i)) :
    maxWelfare (Function.update y 0 0) = y 1 Finset.univ ∧
      maxWelfare (Function.update y 1 0) = y 0 Finset.univ := by
  constructor
  · refine (maxWelfare_eq_of (giveAll 1) ?_ fun B => ?_).1
    · simp [welfare, Fin.sum_univ_two]
    · simpa [welfare, Fin.sum_univ_two] using (hy 1).mono _ _ (Finset.subset_univ _)
  · refine (maxWelfare_eq_of (giveAll 0) ?_ fun B => ?_).1
    · simp [welfare, Fin.sum_univ_two]
    · simpa [welfare, Fin.sum_univ_two] using (hy 0).mono _ _ (Finset.subset_univ _)

/-- **Claim** (Krishna, p. 232): with two buyers the revenue of the VCG mechanism is
`x¹(K) + x²(K) - x¹(S¹) - x²(S²)`, where `(S¹, S²)` is the efficient allocation. -/
theorem two_buyers_revenue {y : Fin 2 → PackageValue L} (hy : ∀ i, IsPackageValue (y i))
    {S : AllocationRule (Fin 2) L} (hS : EfficientOn (fun _ => {z | IsPackageValue z}) S) :
    vcgPay S y 0 = y 1 Finset.univ - y 1 ((S y).1 1) ∧
      vcgPay S y 1 = y 0 Finset.univ - y 0 ((S y).1 0) ∧
      vcgRevenue S y = y 0 Finset.univ + y 1 Finset.univ - maxWelfare y := by
  have h0 : ∀ _ : Fin 2, (0 : PackageValue L) ∈ {z : PackageValue L | IsPackageValue z} :=
    fun _ => isPackageValue_zero
  have e0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have e1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  have h1 := equation_16_4 hS h0 hy 0
  have h2 := equation_16_4 hS h0 hy 1
  rw [(two_buyers_absent hy).1, othersWelfare, e0, Finset.sum_singleton] at h1
  rw [(two_buyers_absent hy).2, othersWelfare, e1, Finset.sum_singleton] at h2
  refine ⟨h1, h2, ?_⟩
  rw [vcgRevenue, Fin.sum_univ_two, h1, h2, equation_16_2 (hS y hy), welfare, Fin.sum_univ_two]
  ring

/-- **Equation (16.10)** (Krishna, p. 232): the constrained efficient welfare is at least the
welfare from giving all objects to one of the buyers. -/
theorem equation_16_10 {x : Fin 2 → PackageValue K} (hx : ∀ i, IsPackageValue (x i))
    (P : Finpartition (Finset.univ : Finset K)) :
    max (x 0 Finset.univ) (x 1 Finset.univ) ≤ maxWelfare fun i => bundleValue P (x i) := by
  have h := fun k : Fin 2 => welfare_le_max (fun i => bundleValue P (x i)) (giveAll k)
  simp only [welfare_giveAll fun i => isPackageValue_bundle P (hx i), bundleValue_univ] at h
  exact max_le (h 0) (h 1)

/-- With two buyers the single bundle raises the revenue `min {x¹(K), x²(K)}` (Krishna, p. 232). -/
theorem single_bundle_revenue [Nonempty K] {x : Fin 2 → PackageValue K}
    (hx : ∀ i, IsPackageValue (x i)) {S : AllocationRule (Fin 2) (singleBundle K).parts}
    (hS : EfficientOn (fun _ => {z | IsPackageValue z}) S) :
    vcgRevenue S (fun i => bundleValue (singleBundle K) (x i)) =
      min (x 0 Finset.univ) (x 1 Finset.univ) := by
  have hb := fun i => isPackageValue_bundle (singleBundle K) (hx i)
  obtain ⟨h1, ⟨l⟩⟩ := singleBundle_parts (K := K)
  have : Nonempty (singleBundle K).parts := ⟨l⟩
  have hW : maxWelfare (fun i => bundleValue (singleBundle K) (x i)) =
      max (x 0 Finset.univ) (x 1 Finset.univ) := by
    refine le_antisymm (maxWelfare_le fun A => ?_) (equation_16_10 hx _)
    rw [alloc_eq_giveAll A l, welfare_giveAll hb, bundleValue_univ]
    generalize owner A l = k
    fin_cases k
    · exact le_max_left _ _
    · exact le_max_right _ _
  rw [(two_buyers_revenue hb hS).2.2, hW]
  simp only [bundleValue_univ]
  linarith [min_add_max (x 0 Finset.univ) (x 1 Finset.univ)]

/-- **Proposition 16.3** (Krishna, p. 232): with two buyers, for all their values, the revenue of
the VCG mechanism from selling all the objects as a single bundle is at least the revenue from any
other partition into bundles. -/
theorem proposition_16_3 [Nonempty K] {x : Fin 2 → PackageValue K}
    (hx : ∀ i, IsPackageValue (x i)) (P : Finpartition (Finset.univ : Finset K))
    {S : AllocationRule (Fin 2) P.parts} (hS : EfficientOn (fun _ => {z | IsPackageValue z}) S)
    {S₁ : AllocationRule (Fin 2) (singleBundle K).parts}
    (hS₁ : EfficientOn (fun _ => {z | IsPackageValue z}) S₁) :
    vcgRevenue S (fun i => bundleValue P (x i)) ≤
      vcgRevenue S₁ (fun i => bundleValue (singleBundle K) (x i)) := by
  rw [single_bundle_revenue hx hS₁,
    (two_buyers_revenue (fun i => isPackageValue_bundle P (hx i)) hS).2.2]
  simp only [bundleValue_univ]
  linarith [equation_16_10 hx P, min_add_max (x 0 Finset.univ) (x 1 Finset.univ)]

/-- **Claim** (Krishna, p. 232): in particular, with two buyers the single bundle raises at least
the revenue from selling the objects individually. -/
theorem proposition_16_3_individually [Nonempty K] {x : Fin 2 → PackageValue K}
    (hx : ∀ i, IsPackageValue (x i)) {S : AllocationRule (Fin 2) K}
    (hS : EfficientOn (fun _ => {z | IsPackageValue z}) S)
    {S₁ : AllocationRule (Fin 2) (singleBundle K).parts}
    (hS₁ : EfficientOn (fun _ => {z | IsPackageValue z}) S₁) :
    vcgRevenue S x ≤ vcgRevenue S₁ (fun i => bundleValue (singleBundle K) (x i)) := by
  obtain ⟨S', hS'⟩ := exists_efficient_rule (ι := Fin 2)
    (K := (⊥ : Finpartition (Finset.univ : Finset K)).parts)
  rw [← revenue_discrete hx hS (hS' _)]
  exact proposition_16_3 hx ⊥ (hS' _) hS₁

/-- **Claim** (Krishna, p. 232): the single bundle is strictly better for the seller than the
partition `P` iff the inequality in (16.10) is strict, that is, iff it is not constrained efficient
to allocate all objects to one of the two buyers. -/
theorem proposition_16_3_strict [Nonempty K] {x : Fin 2 → PackageValue K}
    (hx : ∀ i, IsPackageValue (x i)) (P : Finpartition (Finset.univ : Finset K))
    {S : AllocationRule (Fin 2) P.parts} (hS : EfficientOn (fun _ => {z | IsPackageValue z}) S)
    {S₁ : AllocationRule (Fin 2) (singleBundle K).parts}
    (hS₁ : EfficientOn (fun _ => {z | IsPackageValue z}) S₁) :
    (vcgRevenue S (fun i => bundleValue P (x i)) <
        vcgRevenue S₁ (fun i => bundleValue (singleBundle K) (x i)) ↔
      max (x 0 Finset.univ) (x 1 Finset.univ) < maxWelfare fun i => bundleValue P (x i)) ∧
    (max (x 0 Finset.univ) (x 1 Finset.univ) < maxWelfare (fun i => bundleValue P (x i)) ↔
      ¬∃ k : Fin 2, IsEfficient (fun i => bundleValue P (x i)) (giveAll k)) := by
  have hb := fun i => isPackageValue_bundle P (hx i)
  constructor
  · rw [single_bundle_revenue hx hS₁, (two_buyers_revenue hb hS).2.2]
    simp only [bundleValue_univ]
    have := min_add_max (x 0 Finset.univ) (x 1 Finset.univ)
    constructor <;> intro h <;> linarith
  · have h10 := equation_16_10 hx P
    simp only [isEfficient_iff, welfare_giveAll hb, bundleValue_univ, Fin.exists_fin_two, not_or]
    constructor
    · intro h
      exact ⟨((le_max_left _ _).trans_lt h).ne, ((le_max_right _ _).trans_lt h).ne⟩
    · rintro ⟨h1, h2⟩
      refine lt_of_le_of_ne h10 fun he => ?_
      rcases max_choice (x 0 Finset.univ) (x 1 Finset.univ) with hm | hm
      · exact h1 (hm ▸ he)
      · exact h2 (hm ▸ he)

/-- **Proposition 16.3, strict reading, is false** (Krishna, p. 232). If buyer `1` values every
package at `0`, and buyer `0` values each of two objects at `1`, then selling the objects
individually and selling them as one bundle both raise `0`. -/
theorem proposition_16_3_printed_false :
    ∃ x : Fin 2 → PackageValue (Fin 2), (∀ i, IsPackageValue (x i)) ∧
      ∀ (S : AllocationRule (Fin 2) (⊥ : Finpartition (Finset.univ : Finset (Fin 2))).parts)
        (S₁ : AllocationRule (Fin 2) (singleBundle (Fin 2)).parts),
        EfficientOn (fun _ => {z | IsPackageValue z}) S →
        EfficientOn (fun _ => {z | IsPackageValue z}) S₁ →
        ¬ vcgRevenue S (fun i => bundleValue ⊥ (x i)) <
          vcgRevenue S₁ (fun i => bundleValue (singleBundle (Fin 2)) (x i)) := by
  let x : Fin 2 → PackageValue (Fin 2) := fun i T => if i = 0 then T.card else 0
  have hx : ∀ i, IsPackageValue (x i) := fun i => by
    refine ⟨by simp [x], fun S T hST => ?_⟩
    by_cases h : i = 0
    · simpa [x, h] using Finset.card_le_card hST
    · simp [x, h]
  refine ⟨x, hx, fun S S₁ hS hS₁ h => ?_⟩
  have h2 := (two_buyers_revenue (fun i => isPackageValue_bundle ⊥ (hx i)) hS)
  rw [single_bundle_revenue hx hS₁] at h
  have h3 : 0 ≤ vcgRevenue S (fun i => bundleValue ⊥ (x i)) := Finset.sum_nonneg fun i _ =>
    vcgPay_nonneg hS (fun _ => isPackageValue_zero) (fun i => isPackageValue_bundle ⊥ (hx i)) i
  have h4 : min (x 0 Finset.univ) (x 1 Finset.univ) ≤ 0 := (min_le_right _ _).trans (by simp [x])
  linarith

end Krishna.NonidenticalObjects
