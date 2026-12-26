/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Lattice
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Packages, allocations, efficiency and the VCG payments

Krishna, *Auction Theory*, §16.1-16.2, pp. 227-229: the model of auctions for nonidentical objects.

* `PackageValue K` is the space of value vectors `(x(S))_{S ⊆ K}`; `IsPackageValue` states the
  standing assumptions `x(∅) = 0` and `S ⊆ T → x(S) ≤ x(T)`; `IsTypeSet` those on the set of
  possible value vectors of a buyer.
* `IsAllocation`, `Allocation ι K`: ordered partitions `⟨S¹, …, Sᴺ⟩` of the set of objects.
  Allocations are the same as assignments of a buyer to every object (`allocationEquiv`).
* `welfare`, `othersWelfare`, `IsEfficient`, `maxWelfare` (the book's `W(x)`), `EfficientOn`.
* `vcgPay`: the payment rule (16.4), and the ex post payoffs in the VCG mechanism.

The type sets and the values are not restricted in the definitions. Every result states which of the
standing assumptions it uses.
-/

namespace Krishna.NonidenticalObjects

/-! ### Values of packages -/

/-- Krishna, p. 227: a buyer's value vector, which gives a value `x(S)` for every package
`S ⊆ K`. -/
abbrev PackageValue (K : Type*) := Finset K → ℝ

variable {ι K : Type*}

/-- Krishna, p. 227: the standing assumptions on values, `x(∅) = 0` and `x(S) ≤ x(T)` if
`S ⊆ T`. -/
structure IsPackageValue (x : PackageValue K) : Prop where
  empty : x ∅ = 0
  mono : ∀ S T, S ⊆ T → x S ≤ x T

/-- Values of packages are nonnegative. -/
theorem IsPackageValue.nonneg {x : PackageValue K} (hx : IsPackageValue x) (S : Finset K) :
    0 ≤ x S := by
  rw [← hx.empty]; exact hx.mono _ _ (Finset.empty_subset S)

/-- The value vector `0` satisfies the standing assumptions. -/
theorem isPackageValue_zero : IsPackageValue (0 : PackageValue K) :=
  ⟨rfl, fun _ _ _ => le_rfl⟩

/-- Krishna, p. 227: the assumptions on the set `𝒳ⁱ` of possible value vectors of a buyer: it is
closed and convex and contains `0`, and its elements satisfy the standing assumptions. -/
structure IsTypeSet (X : Set (PackageValue K)) : Prop where
  closed : IsClosed X
  convex : Convex ℝ X
  zero_mem : (0 : PackageValue K) ∈ X
  value : ∀ x ∈ X, IsPackageValue x

/-- The set of all value vectors with `x(∅) = 0` and `x` monotone is a type set in the sense of
Krishna, p. 227. -/
theorem isTypeSet_all : IsTypeSet {x : PackageValue K | IsPackageValue x} := by
  refine ⟨?_, ?_, isPackageValue_zero, fun x hx => hx⟩
  · have : {x : PackageValue K | IsPackageValue x} =
        {x | x ∅ = 0} ∩ ⋂ S, ⋂ T, ⋂ (_ : S ⊆ T), {x : PackageValue K | x S ≤ x T} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => ⟨h.empty, h.mono⟩, fun h => ⟨h.1, h.2⟩⟩
    rw [this]
    refine (isClosed_eq (continuous_apply _) continuous_const).inter ?_
    exact isClosed_iInter fun S => isClosed_iInter fun T => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply _) (continuous_apply _)
  · intro x hx y hy a b ha hb _
    refine ⟨by simp [hx.empty, hy.empty], fun S T hST => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hx.mono S T hST) ha)
      (mul_le_mul_of_nonneg_left (hy.mono S T hST) hb)

/-- Type sets are star shaped: `t x ∈ 𝒳ⁱ` for `x ∈ 𝒳ⁱ` and `0 ≤ t ≤ 1`. -/
theorem IsTypeSet.smul_mem {X : Set (PackageValue K)} (hX : IsTypeSet X) {x : PackageValue K}
    (hx : x ∈ X) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : t • x ∈ X := by
  have := hX.convex hx hX.zero_mem h0 (sub_nonneg.2 h1) (by ring)
  simpa using this

/-! ### Allocations -/

variable [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K]

/-- Krishna, p. 227: an allocation is an ordered collection of packages, one for each buyer, that
partitions `K`: every object is allocated, and to one buyer only. -/
structure IsAllocation (A : ι → Finset K) : Prop where
  cover : Finset.univ.biUnion A = Finset.univ
  disj : ∀ i j, i ≠ j → Disjoint (A i) (A j)

variable (ι K) in
/-- Krishna, p. 227: the set `𝕂` of all allocations. -/
abbrev Allocation := {A : ι → Finset K // IsAllocation A}

/-- The allocation in which buyer `σ(a)` gets the object `a`. -/
def ofAssign (σ : K → ι) : Allocation ι K :=
  ⟨fun i => Finset.univ.filter fun a => σ a = i,
    ⟨by ext a; simp, fun i j hij => Finset.disjoint_left.2 fun a hi hj => by
      simp only [Finset.mem_filter] at hi hj
      exact hij (hi.2.symm.trans hj.2)⟩⟩

/-- Membership in the package given by an assignment. -/
@[simp] theorem mem_ofAssign (σ : K → ι) (i : ι) (a : K) : a ∈ (ofAssign σ).1 i ↔ σ a = i := by
  simp [ofAssign]

omit [DecidableEq ι] in
/-- Every object goes to some buyer. -/
theorem exists_owner (A : Allocation ι K) (a : K) : ∃ i, a ∈ A.1 i := by
  have : a ∈ Finset.univ.biUnion A.1 := by rw [A.2.cover]; exact Finset.mem_univ a
  simpa using this

/-- The buyer who receives the object `a`. -/
noncomputable def owner (A : Allocation ι K) (a : K) : ι := (exists_owner A a).choose

omit [DecidableEq ι] in
/-- `a` belongs to the package of buyer `i` iff `i` is the owner of `a`. -/
theorem mem_alloc_iff (A : Allocation ι K) (i : ι) (a : K) : a ∈ A.1 i ↔ owner A a = i := by
  have h := (exists_owner A a).choose_spec
  refine ⟨fun hi => ?_, fun he => he ▸ h⟩
  by_contra hne
  exact Finset.disjoint_left.1 (A.2.disj _ _ hne) h hi

/-- Krishna, p. 227: allocations are the same as assignments of one buyer to each object. -/
noncomputable def allocationEquiv : Allocation ι K ≃ (K → ι) where
  toFun A := owner A
  invFun := ofAssign
  left_inv A := by
    refine Subtype.ext (funext fun i => Finset.ext fun a => ?_)
    rw [mem_ofAssign, mem_alloc_iff]
  right_inv σ := by
    funext a
    exact (mem_alloc_iff (ofAssign σ) _ a).1 ((mem_ofAssign σ (σ a) a).2 rfl)

/-- Every allocation comes from an assignment. -/
theorem exists_assign (A : Allocation ι K) : ∃ σ : K → ι, A = ofAssign σ :=
  ⟨owner A, (allocationEquiv.left_inv A).symm⟩

omit [DecidableEq ι] in
/-- **Claim** (Krishna, p. 234): the number of allocations is `N ^ |K|`, which grows exponentially
with the number of objects. -/
theorem claim_16_card_allocations :
    Nat.card (Allocation ι K) = Fintype.card ι ^ Fintype.card K := by
  classical
  rw [Nat.card_congr (allocationEquiv (ι := ι) (K := K)), Nat.card_eq_fintype_card,
    Fintype.card_fun]

/-- The allocation that gives all the objects to buyer `i`. -/
def giveAll (i : ι) : Allocation ι K := ofAssign fun _ => i

/-- Buyer `i` gets everything in `giveAll i`. -/
@[simp] theorem giveAll_self (i : ι) : (giveAll i : Allocation ι K).1 i = Finset.univ := by
  ext a; simp [giveAll]

/-- The other buyers get nothing in `giveAll i`. -/
theorem giveAll_of_ne {i j : ι} (h : j ≠ i) : (giveAll i : Allocation ι K).1 j = ∅ := by
  ext a; simp [giveAll, h.symm]

omit [DecidableEq ι] in
/-- There is an allocation if there is a buyer. -/
theorem nonempty_allocation [Nonempty ι] : Nonempty (Allocation ι K) := by
  classical
  exact ⟨giveAll (Classical.arbitrary ι)⟩

/-! ### Welfare and efficiency -/

/-- Krishna, p. 229: social welfare, the sum of the buyers' values. -/
def welfare (x : ι → PackageValue K) (A : ι → Finset K) : ℝ := ∑ i, x i (A i)

/-- Krishna, (16.3), p. 229: the welfare of the buyers other than `i`. -/
def othersWelfare (x : ι → PackageValue K) (i : ι) (A : ι → Finset K) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, x j (A j)

/-- Krishna, p. 229: the allocation `A` maximises social welfare over all allocations. -/
def IsEfficient (x : ι → PackageValue K) (A : Allocation ι K) : Prop :=
  ∀ B : Allocation ι K, welfare x B.1 ≤ welfare x A.1

/-- Krishna, (16.2), p. 229: the maximal social welfare `W(x)`. -/
noncomputable def maxWelfare (x : ι → PackageValue K) : ℝ :=
  ⨆ A : Allocation ι K, welfare x A.1

omit [Fintype K] [DecidableEq K] in
/-- Social welfare is buyer `i`'s value plus the welfare of the others. -/
theorem welfare_eq (x : ι → PackageValue K) (i : ι) (A : ι → Finset K) :
    welfare x A = x i (A i) + othersWelfare x i A :=
  (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm

omit [Fintype K] [DecidableEq K] in
/-- The welfare of the others does not depend on buyer `i`'s value. -/
theorem othersWelfare_update (x : ι → PackageValue K) (i : ι) (z : PackageValue K)
    (A : ι → Finset K) : othersWelfare (Function.update x i z) i A = othersWelfare x i A :=
  Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

omit [Fintype K] [DecidableEq K] in
/-- Welfare when buyer `i` has the value vector `z`. -/
theorem welfare_update (x : ι → PackageValue K) (i : ι) (z : PackageValue K)
    (A : ι → Finset K) :
    welfare (Function.update x i z) A = z (A i) + othersWelfare x i A := by
  rw [welfare_eq _ i, othersWelfare_update, Function.update_self]

omit [Fintype K] [DecidableEq K] in
/-- Welfare when buyer `i` has the value vector `0`. -/
theorem welfare_update_zero (x : ι → PackageValue K) (i : ι) (A : ι → Finset K) :
    welfare (Function.update x i 0) A = othersWelfare x i A := by
  rw [welfare_update]; simp

omit [DecidableEq ι] in
/-- No allocation has a welfare above `W(x)`. -/
theorem welfare_le_max (x : ι → PackageValue K) (A : Allocation ι K) :
    welfare x A.1 ≤ maxWelfare x := by
  classical
  exact le_ciSup (f := fun A : Allocation ι K => welfare x A.1) (Set.finite_range _).bddAbove A

omit [DecidableEq ι] in
/-- An efficient allocation exists for every profile of values. -/
theorem exists_efficient [Nonempty ι] (x : ι → PackageValue K) :
    ∃ A : Allocation ι K, IsEfficient x A := by
  classical
  have := nonempty_allocation (ι := ι) (K := K)
  obtain ⟨A, hA⟩ := Finite.exists_max fun A : Allocation ι K => welfare x A.1
  exact ⟨A, hA⟩

omit [DecidableEq ι] in
/-- **Equation (16.2)** (Krishna, p. 229): `W(x)` is the welfare from any efficient allocation. -/
theorem equation_16_2 {x : ι → PackageValue K} {A : Allocation ι K} (hA : IsEfficient x A) :
    maxWelfare x = welfare x A.1 :=
  have : Nonempty (Allocation ι K) := ⟨A⟩
  le_antisymm (ciSup_le hA) (welfare_le_max x A)

omit [DecidableEq ι] in
/-- An allocation is efficient iff its welfare is `W(x)`. -/
theorem isEfficient_iff {x : ι → PackageValue K} {A : Allocation ι K} :
    IsEfficient x A ↔ welfare x A.1 = maxWelfare x :=
  ⟨fun h => (equation_16_2 h).symm, fun h B => h ▸ welfare_le_max x B⟩

omit [DecidableEq ι] in
/-- A bound on the welfare of all allocations bounds `W(x)`. -/
theorem maxWelfare_le [Nonempty ι] {x : ι → PackageValue K} {c : ℝ}
    (h : ∀ A : Allocation ι K, welfare x A.1 ≤ c) : maxWelfare x ≤ c := by
  classical
  have := nonempty_allocation (ι := ι) (K := K)
  exact ciSup_le h

omit [DecidableEq ι] in
/-- `W(x)` is computed by exhibiting an allocation that no other allocation beats. -/
theorem maxWelfare_eq_of {x : ι → PackageValue K} {c : ℝ} (A : Allocation ι K)
    (hA : welfare x A.1 = c) (h : ∀ B : Allocation ι K, welfare x B.1 ≤ c) :
    maxWelfare x = c ∧ IsEfficient x A := by
  have he : IsEfficient x A := fun B => hA ▸ h B
  exact ⟨(equation_16_2 he).trans hA, he⟩

omit [DecidableEq ι] in
/-- With monotone values it does not matter that allocations must give away every object: packages
that are merely disjoint never yield more than `W(x)`. -/
theorem sum_le_maxWelfare [Nonempty ι] {x : ι → PackageValue K}
    (hx : ∀ i, IsPackageValue (x i)) {T : ι → Finset K}
    (hT : ∀ i j, i ≠ j → Disjoint (T i) (T j)) : ∑ i, x i (T i) ≤ maxWelfare x := by
  classical
  let σ : K → ι := fun a => if h : ∃ i, a ∈ T i then h.choose else Classical.arbitrary ι
  refine le_trans (Finset.sum_le_sum fun i _ => (hx i).mono _ ((ofAssign σ).1 i) fun a ha => ?_)
    (welfare_le_max x (ofAssign σ))
  rw [mem_ofAssign]
  have h : ∃ i, a ∈ T i := ⟨i, ha⟩
  have hσ : σ a = h.choose := by simp only [σ, h, ↓reduceDIte]
  rw [hσ]
  by_contra hne
  exact Finset.disjoint_left.1 (hT _ _ hne) h.choose_spec ha

omit [DecidableEq ι] in
/-- `W(x) ≥ 0`. -/
theorem maxWelfare_nonneg [Nonempty ι] {x : ι → PackageValue K}
    (hx : ∀ i, IsPackageValue (x i)) : 0 ≤ maxWelfare x := by
  classical
  exact (Finset.sum_nonneg fun i _ => (hx i).nonneg _).trans
    (welfare_le_max x (giveAll (Classical.arbitrary ι)))

/-- Krishna, p. 229: `W(0, x⁻ⁱ) = W⁻ⁱ(0, x⁻ⁱ)`, since buyer `i`'s own value is then `0`. -/
theorem maxWelfare_zero_eq_others {x : ι → PackageValue K} {i : ι} {A : Allocation ι K}
    (hA : IsEfficient (Function.update x i 0) A) :
    maxWelfare (Function.update x i 0) = othersWelfare x i A.1 := by
  rw [equation_16_2 hA, welfare_update_zero]

/-- What the others get in any allocation is at most `W(0, x⁻ⁱ)`. -/
theorem othersWelfare_le (x : ι → PackageValue K) (i : ι) (A : Allocation ι K) :
    othersWelfare x i A.1 ≤ maxWelfare (Function.update x i 0) := by
  rw [← welfare_update_zero]; exact welfare_le_max _ A

/-- **Claim** (Krishna, p. 229): `W(0, x⁻ⁱ)` is the maximal welfare in the economy from which buyer
`i` has been removed. It is assumed that values are monotone and that there is another buyer. -/
theorem claim_16_absent {x : ι → PackageValue K} (hx : ∀ j, IsPackageValue (x j)) {i i' : ι}
    (hi : i' ≠ i) :
    maxWelfare (fun j : {j // j ≠ i} => x j) = maxWelfare (Function.update x i 0) := by
  have : Nonempty {j // j ≠ i} := ⟨⟨i', hi⟩⟩
  have : Nonempty ι := ⟨i⟩
  have hsum : ∀ A : ι → Finset K,
      othersWelfare x i A = ∑ j : {j // j ≠ i}, x j (A j) := fun A => by
    rw [othersWelfare]
    exact Finset.sum_subtype _ (by simp) fun j => x j (A j)
  refine le_antisymm (maxWelfare_le fun B => ?_) (maxWelfare_le fun A => ?_)
  · let A : Allocation ι K := ofAssign fun a => (owner B a).1
    have hAB : ∀ j : {j // j ≠ i}, A.1 j = B.1 j := fun j => by
      ext a
      rw [mem_ofAssign, mem_alloc_iff, Subtype.ext_iff]
    have h := othersWelfare_le x i A
    rw [hsum] at h
    simpa only [hAB, welfare] using h
  · rw [welfare_update_zero, hsum]
    exact sum_le_maxWelfare (x := fun j : {j // j ≠ i} => x j) (fun j => hx j)
      (T := fun j => A.1 j) fun j k hjk => A.2.disj _ _ fun h => hjk (Subtype.ext h)

/-! ### Allocation rules and the VCG payments -/

variable (ι K) in
/-- Krishna, p. 228: an allocation rule assigns an allocation to every profile of value vectors. -/
abbrev AllocationRule := (ι → PackageValue K) → Allocation ι K

/-- Krishna, p. 229: the allocation rule `S` is efficient on the type sets `𝒳`. -/
def EfficientOn (X : ι → Set (PackageValue K)) (S : AllocationRule ι K) : Prop :=
  ∀ x, (∀ i, x i ∈ X i) → IsEfficient x (S x)

omit [DecidableEq ι] in
/-- An efficient allocation rule exists. -/
theorem exists_efficient_rule [Nonempty ι] :
    ∃ S : AllocationRule ι K, ∀ X : ι → Set (PackageValue K), EfficientOn X S :=
  ⟨fun x => (exists_efficient x).choose, fun _ x _ => (exists_efficient x).choose_spec⟩

/-- **Equation (16.4)** (Krishna, p. 229): the payment of buyer `i` in the VCG mechanism with the
allocation rule `S`, `∑_{j≠i} xʲ(Sʲ(0, x⁻ⁱ)) - ∑_{j≠i} xʲ(Sʲ(x))`. -/
def vcgPay (S : AllocationRule ι K) (x : ι → PackageValue K) (i : ι) : ℝ :=
  othersWelfare x i (S (Function.update x i 0)).1 - othersWelfare x i (S x).1

omit [Fintype ι] [DecidableEq K] [Fintype K] in
/-- Replacing one buyer's value vector by an element of his type set stays in the type sets. -/
theorem update_mem {X : ι → Set (PackageValue K)} {x : ι → PackageValue K}
    (hx : ∀ i, x i ∈ X i) {i : ι} {z : PackageValue K} (hz : z ∈ X i) (j : ι) :
    Function.update x i z j ∈ X j := by
  by_cases h : j = i
  · subst h; simpa using hz
  · simpa [Function.update_of_ne h] using hx j

/-- **Equation (16.4)** (Krishna, p. 229), second form: buyer `i` pays the externality that he
exerts on the others, `W(0, x⁻ⁱ) - W⁻ⁱ(x)`. The first term does not depend on which efficient
allocation the rule selects. -/
theorem equation_16_4 {X : ι → Set (PackageValue K)} {S : AllocationRule ι K}
    (hS : EfficientOn X S) (h0 : ∀ i, 0 ∈ X i) {x : ι → PackageValue K} (hx : ∀ i, x i ∈ X i)
    (i : ι) :
    vcgPay S x i = maxWelfare (Function.update x i 0) - othersWelfare x i (S x).1 := by
  rw [maxWelfare_zero_eq_others (hS _ (update_mem hx (h0 i)))]; rfl

/-- **Equation (16.5), corrected** (Krishna, p. 229): when buyer `i` with value `xⁱ` reports `zⁱ`,
his ex post payoff in the VCG mechanism is the welfare *at the true values* `x` of the allocation
chosen for the reports `(zⁱ, x⁻ⁱ)`, less `W(0, x⁻ⁱ)`. The book prints `W(zⁱ, x⁻ⁱ)` for the first
term, which is the welfare at the reported values. -/
theorem equation_16_5 {X : ι → Set (PackageValue K)} {S : AllocationRule ι K}
    (hS : EfficientOn X S) (h0 : ∀ i, 0 ∈ X i) {x : ι → PackageValue K} (hx : ∀ i, x i ∈ X i)
    {i : ι} {z : PackageValue K} (hz : z ∈ X i) :
    x i ((S (Function.update x i z)).1 i) - vcgPay S (Function.update x i z) i =
      welfare x (S (Function.update x i z)).1 - maxWelfare (Function.update x i 0) := by
  rw [equation_16_4 hS h0 (update_mem hx hz), othersWelfare_update, Function.update_idem,
    welfare_eq x i]
  ring

/-- **Equation (16.5)** (Krishna, p. 230) under truth-telling: buyer `i`'s payoff in the VCG
mechanism is `W(x) - W(0, x⁻ⁱ)`. It does not depend on the selection of the efficient
allocations. -/
theorem equation_16_5_truthful {X : ι → Set (PackageValue K)} {S : AllocationRule ι K}
    (hS : EfficientOn X S) (h0 : ∀ i, 0 ∈ X i) {x : ι → PackageValue K} (hx : ∀ i, x i ∈ X i)
    (i : ι) :
    x i ((S x).1 i) - vcgPay S x i = maxWelfare x - maxWelfare (Function.update x i 0) := by
  have h := equation_16_5 hS h0 hx (hx i)
  rw [Function.update_eq_self] at h
  rw [h, equation_16_2 (hS x hx)]

/-- Krishna, p. 230: `W(x) ≥ W(0, x⁻ⁱ)` for nonnegative values, so the VCG mechanism is ex post
individually rational. -/
theorem maxWelfare_zero_le [Nonempty ι] {x : ι → PackageValue K} {i : ι}
    (hx : ∀ S, 0 ≤ x i S) : maxWelfare (Function.update x i 0) ≤ maxWelfare x :=
  maxWelfare_le fun A => by
    rw [welfare_update_zero]
    refine le_trans ?_ (welfare_le_max x A)
    rw [welfare_eq x i]
    linarith [hx (A.1 i)]

/-- VCG payments are nonnegative. -/
theorem vcgPay_nonneg {X : ι → Set (PackageValue K)} {S : AllocationRule ι K}
    (hS : EfficientOn X S) (h0 : ∀ i, 0 ∈ X i) {x : ι → PackageValue K} (hx : ∀ i, x i ∈ X i)
    (i : ι) : 0 ≤ vcgPay S x i := by
  rw [equation_16_4 hS h0 hx]
  exact sub_nonneg.2 (othersWelfare_le x i (S x))

/-- VCG payments never exceed the value of the package received. -/
theorem vcgPay_le {X : ι → Set (PackageValue K)} {S : AllocationRule ι K}
    (hS : EfficientOn X S) (h0 : ∀ i, 0 ∈ X i) {x : ι → PackageValue K} (hx : ∀ i, x i ∈ X i)
    {i : ι} (hi : ∀ T, 0 ≤ x i T) : vcgPay S x i ≤ x i ((S x).1 i) := by
  have : Nonempty ι := ⟨i⟩
  have h1 := equation_16_5_truthful hS h0 hx i
  have h2 := maxWelfare_zero_le hi
  linarith

/-- **Claim** (Krishna, p. 234): the payment of a buyer who receives nothing is `0`, so an
allocation problem without buyer `i` has to be solved only for the buyers who receive an object. -/
theorem claim_16_empty_pays_zero {X : ι → Set (PackageValue K)} {S : AllocationRule ι K}
    (hS : EfficientOn X S) (h0 : ∀ i, 0 ∈ X i) {x : ι → PackageValue K} (hx : ∀ i, x i ∈ X i)
    {i : ι} (hi : IsPackageValue (x i)) (hA : (S x).1 i = ∅) : vcgPay S x i = 0 := by
  refine le_antisymm ?_ (vcgPay_nonneg hS h0 hx i)
  have := vcgPay_le hS h0 hx hi.nonneg
  rwa [hA, hi.empty] at this

/-- Krishna, p. 230: the seller's revenue in the VCG mechanism. -/
def vcgRevenue (S : AllocationRule ι K) (x : ι → PackageValue K) : ℝ := ∑ i, vcgPay S x i

/-- The revenue of the VCG mechanism is `∑ᵢ W(0, x⁻ⁱ) - (N - 1) W(x)`. Unlike the payments of the
buyers, it does not depend on the selection of the efficient allocations. -/
theorem vcgRevenue_eq {X : ι → Set (PackageValue K)} {S : AllocationRule ι K}
    (hS : EfficientOn X S) (h0 : ∀ i, 0 ∈ X i) {x : ι → PackageValue K} (hx : ∀ i, x i ∈ X i) :
    vcgRevenue S x =
      ∑ i, maxWelfare (Function.update x i 0) - (Fintype.card ι - 1) * maxWelfare x := by
  have h : ∀ i, vcgPay S x i =
      x i ((S x).1 i) - (maxWelfare x - maxWelfare (Function.update x i 0)) := fun i => by
    rw [← equation_16_5_truthful hS h0 hx i]; ring
  have h2 := equation_16_2 (hS x hx)
  rw [welfare] at h2
  simp only [vcgRevenue, h, Finset.sum_sub_distrib, ← h2, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  ring

end Krishna.NonidenticalObjects
