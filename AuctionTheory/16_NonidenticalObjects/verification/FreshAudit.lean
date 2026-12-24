import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Lattice
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas
import MWGMechanismDesign.LinearBIC
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import MWGMechanismDesign.Quasilinear
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Order.Partition.Finpartition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Data.EReal.Basic
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Direct mechanisms and revenue equivalence

Krishna, *Auction Theory*, §16.1, p. 228.

The value vectors are independent, buyer `i`'s with an arbitrary law `μ i` on the space of value
vectors. A direct mechanism is an allocation rule with a payment rule. The probabilities
`qⁱ(S, zⁱ)`, the expected payments `mⁱ(zⁱ)` and the expected payoffs are integrals over the values
of the others, and the book's formula `qⁱ(zⁱ) · xⁱ - mⁱ(zⁱ)` is proved (`interimPayoff_eq`).

* `ray_envelope`: the formula (16.1) for any interim functions `(q, m)` satisfying the incentive
  constraints, including the existence of the integral.
* `equation_16_1`, `proposition_16_1`: the payoff formula and revenue equivalence.
* `footnote_16_1`: the same for randomised allocation rules.

The profile `Function.update ω i z` is the book's `(zⁱ, ω⁻ⁱ)`; the coordinate `ω i` is ignored.
-/

namespace Krishna.NonidenticalObjects

open MeasureTheory

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K]

/-! ### The payoff formula along rays -/

omit [Fintype K] [DecidableEq K] in
/-- If `g(s)` is a subgradient of `U` at every `s ∈ [0, 1]`, then `g` is integrable on `[0, 1]` and
`U(1) = U(0) + ∫₀¹ g`. No regularity of `U` or `g` is assumed. -/
theorem ray_integral {U g : ℝ → ℝ}
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, U s + (t - s) * g s ≤ U t) :
    IntervalIntegrable g volume 0 1 ∧ U 1 = U 0 + ∫ t in (0 : ℝ)..1, g t := by
  have hmono : MonotoneOn g (Set.Icc 0 1) := by
    intro s hs t ht hst
    rcases hst.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have h1 := h s hs t ht
      have h2 := h t ht s hs
      have h3 : (t - s) * g s ≤ (t - s) * g t := by linarith
      exact le_of_mul_le_mul_left h3 (sub_pos.2 hlt)
  refine ⟨MonotoneOn.intervalIntegrable (by rwa [Set.uIcc_of_le zero_le_one]), ?_⟩
  refine MWG.MechanismDesign.integral_eq_of_slope_bounds hmono (fun s hs t ht _ => ?_) 1
    ⟨zero_le_one, le_rfl⟩
  have h1 := h s hs t ht
  have h2 := h t ht s hs
  constructor <;> linarith

/-- The inner product `q · x` of a vector of probabilities and a value vector. -/
def dot (q x : Finset K → ℝ) : ℝ := ∑ T, q T * x T

omit [DecidableEq K] in
/-- `q · (t x) = t (q · x)`. -/
theorem dot_smul (q x : Finset K → ℝ) (t : ℝ) : dot q (t • x) = t * dot q x := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun T _ => by ring

omit [DecidableEq K] in
/-- `q · 0 = 0`. -/
theorem dot_zero (q : Finset K → ℝ) : dot q 0 = 0 := by simp [dot]

omit [DecidableEq K] in
/-- **Equation (16.1)** (Krishna, p. 228) for arbitrary interim functions: if `(q, m)` satisfies the
incentive constraints on a type set, then `t ↦ q(tx) · x` is integrable on `[0, 1]` and the
truthful payoff is `U(x) = U(0) + ∫₀¹ q(tx) · x dt`. -/
theorem ray_envelope {X : Set (PackageValue K)} (hX : IsTypeSet X)
    {q : PackageValue K → Finset K → ℝ} {m : PackageValue K → ℝ}
    (hIC : ∀ x ∈ X, ∀ z ∈ X, dot (q z) x - m z ≤ dot (q x) x - m x) {x : PackageValue K}
    (hx : x ∈ X) :
    IntervalIntegrable (fun t : ℝ => dot (q (t • x)) x) volume 0 1 ∧
      dot (q x) x - m x = (dot (q 0) 0 - m 0) + ∫ t in (0 : ℝ)..1, dot (q (t • x)) x := by
  have h := ray_integral (U := fun t : ℝ => dot (q (t • x)) (t • x) - m (t • x))
    (g := fun t : ℝ => dot (q (t • x)) x) fun s hs t ht => by
      have := hIC (t • x) (hX.smul_mem hx ht.1 ht.2) (s • x) (hX.smul_mem hx hs.1 hs.2)
      simp only [dot_smul] at this ⊢
      linarith
  simpa using h

/-! ### Direct mechanisms -/

variable (ι K) in
/-- Krishna, p. 228: a direct mechanism `(𝕊, M)`, an allocation rule with a payment rule. -/
structure DirectMechanism where
  alloc : AllocationRule ι K
  pay : (ι → PackageValue K) → ι → ℝ

/-- Krishna, p. 228: the probability `qⁱ(T, zⁱ)` that buyer `i` is allocated the package `T` when
he reports `zⁱ` and the others report truthfully. -/
noncomputable def allocProb (μ : ι → Measure (PackageValue K)) (M : DirectMechanism ι K) (i : ι)
    (z : PackageValue K) (T : Finset K) : ℝ :=
  (Measure.pi μ).real {ω | (M.alloc (Function.update ω i z)).1 i = T}

/-- Krishna, p. 228: buyer `i`'s expected payment `mⁱ(zⁱ)` when he reports `zⁱ`. -/
noncomputable def interimPay (μ : ι → Measure (PackageValue K)) (M : DirectMechanism ι K) (i : ι)
    (z : PackageValue K) : ℝ :=
  ∫ ω, M.pay (Function.update ω i z) i ∂(Measure.pi μ)

/-- Krishna, p. 228: buyer `i`'s expected payoff when his value vector is `x`, he reports `z` and
the others report truthfully. -/
noncomputable def interimPayoff (μ : ι → Measure (PackageValue K)) (M : DirectMechanism ι K)
    (i : ι) (x z : PackageValue K) : ℝ :=
  ∫ ω, (x ((M.alloc (Function.update ω i z)).1 i) - M.pay (Function.update ω i z) i)
    ∂(Measure.pi μ)

variable (μ : ι → Measure (PackageValue K)) (X : ι → Set (PackageValue K)) in
/-- The expectations of the model exist: the allocation rule is measurable, and the payments of
every buyer have an expectation for each of his reports. -/
structure IsRegular (M : DirectMechanism ι K) : Prop where
  meas : ∀ A, MeasurableSet {x | M.alloc x = A}
  integ : ∀ i, ∀ z ∈ X i,
    Integrable (fun ω => M.pay (Function.update ω i z) i) (Measure.pi μ)

/-- The laws of the value vectors are carried by the type sets. -/
def IsCarried (μ : ι → Measure (PackageValue K)) (X : ι → Set (PackageValue K)) : Prop :=
  ∀ i, ∀ᵐ x ∂(μ i), x ∈ X i

/-- Krishna, p. 228: incentive compatibility, truth-telling is an equilibrium. -/
def IsIC (μ : ι → Measure (PackageValue K)) (X : ι → Set (PackageValue K))
    (M : DirectMechanism ι K) : Prop :=
  ∀ i, ∀ x ∈ X i, ∀ z ∈ X i, interimPayoff μ M i x z ≤ interimPayoff μ M i x x

/-- Krishna, p. 228: individual rationality, `Uⁱ(xⁱ) ≥ 0`. -/
def IsIR (μ : ι → Measure (PackageValue K)) (X : ι → Set (PackageValue K))
    (M : DirectMechanism ι K) : Prop :=
  ∀ i, ∀ x ∈ X i, 0 ≤ interimPayoff μ M i x x

omit [DecidableEq ι] [Fintype K] [DecidableEq K] in
/-- Almost surely every value vector lies in its type set. -/
theorem IsCarried.ae_all {μ : ι → Measure (PackageValue K)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ι → Set (PackageValue K)} (h : IsCarried μ X) :
    ∀ᵐ ω ∂(Measure.pi μ), ∀ i, ω i ∈ X i :=
  ae_all_iff.2 fun i => (measurePreserving_eval μ i).quasiMeasurePreserving.ae (h i)

omit [DecidableEq ι] in
/-- A function of the allocation chosen by a measurable rule is measurable. -/
theorem measurable_alloc_comp {S : AllocationRule ι K} (hS : ∀ A, MeasurableSet {x | S x = A})
    {β : Type*} [MeasurableSpace β] (f : Allocation ι K → β) : Measurable fun x => f (S x) := by
  classical
  let _ : MeasurableSpace (Allocation ι K) := ⊤
  have h : Measurable S := measurable_to_countable' fun A => hS A
  exact (measurable_from_top (f := f)).comp h

/-- A real function of the allocation chosen after a report has an expectation. -/
theorem integrable_alloc_comp {μ : ι → Measure (PackageValue K)}
    [∀ i, IsProbabilityMeasure (μ i)] {S : AllocationRule ι K}
    (hS : ∀ A, MeasurableSet {x | S x = A}) (f : Allocation ι K → ℝ) (i : ι)
    (z : PackageValue K) :
    Integrable (fun ω => f (S (Function.update ω i z))) (Measure.pi μ) := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun A => ‖f A‖).bddAbove
  exact Integrable.of_bound
    ((measurable_alloc_comp hS f).comp measurable_update_left).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω => hC ⟨_, rfl⟩)

/-- The expected value `qⁱ(z) · x` of the package received after the report `z`. -/
theorem integral_value_eq {μ : ι → Measure (PackageValue K)} [∀ i, IsProbabilityMeasure (μ i)]
    {M : DirectMechanism ι K} (hS : ∀ A, MeasurableSet {x | M.alloc x = A}) (i : ι)
    (x z : PackageValue K) :
    ∫ ω, x ((M.alloc (Function.update ω i z)).1 i) ∂(Measure.pi μ) =
      dot (allocProb μ M i z) x := by
  have hm : ∀ T, MeasurableSet {ω : ι → PackageValue K |
      (M.alloc (Function.update ω i z)).1 i = T} := fun T =>
    ((measurable_alloc_comp hS fun A => A.1 i = T).comp measurable_update_left).setOf
  have h : ∀ ω : ι → PackageValue K, x ((M.alloc (Function.update ω i z)).1 i) =
      ∑ T, {ω : ι → PackageValue K | (M.alloc (Function.update ω i z)).1 i = T}.indicator
        (fun _ => x T) ω := fun ω => by
    simp [Set.indicator_apply]
  simp only [h]
  rw [integral_finsetSum _ fun T _ => (integrable_const _).indicator (hm T)]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [integral_indicator_const _ (hm T)]
  rfl

/-- **Claim** (Krishna, p. 228): buyer `i`'s expected payoff from reporting `z` when his value
vector is `x` is `qⁱ(z) · x - mⁱ(z)`. -/
theorem interimPayoff_eq {μ : ι → Measure (PackageValue K)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ι → Set (PackageValue K)} {M : DirectMechanism ι K} (hM : IsRegular μ X M) {i : ι}
    (x : PackageValue K) {z : PackageValue K} (hz : z ∈ X i) :
    interimPayoff μ M i x z = dot (allocProb μ M i z) x - interimPay μ M i z := by
  rw [interimPayoff, integral_sub (integrable_alloc_comp hM.meas (fun A => x (A.1 i)) i z)
    (hM.integ i z hz), integral_value_eq hM.meas]
  rfl

/-- The allocation probabilities `qⁱ(·, z)` are nonnegative and add up to one. -/
theorem allocProb_nonneg_sum {μ : ι → Measure (PackageValue K)}
    [∀ i, IsProbabilityMeasure (μ i)] {M : DirectMechanism ι K}
    (hS : ∀ A, MeasurableSet {x | M.alloc x = A}) (i : ι) (z : PackageValue K) :
    (∀ T, 0 ≤ allocProb μ M i z T) ∧ ∑ T, allocProb μ M i z T = 1 := by
  refine ⟨fun T => measureReal_nonneg, ?_⟩
  have h := integral_value_eq (μ := μ) hS i (fun _ => 1) z
  simpa [dot] using h.symm

/-! ### Revenue equivalence -/

/-- **Equation (16.1)** (Krishna, p. 228): in an incentive compatible mechanism
`Uⁱ(xⁱ) = Uⁱ(0) + ∫₀¹ qⁱ(t xⁱ) · xⁱ dt` for every `xⁱ ∈ 𝒳ⁱ`. The integral exists. -/
theorem equation_16_1 {μ : ι → Measure (PackageValue K)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ι → Set (PackageValue K)} (hX : ∀ i, IsTypeSet (X i)) {M : DirectMechanism ι K}
    (hM : IsRegular μ X M) (hIC : IsIC μ X M) {i : ι} {x : PackageValue K} (hx : x ∈ X i) :
    IntervalIntegrable (fun t : ℝ => dot (allocProb μ M i (t • x)) x) volume 0 1 ∧
      interimPayoff μ M i x x =
        interimPayoff μ M i 0 0 + ∫ t in (0 : ℝ)..1, dot (allocProb μ M i (t • x)) x := by
  rw [interimPayoff_eq hM x hx, interimPayoff_eq hM 0 (hX i).zero_mem]
  refine ray_envelope (hX i) (m := interimPay μ M i) (fun y hy z hz => ?_) hx
  rw [← interimPayoff_eq hM y hz, ← interimPayoff_eq hM y hy]
  exact hIC i y hy z hz

/-- If two mechanisms have the same allocation rule on the type sets, the allocation probabilities
agree. -/
theorem allocProb_congr {μ : ι → Measure (PackageValue K)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ι → Set (PackageValue K)} (hμ : IsCarried μ X) {M M' : DirectMechanism ι K}
    (hMM' : ∀ x, (∀ i, x i ∈ X i) → M.alloc x = M'.alloc x) {i : ι} {z : PackageValue K}
    (hz : z ∈ X i) : allocProb μ M i z = allocProb μ M' i z := by
  funext T
  refine measureReal_congr ?_
  filter_upwards [hμ.ae_all] with ω hω
  refine propext ?_
  rw [hMM' _ (update_mem hω hz)]

/-- **Proposition 16.1** (Krishna, p. 228): in any two incentive compatible mechanisms with the same
allocation rule, the expected payoff functions of a buyer differ by an additive constant, and so do
his expected payment functions. -/
theorem proposition_16_1 {μ : ι → Measure (PackageValue K)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ι → Set (PackageValue K)} (hX : ∀ i, IsTypeSet (X i)) (hμ : IsCarried μ X)
    {M M' : DirectMechanism ι K} (hM : IsRegular μ X M) (hM' : IsRegular μ X M')
    (hIC : IsIC μ X M) (hIC' : IsIC μ X M')
    (hMM' : ∀ x, (∀ i, x i ∈ X i) → M.alloc x = M'.alloc x) (i : ι) :
    ∃ c : ℝ, ∀ x ∈ X i,
      interimPayoff μ M' i x x = interimPayoff μ M i x x + c ∧
        interimPay μ M' i x = interimPay μ M i x - c := by
  refine ⟨interimPayoff μ M' i 0 0 - interimPayoff μ M i 0 0, fun x hx => ?_⟩
  have h1 := (equation_16_1 hX hM hIC hx).2
  have h2 := (equation_16_1 hX hM' hIC' hx).2
  have h3 : ∫ t in (0 : ℝ)..1, dot (allocProb μ M' i (t • x)) x =
      ∫ t in (0 : ℝ)..1, dot (allocProb μ M i (t • x)) x := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [allocProb_congr hμ hMM' ((hX i).smul_mem hx ht.1 ht.2)]
  have h4 : interimPayoff μ M' i x x = interimPayoff μ M i x x +
      (interimPayoff μ M' i 0 0 - interimPayoff μ M i 0 0) := by
    rw [h1, h2, h3]; ring
  refine ⟨h4, ?_⟩
  have h5 := interimPayoff_eq hM x hx
  have h6 := interimPayoff_eq hM' x hx
  rw [← allocProb_congr hμ hMM' hx] at h6
  linarith

/-! ### Randomised allocation rules -/

variable (ι K) in
/-- Krishna, footnote 1, p. 228: a direct mechanism with a randomised allocation rule. For each
profile `lottery x` is a probability distribution over the assignments of the objects to the buyers,
that is, over the allocations. -/
structure RandomMechanism where
  lottery : (ι → PackageValue K) → (K → ι) → ℝ
  pay : (ι → PackageValue K) → ι → ℝ
  nonneg : ∀ x σ, 0 ≤ lottery x σ
  sum_one : ∀ x, ∑ σ, lottery x σ = 1

/-- The expected value to buyer `i` with value vector `x` of the lottery chosen at the profile
`y`. -/
def RandomMechanism.value (M : RandomMechanism ι K) (y : ι → PackageValue K) (i : ι)
    (x : PackageValue K) : ℝ :=
  ∑ σ, M.lottery y σ * x ((ofAssign σ).1 i)

/-- The probability that buyer `i` is allocated `T` after the report `z`, with a randomised rule. -/
noncomputable def RandomMechanism.allocProb (μ : ι → Measure (PackageValue K))
    (M : RandomMechanism ι K) (i : ι) (z : PackageValue K) (T : Finset K) : ℝ :=
  ∫ ω, ∑ σ with (ofAssign σ).1 i = T, M.lottery (Function.update ω i z) σ ∂(Measure.pi μ)

/-- The expected payment after the report `z`. -/
noncomputable def RandomMechanism.interimPay (μ : ι → Measure (PackageValue K))
    (M : RandomMechanism ι K) (i : ι) (z : PackageValue K) : ℝ :=
  ∫ ω, M.pay (Function.update ω i z) i ∂(Measure.pi μ)

/-- The expected payoff of buyer `i` with value vector `x` after the report `z`. -/
noncomputable def RandomMechanism.interimPayoff (μ : ι → Measure (PackageValue K))
    (M : RandomMechanism ι K) (i : ι) (x z : PackageValue K) : ℝ :=
  ∫ ω, (M.value (Function.update ω i z) i x - M.pay (Function.update ω i z) i) ∂(Measure.pi μ)

variable (μ : ι → Measure (PackageValue K)) (X : ι → Set (PackageValue K)) in
/-- The expectations of a randomised mechanism exist. -/
structure RandomMechanism.IsRegular (M : RandomMechanism ι K) : Prop where
  meas : ∀ σ, Measurable fun x => M.lottery x σ
  integ : ∀ i, ∀ z ∈ X i,
    Integrable (fun ω => M.pay (Function.update ω i z) i) (Measure.pi μ)

/-- Incentive compatibility of a randomised mechanism. -/
def RandomMechanism.IsIC (μ : ι → Measure (PackageValue K)) (X : ι → Set (PackageValue K))
    (M : RandomMechanism ι K) : Prop :=
  ∀ i, ∀ x ∈ X i, ∀ z ∈ X i, M.interimPayoff μ i x z ≤ M.interimPayoff μ i x x

/-- Probabilities in a lottery have expectations. -/
theorem RandomMechanism.integrable_lottery {μ : ι → Measure (PackageValue K)}
    [∀ i, IsProbabilityMeasure (μ i)] {M : RandomMechanism ι K}
    (hM : ∀ σ, Measurable fun x => M.lottery x σ) (i : ι) (z : PackageValue K) (σ : K → ι) :
    Integrable (fun ω => M.lottery (Function.update ω i z) σ) (Measure.pi μ) :=
  Integrable.of_bound ((hM σ).comp measurable_update_left).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (M.nonneg _ _), ← M.sum_one (Function.update ω i z)]
      exact Finset.single_le_sum (fun τ _ => M.nonneg _ τ) (Finset.mem_univ σ))

/-- With a randomised rule the expected payoff is again `qⁱ(z) · x - mⁱ(z)`. -/
theorem RandomMechanism.interimPayoff_eq {μ : ι → Measure (PackageValue K)}
    [∀ i, IsProbabilityMeasure (μ i)] {X : ι → Set (PackageValue K)} {M : RandomMechanism ι K}
    (hM : M.IsRegular μ X) {i : ι} (x : PackageValue K) {z : PackageValue K} (hz : z ∈ X i) :
    (Integrable (fun ω => M.value (Function.update ω i z) i x) (Measure.pi μ) ∧
      ∫ ω, M.value (Function.update ω i z) i x ∂(Measure.pi μ) = dot (M.allocProb μ i z) x) ∧
    M.interimPayoff μ i x z = dot (M.allocProb μ i z) x - M.interimPay μ i z := by
  have hint := fun σ => RandomMechanism.integrable_lottery (μ := μ) hM.meas i z σ
  have h1 : Integrable (fun ω => M.value (Function.update ω i z) i x) (Measure.pi μ) :=
    integrable_finsetSum _ fun σ _ => (hint σ).mul_const _
  have h2 : ∫ ω, M.value (Function.update ω i z) i x ∂(Measure.pi μ) =
      dot (M.allocProb μ i z) x := by
    simp only [RandomMechanism.value]
    rw [integral_finsetSum _ fun σ _ => (hint σ).mul_const _, dot,
      ← Finset.sum_fiberwise Finset.univ fun σ : K → ι => (ofAssign σ).1 i]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [RandomMechanism.allocProb, integral_finsetSum _ fun σ _ => hint σ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [integral_mul_const, (Finset.mem_filter.1 hσ).2]
  refine ⟨⟨h1, h2⟩, ?_⟩
  rw [RandomMechanism.interimPayoff, integral_sub h1 (hM.integ i z hz), h2]
  rfl

/-- **Footnote 1** (Krishna, p. 228): the payoff formula (16.1) holds for randomised allocation
rules. -/
theorem footnote_16_1_payoff {μ : ι → Measure (PackageValue K)}
    [∀ i, IsProbabilityMeasure (μ i)] {X : ι → Set (PackageValue K)}
    (hX : ∀ i, IsTypeSet (X i)) {M : RandomMechanism ι K} (hM : M.IsRegular μ X)
    (hIC : M.IsIC μ X) {i : ι} {x : PackageValue K} (hx : x ∈ X i) :
    IntervalIntegrable (fun t : ℝ => dot (M.allocProb μ i (t • x)) x) volume 0 1 ∧
      M.interimPayoff μ i x x =
        M.interimPayoff μ i 0 0 + ∫ t in (0 : ℝ)..1, dot (M.allocProb μ i (t • x)) x := by
  rw [(RandomMechanism.interimPayoff_eq hM x hx).2,
    (RandomMechanism.interimPayoff_eq hM 0 (hX i).zero_mem).2]
  refine ray_envelope (hX i) (m := M.interimPay μ i) (fun y hy z hz => ?_) hx
  rw [← (RandomMechanism.interimPayoff_eq hM y hz).2,
    ← (RandomMechanism.interimPayoff_eq hM y hy).2]
  exact hIC i y hy z hz

/-- **Footnote 1** (Krishna, p. 228): Proposition 16.1 holds for randomised allocation rules. -/
theorem footnote_16_1 {μ : ι → Measure (PackageValue K)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ι → Set (PackageValue K)} (hX : ∀ i, IsTypeSet (X i)) (hμ : IsCarried μ X)
    {M M' : RandomMechanism ι K} (hM : M.IsRegular μ X) (hM' : M'.IsRegular μ X)
    (hIC : M.IsIC μ X) (hIC' : M'.IsIC μ X)
    (hMM' : ∀ x, (∀ i, x i ∈ X i) → M.lottery x = M'.lottery x) (i : ι) :
    ∃ c : ℝ, ∀ x ∈ X i,
      M'.interimPayoff μ i x x = M.interimPayoff μ i x x + c ∧
        M'.interimPay μ i x = M.interimPay μ i x - c := by
  have hq : ∀ z ∈ X i, M'.allocProb μ i z = M.allocProb μ i z := fun z hz => by
    funext T
    refine integral_congr_ae ?_
    filter_upwards [hμ.ae_all] with ω hω
    rw [hMM' _ (update_mem hω hz)]
  refine ⟨M'.interimPayoff μ i 0 0 - M.interimPayoff μ i 0 0, fun x hx => ?_⟩
  have h1 := (footnote_16_1_payoff hX hM hIC hx).2
  have h2 := (footnote_16_1_payoff hX hM' hIC' hx).2
  have h3 : ∫ t in (0 : ℝ)..1, dot (M'.allocProb μ i (t • x)) x =
      ∫ t in (0 : ℝ)..1, dot (M.allocProb μ i (t • x)) x := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [hq _ ((hX i).smul_mem hx ht.1 ht.2)]
  have h4 : M'.interimPayoff μ i x x = M.interimPayoff μ i x x +
      (M'.interimPayoff μ i 0 0 - M.interimPayoff μ i 0 0) := by
    rw [h1, h2, h3]; ring
  refine ⟨h4, ?_⟩
  have h5 := (RandomMechanism.interimPayoff_eq hM x hx).2
  have h6 := (RandomMechanism.interimPayoff_eq hM' x hx).2
  rw [hq x hx] at h6
  linarith

end Krishna.NonidenticalObjects

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The VCG mechanism for nonidentical objects

Krishna, *Auction Theory*, §16.2, pp. 229-230.

* `vcg_strategyProof`, `claim_16_dominant`: truth-telling is weakly dominant. This is derived from
  Groves' theorem, MWG Proposition 23.C.4.
* `exists_measurable_rule`: efficient allocation rules with well-defined expectations exist.
* `vcg_isRegular`, `claim_16_vcg_ic`, `claim_16_vcg_ir`: the VCG mechanism is incentive compatible
  and individually rational for arbitrary independent laws, without any moment condition.
* `efficient_ray`: the expected payoff in the VCG mechanism is the integral of (16.1) for every
  efficient allocation rule, whatever its selection.

**Departure.** (16.5) is printed with the welfare at the reported values
(`equation_16_5_printed_false`).
-/

namespace Krishna.NonidenticalObjects

open MeasureTheory

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K]

/-- Krishna, p. 229: the VCG mechanism with the allocation rule `S`. -/
def vcg (S : AllocationRule ι K) : DirectMechanism ι K := ⟨S, vcgPay S⟩

/-! ### Dominance -/

/-- **Claim** (Krishna, p. 230), in the terms of MWG, Section 23.C: the VCG mechanism is a Groves
mechanism, so truth-telling is a dominant strategy equilibrium. The types of buyer `i` are the
elements of `𝒳ⁱ`. -/
theorem vcg_strategyProof {X : ι → Set (PackageValue K)} {S : AllocationRule ι K}
    (hS : EfficientOn X S) :
    MWG.MechanismDesign.StrategyProof
      (MWG.MechanismDesign.qlU
        (fun i (A : Allocation ι K) (θ : {x // x ∈ X i}) => θ.1 (A.1 i)) fun _ => 0)
      fun θ => (S fun j => (θ j).1, fun i => -vcgPay S (fun j => (θ j).1) i) := by
  have hco : ∀ (θ : (j : ι) → {x // x ∈ X j}) (i : ι) (a : {x // x ∈ X i}),
      (fun j => (Function.update θ i a j).1) = Function.update (fun j => (θ j).1) i a.1 := by
    intro θ i a
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  have h := MWG.MechanismDesign.proposition_23_C_4
    (v := fun i (A : Allocation ι K) (θ : {x // x ∈ X i}) => θ.1 (A.1 i)) (fun _ => 0)
    (k := fun θ => S fun j => (θ j).1) (fun θ B => hS _ (fun j => (θ j).2) B)
    (h := fun i θ => -othersWelfare (fun j => (θ j).1) i
      (S (Function.update (fun j => (θ j).1) i 0)).1) (fun i θ a => by
        simp only [hco, Function.update_idem, othersWelfare_update])
  have he : (fun θ : (j : ι) → {x // x ∈ X j} => ((S fun j => (θ j).1 : Allocation ι K),
      fun i => -vcgPay S (fun j => (θ j).1) i)) = fun θ => (S fun j => (θ j).1,
        MWG.MechanismDesign.grovesTransfer
          (fun i (A : Allocation ι K) (θ : {x // x ∈ X i}) => θ.1 (A.1 i))
          (fun θ => S fun j => (θ j).1) (fun i θ => -othersWelfare (fun j => (θ j).1) i
            (S (Function.update (fun j => (θ j).1) i 0)).1) θ) := by
    funext θ
    refine Prod.ext rfl (funext fun i => ?_)
    simp only [vcgPay, MWG.MechanismDesign.grovesTransfer, othersWelfare]
    ring
  rw [he]
  exact h

/-- **Claim** (Krishna, pp. 229-230): in the VCG mechanism truth-telling is weakly dominant:
whatever the reports of the others, no report gives buyer `i` more than his true value vector. -/
theorem claim_16_dominant {X : ι → Set (PackageValue K)} {S : AllocationRule ι K}
    (hS : EfficientOn X S) {x : ι → PackageValue K} (hx : ∀ i, x i ∈ X i) {i : ι}
    {z : PackageValue K} (hz : z ∈ X i) :
    x i ((S (Function.update x i z)).1 i) - vcgPay S (Function.update x i z) i ≤
      x i ((S x).1 i) - vcgPay S x i := by
  have h := vcg_strategyProof hS i (fun j => ⟨x j, hx j⟩) ⟨z, hz⟩
  have hco : (fun j => (Function.update (fun j => (⟨x j, hx j⟩ : {y // y ∈ X j})) i
      ⟨z, hz⟩ j).1) = Function.update x i z := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  simp only [MWG.MechanismDesign.qlU, hco] at h
  linarith

/-! ### One object: a test case -/

/-- The value vector of a buyer who values a single object at `v`. -/
def oneGood (v : ℝ) : PackageValue (Fin 1) := fun S => if 0 ∈ S then v else 0

/-- `oneGood v` satisfies the standing assumptions for `v ≥ 0`. -/
theorem isPackageValue_oneGood {v : ℝ} (hv : 0 ≤ v) : IsPackageValue (oneGood v) := by
  refine ⟨by simp [oneGood], fun S T hST => ?_⟩
  by_cases hS : 0 ∈ S
  · simp [oneGood, hS, hST hS]
  · by_cases hT : 0 ∈ T <;> simp [oneGood, hS, hT, hv]

omit [DecidableEq ι] in
/-- With one object, welfare is the value of the buyer who receives it. -/
theorem welfare_oneGood (v : ι → ℝ) (A : Allocation ι (Fin 1)) :
    welfare (fun i => oneGood (v i)) A.1 = v (owner A 0) := by
  classical
  simp [welfare, oneGood, mem_alloc_iff]

omit [DecidableEq ι] in
/-- With one object, an allocation is efficient iff the object goes to a buyer with the highest
value. -/
theorem isEfficient_oneGood (v : ι → ℝ) (A : Allocation ι (Fin 1)) :
    IsEfficient (fun i => oneGood (v i)) A ↔ ∀ j, v j ≤ v (owner A 0) := by
  classical
  refine ⟨fun h j => ?_, fun h B => ?_⟩
  · have := h (giveAll j)
    rw [welfare_oneGood, welfare_oneGood] at this
    have hj : owner (giveAll j : Allocation ι (Fin 1)) 0 = j :=
      (mem_alloc_iff _ _ _).1 (by simp)
    rwa [hj] at this
  · rw [welfare_oneGood, welfare_oneGood]; exact h _

omit [Fintype ι] in
/-- Changing one buyer's value of the single object. -/
theorem update_oneGood (v : ι → ℝ) (i : ι) (z : ℝ) :
    Function.update (fun j => oneGood (v j)) i (oneGood z) =
      fun j => oneGood (Function.update v i z j) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj]

/-- The value vector `0` with one object. -/
theorem oneGood_zero : oneGood 0 = 0 := by funext S; simp [oneGood]

/-- **Equation (16.5) is false as printed** (Krishna, p. 229). One object, buyer `0` values it at
`1` and buyer `1` at `0`. If buyer `0` reports `2`, his payoff is `1`, but
`W(z⁰, x¹) - W(0, x¹) = 2`. The first term `W(zⁱ, x⁻ⁱ)` is not maximised by truth-telling either:
it is larger at the report `2`. -/
theorem equation_16_5_printed_false :
    ∃ (S : AllocationRule (Fin 2) (Fin 1)) (x : Fin 2 → PackageValue (Fin 1))
      (z : PackageValue (Fin 1)),
      EfficientOn (fun _ => {y | IsPackageValue y}) S ∧ (∀ i, IsPackageValue (x i)) ∧
      IsPackageValue z ∧
      x 0 ((S (Function.update x 0 z)).1 0) - vcgPay S (Function.update x 0 z) 0 ≠
        maxWelfare (Function.update x 0 z) - maxWelfare (Function.update x 0 0) ∧
      maxWelfare x < maxWelfare (Function.update x 0 z) := by
  obtain ⟨S, hS⟩ := exists_efficient_rule (ι := Fin 2) (K := Fin 1)
  let v : Fin 2 → ℝ := ![1, 0]
  have hv : ∀ i, 0 ≤ v i := by intro i; fin_cases i <;> simp [v]
  have hx : ∀ i, IsPackageValue (oneGood (v i)) := fun i => isPackageValue_oneGood (hv i)
  have hz : IsPackageValue (oneGood 2) := isPackageValue_oneGood (by norm_num)
  have hW : ∀ u : Fin 2 → ℝ, (∀ j, u j ≤ u 0) → maxWelfare (fun i => oneGood (u i)) = u 0 := by
    intro u hu
    refine (maxWelfare_eq_of (giveAll 0) ?_ fun B => ?_).1
    · rw [welfare_oneGood, (mem_alloc_iff _ _ _).1 (?_ : (0 : Fin 1) ∈ (giveAll 0).1 (0 : Fin 2))]
      simp
    · rw [welfare_oneGood]; exact hu _
  have hW1 : maxWelfare (fun i => oneGood (v i)) = 1 := by
    rw [hW v (by intro j; fin_cases j <;> simp [v])]; simp [v]
  have hW2 : maxWelfare (Function.update (fun i => oneGood (v i)) 0 (oneGood 2)) = 2 := by
    rw [update_oneGood, hW _ (by intro j; fin_cases j <;> simp [v])]; simp
  have hW0 : maxWelfare (Function.update (fun i => oneGood (v i)) 0 0) = 0 := by
    rw [← oneGood_zero, update_oneGood, hW _ (by intro j; fin_cases j <;> simp [v])]; simp
  refine ⟨S, fun i => oneGood (v i), oneGood 2, hS _, hx, hz, ?_, by rw [hW1, hW2]; norm_num⟩
  have hd := claim_16_dominant (hS fun _ => {y | IsPackageValue y})
    (x := fun i => oneGood (v i)) hx (i := 0) hz
  rw [equation_16_5_truthful (hS fun _ => {y | IsPackageValue y})
    (fun _ => isPackageValue_zero) hx 0, hW1, hW0] at hd
  rw [hW2, hW0]
  intro he
  rw [he] at hd
  norm_num at hd

/-! ### Efficient rules with expectations -/

omit [Fintype ι] [DecidableEq ι] [DecidableEq K] [Fintype K] in
/-- The value of a fixed package is a measurable function of the profile. -/
theorem measurable_value (i : ι) (T : Finset K) :
    Measurable fun x : ι → PackageValue K => x i T :=
  (measurable_pi_apply T).comp (measurable_pi_apply i)

omit [DecidableEq ι] in
/-- The set of profiles at which `A` is efficient is measurable. -/
theorem measurableSet_efficient (A : Allocation ι K) :
    MeasurableSet {x : ι → PackageValue K | IsEfficient x A} := by
  classical
  have hw : ∀ B : ι → Finset K, Measurable fun x : ι → PackageValue K => welfare x B :=
    fun B => Finset.measurable_sum _ fun i _ => measurable_value i (B i)
  have : {x : ι → PackageValue K | IsEfficient x A} =
      ⋂ B : Allocation ι K, {x | welfare x B.1 ≤ welfare x A.1} := by
    ext x; simp [IsEfficient]
  rw [this]
  exact MeasurableSet.iInter fun B => measurableSet_le (hw _) (hw _)

omit [DecidableEq ι] in
/-- There is a measurable allocation rule that is efficient at every profile. It can be chosen to
select a given allocation whenever that allocation is efficient. -/
theorem exists_measurable_rule (A₀ : Allocation ι K) :
    ∃ S : AllocationRule ι K, (∀ A, MeasurableSet {x | S x = A}) ∧
      (∀ X : ι → Set (PackageValue K), EfficientOn X S) ∧ ∀ x, IsEfficient x A₀ → S x = A₀ := by
  classical
  have : Nonempty (Allocation ι K) := ⟨A₀⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Allocation ι K)
  have hne : ∀ x : ι → PackageValue K,
      (Finset.univ.filter fun k : Fin n => IsEfficient x (e.symm k)).Nonempty := fun x => by
    obtain ⟨A, hA⟩ := Finite.exists_max fun A : Allocation ι K => welfare x A.1
    exact ⟨e A, by simpa [IsEfficient] using hA⟩
  let S₁ : AllocationRule ι K := fun x => e.symm (Finset.min' _ (hne x))
  have hS₁ : ∀ x, IsEfficient x (S₁ x) := fun x =>
    (Finset.mem_filter.1 (Finset.min'_mem _ (hne x))).2
  have hmS₁ : ∀ A, MeasurableSet {x | S₁ x = A} := fun A => by
    have : {x : ι → PackageValue K | S₁ x = A} = {x | IsEfficient x A} ∩
        ⋂ k : Fin n, ⋂ (_ : k < e A), {x | IsEfficient x (e.symm k)}ᶜ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
      constructor
      · rintro rfl
        refine ⟨hS₁ x, fun k hk hkE => ?_⟩
        have := Finset.min'_le (Finset.univ.filter fun k : Fin n => IsEfficient x (e.symm k)) k
          (by simpa using hkE)
        simp only [S₁, Equiv.apply_symm_apply] at hk
        exact absurd hk (not_lt.2 this)
      · rintro ⟨hA, hlt⟩
        rw [Equiv.symm_apply_eq]
        refine le_antisymm (Finset.min'_le _ _ (by simpa using hA)) ?_
        refine Finset.le_min' _ _ _ fun k hk => ?_
        by_contra hkA
        exact hlt k (not_le.1 hkA) (Finset.mem_filter.1 hk).2
    rw [this]
    exact (measurableSet_efficient A).inter (MeasurableSet.iInter fun k =>
      MeasurableSet.iInter fun _ => (measurableSet_efficient _).compl)
  refine ⟨fun x => if IsEfficient x A₀ then A₀ else S₁ x, fun A => ?_, fun X x _ => ?_,
    fun x hx => by simp only [hx, ↓reduceIte]⟩
  · have : {x : ι → PackageValue K | (if IsEfficient x A₀ then A₀ else S₁ x) = A} =
        ({x | IsEfficient x A₀} ∩ {_x | A₀ = A}) ∪ ({x | IsEfficient x A₀}ᶜ ∩ {x | S₁ x = A}) := by
      ext x
      by_cases hx : IsEfficient x A₀ <;> simp [hx]
    rw [this]
    exact ((measurableSet_efficient A₀).inter (MeasurableSet.const _)).union
      ((measurableSet_efficient A₀).compl.inter (hmS₁ A))
  · by_cases hx : IsEfficient x A₀
    · simp only [hx, ↓reduceIte]
    · simp only [hx, ↓reduceIte]; exact hS₁ x

omit [DecidableEq ι] in
/-- A measurable function of the profile and of the allocation chosen at a measurable function of
the profile is measurable. -/
theorem measurable_joint {S : AllocationRule ι K} (hS : ∀ A, MeasurableSet {x | S x = A})
    {F : (ι → PackageValue K) → Allocation ι K → ℝ} (hF : ∀ A, Measurable fun x => F x A)
    {g : (ι → PackageValue K) → ι → PackageValue K} (hg : Measurable g) :
    Measurable fun x => F x (S (g x)) := by
  intro t ht
  have : (fun x => F x (S (g x))) ⁻¹' t =
      ⋃ A : Allocation ι K, (g ⁻¹' {x | S x = A}) ∩ ((fun x => F x A) ⁻¹' t) := by
    ext x; simp
  rw [this]
  exact MeasurableSet.iUnion fun A => (hg (hS A)).inter (hF A ht)

/-- The VCG payments are measurable functions of the reports. -/
theorem measurable_vcgPay {S : AllocationRule ι K} (hS : ∀ A, MeasurableSet {x | S x = A})
    (i : ι) : Measurable fun x => vcgPay S x i := by
  have hF : ∀ A : Allocation ι K, Measurable fun x : ι → PackageValue K =>
      othersWelfare x i A.1 := fun A =>
    Finset.measurable_sum _ fun j _ => measurable_value j (A.1 j)
  exact (measurable_joint hS hF (measurable_update_left (a := i) (x := 0))).sub
    (measurable_joint hS hF measurable_id)

/-- The VCG mechanism has well-defined expectations: the payment after the report `z` lies between
`0` and `z(K)`. No moments of the value distributions are needed. -/
theorem vcg_isRegular {μ : ι → Measure (PackageValue K)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ι → Set (PackageValue K)} (hX : ∀ i, IsTypeSet (X i)) (hμ : IsCarried μ X)
    {S : AllocationRule ι K} (hm : ∀ A, MeasurableSet {x | S x = A}) (hS : EfficientOn X S) :
    IsRegular μ X (vcg S) := by
  refine ⟨hm, fun i z hz => ?_⟩
  refine Integrable.of_bound
    ((measurable_vcgPay hm i).comp measurable_update_left).aestronglyMeasurable (z Finset.univ) ?_
  filter_upwards [hμ.ae_all] with ω hω
  have hω' := update_mem hω hz
  have h0 : ∀ i, 0 ∈ X i := fun i => (hX i).zero_mem
  have hzv := (hX i).value z hz
  have h1 := vcgPay_nonneg hS h0 hω' i
  have h2 := vcgPay_le hS h0 hω' (i := i) (by simpa using hzv.nonneg)
  rw [Function.update_self] at h2
  change ‖vcgPay S (Function.update ω i z) i‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg h1]
  exact h2.trans (hzv.mono _ _ (Finset.subset_univ _))

/-- Expected payoffs from different reports are compared pointwise. -/
theorem interimPayoff_mono {μ : ι → Measure (PackageValue K)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ι → Set (PackageValue K)} (hμ : IsCarried μ X) {M : DirectMechanism ι K}
    (hM : IsRegular μ X M) {i : ι} {x z : PackageValue K} (hx : x ∈ X i) (hz : z ∈ X i)
    (h : ∀ y, (∀ j, y j ∈ X j) → y i = x →
      x ((M.alloc (Function.update y i z)).1 i) - M.pay (Function.update y i z) i ≤
        x ((M.alloc y).1 i) - M.pay y i) :
    interimPayoff μ M i x z ≤ interimPayoff μ M i x x := by
  refine integral_mono_ae
    ((integrable_alloc_comp hM.meas (fun A => x (A.1 i)) i z).sub (hM.integ i z hz))
    ((integrable_alloc_comp hM.meas (fun A => x (A.1 i)) i x).sub (hM.integ i x hx)) ?_
  filter_upwards [hμ.ae_all] with ω hω
  have := h (Function.update ω i x) (update_mem hω hx) (by simp)
  rwa [Function.update_idem] at this

/-- **Claim** (Krishna, p. 230): the VCG mechanism is incentive compatible. -/
theorem claim_16_vcg_ic {μ : ι → Measure (PackageValue K)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ι → Set (PackageValue K)} (hX : ∀ i, IsTypeSet (X i)) (hμ : IsCarried μ X)
    {S : AllocationRule ι K} (hm : ∀ A, MeasurableSet {x | S x = A}) (hS : EfficientOn X S) :
    IsIC μ X (vcg S) := by
  intro i x hx z hz
  refine interimPayoff_mono hμ (vcg_isRegular hX hμ hm hS) hx hz fun y hy hyx => ?_
  have := claim_16_dominant hS hy hz
  rwa [hyx] at this

/-- **Claim** (Krishna, p. 230): the expected payoff of buyer `i` in the VCG mechanism is
the expectation of `W(x) - W(0, x⁻ⁱ)`, for every efficient allocation rule. -/
theorem vcg_payoff_eq {μ : ι → Measure (PackageValue K)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ι → Set (PackageValue K)} (hX : ∀ i, IsTypeSet (X i)) (hμ : IsCarried μ X)
    {S : AllocationRule ι K} (hS : EfficientOn X S) {i : ι} {x : PackageValue K}
    (hx : x ∈ X i) :
    interimPayoff μ (vcg S) i x x =
      ∫ ω, (maxWelfare (Function.update ω i x) - maxWelfare (Function.update ω i 0))
        ∂(Measure.pi μ) := by
  refine integral_congr_ae ?_
  filter_upwards [hμ.ae_all] with ω hω
  have := equation_16_5_truthful hS (fun i => (hX i).zero_mem) (update_mem hω hx) i
  rwa [Function.update_self, Function.update_idem] at this

/-- **Claim** (Krishna, p. 230): the VCG mechanism is individually rational, and the payoff of a
buyer with value vector `0` is `0`. -/
theorem claim_16_vcg_ir {μ : ι → Measure (PackageValue K)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ι → Set (PackageValue K)} (hX : ∀ i, IsTypeSet (X i)) (hμ : IsCarried μ X)
    {S : AllocationRule ι K} (hS : EfficientOn X S) :
    IsIR μ X (vcg S) ∧ ∀ i, interimPayoff μ (vcg S) i 0 0 = 0 := by
  refine ⟨fun i x hx => ?_, fun i => ?_⟩
  · rw [vcg_payoff_eq hX hμ hS hx]
    refine integral_nonneg fun ω => sub_nonneg.2 ?_
    have : Nonempty ι := ⟨i⟩
    have h := maxWelfare_zero_le (x := Function.update ω i x) (i := i)
      (by simpa using ((hX i).value x hx).nonneg)
    rwa [Function.update_idem] at h
  · rw [vcg_payoff_eq hX hμ hS (hX i).zero_mem]
    simp

/-! ### Efficient mechanisms -/

omit [DecidableEq ι] in
/-- `W(x)` is a measurable function of the profile. -/
theorem measurable_maxWelfare [Nonempty ι] :
    Measurable fun x : ι → PackageValue K => maxWelfare x := by
  classical
  obtain ⟨S, hm, hS, -⟩ := exists_measurable_rule (ι := ι) (K := K)
    (giveAll (Classical.arbitrary ι))
  have h : (fun x : ι → PackageValue K => maxWelfare x) = fun x => welfare x (S x).1 := by
    funext x
    exact equation_16_2 (hS (fun _ => Set.univ) x fun _ => Set.mem_univ _)
  rw [h]
  exact measurable_joint hm
    (fun A => Finset.measurable_sum _ fun i _ => measurable_value i (A.1 i)) measurable_id

/-- The gain in welfare from buyer `i`'s presence has an expectation. -/
theorem integrable_gain {μ : ι → Measure (PackageValue K)} [∀ i, IsProbabilityMeasure (μ i)]
    {i : ι} {x : PackageValue K} (hx : IsPackageValue x) :
    Integrable (fun ω => maxWelfare (Function.update ω i x) - maxWelfare (Function.update ω i 0))
      (Measure.pi μ) := by
  have : Nonempty ι := ⟨i⟩
  refine Integrable.of_bound ((measurable_maxWelfare.comp measurable_update_left).sub
    (measurable_maxWelfare.comp measurable_update_left)).aestronglyMeasurable (x Finset.univ) ?_
  refine Filter.Eventually.of_forall fun ω => ?_
  have h1 := maxWelfare_zero_le (x := Function.update ω i x) (i := i) (by simpa using hx.nonneg)
  rw [Function.update_idem] at h1
  have h2 : maxWelfare (Function.update ω i x) ≤
      x Finset.univ + maxWelfare (Function.update ω i 0) := maxWelfare_le fun A => by
    rw [welfare_update]
    exact add_le_add (hx.mono _ _ (Finset.subset_univ _)) (othersWelfare_le ω i A)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 h1)]
  linarith

/-- The key step for Proposition 16.2. For any way `v(t)` of evaluating along the ray `t x` the
package that buyer `i` receives in efficient allocations, `∫₀¹ v` is the expected payoff in the VCG
mechanism. The selection of the efficient allocations, random or not, does not matter. -/
theorem efficient_ray {μ : ι → Measure (PackageValue K)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ι → Set (PackageValue K)} (hX : ∀ i, IsTypeSet (X i)) (hμ : IsCarried μ X) {i : ι}
    {x : PackageValue K} (hx : x ∈ X i) {V : ℝ → (ι → PackageValue K) → ℝ}
    (hV : ∀ t ∈ Set.Icc (0 : ℝ) 1, Integrable (V t) (Measure.pi μ))
    (hsub : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ ω, (∀ j, ω j ∈ X j) →
      maxWelfare (Function.update ω i (s • x)) + (t - s) * V s ω ≤
        maxWelfare (Function.update ω i (t • x))) :
    ∫ t in (0 : ℝ)..1, (∫ ω, V t ω ∂(Measure.pi μ)) =
      ∫ ω, (maxWelfare (Function.update ω i x) - maxWelfare (Function.update ω i 0))
        ∂(Measure.pi μ) := by
  have hgain := fun (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) => integrable_gain (μ := μ) (i := i)
    ((hX i).value _ ((hX i).smul_mem hx ht.1 ht.2))
  have h := (ray_integral (U := fun t : ℝ => ∫ ω, (maxWelfare (Function.update ω i (t • x)) -
    maxWelfare (Function.update ω i 0)) ∂(Measure.pi μ))
    (g := fun t => ∫ ω, V t ω ∂(Measure.pi μ)) fun s hs t ht => by
      rw [← integral_const_mul, ← integral_add (hgain s hs) ((hV s hs).const_mul _)]
      refine integral_mono_ae ((hgain s hs).add ((hV s hs).const_mul _)) (hgain t ht) ?_
      filter_upwards [hμ.ae_all] with ω hω
      have := hsub s hs t ht ω hω
      linarith).2
  simp only [one_smul, zero_smul, sub_self, integral_zero, zero_add] at h
  exact h.symm

end Krishna.NonidenticalObjects

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The VCG mechanism among efficient mechanisms

Krishna, *Auction Theory*, §16.2, p. 230: Proposition 16.2. The VCG mechanism is compared with every
efficient, incentive compatible and individually rational mechanism, for arbitrary independent laws
of the value vectors.

Efficient allocations need not be unique, so "the VCG mechanism" depends on a selection.

* `efficient_payoff_eq`: in every efficient and incentive compatible mechanism a buyer's expected
  payoff is that in the VCG mechanism plus a constant. The selections may differ.
* `proposition_16_2`: the expected payment of each buyer, for each of his value vectors, is at most
  that in the VCG mechanism with the same allocation rule.
* `proposition_16_2_noTies`: the same for the VCG mechanism with any efficient allocation rule, if
  ties have probability zero.
* `proposition_16_2_printed_false`: with ties and a different selection an efficient mechanism can
  give a higher expected payment of one buyer.
* `proposition_16_2_revenue`: the expected revenue of the VCG mechanism is maximal for every
  selection, with or without ties.
* `footnote_16_1_efficient`: randomised efficient allocation rules.
-/

namespace Krishna.NonidenticalObjects

open MeasureTheory

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K]

/-- If `A` is efficient when buyer `i` has the value vector `s x`, then `x(Aⁱ)` is a subgradient of
`t ↦ W(t x, ω⁻ⁱ)` at `s`. -/
theorem efficient_subgradient {ω : ι → PackageValue K} {i : ι} {x : PackageValue K} (s t : ℝ)
    {A : Allocation ι K} (hA : IsEfficient (Function.update ω i (s • x)) A) :
    maxWelfare (Function.update ω i (s • x)) + (t - s) * x (A.1 i) ≤
      maxWelfare (Function.update ω i (t • x)) := by
  refine le_trans (le_of_eq ?_) (welfare_le_max _ A)
  rw [equation_16_2 hA, welfare_update, welfare_update]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- For a deterministic efficient rule, `∫₀¹ qⁱ(t x) · x dt` is the expected payoff in the VCG
mechanism, whatever the selection. -/
theorem efficient_ray_dot {μ : ι → Measure (PackageValue K)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ι → Set (PackageValue K)} (hX : ∀ i, IsTypeSet (X i)) (hμ : IsCarried μ X)
    {M : DirectMechanism ι K} (hm : ∀ A, MeasurableSet {x | M.alloc x = A})
    (hS : EfficientOn X M.alloc) {i : ι} {x : PackageValue K} (hx : x ∈ X i) :
    ∫ t in (0 : ℝ)..1, dot (allocProb μ M i (t • x)) x =
      ∫ ω, (maxWelfare (Function.update ω i x) - maxWelfare (Function.update ω i 0))
        ∂(Measure.pi μ) := by
  rw [← efficient_ray hX hμ hx
    (V := fun t ω => x ((M.alloc (Function.update ω i (t • x))).1 i))
    (fun t _ => integrable_alloc_comp hm (fun A => x (A.1 i)) i (t • x))
    fun s hs t _ ω hω => efficient_subgradient s t
      (hS _ (update_mem hω ((hX i).smul_mem hx hs.1 hs.2)))]
  refine intervalIntegral.integral_congr fun t _ => ?_
  exact (integral_value_eq hm i x (t • x)).symm

/-- In every efficient and incentive compatible mechanism the expected payoff of buyer `i` is his
expected payoff in the VCG mechanism plus his payoff at the value vector `0`. The efficient
allocation rules of the two mechanisms may differ. -/
theorem efficient_payoff_eq {μ : ι → Measure (PackageValue K)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ι → Set (PackageValue K)} (hX : ∀ i, IsTypeSet (X i)) (hμ : IsCarried μ X)
    {M : DirectMechanism ι K} (hM : IsRegular μ X M) (hE : EfficientOn X M.alloc)
    (hIC : IsIC μ X M) {S : AllocationRule ι K} (hS : EfficientOn X S) {i : ι}
    {x : PackageValue K} (hx : x ∈ X i) :
    interimPayoff μ M i x x =
      interimPayoff μ M i 0 0 + interimPayoff μ (vcg S) i x x := by
  rw [(equation_16_1 hX hM hIC hx).2, efficient_ray_dot hX hμ hM.meas hE hx,
    vcg_payoff_eq hX hμ hS hx]

/-- Krishna, p. 230: the expected payoff of a buyer in the VCG mechanism is the lowest among all
efficient, incentive compatible and individually rational mechanisms. -/
theorem efficient_payoff_ge {μ : ι → Measure (PackageValue K)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ι → Set (PackageValue K)} (hX : ∀ i, IsTypeSet (X i)) (hμ : IsCarried μ X)
    {M : DirectMechanism ι K} (hM : IsRegular μ X M) (hE : EfficientOn X M.alloc)
    (hIC : IsIC μ X M) (hIR : IsIR μ X M) {S : AllocationRule ι K} (hS : EfficientOn X S) {i : ι}
    {x : PackageValue K} (hx : x ∈ X i) :
    interimPayoff μ (vcg S) i x x ≤ interimPayoff μ M i x x := by
  rw [efficient_payoff_eq hX hμ hM hE hIC hS hx]
  linarith [hIR i 0 (hX i).zero_mem]

/-- **Proposition 16.2** (Krishna, p. 230): the expected payment of each buyer, at each of his value
vectors, in an efficient, incentive compatible and individually rational mechanism is at most his
expected payment in the VCG mechanism with the same allocation rule, which is itself efficient,
incentive compatible and individually rational. The laws of the value vectors are arbitrary. -/
theorem proposition_16_2 {μ : ι → Measure (PackageValue K)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ι → Set (PackageValue K)} (hX : ∀ i, IsTypeSet (X i)) (hμ : IsCarried μ X)
    {M : DirectMechanism ι K} (hM : IsRegular μ X M) (hE : EfficientOn X M.alloc)
    (hIC : IsIC μ X M) (hIR : IsIR μ X M) :
    (IsRegular μ X (vcg M.alloc) ∧ IsIC μ X (vcg M.alloc) ∧ IsIR μ X (vcg M.alloc)) ∧
      ∀ i, ∀ x ∈ X i, interimPay μ M i x ≤ interimPay μ (vcg M.alloc) i x := by
  have hV := vcg_isRegular hX hμ hM.meas hE
  refine ⟨⟨hV, claim_16_vcg_ic hX hμ hM.meas hE, (claim_16_vcg_ir hX hμ hE).1⟩,
    fun i x hx => ?_⟩
  have h1 := efficient_payoff_ge hX hμ hM hE hIC hIR hE hx
  rw [interimPayoff_eq hM x hx, interimPayoff_eq hV x hx] at h1
  have h2 : allocProb μ (vcg M.alloc) i x = allocProb μ M i x := rfl
  rw [h2] at h1
  linarith

/-- Ties do not matter: for each value vector `z` of buyer `i` and almost all values of the others,
buyer `i`'s value of his package is the same in all efficient allocations. This holds in
particular if the efficient allocation is almost surely unique. -/
def NoTies (μ : ι → Measure (PackageValue K)) (X : ι → Set (PackageValue K)) : Prop :=
  ∀ i, ∀ z ∈ X i, ∀ᵐ ω ∂(Measure.pi μ), ∀ A B : Allocation ι K,
    IsEfficient (Function.update ω i z) A → IsEfficient (Function.update ω i z) B →
      z (A.1 i) = z (B.1 i)

/-- **Proposition 16.2** (Krishna, p. 230) for the VCG mechanism with a fixed efficient allocation
rule `S`: if ties have probability zero, then the expected payment of each buyer is at most that in
the VCG mechanism, whatever efficient allocation rule the other mechanism uses. -/
theorem proposition_16_2_noTies {μ : ι → Measure (PackageValue K)}
    [∀ i, IsProbabilityMeasure (μ i)] {X : ι → Set (PackageValue K)}
    (hX : ∀ i, IsTypeSet (X i)) (hμ : IsCarried μ X) (hT : NoTies μ X)
    {M : DirectMechanism ι K} (hM : IsRegular μ X M) (hE : EfficientOn X M.alloc)
    (hIC : IsIC μ X M) (hIR : IsIR μ X M) {S : AllocationRule ι K}
    (hm : ∀ A, MeasurableSet {x | S x = A}) (hS : EfficientOn X S) (i : ι) {x : PackageValue K}
    (hx : x ∈ X i) : interimPay μ M i x ≤ interimPay μ (vcg S) i x := by
  have hV := vcg_isRegular hX hμ hm hS
  have h1 := efficient_payoff_ge hX hμ hM hE hIC hIR hS hx
  rw [interimPayoff_eq hM x hx, interimPayoff_eq hV x hx] at h1
  have h2 : dot (allocProb μ (vcg S) i x) x = dot (allocProb μ M i x) x := by
    rw [← integral_value_eq hM.meas, ← integral_value_eq hV.meas]
    refine integral_congr_ae ?_
    filter_upwards [hT i x hx, hμ.ae_all] with ω hω hωX
    exact hω _ _ (hS _ (update_mem hωX hx)) (hE _ (update_mem hωX hx))
  linarith

/-! ### Expected revenue -/

omit [Fintype K] [DecidableEq K] in
/-- Drawing a report from `μ i` and the others' values from the prior gives the prior. -/
theorem measurePreserving_report (μ : ι → Measure (PackageValue K))
    [∀ i, IsProbabilityMeasure (μ i)] (i : ι) :
    MeasurePreserving (fun p : PackageValue K × (ι → PackageValue K) => Function.update p.2 i p.1)
      ((μ i).prod (Measure.pi μ)) (Measure.pi μ) := by
  have hmeas : Measurable fun p : PackageValue K × (ι → PackageValue K) =>
      Function.update p.2 i p.1 := measurable_update'.comp measurable_swap
  refine ⟨hmeas, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have : (fun p : PackageValue K × (ι → PackageValue K) => Function.update p.2 i p.1) ⁻¹'
      Set.univ.pi s = s i ×ˢ Set.univ.pi (Function.update s i Set.univ) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    refine ⟨fun h => ⟨by simpa using h i, fun j => ?_⟩, fun h j => ?_⟩
    · by_cases hj : j = i
      · subst hj; simp
      · simpa [Function.update_of_ne hj] using h j
    · by_cases hj : j = i
      · subst hj; simpa using h.1
      · simpa [Function.update_of_ne hj] using h.2 j
  rw [this, Measure.prod_prod, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, measure_univ, one_mul]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

omit [Fintype K] [DecidableEq K] in
/-- An ex ante expectation is the expectation of the interim expectations. -/
theorem integral_report {μ : ι → Measure (PackageValue K)} [∀ i, IsProbabilityMeasure (μ i)]
    (i : ι) {h : (ι → PackageValue K) → ℝ} (hh : Integrable h (Measure.pi μ)) :
    Integrable (fun z => ∫ ω, h (Function.update ω i z) ∂(Measure.pi μ)) (μ i) ∧
      ∫ x, h x ∂(Measure.pi μ) = ∫ z, ∫ ω, h (Function.update ω i z) ∂(Measure.pi μ) ∂(μ i) := by
  have hp := measurePreserving_report μ i
  have h1 : Integrable (fun p : PackageValue K × (ι → PackageValue K) =>
      h (Function.update p.2 i p.1)) ((μ i).prod (Measure.pi μ)) :=
    hp.integrable_comp_of_integrable hh
  refine ⟨h1.integral_prod_left, ?_⟩
  rw [← integral_prod _ h1]
  conv_lhs => rw [← hp.map_eq]
  exact integral_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact hh.aestronglyMeasurable)

/-- The seller's expected revenue in the mechanism `M` under truth-telling. -/
noncomputable def expectedRevenue (μ : ι → Measure (PackageValue K)) (M : DirectMechanism ι K) :
    ℝ :=
  ∫ x, ∑ i, M.pay x i ∂(Measure.pi μ)

omit [DecidableEq ι] in
/-- The realised value of a buyer's package has an expectation if the values do. -/
theorem integrable_own_value {μ : ι → Measure (PackageValue K)} [∀ i, IsProbabilityMeasure (μ i)]
    (hv : ∀ i T, Integrable (fun x => x T) (μ i)) {S : AllocationRule ι K}
    (hm : ∀ A, MeasurableSet {x | S x = A}) (i : ι) :
    Integrable (fun x => x i ((S x).1 i)) (Measure.pi μ) := by
  have h1 : ∀ T, Integrable (fun x : ι → PackageValue K => x i T) (Measure.pi μ) := fun T =>
    (measurePreserving_eval μ i).integrable_comp_of_integrable (hv i T)
  refine Integrable.mono' (g := fun x => ∑ T, |x i T|)
    (integrable_finsetSum _ fun T _ => (h1 T).abs)
    (measurable_joint hm (fun A => measurable_value i (A.1 i)) measurable_id).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun T => |x i T|) (fun T _ => abs_nonneg _) (Finset.mem_univ _)

/-- The VCG payments have ex ante expectations if the values do. -/
theorem integrable_vcgPay {μ : ι → Measure (PackageValue K)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ι → Set (PackageValue K)} (hX : ∀ i, IsTypeSet (X i)) (hμ : IsCarried μ X)
    (hv : ∀ i T, Integrable (fun x => x T) (μ i)) {S : AllocationRule ι K}
    (hm : ∀ A, MeasurableSet {x | S x = A}) (hS : EfficientOn X S) (i : ι) :
    Integrable (fun x => vcgPay S x i) (Measure.pi μ) := by
  refine Integrable.mono' (integrable_own_value hv hm i)
    (measurable_vcgPay hm i).aestronglyMeasurable ?_
  filter_upwards [hμ.ae_all] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (vcgPay_nonneg hS (fun i => (hX i).zero_mem) hx i)]
  exact vcgPay_le hS (fun i => (hX i).zero_mem) hx ((hX i).value _ (hx i)).nonneg

/-- **Claim** (Krishna, p. 230): the VCG mechanism raises the highest expected revenue among all
efficient, incentive compatible and individually rational mechanisms. This holds for every
selection of efficient allocations in the VCG mechanism, also if ties have positive probability. The
expectations of the values and of the payments are assumed to exist. -/
theorem proposition_16_2_revenue {μ : ι → Measure (PackageValue K)}
    [∀ i, IsProbabilityMeasure (μ i)] {X : ι → Set (PackageValue K)}
    (hX : ∀ i, IsTypeSet (X i)) (hμ : IsCarried μ X)
    (hv : ∀ i T, Integrable (fun x => x T) (μ i))
    {M : DirectMechanism ι K} (hM : IsRegular μ X M) (hE : EfficientOn X M.alloc)
    (hIC : IsIC μ X M) (hIR : IsIR μ X M)
    (hpay : ∀ i, Integrable (fun x => M.pay x i) (Measure.pi μ)) {S : AllocationRule ι K}
    (hm : ∀ A, MeasurableSet {x | S x = A}) (hS : EfficientOn X S) :
    expectedRevenue μ M ≤ expectedRevenue μ (vcg S) := by
  have hpayV := integrable_vcgPay hX hμ hv hm hS
  have hu : ∀ i, Integrable (fun x => x i ((M.alloc x).1 i) - M.pay x i) (Measure.pi μ) :=
    fun i => (integrable_own_value hv hM.meas i).sub (hpay i)
  have huV : ∀ i, Integrable (fun x => x i ((S x).1 i) - vcgPay S x i) (Measure.pi μ) :=
    fun i => (integrable_own_value hv hm i).sub (hpayV i)
  -- each buyer's ex ante payoff is at least that in the VCG mechanism
  have hle : ∀ i, ∫ x, (x i ((S x).1 i) - vcgPay S x i) ∂(Measure.pi μ) ≤
      ∫ x, (x i ((M.alloc x).1 i) - M.pay x i) ∂(Measure.pi μ) := fun i => by
    have h1 := integral_report i (hu i)
    have h2 := integral_report i (huV i)
    rw [h1.2, h2.2]
    refine integral_mono_ae h2.1 h1.1 ?_
    filter_upwards [hμ i] with z hz
    simp only [Function.update_self]
    exact efficient_payoff_ge hX hμ hM hE hIC hIR hS hz
  -- total payoffs plus revenue equal maximal welfare in both mechanisms
  have hW : ∫ x, ∑ i, x i ((M.alloc x).1 i) ∂(Measure.pi μ) =
      ∫ x, ∑ i, x i ((S x).1 i) ∂(Measure.pi μ) := by
    refine integral_congr_ae ?_
    filter_upwards [hμ.ae_all] with x hx
    have h1 := equation_16_2 (hE x hx)
    have h2 := equation_16_2 (hS x hx)
    exact h1.symm.trans h2
  have e1 : ∫ x, ∑ i, x i ((M.alloc x).1 i) ∂(Measure.pi μ) = expectedRevenue μ M +
      ∑ i, ∫ x, (x i ((M.alloc x).1 i) - M.pay x i) ∂(Measure.pi μ) := by
    rw [expectedRevenue, ← integral_finsetSum _ fun i _ => hu i,
      ← integral_add (integrable_finsetSum _ fun i _ => hpay i)
        (integrable_finsetSum _ fun i _ => hu i)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [Finset.sum_sub_distrib]
    ring
  have e2 : ∫ x, ∑ i, x i ((S x).1 i) ∂(Measure.pi μ) = expectedRevenue μ (vcg S) +
      ∑ i, ∫ x, (x i ((S x).1 i) - vcgPay S x i) ∂(Measure.pi μ) := by
    have hp : ∀ i, Integrable (fun x => (vcg S).pay x i) (Measure.pi μ) := hpayV
    rw [expectedRevenue, ← integral_finsetSum _ fun i _ => huV i,
      ← integral_add (integrable_finsetSum _ fun i _ => hp i)
        (integrable_finsetSum _ fun i _ => huV i)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [Finset.sum_sub_distrib, vcg]
    ring
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hle i
  linarith

/-! ### Ties -/

/-- **Proposition 16.2 is false for a fixed selection if ties have positive probability** (Krishna,
p. 230). One object and two buyers who both value it at `1`. If the VCG mechanism gives the object
to buyer `1` in case of a tie, buyer `0` pays nothing. The mechanism that gives the object to buyer
`0` in case of a tie and charges the VCG payments for this selection is also efficient, incentive
compatible and individually rational, and buyer `0` pays `1`. -/
theorem proposition_16_2_printed_false :
    ∃ (μ : Fin 2 → Measure (PackageValue (Fin 1))) (S : AllocationRule (Fin 2) (Fin 1))
      (M : DirectMechanism (Fin 2) (Fin 1)) (x : PackageValue (Fin 1)),
      (∀ i, IsProbabilityMeasure (μ i)) ∧ IsCarried μ (fun _ => {y | IsPackageValue y}) ∧
      (∀ A, MeasurableSet {x | S x = A}) ∧ EfficientOn (fun _ => {y | IsPackageValue y}) S ∧
      IsRegular μ (fun _ => {y | IsPackageValue y}) M ∧
      EfficientOn (fun _ => {y | IsPackageValue y}) M.alloc ∧
      IsIC μ (fun _ => {y | IsPackageValue y}) M ∧ IsIR μ (fun _ => {y | IsPackageValue y}) M ∧
      IsPackageValue x ∧ interimPay μ (vcg S) 0 x < interimPay μ M 0 x := by
  obtain ⟨S₀, hm₀, hE₀, hs₀⟩ := exists_measurable_rule (giveAll 0 : Allocation (Fin 2) (Fin 1))
  obtain ⟨S₁, hm₁, hE₁, hs₁⟩ := exists_measurable_rule (giveAll 1 : Allocation (Fin 2) (Fin 1))
  have h1 : IsPackageValue (oneGood 1) := isPackageValue_oneGood zero_le_one
  let μ : Fin 2 → Measure (PackageValue (Fin 1)) := fun _ => Measure.dirac (oneGood 1)
  have hμp : ∀ i, IsProbabilityMeasure (μ i) := fun i => by
    simp only [μ]; infer_instance
  have hX : ∀ _ : Fin 2, IsTypeSet {y : PackageValue (Fin 1) | IsPackageValue y} :=
    fun _ => isTypeSet_all
  have hc : IsCarried μ (fun _ => {y | IsPackageValue y}) := fun i => by
    simp only [μ]
    exact (ae_dirac_iff (hX 0).closed.measurableSet).2 h1
  have hpi : Measure.pi μ = Measure.dirac fun _ => oneGood 1 := by
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
    simp only [μ, Measure.dirac_apply' _ (hs _), Fin.prod_univ_two]
    by_cases ha : oneGood 1 ∈ s 0 <;> by_cases hb : oneGood 1 ∈ s 1 <;>
      simp [Fin.forall_fin_two, ha, hb]
  have hown : ∀ j : Fin 2, owner (giveAll j : Allocation (Fin 2) (Fin 1)) 0 = j := fun j =>
    (mem_alloc_iff _ _ _).1 (by simp)
  have heff : ∀ j : Fin 2, IsEfficient (fun _ : Fin 2 => oneGood 1) (giveAll j) := fun j =>
    (isEfficient_oneGood (fun _ => 1) _).2 fun _ => le_rfl
  have hupd : Function.update (fun _ : Fin 2 => oneGood 1) 0 (oneGood 1) =
      fun _ => oneGood 1 := Function.update_eq_self _ _
  have hx1 : ∀ i : Fin 2, (fun _ : Fin 2 => oneGood 1) i ∈
      (fun _ : Fin 2 => {y | IsPackageValue y}) i := fun _ => h1
  have hpay : ∀ (S : AllocationRule (Fin 2) (Fin 1)) (j : Fin 2),
      (∀ A, MeasurableSet {x | S x = A}) →
      EfficientOn (fun _ => {y | IsPackageValue y}) S → S (fun _ => oneGood 1) = giveAll j →
      interimPay μ (vcg S) 0 (oneGood 1) = if j = 0 then 1 else 0 := by
    intro S j hm hE hj
    have hpm : Measurable fun ω : Fin 2 → PackageValue (Fin 1) =>
        vcgPay S (Function.update ω 0 (oneGood 1)) 0 :=
      (measurable_vcgPay hm 0).comp measurable_update_left
    change ∫ ω, vcgPay S (Function.update ω 0 (oneGood 1)) 0 ∂(Measure.pi μ) = _
    rw [hpi, integral_dirac' _ _ hpm.stronglyMeasurable, hupd,
      equation_16_4 hE (fun _ => isPackageValue_zero) hx1, hj]
    have hW : maxWelfare (Function.update (fun _ : Fin 2 => oneGood 1) 0 0) = 1 := by
      rw [← oneGood_zero, update_oneGood (fun _ => 1)]
      refine (maxWelfare_eq_of (giveAll 1) ?_ fun B => ?_).1
      · rw [welfare_oneGood, hown]; simp
      · rw [welfare_oneGood]
        generalize owner B 0 = k
        fin_cases k <;> simp
    rw [hW]
    have hO : othersWelfare (fun _ : Fin 2 => oneGood 1) 0
        (giveAll j : Allocation (Fin 2) (Fin 1)).1 = if j = 1 then 1 else 0 := by
      have : Finset.univ.erase (0 : Fin 2) = {1} := by decide
      rw [othersWelfare, this, Finset.sum_singleton]
      simp [oneGood, giveAll]
    rw [hO]
    fin_cases j <;> simp
  refine ⟨μ, S₁, vcg S₀, oneGood 1, hμp, hc, hm₁, hE₁ _, vcg_isRegular hX hc hm₀ (hE₀ _), hE₀ _,
    claim_16_vcg_ic hX hc hm₀ (hE₀ _), (claim_16_vcg_ir hX hc (hE₀ _)).1, h1, ?_⟩
  rw [hpay S₁ 1 hm₁ (hE₁ _) (hs₁ _ (heff 1)), hpay S₀ 0 hm₀ (hE₀ _) (hs₀ _ (heff 0))]
  norm_num

/-- A buyer's value of a single object is uniform on `[0, 1]`. -/
noncomputable def uniformGood : Measure (PackageValue (Fin 1)) :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).map oneGood

/-- `oneGood` is measurable. -/
theorem measurable_oneGood : Measurable oneGood := by
  refine measurable_pi_iff.2 fun T => ?_
  by_cases h : 0 ∈ T
  · simp only [oneGood, h, ↓reduceIte]
    exact measurable_id
  · simp [oneGood, h]

/-- Every value vector for one object is `oneGood v`, where `v` is the value of the object. -/
theorem eq_oneGood {x : PackageValue (Fin 1)} (hx : IsPackageValue x) : x = oneGood (x {0}) := by
  funext T
  by_cases h : 0 ∈ T
  · have : T = {0} := by ext a; fin_cases a; simp [h]
    simp [oneGood, this]
  · have : T = ∅ := by ext a; fin_cases a; simp [h]
    simp [oneGood, this, hx.empty]

/-- An instance of the hypotheses of Propositions 16.1 and 16.2, with ties of probability zero: one
object and any number of buyers with independent uniformly distributed values. -/
theorem noTies_instance :
    (∀ _ : ι, IsProbabilityMeasure uniformGood) ∧
      (∀ _ : ι, IsTypeSet {x : PackageValue (Fin 1) | IsPackageValue x}) ∧
      IsCarried (fun _ : ι => uniformGood) (fun _ => {x | IsPackageValue x}) ∧
      (∀ (_ : ι) T, Integrable (fun x => x T) uniformGood) ∧
      NoTies (fun _ : ι => uniformGood) (fun _ => {x | IsPackageValue x}) := by
  have hX := isTypeSet_all (K := Fin 1)
  have hP0 : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by simp⟩
  have hP : IsProbabilityMeasure uniformGood :=
    (Measure.isProbabilityMeasure_map_iff measurable_oneGood.aemeasurable).2 hP0
  have hc : IsCarried (fun _ : ι => uniformGood) (fun _ => {x | IsPackageValue x}) := fun _ => by
    refine (ae_map_iff measurable_oneGood.aemeasurable hX.closed.measurableSet).2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    exact isPackageValue_oneGood hv.1
  refine ⟨fun _ => hP, fun _ => hX, hc, fun _ T => ?_, fun i z hz => ?_⟩
  · refine Integrable.of_bound (measurable_pi_apply T).aestronglyMeasurable 1 ?_
    refine (ae_map_iff measurable_oneGood.aemeasurable
      (measurableSet_le (measurable_pi_apply T).norm measurable_const)).2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    by_cases h : 0 ∈ T <;> simp [oneGood, h, abs_of_nonneg hv.1, hv.2]
  have hne : ∀ j : ι, ∀ᵐ ω ∂(Measure.pi fun _ : ι => uniformGood), ω j {0} ≠ z {0} := by
    intro j
    refine (measurePreserving_eval (fun _ : ι => uniformGood) j).quasiMeasurePreserving.ae
      (p := fun x => x {0} ≠ z {0}) ?_
    refine (ae_map_iff measurable_oneGood.aemeasurable
      ((measurable_pi_apply _) (measurableSet_singleton (z {0})).compl)).2 ?_
    refine ae_restrict_of_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := volume) (z {0}))] with v hv
    simpa [oneGood] using hv
  filter_upwards [hc.ae_all, ae_all_iff.2 hne] with ω hω hωne A B hA hB
  have hz' := eq_oneGood hz
  have hωe : ω = fun j => oneGood (ω j {0}) := funext fun j => eq_oneGood (hω j)
  set v : ι → ℝ := Function.update (fun j => ω j {0}) i (z {0}) with hv
  have he : Function.update ω i z = fun j => oneGood (v j) := by
    conv_lhs => rw [hωe, hz', update_oneGood]
  rw [he, isEfficient_oneGood] at hA hB
  have hvi : v i = z {0} := by simp [hv]
  have hkey : ∀ C D : Allocation ι (Fin 1), (∀ j, v j ≤ v (owner C 0)) →
      (∀ j, v j ≤ v (owner D 0)) → owner C 0 = i → owner D 0 = i := by
    intro C D hC hD hCi
    by_contra hDi
    have h1 : v (owner D 0) = v i := le_antisymm (hCi ▸ hC _) (hD i)
    rw [hvi, hv, Function.update_of_ne hDi] at h1
    exact hωne _ h1
  have hmem : (0 : Fin 1) ∈ A.1 i ↔ (0 : Fin 1) ∈ B.1 i := by
    rw [mem_alloc_iff, mem_alloc_iff]
    exact ⟨hkey A B hA hB, hkey B A hB hA⟩
  have hAB : A.1 i = B.1 i := by
    ext a; fin_cases a; exact hmem
  rw [hAB]

/-! ### Randomised efficient rules -/

/-- **Footnote 1** (Krishna, p. 228) for Proposition 16.2: let a randomised mechanism be incentive
compatible, and let it choose only efficient allocations with positive probability. Then the
expected payoff of buyer `i` is his payoff at the value vector `0` plus his expected payoff in the
VCG mechanism. If the former is nonnegative, his expected payment is at most the expected value of
his package less his payoff in the VCG mechanism. -/
theorem footnote_16_1_efficient {μ : ι → Measure (PackageValue K)}
    [∀ i, IsProbabilityMeasure (μ i)] {X : ι → Set (PackageValue K)}
    (hX : ∀ i, IsTypeSet (X i)) (hμ : IsCarried μ X) {M : RandomMechanism ι K}
    (hM : M.IsRegular μ X) (hIC : M.IsIC μ X)
    (hE : ∀ y, (∀ i, y i ∈ X i) → ∀ σ, M.lottery y σ ≠ 0 → IsEfficient y (ofAssign σ))
    {S : AllocationRule ι K} (hS : EfficientOn X S) {i : ι} {x : PackageValue K} (hx : x ∈ X i) :
    M.interimPayoff μ i x x = M.interimPayoff μ i 0 0 + interimPayoff μ (vcg S) i x x ∧
      (0 ≤ M.interimPayoff μ i 0 0 →
        M.interimPay μ i x ≤ dot (M.allocProb μ i x) x - interimPayoff μ (vcg S) i x x) := by
  have hq : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • x ∈ X i := fun t ht => (hX i).smul_mem hx ht.1 ht.2
  have h1 : ∫ t in (0 : ℝ)..1, dot (M.allocProb μ i (t • x)) x =
      interimPayoff μ (vcg S) i x x := by
    rw [vcg_payoff_eq hX hμ hS hx, ← efficient_ray hX hμ hx
      (V := fun t ω => M.value (Function.update ω i (t • x)) i x)
      (fun t ht => (RandomMechanism.interimPayoff_eq hM x (hq t ht)).1.1)
      fun s hs t _ ω hω => ?_]
    · refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      exact (RandomMechanism.interimPayoff_eq hM x (hq t ht)).1.2.symm
    · set y := Function.update ω i (s • x) with hy
      have hyX := update_mem hω (hq s hs)
      have h2 : ∑ σ, M.lottery y σ * (maxWelfare y + (t - s) * x ((ofAssign σ).1 i)) ≤
          ∑ σ, M.lottery y σ * maxWelfare (Function.update ω i (t • x)) := by
        refine Finset.sum_le_sum fun σ _ => ?_
        by_cases h0 : M.lottery y σ = 0
        · simp [h0]
        · exact mul_le_mul_of_nonneg_left (efficient_subgradient s t (hE y hyX σ h0))
            (M.nonneg _ _)
      rw [← Finset.sum_mul, M.sum_one, one_mul] at h2
      refine le_trans (le_of_eq ?_) h2
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, M.sum_one, one_mul,
        RandomMechanism.value, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun σ _ => by ring
  have h3 := (footnote_16_1_payoff hX hM hIC hx).2
  rw [h1] at h3
  refine ⟨h3, fun h0 => ?_⟩
  have h4 := (RandomMechanism.interimPayoff_eq hM x hx).2
  linarith

end Krishna.NonidenticalObjects

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Substitutes and complements

Krishna, *Auction Theory*, §16.3, pp. 230-231, and Problem 16.3, p. 237.

* `IsSubstitutes` is (16.6), decreasing marginal values, and `IsSubmodular` is (16.7);
  `equation_16_7` (`problem_16_3`) shows that they are equivalent.
* `IsComplements` is (16.8) and `IsSupermodular` is (16.9); `equation_16_9` shows that they are
  equivalent.
* Submodular values are subadditive, supermodular values are superadditive, and values that are
  both are additive.
* `claim_16_identical`: for identical units, (16.6) is the decreasing marginal values of the earlier
  chapters.

Monotonicity of the values is not used anywhere. `x(∅) = 0` is used only for the additivity results.
-/

namespace Krishna.NonidenticalObjects

variable {K : Type*} [DecidableEq K]

/-- **(16.6)** (Krishna, p. 230): the objects are substitutes for a buyer with values `x`: the
marginal value of an object `a` is smaller if the set of objects already in hand is larger. -/
def IsSubstitutes (x : PackageValue K) : Prop :=
  ∀ (a : K) (S T : Finset K), a ∉ S → a ∉ T → S ⊂ T →
    x (insert a T) - x T ≤ x (insert a S) - x S

/-- **(16.7)** (Krishna, p. 230): submodular values. -/
def IsSubmodular (x : PackageValue K) : Prop :=
  ∀ S T : Finset K, x (S ∪ T) + x (S ∩ T) ≤ x S + x T

/-- **(16.8)** (Krishna, p. 231): the objects are complements for a buyer with values `x`: the
marginal value of an object `a` is larger if the set of objects already in hand is larger. -/
def IsComplements (x : PackageValue K) : Prop :=
  ∀ (a : K) (S T : Finset K), a ∉ S → a ∉ T → S ⊂ T →
    x (insert a S) - x S ≤ x (insert a T) - x T

/-- **(16.9)** (Krishna, p. 231): supermodular values. By footnote 2 these are the convex
characteristic functions of the theory of cooperative games. -/
def IsSupermodular (x : PackageValue K) : Prop :=
  ∀ S T : Finset K, x S + x T ≤ x (S ∪ T) + x (S ∩ T)

/-- Krishna, p. 231: subadditive values. -/
def IsSubadditive (x : PackageValue K) : Prop :=
  ∀ S T : Finset K, Disjoint S T → x (S ∪ T) ≤ x S + x T

/-- Krishna, p. 231: superadditive values. -/
def IsSuperadditive (x : PackageValue K) : Prop :=
  ∀ S T : Finset K, Disjoint S T → x S + x T ≤ x (S ∪ T)

/-- Krishna, p. 231: additive values: the value of a package is the sum of the values of its
objects. -/
def IsAdditive (x : PackageValue K) : Prop := ∀ S : Finset K, x S = ∑ a ∈ S, x {a}

/-- Under (16.6) the marginal value of a whole set `D` of objects is smaller if the set of objects
already in hand is larger. -/
theorem IsSubstitutes.marginal_le {x : PackageValue K} (h : IsSubstitutes x) {A B : Finset K}
    (hAB : A ⊆ B) (D : Finset K) (hD : Disjoint B D) :
    x (B ∪ D) - x B ≤ x (A ∪ D) - x A := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert a D haD ih =>
    rw [Finset.disjoint_insert_right] at hD
    have h1 := ih hD.2
    have haB : a ∉ B ∪ D := by simp [hD.1, haD]
    have haA : a ∉ A ∪ D := by
      simp only [Finset.mem_union, not_or]; exact ⟨fun h => hD.1 (hAB h), haD⟩
    have h2 : x (insert a (B ∪ D)) - x (B ∪ D) ≤ x (insert a (A ∪ D)) - x (A ∪ D) := by
      rcases (Finset.union_subset_union_left (t := D) hAB).eq_or_ssubset with he | hs
      · rw [he]
      · exact h a _ _ haA haB hs
    rw [Finset.union_insert, Finset.union_insert]
    linarith

/-- **Claim** (Krishna, p. 230): (16.6) and (16.7) are equivalent. No monotonicity is needed. -/
theorem equation_16_7 (x : PackageValue K) : IsSubstitutes x ↔ IsSubmodular x := by
  constructor
  · intro h S T
    have h1 := h.marginal_le (Finset.inter_subset_right (s₁ := S) (s₂ := T)) (S \ T)
      Finset.disjoint_sdiff
    have h2 : S ∩ T ∪ S \ T = S := by
      rw [Finset.union_comm]; exact Finset.sdiff_union_inter S T
    rw [Finset.union_sdiff_self_eq_union, Finset.union_comm T S, h2] at h1
    linarith
  · intro h a S T haS haT hST
    have h1 := h (insert a S) T
    have h2 : insert a S ∪ T = insert a T := by
      rw [Finset.insert_union, Finset.union_eq_right.2 hST.subset]
    have h3 : insert a S ∩ T = S := by
      rw [Finset.insert_inter_of_notMem haT, Finset.inter_eq_left.2 hST.subset]
    rw [h2, h3] at h1
    linarith

/-- **Problem 16.3** (Krishna, p. 237): the conditions (16.6) and (16.7) are equivalent. -/
theorem problem_16_3 (x : PackageValue K) :
    (∀ (a : K) (S T : Finset K), a ∉ S → a ∉ T → S ⊂ T →
      x (T ∪ {a}) - x T ≤ x (S ∪ {a}) - x S) ↔
    ∀ S T : Finset K, x (S ∪ T) + x (S ∩ T) ≤ x S + x T := by
  simp only [Finset.union_singleton]
  exact equation_16_7 x

/-- Complements are substitutes for the negative of the values. -/
theorem isComplements_iff_neg (x : PackageValue K) :
    IsComplements x ↔ IsSubstitutes (-x) := by
  refine forall_congr' fun a => forall_congr' fun S => forall_congr' fun T =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => ?_
  simp only [Pi.neg_apply]
  constructor <;> intro h <;> linarith

/-- **Claim** (Krishna, p. 231): (16.8) and (16.9) are equivalent. No monotonicity is needed. -/
theorem equation_16_9 (x : PackageValue K) : IsComplements x ↔ IsSupermodular x := by
  rw [isComplements_iff_neg, equation_16_7]
  refine forall_congr' fun S => forall_congr' fun T => ?_
  simp only [Pi.neg_apply]
  constructor <;> intro h <;> linarith

/-- **Claim** (Krishna, pp. 230-231): if the objects are substitutes, then `x(·)` is subadditive. -/
theorem claim_16_subadditive {x : PackageValue K} (h0 : x ∅ = 0) (h : IsSubstitutes x) :
    IsSubadditive x := fun S T hST => by
  have := (equation_16_7 x).1 h S T
  rwa [Finset.disjoint_iff_inter_eq_empty.1 hST, h0, add_zero] at this

/-- **Claim** (Krishna, p. 231): if the objects are complements, then `x(·)` is superadditive. -/
theorem claim_16_superadditive {x : PackageValue K} (h0 : x ∅ = 0) (h : IsComplements x) :
    IsSuperadditive x := fun S T hST => by
  have := (equation_16_9 x).1 h S T
  rwa [Finset.disjoint_iff_inter_eq_empty.1 hST, h0, add_zero] at this

/-- **Claim** (Krishna, p. 231): the values are additive iff `x(∅) = 0` and both (16.6) and (16.8)
hold. -/
theorem claim_16_additive (x : PackageValue K) :
    IsAdditive x ↔ x ∅ = 0 ∧ IsSubstitutes x ∧ IsComplements x := by
  constructor
  · intro h
    have hm : ∀ (a : K) (S : Finset K), a ∉ S → x (insert a S) - x S = x {a} := fun a S ha => by
      rw [h (insert a S), Finset.sum_insert ha, h S]; ring
    exact ⟨by rw [h ∅]; simp, fun a S T hS hT _ => by rw [hm a S hS, hm a T hT],
      fun a S T hS hT _ => by rw [hm a S hS, hm a T hT]⟩
  · rintro ⟨h0, h1, h2⟩ S
    induction S using Finset.induction_on with
    | empty => simp [h0]
    | insert a S ha ih =>
      have hd : Disjoint {a} S := Finset.disjoint_singleton_left.2 ha
      have h3 := claim_16_subadditive h0 h1 {a} S hd
      have h4 := claim_16_superadditive h0 h2 {a} S hd
      rw [Finset.sum_insert ha, ← ih, Finset.insert_eq]
      linarith

/-- **Claim** (Krishna, p. 231): with additive values the marginal value of an object `a` does not
depend on the other objects obtained. -/
theorem claim_16_unrelated {x : PackageValue K} (h : IsAdditive x) {a : K} {S : Finset K}
    (ha : a ∉ S) : x (insert a S) - x S = x {a} := by
  rw [h (insert a S), Finset.sum_insert ha, h S]; ring

/-- **Claim** (Krishna, p. 230): for identical units, where the value `f(|S|)` of a package depends
only on the number of units, (16.6) says that the marginal values of additional units decline. -/
theorem claim_16_identical [Fintype K] (f : ℕ → ℝ) :
    IsSubstitutes (fun S : Finset K => f S.card) ↔
      ∀ k, k + 2 ≤ Fintype.card K → f (k + 2) - f (k + 1) ≤ f (k + 1) - f k := by
  constructor
  · intro h k hk
    obtain ⟨U, -, hU⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset K)) (n := k + 2)
      (by rwa [Finset.card_univ])
    obtain ⟨a, T, haT, rfl, hT⟩ := Finset.card_eq_succ.1 hU
    obtain ⟨b, S, hbS, rfl, hS⟩ := Finset.card_eq_succ.1 hT
    have haS : a ∉ S := fun hs => haT (Finset.mem_insert_of_mem hs)
    have h1 := h a S (insert b S) haS haT (Finset.ssubset_insert hbS)
    simp only [Finset.card_insert_of_notMem haT, Finset.card_insert_of_notMem haS,
      Finset.card_insert_of_notMem hbS, hS] at h1
    exact h1
  · intro h a S T haS haT hST
    simp only [Finset.card_insert_of_notMem haS, Finset.card_insert_of_notMem haT]
    have hT : T.card + 1 ≤ Fintype.card K := by
      rw [← Finset.card_insert_of_notMem haT]; exact Finset.card_le_univ _
    have key : ∀ n, S.card ≤ n → n + 1 ≤ Fintype.card K →
        f (n + 1) - f n ≤ f (S.card + 1) - f S.card := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ n _ ih => intro hc; exact (h n hc).trans (ih (by omega))
    exact key _ (Finset.card_le_card hST.subset) hT

end Krishna.NonidenticalObjects

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Example 16.1 and Problems 16.1-16.2

Krishna, *Auction Theory*, pp. 233 and 237. Objects `a, b` are `0, 1 : Fin 2`, and buyers `1, 2, 3`
are `0, 1, 2 : Fin 3`. `twoGoods a b ab` is the value vector with the entries `a`, `b`, `ab` of the
book's tables. All payments are computed for every efficient allocation rule.

* `example_16_1`: with three buyers and complements, revenue is `13` if the objects are sold
  separately and `12` if they are sold as one bundle.
* `claim_16_three_buyers`: with three buyers either way of selling can raise more revenue, whether
  the objects are substitutes or complements.
* `problem_16_1_a`, `problem_16_1_b`, `problem_16_2_a`.
-/

namespace Krishna.NonidenticalObjects

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Two objects -/

/-- The value vector for two objects with `x(a) = a`, `x(b) = b` and `x(ab) = ab`. -/
def twoGoods (a b ab : ℝ) : PackageValue (Fin 2) := fun S =>
  if 0 ∈ S then if 1 ∈ S then ab else a else if 1 ∈ S then b else 0

/-- The standing assumptions for two objects. -/
theorem isPackageValue_twoGoods {a b ab : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : a ≤ ab)
    (h2 : b ≤ ab) : IsPackageValue (twoGoods a b ab) := by
  refine ⟨by simp [twoGoods], fun S T hST => ?_⟩
  have h0 := @hST 0
  have h1' := @hST 1
  unfold twoGoods
  split_ifs <;> first | linarith | (exfalso; tauto)

/-- The entries of the table. -/
theorem twoGoods_apply (a b ab : ℝ) :
    twoGoods a b ab {0} = a ∧ twoGoods a b ab {1} = b ∧ twoGoods a b ab {0, 1} = ab ∧
      twoGoods a b ab Finset.univ = ab ∧ twoGoods a b ab ∅ = 0 := by
  simp [twoGoods]

/-- The value vector `0`. -/
theorem twoGoods_zero : twoGoods 0 0 0 = 0 := by funext S; simp [twoGoods]

/-- Two objects are complements iff `x(a) + x(b) ≤ x(ab)`, and substitutes iff
`x(ab) ≤ x(a) + x(b)`. -/
theorem twoGoods_iff (a b ab : ℝ) :
    (IsComplements (twoGoods a b ab) ↔ a + b ≤ ab) ∧
      (IsSubstitutes (twoGoods a b ab) ↔ ab ≤ a + b) := by
  have hs : ∀ (c : Fin 2) (S T : Finset (Fin 2)), c ∉ S → c ∉ T → S ⊂ T →
      (c = 0 ∧ S = ∅ ∧ T = {1}) ∨ (c = 1 ∧ S = ∅ ∧ T = {0}) := by decide
  constructor
  · constructor
    · intro h
      have := h 0 ∅ {1} (by simp) (by simp) (by decide)
      simp [twoGoods] at this
      linarith
    · intro h c S T hS hT hST
      rcases hs c S T hS hT hST with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [twoGoods] <;>
        linarith
  · constructor
    · intro h
      have := h 0 ∅ {1} (by simp) (by simp) (by decide)
      simp [twoGoods] at this
      linarith
    · intro h c S T hS hT hST
      rcases hs c S T hS hT hST with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [twoGoods] <;>
        linarith

omit [DecidableEq ι] in
/-- Welfare with two objects, in terms of the buyers who receive `a` and `b`. -/
theorem welfare_twoGoods [DecidableEq ι] (a b ab : ι → ℝ) (A : Allocation ι (Fin 2)) :
    welfare (fun i => twoGoods (a i) (b i) (ab i)) A.1 =
      if owner A 0 = owner A 1 then ab (owner A 0) else a (owner A 0) + b (owner A 1) := by
  simp only [welfare, twoGoods, mem_alloc_iff]
  by_cases h : owner A 0 = owner A 1
  · simp only [h, ↓reduceIte]
    rw [Finset.sum_eq_single (owner A 1)]
    · simp
    · intro j _ hj; simp [hj.symm]
    · simp
  · simp only [h, ↓reduceIte]
    have : ∀ i, (if owner A 0 = i then if owner A 1 = i then ab i else a i
        else if owner A 1 = i then b i else 0) =
        (if owner A 0 = i then a i else 0) + if owner A 1 = i then b i else 0 := by
      intro i
      by_cases h0 : owner A 0 = i
      · have h1 : owner A 1 ≠ i := fun h1 => h (h0.trans h1.symm)
        simp [h0, h1]
      · simp [h0]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

omit [Fintype ι] in
/-- Replacing one row of the table by zeros. -/
theorem update_twoGoods (a b ab : ι → ℝ) (i : ι) :
    Function.update (fun j => twoGoods (a j) (b j) (ab j)) i 0 = fun j =>
      twoGoods (Function.update a i 0 j) (Function.update b i 0 j) (Function.update ab i 0 j) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [twoGoods_zero]
  · simp [Function.update_of_ne hj]

/-- The allocation that gives `a` to buyer `p` and `b` to buyer `q`. -/
def giveTwo (p q : ι) : Allocation ι (Fin 2) := ofAssign ![p, q]

/-- The owners in `giveTwo p q`. -/
@[simp] theorem owner_giveTwo (p q : ι) :
    owner (giveTwo p q) 0 = p ∧ owner (giveTwo p q) 1 = q :=
  ⟨(mem_alloc_iff _ _ _).1 (by simp [giveTwo]), (mem_alloc_iff _ _ _).1 (by simp [giveTwo])⟩

/-- An allocation of two objects is determined by the owners. -/
theorem eq_giveTwo {A : Allocation ι (Fin 2)} {p q : ι} (hp : owner A 0 = p)
    (hq : owner A 1 = q) : A = giveTwo p q := by
  refine Subtype.ext (funext fun i => Finset.ext fun a => ?_)
  rw [mem_alloc_iff, giveTwo, mem_ofAssign]
  fin_cases a
  · simp [hp]
  · simp [hq]

/-- `W` for two objects: an upper bound for all pairs of owners that is attained. -/
theorem maxWelfare_twoGoods {a b ab : ι → ℝ} {c : ℝ} (p q : ι)
    (hpq : (if p = q then ab p else a p + b q) = c)
    (h : ∀ p q, (if p = q then ab p else a p + b q) ≤ c) :
    maxWelfare (fun i => twoGoods (a i) (b i) (ab i)) = c ∧
      IsEfficient (fun i => twoGoods (a i) (b i) (ab i)) (giveTwo p q) := by
  refine maxWelfare_eq_of _ ?_ fun B => ?_
  · rw [welfare_twoGoods, (owner_giveTwo p q).1, (owner_giveTwo p q).2, hpq]
  · rw [welfare_twoGoods]; exact h _ _

/-- The revenue from selling one bundle if buyer `w` has the highest value for `K` and `p` is the
highest value among the others. -/
theorem single_bundle_second_price {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    {x : ι → PackageValue K} (hx : ∀ i, IsPackageValue (x i))
    {S : AllocationRule ι (singleBundle K).parts}
    (hS : EfficientOn (fun _ => {z | IsPackageValue z}) S) (w : ι) {p : ℝ}
    (hw : ∀ j, j ≠ w → x j Finset.univ < x w Finset.univ)
    (hp : IsGreatest {q | ∃ j, j ≠ w ∧ x j Finset.univ = q} p) :
    S (fun i => bundleValue (singleBundle K) (x i)) = giveAll w ∧
      vcgPay S (fun i => bundleValue (singleBundle K) (x i)) w = p ∧
      vcgRevenue S (fun i => bundleValue (singleBundle K) (x i)) = p := by
  obtain ⟨h1, h2⟩ := singleBundle_parts (K := K)
  obtain ⟨j, hj, -⟩ := hp.1
  have hN : 1 < Fintype.card ι := Fintype.one_lt_card_iff.2 ⟨j, w, hj⟩
  obtain ⟨w', hA, hmax, hlose, hpay⟩ :=
    claim_16_second_price (fun i => isPackageValue_bundle (singleBundle K) (hx i)) hS hN
  simp only [bundleValue_univ] at hmax hpay
  obtain rfl : w' = w := by
    by_contra hne
    exact absurd (hmax w) (not_le.2 (hw w' hne))
  have hp' := hpay.unique hp
  refine ⟨hA, hp', ?_⟩
  rw [vcgRevenue, Finset.sum_eq_single w' (fun i _ hi => hlose i hi) (by simp), hp']

/-! ### Example 16.1 -/

/-- The value vectors of Example 16.1 (Krishna, p. 233). -/
def exValues : Fin 3 → PackageValue (Fin 2) := fun i =>
  twoGoods (![8, 4, 7] i) (![4, 7, 1] i) (![14, 12, 10] i)

/-- The values of Example 16.1 satisfy the standing assumptions, and the objects are complements for
every buyer, strictly (Krishna, p. 233). -/
theorem example_16_1_complements :
    (∀ i, IsPackageValue (exValues i)) ∧ (∀ i, IsComplements (exValues i)) ∧
      ∀ i, exValues i {0} + exValues i {1} < exValues i {0, 1} := by
  refine ⟨fun i => ?_, fun i => (twoGoods_iff _ _ _).1.2 ?_, fun i => ?_⟩
  · refine isPackageValue_twoGoods ?_ ?_ ?_ ?_ <;> fin_cases i <;> simp <;> norm_num
  · fin_cases i <;> simp <;> norm_num
  · simp only [exValues, twoGoods_apply]
    fin_cases i <;> simp <;> norm_num

/-- The welfare numbers of Example 16.1 (Krishna, p. 233): `W(x) = 15`, and `W(0, x⁻ⁱ)` is `14`,
`14` and `15` for the three buyers. The efficient allocation, `a` to buyer 1 and `b` to buyer 2, is
strictly better than every other allocation. -/
theorem example_16_1_welfare :
    maxWelfare exValues = 15 ∧ maxWelfare (Function.update exValues 0 0) = 14 ∧
      maxWelfare (Function.update exValues 1 0) = 14 ∧
      maxWelfare (Function.update exValues 2 0) = 15 ∧
      ∀ B : Allocation (Fin 3) (Fin 2), B ≠ giveTwo 0 1 → welfare exValues B.1 < 15 := by
  unfold exValues
  simp only [update_twoGoods]
  refine ⟨(maxWelfare_twoGoods 0 1 ?_ ?_).1, (maxWelfare_twoGoods 2 1 ?_ ?_).1,
    (maxWelfare_twoGoods 0 0 ?_ ?_).1, (maxWelfare_twoGoods 0 1 ?_ ?_).1, fun B hB => ?_⟩
  · simp; norm_num
  · intro p q; fin_cases p <;> fin_cases q <;> simp <;> norm_num
  · simp [Function.update]; norm_num
  · intro p q; fin_cases p <;> fin_cases q <;> simp [Function.update] <;> norm_num
  · simp [Function.update]
  · intro p q; fin_cases p <;> fin_cases q <;> simp [Function.update] <;> norm_num
  · simp [Function.update]; norm_num
  · intro p q; fin_cases p <;> fin_cases q <;> simp [Function.update] <;> norm_num
  · rw [welfare_twoGoods]
    have hne : ¬(owner B 0 = 0 ∧ owner B 1 = 1) := fun h => hB (eq_giveTwo h.1 h.2)
    revert hne
    generalize owner B 0 = p
    generalize owner B 1 = q
    fin_cases p <;> fin_cases q <;> simp <;> norm_num

/-- **Example 16.1** (Krishna, p. 233): without bundling the VCG mechanism gives `a` to buyer 1 and
`b` to buyer 2, who pay `7` and `6`, and the revenue is `13`. The single bundle goes to buyer 1, who
pays `12`. So with three buyers it can be better to sell the objects separately, although all buyers
consider them to be complements. -/
theorem example_16_1 {S : AllocationRule (Fin 3) (Fin 2)}
    (hS : EfficientOn (fun _ => {z | IsPackageValue z}) S)
    {S₁ : AllocationRule (Fin 3) (singleBundle (Fin 2)).parts}
    (hS₁ : EfficientOn (fun _ => {z | IsPackageValue z}) S₁) :
    (S exValues = giveTwo 0 1 ∧ vcgPay S exValues 0 = 7 ∧ vcgPay S exValues 1 = 6 ∧
      vcgPay S exValues 2 = 0 ∧ vcgRevenue S exValues = 13) ∧
    (S₁ (fun i => bundleValue (singleBundle (Fin 2)) (exValues i)) = giveAll 0 ∧
      vcgPay S₁ (fun i => bundleValue (singleBundle (Fin 2)) (exValues i)) 0 = 12 ∧
      vcgRevenue S₁ (fun i => bundleValue (singleBundle (Fin 2)) (exValues i)) = 12) ∧
    vcgRevenue S₁ (fun i => bundleValue (singleBundle (Fin 2)) (exValues i)) <
      vcgRevenue S exValues := by
  have hx := example_16_1_complements.1
  obtain ⟨hW, h0, h1, h2, huniq⟩ := example_16_1_welfare
  have hz : ∀ _ : Fin 3, (0 : PackageValue (Fin 2)) ∈ {z | IsPackageValue z} :=
    fun _ => isPackageValue_zero
  have hA : S exValues = giveTwo 0 1 := by
    by_contra hne
    have := equation_16_2 (hS _ hx)
    rw [hW] at this
    exact absurd this (huniq _ hne).ne'
  have hv : ∀ i, exValues i ((S exValues).1 i) = ![8, 7, 0] i := by
    intro i
    simp only [exValues, twoGoods, hA, mem_alloc_iff, (owner_giveTwo (0 : Fin 3) 1).1,
      (owner_giveTwo (0 : Fin 3) 1).2]
    fin_cases i <;> simp
  have hpay : ∀ i, vcgPay S exValues i =
      ![8, 7, 0] i - (15 - maxWelfare (Function.update exValues i 0)) := fun i => by
    have := equation_16_5_truthful hS hz hx i
    rw [hv, hW] at this
    linarith
  have p0 : vcgPay S exValues 0 = 7 := by rw [hpay, h0]; simp; norm_num
  have p1 : vcgPay S exValues 1 = 6 := by rw [hpay, h1]; simp; norm_num
  have p2 : vcgPay S exValues 2 = 0 := by rw [hpay, h2]; simp
  have hrev : vcgRevenue S exValues = 13 := by
    rw [vcgRevenue, Fin.sum_univ_three, p0, p1, p2]; norm_num
  have hu : ∀ i, exValues i Finset.univ = ![14, 12, 10] i := fun i => (twoGoods_apply _ _ _).2.2.2.1
  have hb := single_bundle_second_price hx hS₁ 0 (p := 12)
    (fun j hj => by rw [hu, hu]; fin_cases j <;> simp at hj ⊢ <;> norm_num)
    ⟨⟨1, by decide, by rw [hu]; simp⟩, by
      rintro q ⟨j, hj, rfl⟩
      rw [hu]
      fin_cases j <;> simp at hj ⊢
      norm_num⟩
  exact ⟨⟨hA, p0, p1, p2, hrev⟩, hb, by rw [hb.2.2, hrev]; norm_num⟩

/-- **Claim** (Krishna, pp. 231-232): bundling can destroy welfare. In Example 16.1 the maximal
welfare is `15`, but only `14` if the two objects are sold as one bundle. -/
theorem claim_16_bundling_inefficient :
    maxWelfare (fun i => bundleValue (singleBundle (Fin 2)) (exValues i)) = 14 ∧
      maxWelfare exValues = 15 := by
  refine ⟨?_, example_16_1_welfare.1⟩
  have hb := fun i => isPackageValue_bundle (singleBundle (Fin 2)) (example_16_1_complements.1 i)
  obtain ⟨h1, ⟨l⟩⟩ := singleBundle_parts (K := Fin 2)
  have : Nonempty (singleBundle (Fin 2)).parts := ⟨l⟩
  have hu : ∀ i, exValues i Finset.univ = ![14, 12, 10] i := fun i => (twoGoods_apply _ _ _).2.2.2.1
  refine (maxWelfare_eq_of (giveAll 0) ?_ fun B => ?_).1
  · rw [welfare_giveAll hb, bundleValue_univ, hu]; simp
  · rw [alloc_eq_giveAll B l, welfare_giveAll hb, bundleValue_univ, hu]
    generalize owner B l = k
    fin_cases k <;> simp <;> norm_num

/-- **Claim** (Krishna, p. 233): with three buyers, whether bundling is advantageous depends on the
values. In both cases below the values are additive, so the objects are substitutes and complements
at the same time. In the first case selling separately raises `18` and the bundle `10`, in the
second case selling separately raises `0` and the bundle `3`. -/
theorem claim_16_three_buyers {S : AllocationRule (Fin 3) (Fin 2)}
    (hS : EfficientOn (fun _ => {z | IsPackageValue z}) S)
    {S₁ : AllocationRule (Fin 3) (singleBundle (Fin 2)).parts}
    (hS₁ : EfficientOn (fun _ => {z | IsPackageValue z}) S₁) :
    (∃ x : Fin 3 → PackageValue (Fin 2), (∀ i, IsPackageValue (x i)) ∧
      (∀ i, IsSubstitutes (x i) ∧ IsComplements (x i)) ∧ vcgRevenue S x = 18 ∧
      vcgRevenue S₁ (fun i => bundleValue (singleBundle (Fin 2)) (x i)) = 10) ∧
    ∃ x : Fin 3 → PackageValue (Fin 2), (∀ i, IsPackageValue (x i)) ∧
      (∀ i, IsSubstitutes (x i) ∧ IsComplements (x i)) ∧ vcgRevenue S x = 0 ∧
      vcgRevenue S₁ (fun i => bundleValue (singleBundle (Fin 2)) (x i)) = 3 := by
  have hz : ∀ _ : Fin 3, (0 : PackageValue (Fin 2)) ∈ {z | IsPackageValue z} :=
    fun _ => isPackageValue_zero
  constructor
  · let x : Fin 3 → PackageValue (Fin 2) := fun i =>
      twoGoods (![10, 0, 9] i) (![0, 10, 9] i) (![10, 10, 18] i)
    have hx : ∀ i, IsPackageValue (x i) := fun i => by
      refine isPackageValue_twoGoods ?_ ?_ ?_ ?_ <;> fin_cases i <;> simp <;> norm_num
    have hu : ∀ i, x i Finset.univ = ![10, 10, 18] i := fun i => (twoGoods_apply _ _ _).2.2.2.1
    refine ⟨x, hx, fun i => ⟨(twoGoods_iff _ _ _).2.2 ?_, (twoGoods_iff _ _ _).1.2 ?_⟩, ?_, ?_⟩
    · fin_cases i <;> simp; norm_num
    · fin_cases i <;> simp; norm_num
    · rw [vcgRevenue_eq hS hz hx, Fin.sum_univ_three]
      simp only [x, update_twoGoods]
      rw [(maxWelfare_twoGoods (c := 19) 2 1 (by simp [Function.update]; norm_num) (by
          intro p q; fin_cases p <;> fin_cases q <;> simp [Function.update] <;> norm_num)).1,
        (maxWelfare_twoGoods (c := 19) 0 2 (by simp [Function.update]; norm_num) (by
          intro p q; fin_cases p <;> fin_cases q <;> simp [Function.update] <;> norm_num)).1,
        (maxWelfare_twoGoods (c := 20) 0 1 (by simp [Function.update]; norm_num) (by
          intro p q; fin_cases p <;> fin_cases q <;> simp [Function.update] <;> norm_num)).1,
        (maxWelfare_twoGoods (c := 20) 0 1 (by simp; norm_num) (by
          intro p q; fin_cases p <;> fin_cases q <;> simp <;> norm_num)).1]
      simp; norm_num
    · exact (single_bundle_second_price hx hS₁ 2 (p := 10)
        (fun j hj => by rw [hu, hu]; fin_cases j <;> simp at hj ⊢ <;> norm_num)
        ⟨⟨1, by decide, by rw [hu]; simp⟩, by
          rintro q ⟨j, hj, rfl⟩
          rw [hu]
          fin_cases j <;> simp at hj ⊢⟩).2.2
  · let x : Fin 3 → PackageValue (Fin 2) := fun i =>
      twoGoods (![4, 0, 0] i) (![0, 3, 0] i) (![4, 3, 0] i)
    have hx : ∀ i, IsPackageValue (x i) := fun i => by
      refine isPackageValue_twoGoods ?_ ?_ ?_ ?_ <;> fin_cases i <;> simp
    have hu : ∀ i, x i Finset.univ = ![4, 3, 0] i := fun i => (twoGoods_apply _ _ _).2.2.2.1
    refine ⟨x, hx, fun i => ⟨(twoGoods_iff _ _ _).2.2 ?_, (twoGoods_iff _ _ _).1.2 ?_⟩, ?_, ?_⟩
    · fin_cases i <;> simp
    · fin_cases i <;> simp
    · rw [vcgRevenue_eq hS hz hx, Fin.sum_univ_three]
      simp only [x, update_twoGoods]
      rw [(maxWelfare_twoGoods (c := 3) 1 1 (by simp [Function.update]) (by
          intro p q; fin_cases p <;> fin_cases q <;> simp [Function.update])).1,
        (maxWelfare_twoGoods (c := 4) 0 0 (by simp [Function.update]) (by
          intro p q; fin_cases p <;> fin_cases q <;> simp [Function.update])).1,
        (maxWelfare_twoGoods (c := 7) 0 1 (by simp [Function.update]; norm_num) (by
          intro p q; fin_cases p <;> fin_cases q <;> simp [Function.update] <;> norm_num)).1,
        (maxWelfare_twoGoods (c := 7) 0 1 (by simp; norm_num) (by
          intro p q; fin_cases p <;> fin_cases q <;> simp <;> norm_num)).1]
      simp; norm_num
    · exact (single_bundle_second_price hx hS₁ 0 (p := 3)
        (fun j hj => by rw [hu, hu]; fin_cases j <;> simp at hj ⊢; norm_num)
        ⟨⟨1, by decide, by rw [hu]; simp⟩, by
          rintro q ⟨j, hj, rfl⟩
          rw [hu]
          fin_cases j <;> simp at hj ⊢⟩).2.2

/-! ### Problem 16.1 -/

/-- The value vectors of Problem 16.1 (Krishna, p. 237). The third row of the table is printed with
the label `x²`; it is buyer 3's. -/
def lowRevenueValues (ε : ℝ) : Fin 3 → PackageValue (Fin 2) := fun i =>
  twoGoods (![0, 10, 10] i) (![0, 10, 10] i) (![10 + ε, 10, 10] i)

/-- **Problem 16.1 a** (Krishna, p. 237): it is efficient to give one object to buyer 2 and the
other to buyer 3, with welfare `20`. In the VCG mechanism buyer 1 pays `0` and buyers 2 and 3 pay
`ε` each, for every selection of the efficient allocations. -/
theorem problem_16_1_a {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) {S : AllocationRule (Fin 3) (Fin 2)}
    (hS : EfficientOn (fun _ => {z | IsPackageValue z}) S) :
    (∀ i, IsPackageValue (lowRevenueValues ε i)) ∧
      IsEfficient (lowRevenueValues ε) (giveTwo 1 2) ∧ maxWelfare (lowRevenueValues ε) = 20 ∧
      vcgPay S (lowRevenueValues ε) 0 = 0 ∧ vcgPay S (lowRevenueValues ε) 1 = ε ∧
      vcgPay S (lowRevenueValues ε) 2 = ε := by
  have hx : ∀ i, IsPackageValue (lowRevenueValues ε i) := fun i => by
    refine isPackageValue_twoGoods ?_ ?_ ?_ ?_ <;> fin_cases i <;> simp <;> linarith
  have hz : ∀ _ : Fin 3, (0 : PackageValue (Fin 2)) ∈ {z | IsPackageValue z} :=
    fun _ => isPackageValue_zero
  have hW : maxWelfare (lowRevenueValues ε) = 20 ∧
      IsEfficient (lowRevenueValues ε) (giveTwo 1 2) := by
    refine maxWelfare_twoGoods 1 2 (by simp; norm_num) ?_
    intro p q; fin_cases p <;> fin_cases q <;> simp <;> linarith
  have w0 : maxWelfare (Function.update (lowRevenueValues ε) 0 0) = 20 := by
    unfold lowRevenueValues
    rw [update_twoGoods]
    refine (maxWelfare_twoGoods 1 2 (by simp [Function.update]; norm_num) ?_).1
    intro p q; fin_cases p <;> fin_cases q <;> simp [Function.update] <;> norm_num
  have w1 : maxWelfare (Function.update (lowRevenueValues ε) 1 0) = 10 + ε := by
    unfold lowRevenueValues
    rw [update_twoGoods]
    refine (maxWelfare_twoGoods 0 0 (by simp [Function.update]) ?_).1
    intro p q; fin_cases p <;> fin_cases q <;> simp [Function.update] <;> linarith
  have w2 : maxWelfare (Function.update (lowRevenueValues ε) 2 0) = 10 + ε := by
    unfold lowRevenueValues
    rw [update_twoGoods]
    refine (maxWelfare_twoGoods 0 0 (by simp [Function.update]) ?_).1
    intro p q; fin_cases p <;> fin_cases q <;> simp [Function.update] <;> linarith
  have hv : ∀ i, lowRevenueValues ε i ((S (lowRevenueValues ε)).1 i) = ![0, 10, 10] i := by
    have he := equation_16_2 (hS _ hx)
    rw [hW.1] at he
    unfold lowRevenueValues at he
    rw [welfare_twoGoods] at he
    have key : ∀ p q i : Fin 3, (if p = q then ![10 + ε, 10, 10] p
        else ![0, 10, 10] p + ![0, 10, 10] q) = 20 →
        (if p = i then if q = i then ![10 + ε, 10, 10] i else ![0, 10, 10] i
          else if q = i then ![0, 10, 10] i else 0) = ![0, 10, 10] i := by
      intro p q i hpq
      fin_cases p <;> fin_cases q <;> first
        | (exfalso; simp at hpq; linarith)
        | (exfalso; simp at hpq; done)
        | (fin_cases i <;> simp)
    intro i
    simp only [lowRevenueValues, twoGoods, mem_alloc_iff]
    exact key _ _ i he.symm
  have hpay : ∀ i, vcgPay S (lowRevenueValues ε) i =
      ![0, 10, 10] i - (20 - maxWelfare (Function.update (lowRevenueValues ε) i 0)) := fun i => by
    have := equation_16_5_truthful hS hz hx i
    rw [hv, hW.1] at this
    linarith
  refine ⟨hx, hW.2, hW.1, ?_, ?_, ?_⟩
  · rw [hpay, w0]; simp
  · rw [hpay, w1]; simp; ring
  · rw [hpay, w2]; simp; ring

/-- **Problem 16.1 b** (Krishna, p. 237): the revenue in the VCG mechanism is `2ε`. -/
theorem problem_16_1_b {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) {S : AllocationRule (Fin 3) (Fin 2)}
    (hS : EfficientOn (fun _ => {z | IsPackageValue z}) S) :
    vcgRevenue S (lowRevenueValues ε) = 2 * ε := by
  obtain ⟨-, -, -, p0, p1, p2⟩ := problem_16_1_a h0 h1 hS
  rw [vcgRevenue, Fin.sum_univ_three, p0, p1, p2]; ring

/-! ### Problem 16.2 -/

/-- The packages of Problem 16.2 (Krishna, p. 237), with `a₁, a₂, b₁, b₂` numbered `0, 1, 2, 3`:
buyer 1 uses `a₁ b₁`, buyers 2 and 3 `a₂ b₂`, buyer 4 `b₁ b₂` and buyer 5 `a₁ a₂`. -/
def usedPackage : Fin 5 → Finset (Fin 4) := ![{0, 2}, {1, 3}, {1, 3}, {2, 3}, {0, 1}]

/-- The values of the packages in Problem 16.2 (Krishna, p. 237). -/
def usedValue : Fin 5 → ℝ := ![10, 20, 25, 10, 10]

/-- The value vectors of Problem 16.2 with free disposal: a package is worth `usedValue i` to buyer
`i` if it contains the package he has use for, and `0` otherwise. -/
def usedValues : Fin 5 → PackageValue (Fin 4) := fun i S =>
  if usedPackage i ⊆ S then usedValue i else 0

/-- The value vectors of Problem 16.2 read literally: all other packages, also larger ones, are
worth `0`. These values are not monotone. -/
def usedValuesLiteral : Fin 5 → PackageValue (Fin 4) := fun i S =>
  if S = usedPackage i then usedValue i else 0

/-- The allocation of Problem 16.2: `a₁ b₁` to buyer 1 and `a₂ b₂` to buyer 3. -/
def usedAlloc : Allocation (Fin 5) (Fin 4) := ofAssign ![0, 2, 0, 2]

/-- The arithmetic of Problem 16.2: `pᵢ ∈ {0, 1}` says whether buyer `i` gets his package. -/
theorem used_arith {p0 p1 p2 p3 p4 : ℝ} (h0 : p0 = 0 ∨ p0 = 1) (h1 : p1 = 0 ∨ p1 = 1)
    (h2 : p2 = 0 ∨ p2 = 1) (h3 : p3 = 0 ∨ p3 = 1) (h4 : p4 = 0 ∨ p4 = 1) (c1 : p0 + p3 ≤ 1)
    (c2 : p0 + p4 ≤ 1) (c3 : p1 + p2 ≤ 1) (c4 : p1 + p3 ≤ 1) (c5 : p1 + p4 ≤ 1)
    (c6 : p2 + p3 ≤ 1) (c7 : p2 + p4 ≤ 1) :
    10 * p0 + 20 * p1 + 25 * p2 + 10 * p3 + 10 * p4 ≤ 35 ∧
      20 * p1 + 25 * p2 + 10 * p3 + 10 * p4 ≤ 25 ∧
      10 * p0 + 20 * p1 + 10 * p3 + 10 * p4 ≤ 30 ∧
      (35 ≤ 10 * p0 + 20 * p1 + 25 * p2 + 10 * p3 + 10 * p4 → p0 = 1 ∧ p2 = 1) := by
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    rcases h3 with rfl | rfl <;> rcases h4 with rfl | rfl <;> first
    | (exfalso; linarith)
    | (refine ⟨by norm_num, by norm_num, by norm_num, fun h => ?_⟩
       first | exact ⟨rfl, rfl⟩ | (exfalso; linarith))

/-- The combinatorial bounds behind Problem 16.2. The packages of two buyers who need the same
object cannot both be provided. -/
theorem usedPackage_bounds (A : Allocation (Fin 5) (Fin 4)) :
    let y : Fin 5 → ℝ := fun i => usedValues i (A.1 i)
    y 0 + y 1 + y 2 + y 3 + y 4 ≤ 35 ∧ y 1 + y 2 + y 3 + y 4 ≤ 25 ∧
      y 0 + y 1 + y 3 + y 4 ≤ 30 ∧ (35 ≤ y 0 + y 1 + y 2 + y 3 + y 4 → A = usedAlloc) := by
  intro y
  let p : Fin 5 → ℝ := fun i => if usedPackage i ⊆ A.1 i then 1 else 0
  have hp : ∀ i, p i = 0 ∨ p i = 1 := fun i => by
    by_cases h : usedPackage i ⊆ A.1 i <;> simp [p, h]
  have hsub : ∀ i, p i = 1 → usedPackage i ⊆ A.1 i := fun i h => by
    by_contra hn
    simp [p, hn] at h
  have hc : ∀ i j (a : Fin 4), i ≠ j → a ∈ usedPackage i → a ∈ usedPackage j →
      p i + p j ≤ 1 := by
    intro i j a hij hi hj
    rcases hp i with h | h <;> rcases hp j with k | k <;> rw [h, k] <;> norm_num
    exact Finset.disjoint_left.1 (A.2.disj i j hij) (hsub i h hi) (hsub j k hj)
  have hy : ∀ i, y i = usedValue i * p i := fun i => by
    by_cases h : usedPackage i ⊆ A.1 i <;> simp [y, usedValues, p, h]
  obtain ⟨a1, a2, a3, a4⟩ := used_arith (hp 0) (hp 1) (hp 2) (hp 3) (hp 4)
    (hc 0 3 2 (by decide) (by decide) (by decide)) (hc 0 4 0 (by decide) (by decide) (by decide))
    (hc 1 2 1 (by decide) (by decide) (by decide)) (hc 1 3 3 (by decide) (by decide) (by decide))
    (hc 1 4 1 (by decide) (by decide) (by decide)) (hc 2 3 3 (by decide) (by decide) (by decide))
    (hc 2 4 1 (by decide) (by decide) (by decide))
  have v : usedValue 0 = 10 ∧ usedValue 1 = 20 ∧ usedValue 2 = 25 ∧ usedValue 3 = 10 ∧
      usedValue 4 = 10 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [hy 0, hy 1, hy 2, hy 3, hy 4, v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2]
  refine ⟨a1, a2, a3, fun h => ?_⟩
  obtain ⟨h0, h2⟩ := a4 h
  have g0 := hsub 0 h0
  have g2 := hsub 2 h2
  refine Subtype.ext (funext fun i => Finset.ext fun a => ?_)
  rw [mem_alloc_iff, usedAlloc, mem_ofAssign]
  have key : owner A a = ![0, 2, 0, 2] a := by
    fin_cases a
    · exact (mem_alloc_iff A 0 0).1 (g0 (by decide))
    · exact (mem_alloc_iff A 2 1).1 (g2 (by decide))
    · exact (mem_alloc_iff A 0 2).1 (g0 (by decide))
    · exact (mem_alloc_iff A 2 3).1 (g2 (by decide))
  rw [key]

/-- The computation behind Problem 16.2, for any values that agree with the table and give the other
packages at most their value under free disposal. -/
theorem problem_16_2_general {x : Fin 5 → PackageValue (Fin 4)} (hx0 : ∀ i S, 0 ≤ x i S)
    (hx1 : ∀ i S, x i S ≤ usedValues i S) (hx2 : ∀ i, x i (usedPackage i) = usedValue i)
    {X : Fin 5 → Set (PackageValue (Fin 4))} (hX : ∀ i, x i ∈ X i) (h0 : ∀ i, 0 ∈ X i)
    {S : AllocationRule (Fin 5) (Fin 4)} (hS : EfficientOn X S) :
    IsEfficient x usedAlloc ∧ maxWelfare x = 35 ∧ S x = usedAlloc ∧
      (∀ i, vcgPay S x i = ![0, 0, 20, 0, 0] i) ∧ vcgRevenue S x = 20 := by
  have he : ∀ i, x i ∅ = 0 := fun i => by
    refine le_antisymm ((hx1 i ∅).trans (le_of_eq ?_)) (hx0 i ∅)
    fin_cases i <;> simp [usedValues, usedPackage]
  have u : usedAlloc.1 0 = usedPackage 0 ∧ usedAlloc.1 1 = ∅ ∧ usedAlloc.1 2 = usedPackage 2 ∧
      usedAlloc.1 3 = ∅ ∧ usedAlloc.1 4 = ∅ := by decide
  have hu : ∀ i, x i (usedAlloc.1 i) = ![10, 0, 25, 0, 0] i := by
    intro i
    fin_cases i
    · change x 0 (usedAlloc.1 0) = 10
      rw [u.1, hx2]; rfl
    · change x 1 (usedAlloc.1 1) = 0
      rw [u.2.1, he]
    · change x 2 (usedAlloc.1 2) = 25
      rw [u.2.2.1, hx2]; rfl
    · change x 3 (usedAlloc.1 3) = 0
      rw [u.2.2.2.1, he]
    · change x 4 (usedAlloc.1 4) = 0
      rw [u.2.2.2.2, he]
  have hw : ∀ B : Allocation (Fin 5) (Fin 4), welfare x B.1 ≤ 35 := fun B => by
    have := (usedPackage_bounds B).1
    rw [welfare, Fin.sum_univ_five]
    linarith [hx1 0 (B.1 0), hx1 1 (B.1 1), hx1 2 (B.1 2), hx1 3 (B.1 3), hx1 4 (B.1 4)]
  have hwu : welfare x usedAlloc.1 = 35 := by
    simp only [welfare, hu, Fin.sum_univ_five]; simp; norm_num
  obtain ⟨hW, hE⟩ := maxWelfare_eq_of usedAlloc hwu hw
  have hoth : ∀ i, othersWelfare x i usedAlloc.1 = 35 - ![10, 0, 25, 0, 0] i := fun i => by
    have := welfare_eq x i usedAlloc.1
    rw [hwu, hu] at this
    linarith
  have hge : ∀ i, 35 - ![10, 0, 25, 0, 0] i ≤ maxWelfare (Function.update x i 0) := fun i =>
    hoth i ▸ othersWelfare_le x i usedAlloc
  have hle : ∀ i, maxWelfare (Function.update x i 0) ≤ 35 := fun i =>
    (maxWelfare_zero_le (hx0 i)).trans hW.le
  have hsum : ∀ (i : Fin 5) (B : Allocation (Fin 5) (Fin 4)), othersWelfare x i B.1 =
      x 0 (B.1 0) + x 1 (B.1 1) + x 2 (B.1 2) + x 3 (B.1 3) + x 4 (B.1 4) - x i (B.1 i) :=
    fun i B => by
      have := welfare_eq x i B.1
      rw [welfare, Fin.sum_univ_five] at this
      linarith
  have w0 : maxWelfare (Function.update x 0 0) = 25 := by
    refine le_antisymm (maxWelfare_le fun B => ?_) (le_trans (by simp; norm_num) (hge 0))
    have := (usedPackage_bounds B).2.1
    rw [welfare_update_zero, hsum]
    linarith [hx1 1 (B.1 1), hx1 2 (B.1 2), hx1 3 (B.1 3), hx1 4 (B.1 4)]
  -- without buyer 3 the package `a₂ b₂` goes to buyer 2
  have w2 : maxWelfare (Function.update x 2 0) = 30 := by
    refine le_antisymm (maxWelfare_le fun B => ?_) ?_
    · have := (usedPackage_bounds B).2.2.1
      rw [welfare_update_zero, hsum]
      linarith [hx1 0 (B.1 0), hx1 1 (B.1 1), hx1 3 (B.1 3), hx1 4 (B.1 4)]
    · let C : Allocation (Fin 5) (Fin 4) := ofAssign ![0, 1, 0, 1]
      have hC : C.1 0 = usedPackage 0 ∧ C.1 1 = usedPackage 1 ∧ C.1 3 = ∅ ∧ C.1 4 = ∅ := by
        decide
      have := othersWelfare_le x 2 C
      rw [hsum, hC.1, hC.2.1, hC.2.2.1, hC.2.2.2, hx2, hx2, he, he] at this
      have v0 : usedValue 0 = 10 := rfl
      have v1 : usedValue 1 = 20 := rfl
      rw [v0, v1] at this
      linarith
  have w1 : ∀ i, i = 1 ∨ i = 3 ∨ i = 4 → maxWelfare (Function.update x i 0) = 35 := by
    intro i hi
    refine le_antisymm (hle i) (le_trans (le_of_eq ?_) (hge i))
    rcases hi with rfl | rfl | rfl <;> simp
  have hSx : S x = usedAlloc := by
    refine (usedPackage_bounds (S x)).2.2.2 ?_
    have := equation_16_2 (hS x hX)
    rw [hW, welfare, Fin.sum_univ_five] at this
    linarith [hx1 0 ((S x).1 0), hx1 1 ((S x).1 1), hx1 2 ((S x).1 2), hx1 3 ((S x).1 3),
      hx1 4 ((S x).1 4)]
  have hpay : ∀ i, vcgPay S x i = ![0, 0, 20, 0, 0] i := fun i => by
    rw [equation_16_4 hS h0 hX, hSx, hoth]
    fin_cases i
    · change maxWelfare (Function.update x 0 0) - (35 - 10) = 0
      rw [w0]; norm_num
    · change maxWelfare (Function.update x 1 0) - (35 - 0) = 0
      rw [w1 1 (by simp)]; norm_num
    · change maxWelfare (Function.update x 2 0) - (35 - 25) = 20
      rw [w2]; norm_num
    · change maxWelfare (Function.update x 3 0) - (35 - 0) = 0
      rw [w1 3 (by simp)]; norm_num
    · change maxWelfare (Function.update x 4 0) - (35 - 0) = 0
      rw [w1 4 (by simp)]; norm_num
  refine ⟨hE, hW, hSx, hpay, ?_⟩
  simp [vcgRevenue, hpay, Fin.sum_univ_five]

/-- **Problem 16.2 a** (Krishna, p. 237): the efficient allocation gives `a₁ b₁` to buyer 1 and `a₂
b₂` to buyer 3, with welfare `35`. In the VCG mechanism buyer 3 pays `20`, and the other buyers,
buyer 1 included, pay `0`. The values are read with free disposal, as the model of §16.1 requires.
-/
theorem problem_16_2_a {S : AllocationRule (Fin 5) (Fin 4)}
    (hS : EfficientOn (fun _ => {z | IsPackageValue z}) S) :
    (∀ i, IsPackageValue (usedValues i)) ∧ IsEfficient usedValues usedAlloc ∧
      maxWelfare usedValues = 35 ∧ S usedValues = usedAlloc ∧
      (∀ i, vcgPay S usedValues i = ![0, 0, 20, 0, 0] i) ∧ vcgRevenue S usedValues = 20 := by
  have hc : ∀ i, 0 ≤ usedValue i := by intro i; fin_cases i <;> simp [usedValue]
  have hx : ∀ i, IsPackageValue (usedValues i) := fun i => by
    refine ⟨?_, fun S T hST => ?_⟩
    · fin_cases i <;> simp [usedValues, usedPackage]
    · by_cases h : usedPackage i ⊆ S
      · simp [usedValues, h, h.trans hST]
      · by_cases h' : usedPackage i ⊆ T <;> simp [usedValues, h, h', hc]
  exact ⟨hx, problem_16_2_general (fun i S => (hx i).nonneg S) (fun _ _ => le_rfl)
    (fun i => by simp [usedValues]) hx (fun _ => isPackageValue_zero) hS⟩

/-- **Problem 16.2 a** (Krishna, p. 237) with the values as printed, where every other package, also
a larger one, is worth `0`. These values violate the monotonicity assumed in §16.1, but the
allocation and the payments are the same. The allocation rule is efficient at every profile. -/
theorem problem_16_2_a_literal {S : AllocationRule (Fin 5) (Fin 4)}
    (hS : EfficientOn (fun _ => Set.univ) S) :
    (∀ i, ¬IsPackageValue (usedValuesLiteral i)) ∧ IsEfficient usedValuesLiteral usedAlloc ∧
      maxWelfare usedValuesLiteral = 35 ∧ S usedValuesLiteral = usedAlloc ∧
      (∀ i, vcgPay S usedValuesLiteral i = ![0, 0, 20, 0, 0] i) ∧
      vcgRevenue S usedValuesLiteral = 20 := by
  have hc : ∀ i, 0 < usedValue i := by intro i; fin_cases i <;> simp [usedValue]
  have hne : ∀ i, (Finset.univ : Finset (Fin 4)) ≠ usedPackage i := by decide
  refine ⟨fun i h => ?_, problem_16_2_general (fun i S => ?_) (fun i S => ?_)
    (fun i => by simp [usedValuesLiteral]) (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _) hS⟩
  · have := h.mono (usedPackage i) Finset.univ (Finset.subset_univ _)
    simp only [usedValuesLiteral, hne i, ↓reduceIte] at this
    exact absurd this (not_le.2 (hc i))
  · by_cases h : S = usedPackage i <;> simp [usedValuesLiteral, h, (hc i).le]
  · by_cases h : S = usedPackage i
    · simp [usedValuesLiteral, usedValues, h]
    · by_cases h' : usedPackage i ⊆ S <;> simp [usedValuesLiteral, usedValues, h, h', (hc i).le]

end Krishna.NonidenticalObjects

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The allocation problem

Krishna, *Auction Theory*, §16.5, pp. 233-235.

* `IsLPFeasible`, `IsIPFeasible`: the constraints (16.12) and (16.13) for real and for `0`-`1`
  variables; `objective` is (16.11).
* `equation_16_11`: the maximal value of the integer program is `W(x)`. The program allows unsold
  objects, whereas allocations give everything away. Monotone values reconcile the two.
* `claim_16_additive_alloc`: with additive values each object is allocated independently.
* `claim_16_identical_alloc`: with identical objects only the numbers of units matter.

That the allocation problem is NP-hard is a citation and is not formalised.
-/

namespace Krishna.NonidenticalObjects

variable {ι K : Type*} [Fintype ι] [Fintype K] [DecidableEq K]

/-- The constraints of the linear relaxation: nonnegative variables, (16.12), so that a buyer is
allocated at most one package, and (16.13), so that an object is allocated at most once. -/
structure IsLPFeasible (θ : ι → Finset K → ℝ) : Prop where
  nonneg : ∀ i S, 0 ≤ θ i S
  buyer : ∀ i, ∑ S, θ i S ≤ 1
  object : ∀ a : K, ∑ S with a ∈ S, ∑ i, θ i S ≤ 1

/-- The constraints of the integer program (Krishna, p. 234): `θⁱ(S) ∈ {0, 1}`, (16.12) and
(16.13). -/
def IsIPFeasible (θ : ι → Finset K → ℝ) : Prop :=
  IsLPFeasible θ ∧ ∀ i S, θ i S = 0 ∨ θ i S = 1

/-- **(16.11)** (Krishna, p. 234): the objective function `∑ᵢ ∑_S xⁱ(S) θⁱ(S)`. -/
def objective (x : ι → PackageValue K) (θ : ι → Finset K → ℝ) : ℝ := ∑ i, ∑ S, x i S * θ i S

/-- Two packages with a common object, for different buyers, have total weight at most one. -/
theorem pair_le_one {θ : ι → Finset K → ℝ} (h0 : ∀ i S, 0 ≤ θ i S)
    (hob : ∀ a : K, ∑ S with a ∈ S, ∑ i, θ i S ≤ 1) {i j : ι} (hij : i ≠ j) {S T : Finset K}
    {a : K} (hS : a ∈ S) (hT : a ∈ T) : θ i S + θ j T ≤ 1 := by
  classical
  refine le_trans ?_ (hob a)
  rw [← Finset.sum_product']
  have hne : (S, i) ≠ (T, j) := fun h => hij (Prod.ext_iff.1 h).2
  rw [← Finset.sum_pair (f := fun p : Finset K × ι => θ p.2 p.1) hne]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => h0 _ _
  intro p hp
  rcases Finset.mem_insert.1 hp with rfl | hp
  · simp [hS]
  · rw [Finset.mem_singleton.1 hp]; simp [hT]

/-- The variables that describe an allocation: `θⁱ(S) = 1` iff `S` is allocated to buyer `i`. -/
def allocVar (A : ι → Finset K) : ι → Finset K → ℝ := fun i S => if A i = S then 1 else 0

omit [Fintype ι] [Fintype K] in
/-- `θⁱ(S) = 1` means that the package `S` is allocated to buyer `i` (Krishna, p. 234). -/
theorem allocVar_eq_one (A : ι → Finset K) (i : ι) (S : Finset K) :
    allocVar A i S = 1 ↔ A i = S := by
  by_cases h : A i = S <;> simp [allocVar, h]

/-- An allocation satisfies the constraints of the integer program, and the objective function is
its welfare. -/
theorem allocVar_feasible (x : ι → PackageValue K) (A : Allocation ι K) :
    IsIPFeasible (allocVar A.1) ∧ objective x (allocVar A.1) = welfare x A.1 := by
  classical
  refine ⟨⟨⟨fun i S => ?_, fun i => ?_, fun a => ?_⟩, fun i S => ?_⟩, ?_⟩
  · by_cases h : A.1 i = S <;> simp [allocVar, h]
  · simp [allocVar]
  · rw [Finset.sum_comm]
    simp only [allocVar, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_alloc_iff]
    simp
  · by_cases h : A.1 i = S <;> simp [allocVar, h]
  · simp [objective, allocVar, welfare]

/-- **The allocation problem** (Krishna, (16.11)-(16.13), p. 234): the maximal value of the integer
program is `W(x)`. -/
theorem equation_16_11 [Nonempty ι] {x : ι → PackageValue K} (hx : ∀ i, IsPackageValue (x i)) :
    IsGreatest {w | ∃ θ, IsIPFeasible θ ∧ objective x θ = w} (maxWelfare x) := by
  classical
  constructor
  · obtain ⟨A, hA⟩ := exists_efficient x
    obtain ⟨h1, h2⟩ := allocVar_feasible x A
    exact ⟨_, h1, h2.trans (equation_16_2 hA).symm⟩
  · rintro w ⟨θ, ⟨hθ, h01⟩, rfl⟩
    -- the package with `θⁱ(S) = 1`, or `∅` if there is none
    let T : ι → Finset K := fun i => if h : ∃ S, θ i S = 1 then h.choose else ∅
    have hT1 : ∀ i S, θ i S = 1 → T i = S := by
      intro i S hS
      have h : ∃ S, θ i S = 1 := ⟨S, hS⟩
      have hTi : T i = h.choose := by simp only [T, h, ↓reduceDIte]
      rw [hTi]
      by_contra hne
      have h2 : θ i h.choose + θ i S ≤ ∑ R, θ i R := by
        rw [← Finset.sum_pair hne]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun R _ _ => hθ.nonneg i R
      have := hθ.buyer i
      rw [h.choose_spec, hS] at h2
      linarith
    have hmem : ∀ i a, a ∈ T i → θ i (T i) = 1 := by
      intro i a ha
      by_cases h : ∃ S, θ i S = 1
      · obtain ⟨S, hS⟩ := h
        rw [hT1 i S hS]; exact hS
      · simp [T, h] at ha
    have hdisj : ∀ i j, i ≠ j → Disjoint (T i) (T j) := by
      intro i j hij
      refine Finset.disjoint_left.2 fun a hi hj => ?_
      have := pair_le_one hθ.nonneg hθ.object hij hi hj
      rw [hmem i a hi, hmem j a hj] at this
      norm_num at this
    refine le_trans (le_of_eq ?_) (sum_le_maxWelfare hx hdisj)
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : ∃ S, θ i S = 1
    · obtain ⟨S, hS⟩ := h
      rw [hT1 i S hS, Finset.sum_eq_single S]
      · rw [hS, mul_one]
      · intro R _ hR
        rcases h01 i R with h0 | h1
        · rw [h0, mul_zero]
        · exact absurd ((hT1 i R h1).symm.trans (hT1 i S hS)) hR
      · simp
    · have hTi : T i = ∅ := by simp only [T, h, ↓reduceDIte]
      rw [hTi, (hx i).empty]
      refine Finset.sum_eq_zero fun S _ => ?_
      rcases h01 i S with h0 | h1
      · rw [h0, mul_zero]
      · exact absurd ⟨S, h1⟩ h

omit [DecidableEq K] in
/-- **Claim** (Krishna, pp. 233-234): a value vector has `2 ^ |K|` components, and the integer
program has `N * 2 ^ |K|` variables. -/
theorem claim_16_size :
    Fintype.card (Finset K) = 2 ^ Fintype.card K ∧
      Fintype.card (ι × Finset K) = Fintype.card ι * 2 ^ Fintype.card K := by
  simp [Fintype.card_prod]

/-! ### Two simple cases -/

/-- With additive values, welfare is the sum over the objects of the value to the buyer who
receives the object. -/
theorem welfare_additive {x : ι → PackageValue K} (hx : ∀ i, IsAdditive (x i))
    (A : Allocation ι K) : welfare x A.1 = ∑ a, x (owner A a) {a} := by
  classical
  rw [welfare, ← Finset.sum_fiberwise Finset.univ (owner A)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hx i]
  have : A.1 i = Finset.univ.filter fun a => owner A a = i := by
    ext a; simp [mem_alloc_iff]
  rw [this]
  exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2]

/-- **Claim** (Krishna, p. 235): with additive values the objects are allocated independently: an
allocation is efficient iff every object goes to a buyer with the highest value for it. The maximal
welfare is the sum of the highest values. -/
theorem claim_16_additive_alloc {x : ι → PackageValue K} (hx : ∀ i, IsAdditive (x i))
    (A : Allocation ι K) :
    (IsEfficient x A ↔ ∀ a i, x i {a} ≤ x (owner A a) {a}) ∧
      (IsEfficient x A → maxWelfare x = ∑ a, ⨆ i, x i {a}) := by
  classical
  have key : IsEfficient x A ↔ ∀ a i, x i {a} ≤ x (owner A a) {a} := by
    constructor
    · intro h a i
      let B : Allocation ι K := ofAssign (Function.update (owner A) a i)
      have hB : ∀ c, owner B c = Function.update (owner A) a i c := fun c =>
        (mem_alloc_iff B _ c).1 (by simp [B])
      have h1 := h B
      rw [welfare_additive hx, welfare_additive hx,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h1
      have h2 : ∑ c ∈ Finset.univ.erase a, x (owner B c) {c} =
          ∑ c ∈ Finset.univ.erase a, x (owner A c) {c} :=
        Finset.sum_congr rfl fun c hc => by
          rw [hB, Function.update_of_ne (Finset.ne_of_mem_erase hc)]
      rw [h2, hB, Function.update_self] at h1
      linarith
    · intro h B
      rw [welfare_additive hx, welfare_additive hx]
      exact Finset.sum_le_sum fun a _ => h a _
  refine ⟨key, fun h => ?_⟩
  rw [equation_16_2 h, welfare_additive hx]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : Nonempty ι := ⟨owner A a⟩
  exact le_antisymm (le_ciSup (f := fun i => x i {a}) (Set.finite_range _).bddAbove (owner A a))
    (ciSup_le fun i => key.1 h a i)

/-- **Claim** (Krishna, p. 235): if the objects are identical, so that buyer `i` values `k` units at
`f i k`, then finding an efficient allocation reduces to choosing the numbers `kᵢ` of units with
`∑ kᵢ = |K|`. -/
theorem claim_16_identical_alloc [Nonempty ι] (f : ι → ℕ → ℝ) :
    IsGreatest {w | ∃ k : ι → ℕ, ∑ i, k i = Fintype.card K ∧ ∑ i, f i (k i) = w}
      (maxWelfare fun i (S : Finset K) => f i S.card) := by
  classical
  constructor
  · obtain ⟨A, hA⟩ := exists_efficient fun i (S : Finset K) => f i S.card
    refine ⟨fun i => (A.1 i).card, ?_, (equation_16_2 hA).symm⟩
    rw [← Finset.card_biUnion fun i _ j _ hij => A.2.disj i j hij, A.2.cover, Finset.card_univ]
  · rintro w ⟨k, hk, rfl⟩
    have hcard : Fintype.card K = Fintype.card (Σ i, Fin (k i)) := by simp [hk]
    let e : K ≃ Σ i, Fin (k i) := Fintype.equivOfCardEq hcard
    have hA : ∀ i, ((ofAssign fun a => (e a).1 : Allocation ι K).1 i).card = k i := by
      intro i
      have h1 : ((ofAssign fun a => (e a).1 : Allocation ι K).1 i).map e.toEmbedding =
          Finset.univ.map ⟨Sigma.mk i, sigma_mk_injective⟩ := by
        ext ⟨j, m⟩
        simp only [mem_ofAssign, Finset.mem_map, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk, Sigma.mk.injEq]
        constructor
        · rintro ⟨a, h1, h2⟩
          have hij : j = i := by
            have h3 : (e a).1 = j := congrArg Sigma.fst h2
            exact h3.symm.trans h1
          subst hij; exact ⟨m, rfl, HEq.rfl⟩
        · rintro ⟨m', h, -⟩
          exact ⟨e.symm ⟨j, m⟩, by simp [h], e.apply_symm_apply _⟩
      have := congrArg Finset.card h1
      simpa using this
    have := welfare_le_max (fun i (S : Finset K) => f i S.card)
      (ofAssign fun a => (e a).1 : Allocation ι K)
    simpa only [welfare, hA] using this

end Krishna.NonidenticalObjects

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Linearly ordered objects and the linear programming relaxation

Krishna, *Auction Theory*, §16.5, p. 235. The objects are `a₁, …, aₙ`, here `Fin n`; they are
complements, and the values are strictly superadditive only among adjacent objects
(`IsAdjacentOnly`). The book claims that the integer program can then be solved as a linear program.

* `claim_16_linear_order`: the maximal value of the linear relaxation is `W(x)`, and it is attained
  by a `0`-`1` solution. The constraint (16.12) is not needed for this.
* `claim_16_linear_order_unique`: if the linear program has only one solution, it is a `0`-`1`
  solution.
* `claim_16_linear_order_printed_false`: the solution need not "automatically" satisfy
  `θⁱ(S) ∈ {0, 1}`. If there are ties, even an extreme point of the feasible set can be a fractional
  solution of the linear program.
* `claim_16_relaxation_gap`: without the assumption of adjacency the relaxation can fail for
  complements.

The proof prices the objects: with `V(k)` the maximal welfare from the first `k` objects, the prices
`V(k) - V(k - 1)` support `W(x)`, because superadditivity allows adding a block of adjacent objects
to what a buyer already has.
-/

namespace Krishna.NonidenticalObjects

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- Krishna, p. 235: the values are strictly superadditive only among adjacent objects. If no object
of `S` equals or is adjacent to an object of `T`, then `x(S ∪ T) = x(S) + x(T)`; for example
`x(a₁a₂a₄) = x(a₁a₂) + x(a₄)`. -/
def IsAdjacentOnly (x : PackageValue (Fin n)) : Prop :=
  ∀ S T : Finset (Fin n), (∀ s ∈ S, ∀ t ∈ T, s.val + 1 < t.val ∨ t.val + 1 < s.val) →
    x (S ∪ T) = x S + x T

/-- The objects with numbers in `[l, r)`. -/
def block (n l r : ℕ) : Finset (Fin n) := Finset.univ.filter fun a => l ≤ a.val ∧ a.val < r

/-- Membership in a block. -/
theorem mem_block {l r : ℕ} {a : Fin n} : a ∈ block n l r ↔ l ≤ a.val ∧ a.val < r := by
  simp [block]

/-- The values when only the first `k` objects are available. -/
def truncValue (x : ι → PackageValue (Fin n)) (k : ℕ) : ι → PackageValue (Fin n) :=
  fun i S => x i (S.filter fun a => a.val < k)

/-- The maximal welfare from the first `k` objects. -/
noncomputable def prefixWelfare (x : ι → PackageValue (Fin n)) (k : ℕ) : ℝ :=
  maxWelfare (truncValue x k)

/-- Giving a block of objects after the first `l` to any buyer is one way to allocate the first `r`
objects. -/
theorem prefixWelfare_add_le [Nonempty ι] {x : ι → PackageValue (Fin n)}
    (hx : ∀ i, IsSuperadditive (x i)) (i : ι) {l r : ℕ} (hlr : l ≤ r) :
    prefixWelfare x l + x i (block n l r) ≤ prefixWelfare x r := by
  classical
  obtain ⟨A, hA⟩ := exists_efficient (truncValue x l)
  let B : Allocation ι (Fin n) := ofAssign fun a => if l ≤ a.val then i else owner A a
  have hBm : ∀ (a : Fin n) (j : ι), a ∈ B.1 j ↔ (if l ≤ a.val then i else owner A a) = j :=
    fun a j => mem_ofAssign _ j a
  have h1 : ∀ j, x j ((A.1 j).filter fun a => a.val < l) +
      (if j = i then x i (block n l r) else 0) ≤ x j ((B.1 j).filter fun a => a.val < r) := by
    intro j
    by_cases hj : j = i
    · subst hj
      have he : (B.1 j).filter (fun a => a.val < r) =
          (A.1 j).filter (fun a => a.val < l) ∪ block n l r := by
        ext a
        simp only [Finset.mem_filter, hBm, Finset.mem_union, mem_block, mem_alloc_iff A]
        by_cases hl : l ≤ a.val
        · simp [hl]
        · simp only [hl, ↓reduceIte, false_and, or_false]
          constructor
          · rintro ⟨h, _⟩; exact ⟨h, by omega⟩
          · rintro ⟨h, _⟩; exact ⟨h, by omega⟩
      rw [he]
      simp only [↓reduceIte]
      refine hx j _ _ (Finset.disjoint_left.2 fun a h h' => ?_)
      have := (Finset.mem_filter.1 h).2
      have := (mem_block.1 h').1
      omega
    · have he : (B.1 j).filter (fun a => a.val < r) = (A.1 j).filter fun a => a.val < l := by
        ext a
        simp only [Finset.mem_filter, hBm, mem_alloc_iff A]
        by_cases hl : l ≤ a.val
        · simp only [hl, ↓reduceIte]
          constructor
          · rintro ⟨h, _⟩; exact absurd h.symm hj
          · rintro ⟨_, h⟩; omega
        · simp only [hl, ↓reduceIte]
          constructor
          · rintro ⟨h, _⟩; exact ⟨h, by omega⟩
          · rintro ⟨h, _⟩; exact ⟨h, by omega⟩
      rw [he]; simp [hj]
  have h2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 j
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i] at h2
  simp only [Finset.mem_univ, ↓reduceIte] at h2
  rw [prefixWelfare, equation_16_2 hA]
  exact h2.trans (welfare_le_max (truncValue x r) B)

/-- The price of an object: the increase in the maximal welfare when it is added to its
predecessors. -/
noncomputable def objectPrice (x : ι → PackageValue (Fin n)) (a : Fin n) : ℝ :=
  prefixWelfare x (a.val + 1) - prefixWelfare x a.val

/-- The prices of the objects in a block add up to the increase in the maximal welfare. -/
theorem sum_objectPrice (x : ι → PackageValue (Fin n)) {l r : ℕ} (hlr : l ≤ r) (hr : r ≤ n) :
    ∑ a ∈ block n l r, objectPrice x a = prefixWelfare x r - prefixWelfare x l := by
  induction r, hlr using Nat.le_induction with
  | base =>
    have : block n l l = ∅ := Finset.eq_empty_of_forall_notMem fun a h => by
      have := mem_block.1 h
      omega
    simp [this]
  | succ r hlr ih =>
    have h1 : block n l (r + 1) = insert ⟨r, by omega⟩ (block n l r) := by
      ext a
      simp only [mem_block, Finset.mem_insert, Fin.ext_iff]
      omega
    have h2 : (⟨r, by omega⟩ : Fin n) ∉ block n l r := by simp [mem_block]
    rw [h1, Finset.sum_insert h2, ih (by omega), objectPrice]
    ring

/-- No package is worth more to any buyer than the sum of the prices of its objects. -/
theorem value_le_prices [Nonempty ι] {x : ι → PackageValue (Fin n)} (h0 : ∀ i, x i ∅ = 0)
    (hs : ∀ i, IsSuperadditive (x i)) (ha : ∀ i, IsAdjacentOnly (x i)) (i : ι) (r : ℕ) :
    r ≤ n → ∀ S : Finset (Fin n), (∀ a ∈ S, a.val < r) → x i S ≤ ∑ a ∈ S, objectPrice x a := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr S hS
    rcases r with _ | r
    · have : S = ∅ := Finset.eq_empty_of_forall_notMem fun a h => absurd (hS a h) (by omega)
      simp [this, h0]
    · by_cases hrS : (⟨r, by omega⟩ : Fin n) ∈ S
      · -- the last maximal run of adjacent objects in `S` is `[l, r]`
        have hex : ∃ l, block n l (r + 1) ⊆ S := ⟨r, fun a h => by
          have := mem_block.1 h
          have : a = ⟨r, by omega⟩ := Fin.ext (by simp only; omega)
          rwa [this]⟩
        classical
        set l := Nat.find hex with hl
        have hlS : block n l (r + 1) ⊆ S := Nat.find_spec hex
        have hlr : l ≤ r := Nat.find_min' hex (fun a h => by
          have := mem_block.1 h
          have : a = ⟨r, by omega⟩ := Fin.ext (by simp only; omega)
          rwa [this])
        have hgap : ∀ a ∈ S, a.val < l → a.val + 1 < l := by
          intro a haS hal
          by_contra hcon
          have hal' : a.val + 1 = l := by omega
          refine Nat.find_min hex (m := a.val) (by omega) fun b hb => ?_
          have hb' := mem_block.1 hb
          rcases Nat.eq_or_lt_of_le hb'.1 with h | h
          · rwa [← Fin.ext h]
          · exact hlS (mem_block.2 ⟨by omega, hb'.2⟩)
        have hsplit : S = (S.filter fun a => a.val < l) ∪ block n l (r + 1) := by
          ext a
          simp only [Finset.mem_union, Finset.mem_filter, mem_block]
          constructor
          · intro h
            by_cases hal : a.val < l
            · exact Or.inl ⟨h, hal⟩
            · exact Or.inr ⟨by omega, hS a h⟩
          · rintro (h | h)
            · exact h.1
            · exact hlS (mem_block.2 h)
        have hdis : Disjoint (S.filter fun a => a.val < l) (block n l (r + 1)) :=
          Finset.disjoint_left.2 fun a h h' => by
            have := (Finset.mem_filter.1 h).2
            have := (mem_block.1 h').1
            omega
        have hval : x i S = x i (S.filter fun a => a.val < l) + x i (block n l (r + 1)) := by
          conv_lhs => rw [hsplit]
          refine ha i _ _ fun s hs t ht => Or.inl ?_
          have h1 := hgap s (Finset.mem_filter.1 hs).1 (Finset.mem_filter.1 hs).2
          have h2 := (mem_block.1 ht).1
          omega
        have h1 := ih l (by omega) (by omega) (S.filter fun a => a.val < l)
          fun a h => (Finset.mem_filter.1 h).2
        have h2 := prefixWelfare_add_le hs i (l := l) (r := r + 1) (by omega)
        have h3 := sum_objectPrice x (l := l) (r := r + 1) (by omega) hr
        rw [hval]
        conv_rhs => rw [hsplit, Finset.sum_union hdis]
        linarith
      · refine ih r (by omega) (by omega) S fun a h => ?_
        have h1 := hS a h
        rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h2 | h2
        · exact h2
        · exact absurd (by rwa [← (Fin.ext h2 : a = ⟨r, by omega⟩)]) hrS

/-- The bound behind the claim on p. 235: for complements that are strictly superadditive only among
adjacent objects, nonnegative variables that satisfy (16.13) give at most `W(x)`. The constraint
(16.12) is not used. -/
theorem objective_le_maxWelfare [Nonempty ι] {x : ι → PackageValue (Fin n)}
    (hx : ∀ i, IsPackageValue (x i)) (hs : ∀ i, IsSuperadditive (x i))
    (ha : ∀ i, IsAdjacentOnly (x i)) {θ : ι → Finset (Fin n) → ℝ} (h0 : ∀ i S, 0 ≤ θ i S)
    (hob : ∀ a : Fin n, ∑ S with a ∈ S, ∑ i, θ i S ≤ 1) : objective x θ ≤ maxWelfare x := by
  classical
  have hp : ∀ a, 0 ≤ objectPrice x a := fun a => by
    have h := prefixWelfare_add_le hs (Classical.arbitrary ι) (l := a.val) (r := a.val + 1)
      (by omega)
    have := (hx (Classical.arbitrary ι)).nonneg (block n a.val (a.val + 1))
    rw [objectPrice]; linarith
  have h1 : objective x θ ≤ ∑ i, ∑ S, (∑ a ∈ S, objectPrice x a) * θ i S :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun S _ =>
      mul_le_mul_of_nonneg_right
        (value_le_prices (fun i => (hx i).empty) hs ha i n le_rfl S fun a _ => a.2) (h0 i S)
  have h2 : ∑ i, ∑ S, (∑ a ∈ S, objectPrice x a) * θ i S =
      ∑ a, objectPrice x a * ∑ S with a ∈ S, ∑ i, θ i S := by
    simp only [Finset.sum_mul, Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_comm, ← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun a haS => ?_
      simp only [haS, ↓reduceIte, Finset.mul_sum]
    · intro a _ haS
      simp [haS]
  have h3 : ∑ a, objectPrice x a = maxWelfare x := by
    have hb : block n 0 n = Finset.univ := by ext a; simp [mem_block]
    have h4 := sum_objectPrice x (Nat.zero_le n) le_rfl
    have h5 : prefixWelfare x 0 = 0 := by
      have h6 : truncValue x 0 = fun _ _ => 0 := by
        funext i S; simp [truncValue, (hx i).empty]
      obtain ⟨A, hA⟩ := exists_efficient (truncValue x 0)
      rw [prefixWelfare, equation_16_2 hA, h6]
      simp [welfare]
    have h7 : truncValue x n = x := by
      funext i S; simp [truncValue]
    rw [hb, h5, prefixWelfare, h7, sub_zero] at h4
    exact h4
  rw [h2] at h1
  refine h1.trans ?_
  rw [← h3]
  exact Finset.sum_le_sum fun a _ =>
    (mul_le_mul_of_nonneg_left (hob a) (hp a)).trans_eq (mul_one _)

/-- **Claim, corrected** (Krishna, p. 235): suppose that the objects can be linearly ordered, that
they are complements, and that the values are strictly superadditive only among adjacent objects.
Then the linear program obtained from (16.11)-(16.13) by dropping `θⁱ(S) ∈ {0, 1}` has the same
maximal value as the integer program, `W(x)`, and it has a solution with all `θⁱ(S) ∈ {0, 1}`, the
one that describes an efficient allocation. -/
theorem claim_16_linear_order [Nonempty ι] {x : ι → PackageValue (Fin n)}
    (hx : ∀ i, IsPackageValue (x i)) (hc : ∀ i, IsComplements (x i))
    (ha : ∀ i, IsAdjacentOnly (x i)) :
    IsGreatest {w | ∃ θ, IsLPFeasible θ ∧ objective x θ = w} (maxWelfare x) ∧
      ∃ θ, IsIPFeasible θ ∧ objective x θ = maxWelfare x := by
  obtain ⟨θ, h1, h2⟩ := (equation_16_11 hx).1
  refine ⟨⟨⟨θ, h1.1, h2⟩, ?_⟩, ⟨θ, h1, h2⟩⟩
  rintro w ⟨θ', hθ', rfl⟩
  exact objective_le_maxWelfare hx (fun i => claim_16_superadditive (hx i).empty (hc i)) ha
    hθ'.nonneg hθ'.object

/-- **Claim, corrected** (Krishna, p. 235): under the same assumptions, if the linear program has
only one solution, then this solution satisfies `θⁱ(S) ∈ {0, 1}`. -/
theorem claim_16_linear_order_unique [Nonempty ι] {x : ι → PackageValue (Fin n)}
    (hx : ∀ i, IsPackageValue (x i)) (hc : ∀ i, IsComplements (x i))
    (ha : ∀ i, IsAdjacentOnly (x i)) {θ : ι → Finset (Fin n) → ℝ}
    (hopt : ∀ θ', IsLPFeasible θ' → objective x θ' ≤ objective x θ)
    (huniq : ∀ θ', IsLPFeasible θ' → objective x θ' = objective x θ → θ' = θ)
    (hθ : IsLPFeasible θ) : ∀ i S, θ i S = 0 ∨ θ i S = 1 := by
  obtain ⟨hg, θ', h1, h2⟩ := claim_16_linear_order hx hc ha
  have h3 := huniq θ' h1.1 (le_antisymm (hopt θ' h1.1) (h2 ▸ hg.2 ⟨θ, hθ, rfl⟩))
  exact h3 ▸ h1.2

/-! ### An instance -/

/-- The objects of `S` whose successor also belongs to `S`. -/
def adjacentPairs (S : Finset (Fin n)) : Finset (Fin n) :=
  S.filter fun a => ∃ b ∈ S, b.val = a.val + 1

/-- One unit of value for each object and one for each pair of adjacent objects. -/
def adjacentValue (n : ℕ) : PackageValue (Fin n) := fun S => S.card + (adjacentPairs S).card

/-- The hypotheses of `claim_16_linear_order` can be met with strict complementarity between
adjacent objects: `adjacentValue n` is monotone, the objects are complements, and the values are
strictly superadditive only among adjacent objects. -/
theorem adjacentValue_spec (n : ℕ) :
    IsPackageValue (adjacentValue n) ∧ IsComplements (adjacentValue n) ∧
      IsAdjacentOnly (adjacentValue n) ∧
      ∀ a b : Fin n, b.val = a.val + 1 →
        adjacentValue n {a} + adjacentValue n {b} < adjacentValue n {a, b} := by
  have hmono : ∀ S T : Finset (Fin n), S ⊆ T → adjacentPairs S ⊆ adjacentPairs T := by
    intro S T hST a ha
    obtain ⟨h1, b, hb, h2⟩ := Finset.mem_filter.1 ha
    exact Finset.mem_filter.2 ⟨hST h1, b, hST hb, h2⟩
  refine ⟨⟨by simp [adjacentValue, adjacentPairs], fun S T hST => ?_⟩, ?_, fun S T hST => ?_, ?_⟩
  · unfold adjacentValue
    exact_mod_cast add_le_add (Finset.card_le_card hST) (Finset.card_le_card (hmono S T hST))
  · rw [equation_16_9]
    intro S T
    have h1 := Finset.card_union_add_card_inter S T
    have h2 := Finset.card_union_add_card_inter (adjacentPairs S) (adjacentPairs T)
    have h3 : (adjacentPairs S ∪ adjacentPairs T).card ≤ (adjacentPairs (S ∪ T)).card :=
      Finset.card_le_card (Finset.union_subset (hmono _ _ Finset.subset_union_left)
        (hmono _ _ Finset.subset_union_right))
    have h4 : (adjacentPairs S ∩ adjacentPairs T).card ≤ (adjacentPairs (S ∩ T)).card := by
      refine Finset.card_le_card fun a ha => ?_
      obtain ⟨hS, hT⟩ := Finset.mem_inter.1 ha
      obtain ⟨h1, b, hb, h2⟩ := Finset.mem_filter.1 hS
      obtain ⟨h1', b', hb', h2'⟩ := Finset.mem_filter.1 hT
      have : b = b' := Fin.ext (h2.trans h2'.symm)
      subst this
      exact Finset.mem_filter.2 ⟨Finset.mem_inter.2 ⟨h1, h1'⟩, b, Finset.mem_inter.2 ⟨hb, hb'⟩, h2⟩
    unfold adjacentValue
    have : S.card + (adjacentPairs S).card + (T.card + (adjacentPairs T).card) ≤
        (S ∪ T).card + (adjacentPairs (S ∪ T)).card +
          ((S ∩ T).card + (adjacentPairs (S ∩ T)).card) := by omega
    exact_mod_cast this
  · have h1 : Disjoint S T := Finset.disjoint_left.2 fun a h h' => by
      have := hST a h a h'
      omega
    have h2 : adjacentPairs (S ∪ T) = adjacentPairs S ∪ adjacentPairs T := by
      refine Finset.Subset.antisymm (fun a ha => ?_)
        (Finset.union_subset (hmono _ _ Finset.subset_union_left)
          (hmono _ _ Finset.subset_union_right))
      obtain ⟨h1, b, hb, h2⟩ := Finset.mem_filter.1 ha
      rcases Finset.mem_union.1 h1 with h1 | h1 <;> rcases Finset.mem_union.1 hb with hb | hb
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h1, b, hb, h2⟩)
      · have := hST a h1 b hb; omega
      · have := hST b hb a h1; omega
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h1, b, hb, h2⟩)
    have h3 : Disjoint (adjacentPairs S) (adjacentPairs T) :=
      Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) h1)
    unfold adjacentValue
    rw [h2, Finset.card_union_of_disjoint h1, Finset.card_union_of_disjoint h3]
    push_cast
    ring
  · intro a b hab
    have hne : a ≠ b := fun h => by rw [h] at hab; omega
    have h1 : ∀ c : Fin n, adjacentPairs {c} = ∅ := fun c => by
      refine Finset.filter_eq_empty_iff.2 fun d hd => ?_
      rintro ⟨e, he, h⟩
      rw [Finset.mem_singleton.1 hd, Finset.mem_singleton.1 he] at h
      omega
    have h2 : 0 < (adjacentPairs {a, b}).card :=
      Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨by simp, b, by simp, hab⟩⟩
    unfold adjacentValue
    rw [h1, h1, Finset.card_pair hne]
    have : (0 : ℝ) < (adjacentPairs {a, b}).card := by exact_mod_cast h2
    simp only [Finset.card_singleton, Finset.card_empty]
    push_cast
    linarith

/-! ### Fractional solutions -/

/-- Three packages of two objects each, any two of which share an object. -/
def cyclePackage : Fin 3 → Finset (Fin 3) := ![{0, 1}, {1, 2}, {0, 2}]

/-- Buyer `i` gets half of the package `cyclePackage i`. -/
noncomputable def cycleVar : Fin 3 → Finset (Fin 3) → ℝ := fun i S =>
  if cyclePackage i = S then 1 / 2 else 0

/-- `cycleVar` satisfies the constraints of the linear program. -/
theorem cycleVar_feasible : IsLPFeasible cycleVar := by
  refine ⟨fun i S => ?_, fun i => ?_, fun a => ?_⟩
  · unfold cycleVar; split_ifs <;> norm_num
  · simp only [cycleVar, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; norm_num
  · rw [Finset.sum_comm]
    simp only [cycleVar, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.sum_univ_three]
    fin_cases a <;> simp [cyclePackage] <;> norm_num

/-- The value of `cycleVar`. -/
theorem objective_cycleVar (x : Fin 3 → PackageValue (Fin 3)) :
    objective x cycleVar =
      (x 0 (cyclePackage 0) + x 1 (cyclePackage 1) + x 2 (cyclePackage 2)) / 2 := by
  simp only [objective, cycleVar, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Fin.sum_univ_three]
  ring

/-- **The claim on p. 235 is false as printed** (Krishna): the solution of the linear program need
not satisfy `θⁱ(S) ∈ {0, 1}`. With three objects and three buyers who value every object at `1`, all
the assumptions hold, and `cycleVar` is a solution of the linear program with values `1/2`. It is
even an extreme point of the feasible set. -/
theorem claim_16_linear_order_printed_false :
    ∃ x : Fin 3 → PackageValue (Fin 3), (∀ i, IsPackageValue (x i)) ∧
      (∀ i, IsComplements (x i)) ∧ (∀ i, IsAdjacentOnly (x i)) ∧
      ∃ θ : Fin 3 → Finset (Fin 3) → ℝ, IsLPFeasible θ ∧
        (∀ θ', IsLPFeasible θ' → objective x θ' ≤ objective x θ) ∧
        θ ∈ Set.extremePoints ℝ {θ' | IsLPFeasible θ'} ∧ θ 0 {0, 1} = 1 / 2 := by
  let x : Fin 3 → PackageValue (Fin 3) := fun _ S => S.card
  have hadd : ∀ i, IsAdditive (x i) := fun i S => by simp [x]
  have hx : ∀ i, IsPackageValue (x i) := fun i =>
    ⟨by simp [x], fun S T hST => by simpa [x] using Finset.card_le_card hST⟩
  have hc : ∀ i, IsComplements (x i) := fun i => ((claim_16_additive _).1 (hadd i)).2.2
  have ha : ∀ i, IsAdjacentOnly (x i) := fun i S T hST => by
    have : Disjoint S T := Finset.disjoint_left.2 fun a h h' => by
      have := hST a h a h'
      omega
    simp [x, Finset.card_union_of_disjoint this]
  have hW : maxWelfare x = 3 := by
    obtain ⟨A, hA⟩ := exists_efficient x
    rw [equation_16_2 hA, welfare_additive hadd]
    simp [x]
  have hobj : objective x cycleVar = 3 := by
    rw [objective_cycleVar]
    have h2 : ∀ i, (cyclePackage i).card = 2 := by decide
    simp only [x, h2]
    norm_num
  refine ⟨x, hx, hc, ha, cycleVar, cycleVar_feasible, fun θ' h => ?_, ?_, ?_⟩
  · rw [hobj, ← hW]
    exact (claim_16_linear_order hx hc ha).1.2 ⟨θ', h, rfl⟩
  · refine mem_extremePoints.2 ⟨cycleVar_feasible, fun θ₁ h₁ θ₂ h₂ hseg => ?_⟩
    obtain ⟨a, b, hapos, hbpos, hab, he⟩ := hseg
    have hev : ∀ i S, a * θ₁ i S + b * θ₂ i S = cycleVar i S := fun i S => by
      rw [← he]; simp
    have hhalf : ∀ i, cycleVar i (cyclePackage i) = 1 / 2 := fun i => by simp [cycleVar]
    -- the weights on the three packages are determined by the three binding constraints
    have hpair : ∀ i j (c : Fin 3), i ≠ j → c ∈ cyclePackage i → c ∈ cyclePackage j →
        θ₁ i (cyclePackage i) + θ₁ j (cyclePackage j) = 1 ∧
          θ₂ i (cyclePackage i) + θ₂ j (cyclePackage j) = 1 := by
      intro i j c hij hi hj
      have k1 := pair_le_one h₁.nonneg h₁.object hij hi hj
      have k2 := pair_le_one h₂.nonneg h₂.object hij hi hj
      have e1 := hev i (cyclePackage i)
      have e2 := hev j (cyclePackage j)
      rw [hhalf] at e1 e2
      have k3 := mul_le_mul_of_nonneg_left k1 hapos.le
      have k4 := mul_le_mul_of_nonneg_left k2 hbpos.le
      constructor
      · refine le_antisymm k1 (le_of_mul_le_mul_left ?_ hapos)
        linarith
      · refine le_antisymm k2 (le_of_mul_le_mul_left ?_ hbpos)
        linarith
    have p1 := hpair 0 1 1 (by decide) (by decide) (by decide)
    have p2 := hpair 1 2 2 (by decide) (by decide) (by decide)
    have p3 := hpair 0 2 0 (by decide) (by decide) (by decide)
    have hon : ∀ i, θ₁ i (cyclePackage i) = 1 / 2 ∧ θ₂ i (cyclePackage i) = 1 / 2 := by
      refine Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
      · exact ⟨by linarith [p1.1, p2.1, p3.1], by linarith [p1.2, p2.2, p3.2]⟩
      · change θ₁ 1 (cyclePackage 1) = 1 / 2 ∧ θ₂ 1 (cyclePackage 1) = 1 / 2
        exact ⟨by linarith [p1.1, p2.1, p3.1], by linarith [p1.2, p2.2, p3.2]⟩
      · change θ₁ 2 (cyclePackage 2) = 1 / 2 ∧ θ₂ 2 (cyclePackage 2) = 1 / 2
        exact ⟨by linarith [p1.1, p2.1, p3.1], by linarith [p1.2, p2.2, p3.2]⟩
    have hall : ∀ i S, θ₁ i S = cycleVar i S ∧ θ₂ i S = cycleVar i S := by
      intro i S
      by_cases hS : cyclePackage i = S
      · subst hS; rw [hhalf]; exact hon i
      · have h0 : cycleVar i S = 0 := by simp [cycleVar, hS]
        have e := hev i S
        rw [h0] at e ⊢
        have g1 := mul_nonneg hapos.le (h₁.nonneg i S)
        have g2 := mul_nonneg hbpos.le (h₂.nonneg i S)
        exact ⟨(mul_eq_zero.1 (by linarith : a * θ₁ i S = 0)).resolve_left hapos.ne',
          (mul_eq_zero.1 (by linarith : b * θ₂ i S = 0)).resolve_left hbpos.ne'⟩
    exact ⟨funext fun i => funext fun S => (hall i S).1,
      funext fun i => funext fun S => (hall i S).2⟩
  · exact (by simp [cycleVar, cyclePackage] : cycleVar 0 {0, 1} = 1 / 2)

/-- The relaxation is not exact for complements in general (Krishna, pp. 234-235): three buyers,
each with value `2` for one of three packages of two objects that pairwise share an object. The
maximal welfare is `2`, but the linear program has the value `3`. Here the first and the third
object are complements without being adjacent. -/
theorem claim_16_relaxation_gap :
    ∃ x : Fin 3 → PackageValue (Fin 3), (∀ i, IsPackageValue (x i)) ∧
      (∀ i, IsComplements (x i)) ∧ maxWelfare x = 2 ∧
      ∃ θ, IsLPFeasible θ ∧ objective x θ = 3 := by
  let x : Fin 3 → PackageValue (Fin 3) := fun i S => if cyclePackage i ⊆ S then 2 else 0
  have hne : ∀ i, ¬cyclePackage i ⊆ ∅ := by decide
  have hx : ∀ i, IsPackageValue (x i) := fun i => by
    refine ⟨by simp only [x, hne i, ↓reduceIte], fun S T hST => ?_⟩
    by_cases h : cyclePackage i ⊆ S
    · simp [x, h, h.trans hST]
    · by_cases h' : cyclePackage i ⊆ T <;> simp [x, h, h']
  have hc : ∀ i, IsComplements (x i) := fun i => by
    rw [equation_16_9]
    intro S T
    by_cases hS : cyclePackage i ⊆ S
    · have h1 : cyclePackage i ⊆ S ∪ T := hS.trans Finset.subset_union_left
      by_cases hT : cyclePackage i ⊆ T
      · simp [x, hS, hT, h1, Finset.subset_inter hS hT]
      · by_cases h2 : cyclePackage i ⊆ S ∩ T <;> simp [x, hS, hT, h1, h2]
    · by_cases hT : cyclePackage i ⊆ T
      · have h1 : cyclePackage i ⊆ S ∪ T := hT.trans Finset.subset_union_right
        by_cases h2 : cyclePackage i ⊆ S ∩ T <;> simp [x, hS, hT, h1, h2]
      · have := add_nonneg ((hx i).nonneg (S ∪ T)) ((hx i).nonneg (S ∩ T))
        simpa [x, hS, hT] using this
  refine ⟨x, hx, hc, ?_, cycleVar, cycleVar_feasible, ?_⟩
  · refine (maxWelfare_eq_of (giveAll 0) ?_ fun B => ?_).1
    · rw [welfare, Fin.sum_univ_three, giveAll_self, giveAll_of_ne (by decide),
        giveAll_of_ne (by decide), (hx 1).empty, (hx 2).empty]
      simp [x]
    · have hex : ∀ i j, i ≠ j → x i (B.1 i) = 0 ∨ x j (B.1 j) = 0 := by
        intro i j hij
        by_contra hcon
        rw [not_or] at hcon
        have h1 : cyclePackage i ⊆ B.1 i := by
          by_contra h; exact hcon.1 (by simp [x, h])
        have h2 : cyclePackage j ⊆ B.1 j := by
          by_contra h; exact hcon.2 (by simp [x, h])
        have h3 : ∀ i j, i ≠ j → ∃ c, c ∈ cyclePackage i ∧ c ∈ cyclePackage j := by decide
        obtain ⟨c, hci, hcj⟩ := h3 i j hij
        exact Finset.disjoint_left.1 (B.2.disj i j hij) (h1 hci) (h2 hcj)
      have hle : ∀ i, x i (B.1 i) ≤ 2 := fun i => by
        by_cases h : cyclePackage i ⊆ B.1 i <;> simp [x, h]
      rw [welfare, Fin.sum_univ_three]
      rcases hex 0 1 (by decide) with h | h <;> rcases hex 1 2 (by decide) with k | k <;>
        rcases hex 0 2 (by decide) with m | m <;> linarith [hle 0, hle 1, hle 2]
  · rw [objective_cycleVar]
    simp [x]
    norm_num

end Krishna.NonidenticalObjects

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Sequential English auctions with budget constraints

Krishna, *Auction Theory*, §16.6, pp. 235-236. Object `a` (`0 : Fin 2`) and then object `b` (`1 :
Fin 2`) are sold in English auctions to two bidders with commonly known values and budgets.

**The game.** In a clock auction with two bidders the auction ends when one of them drops out, so a
strategy in one auction is a drop-out price, and the outcome is that the bidder with the higher
drop-out price wins and pays the lower one (`clockPay`; ties are broken by a fair coin). A strategy
in the whole game is a drop-out price for `a` and, for every winner `j` and price `p` of the first
auction, a drop-out price for `b`. No bidder may stay in beyond what is left of his budget; `⊤`
stands for no budget. The value of `b` for the bidder who holds `a` is `x(ab) - x(a)`.

**The equilibrium notion** (`IsSequentialEq`): in the second auction, after every result of the
first one, each bidder uses a weakly dominant drop-out price; given this, the drop-out prices in the
first auction are best responses to each other, and none of them is weakly dominated.

**Correction.** The table gives `x¹(ab) = 16`, but the text uses the value `3` of `b` for bidder 1
also when he holds `a`, which means `x¹(ab) = 14 + 3 = 17`.

* With `x¹(ab) = 17` the book's results are right for every equilibrium: `claim_16_no_budgets`
  (prices `8` and `3`, revenue `11`) and `claim_16_budgets` (prices `11` and `2`, revenue `13`).
* With the printed `x¹(ab) = 16` every equilibrium has prices `7` and `2` and revenue `9`, both with
  and without the budgets: `claim_16_no_budgets_printed_false`, `claim_16_budgets_printed_false`.
-/

namespace Krishna.NonidenticalObjects

/-! ### One clock auction -/

/-- The payoff in a clock auction with two bidders of a bidder who drops out at `b` when his rival
drops out at `c`: `W p` is his payoff if he wins at the price `p`, and `L p` his payoff if he loses
and the price is `p`. -/
noncomputable def clockPay (W L : ℝ → ℝ) (b c : ℝ) : ℝ :=
  if c < b then W c else if b < c then L b else (W c + L b) / 2

/-- The bidder with the higher drop-out price wins. -/
theorem clockPay_win {W L : ℝ → ℝ} {b c : ℝ} (h : c < b) : clockPay W L b c = W c := by
  simp [clockPay, h]

/-- The bidder with the lower drop-out price loses. -/
theorem clockPay_lose {W L : ℝ → ℝ} {b c : ℝ} (h : b < c) : clockPay W L b c = L b := by
  simp [clockPay, h, not_lt.2 h.le]

/-- Ties are broken by a fair coin. -/
theorem clockPay_tie (W L : ℝ → ℝ) (b : ℝ) : clockPay W L b b = (W b + L b) / 2 := by
  simp [clockPay]

/-- Only the payoffs at the price that is reached matter. -/
theorem clockPay_congr {W W' L L' : ℝ → ℝ} {b c : ℝ} (hW : c ≤ b → W c = W' c)
    (hL : b ≤ c → L b = L' b) : clockPay W L b c = clockPay W' L' b c := by
  rcases lt_trichotomy c b with h | rfl | h
  · rw [clockPay_win h, clockPay_win h, hW h.le]
  · rw [clockPay_tie, clockPay_tie, hW le_rfl, hL le_rfl]
  · rw [clockPay_lose h, clockPay_lose h, hL h.le]

/-- If winning at the price `q` gives `A - q` and losing gives `C`, it is dominant to stay in until
the price reaches `A - C`, or as long as is affordable if this is less. -/
theorem clockPay_dominant {A C t : ℝ} {afford : ℝ → Prop} (ht : t ≤ A - C)
    (hmax : ∀ b, afford b → b ≤ t ∨ t = A - C) {b : ℝ} (hb : afford b) (c : ℝ) :
    clockPay (fun q => A - q) (fun _ => C) b c ≤ clockPay (fun q => A - q) (fun _ => C) t c := by
  rcases lt_trichotomy c t with h | rfl | h
  · rw [clockPay_win h]
    rcases lt_trichotomy c b with k | rfl | k
    · rw [clockPay_win k]
    · rw [clockPay_tie]; linarith
    · rw [clockPay_lose k]; linarith
  · rw [clockPay_tie]
    rcases lt_trichotomy c b with k | rfl | k
    · rw [clockPay_win k]
      rcases hmax b hb with h1 | h1 <;> linarith
    · rw [clockPay_tie]
    · rw [clockPay_lose k]; linarith
  · rw [clockPay_lose h]
    rcases lt_trichotomy c b with k | rfl | k
    · rw [clockPay_win k]
      rcases hmax b hb with h1 | h1 <;> linarith
    · rw [clockPay_tie]
      rcases hmax c hb with h1 | h1 <;> linarith
    · rw [clockPay_lose k]

/-- Any other drop-out price does strictly worse against some drop-out price of the rival, which
lies strictly between the two. -/
theorem clockPay_strict {A C t : ℝ} {afford : ℝ → Prop} (ht : t ≤ A - C)
    (hmax : ∀ b, afford b → b ≤ t ∨ t = A - C) {b : ℝ} (hb : afford b) (hne : b ≠ t) :
    ∃ c, min b t < c ∧ c < max b t ∧
      clockPay (fun q => A - q) (fun _ => C) b c <
        clockPay (fun q => A - q) (fun _ => C) t c := by
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨(b + t) / 2, ?_, ?_, ?_⟩
    · rw [min_eq_left h.le]; linarith
    · rw [max_eq_right h.le]; linarith
    · rw [clockPay_lose (by linarith), clockPay_win (by linarith)]; linarith
  · refine ⟨(b + t) / 2, ?_, ?_, ?_⟩
    · rw [min_eq_right h.le]; linarith
    · rw [max_eq_left h.le]; linarith
    · rw [clockPay_win (by linarith), clockPay_lose (by linarith)]
      rcases hmax b hb with h1 | h1 <;> linarith

/-! ### The two auctions -/

/-- The other bidder. -/
def rival (i : Fin 2) : Fin 2 := 1 - i

/-- What bidder `i` holds after the first auction if `j` won it. -/
def heldAfter (i j : Fin 2) : Finset (Fin 2) := if i = j then {0} else ∅

/-- What bidder `i` has spent in the first auction if `j` won it at the price `p`. -/
def spentAfter (i j : Fin 2) (p : ℝ) : ℝ := if i = j then p else 0

/-- The value of `b` for bidder `i` in the second auction if `j` won the first one. -/
def marginalB (v : Fin 2 → PackageValue (Fin 2)) (i j : Fin 2) : ℝ :=
  v i (insert 1 (heldAfter i j)) - v i (heldAfter i j)

/-- Bidder `i`'s final payoff, the value of the objects that he holds less his payments, if `j` won
`a` at the price `p` and the drop-out prices in the second auction are `b` and, for the rival, `c`.
-/
noncomputable def secondPay (v : Fin 2 → PackageValue (Fin 2)) (i j : Fin 2) (p b c : ℝ) : ℝ :=
  clockPay (fun q => v i (insert 1 (heldAfter i j)) - spentAfter i j p - q)
    (fun _ => v i (heldAfter i j) - spentAfter i j p) b c

variable (v : Fin 2 → PackageValue (Fin 2)) (w : Fin 2 → EReal) in
/-- `b` is a feasible and weakly dominant drop-out price for bidder `i` in the second auction: his
total payments stay within his budget, and no other feasible price does better against any drop-out
price of the rival. -/
structure IsDominantSecond (i j : Fin 2) (p b : ℝ) : Prop where
  nonneg : 0 ≤ b
  afford : ((spentAfter i j p + b : ℝ) : EReal) ≤ w i
  best : ∀ b', 0 ≤ b' → ((spentAfter i j p + b' : ℝ) : EReal) ≤ w i →
    ∀ c, 0 ≤ c → secondPay v i j p b' c ≤ secondPay v i j p b c

/-- Bidder `i`'s payoff as a function of the drop-out prices `b` and, for the rival, `c` in the
first auction, when `β i j p` is the drop-out price of bidder `i` in the second auction after `j`
won the first one at the price `p`. -/
noncomputable def firstPay (v : Fin 2 → PackageValue (Fin 2)) (β : Fin 2 → Fin 2 → ℝ → ℝ)
    (i : Fin 2) (b c : ℝ) : ℝ :=
  clockPay (fun p => secondPay v i i p (β i i p) (β (rival i) i p))
    (fun p => secondPay v i (rival i) p (β i (rival i) p) (β (rival i) (rival i) p)) b c

variable (v : Fin 2 → PackageValue (Fin 2)) (w : Fin 2 → EReal) in
/-- An equilibrium of the two sequential English auctions with values `v` and budgets `w`, where `d`
are the drop-out prices in the first auction and `β` those in the second one. After every possible
result of the first auction the second-auction prices are weakly dominant. The first-auction prices
are best responses to each other, and no feasible price weakly dominates them: if another price is
never worse, it is never better either. -/
structure IsSequentialEq (d : Fin 2 → ℝ) (β : Fin 2 → Fin 2 → ℝ → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ d i
  afford : ∀ i, (d i : EReal) ≤ w i
  second : ∀ i j (p : ℝ), 0 ≤ p → (∀ k, (p : EReal) ≤ w k) → IsDominantSecond v w i j p (β i j p)
  nash : ∀ i (b : ℝ), 0 ≤ b → (b : EReal) ≤ w i →
    firstPay v β i b (d (rival i)) ≤ firstPay v β i (d i) (d (rival i))
  undominated : ∀ i (b : ℝ), 0 ≤ b → (b : EReal) ≤ w i →
    (∀ c : ℝ, 0 ≤ c → (c : EReal) ≤ w (rival i) → firstPay v β i (d i) c ≤ firstPay v β i b c) →
    ∀ c : ℝ, 0 ≤ c → (c : EReal) ≤ w (rival i) → firstPay v β i b c = firstPay v β i (d i) c

/-- The seller's revenue: the price of `a` plus the price of `b`, averaged over the coin in case of
a tie in the first auction. -/
noncomputable def salesRevenue (d : Fin 2 → ℝ) (β : Fin 2 → Fin 2 → ℝ → ℝ) : ℝ :=
  if d 1 < d 0 then d 1 + min (β 0 0 (d 1)) (β 1 0 (d 1))
  else if d 0 < d 1 then d 0 + min (β 0 1 (d 0)) (β 1 1 (d 0))
  else d 0 + (min (β 0 0 (d 0)) (β 1 0 (d 0)) + min (β 0 1 (d 0)) (β 1 1 (d 0))) / 2

/-! ### The second auction -/

/-- The weakly dominant drop-out price in the second auction is unique: the value of `b`, or
whatever is affordable if this is less. -/
theorem isDominantSecond_iff {v : Fin 2 → PackageValue (Fin 2)} {w : Fin 2 → EReal}
    {i j : Fin 2} {p t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ marginalB v i j)
    (hta : ((spentAfter i j p + t : ℝ) : EReal) ≤ w i)
    (hmax : ∀ b : ℝ, ((spentAfter i j p + b : ℝ) : EReal) ≤ w i → b ≤ t ∨ t = marginalB v i j)
    (b : ℝ) : IsDominantSecond v w i j p b ↔ b = t := by
  have e : marginalB v i j = (v i (insert 1 (heldAfter i j)) - spentAfter i j p) -
      (v i (heldAfter i j) - spentAfter i j p) := by rw [marginalB]; ring
  rw [e] at ht
  have hmax' : ∀ b : ℝ, ((spentAfter i j p + b : ℝ) : EReal) ≤ w i → b ≤ t ∨
      t = (v i (insert 1 (heldAfter i j)) - spentAfter i j p) -
        (v i (heldAfter i j) - spentAfter i j p) := fun b hb => by rw [← e]; exact hmax b hb
  constructor
  · intro h
    by_contra hne
    obtain ⟨c, hc, -, hlt⟩ := clockPay_strict ht hmax' h.afford hne
    exact absurd (h.best t h0 hta c ((le_min h.nonneg h0).trans hc.le)) (not_le.2 hlt)
  · rintro rfl
    exact ⟨h0, hta, fun b' _ hb' c _ => clockPay_dominant ht hmax' hb' c⟩

/-- **Claim, corrected** (Krishna, p. 236): in the second auction bidder `i` stays in until the
price reaches the minimum of his residual budget `ω - (what he spent)` and his value of `b`. This
value is `xⁱ(ab) - xⁱ(a)` if he holds `a`; the book writes `xⁱ(b)` in both cases. The price is the
only weakly dominant one. -/
theorem claim_16_second_bid {v : Fin 2 → PackageValue (Fin 2)} {w : Fin 2 → EReal} {i j : Fin 2}
    {p ω : ℝ} (hw : w i = (ω : EReal)) (hm : 0 ≤ marginalB v i j) (hp : spentAfter i j p ≤ ω)
    (b : ℝ) :
    IsDominantSecond v w i j p b ↔ b = min (ω - spentAfter i j p) (marginalB v i j) := by
  refine isDominantSecond_iff (le_min (by linarith) hm) (min_le_right _ _) ?_ (fun b hb => ?_) b
  · rw [hw, EReal.coe_le_coe_iff]
    linarith [min_le_left (ω - spentAfter i j p) (marginalB v i j)]
  · rw [hw, EReal.coe_le_coe_iff] at hb
    rcases le_total (ω - spentAfter i j p) (marginalB v i j) with h | h
    · left; rw [min_eq_left h]; linarith
    · right; exact min_eq_right h

/-- Without a budget bidder `i` stays in the second auction until the price reaches his value of
`b`. -/
theorem claim_16_second_bid_top {v : Fin 2 → PackageValue (Fin 2)} {w : Fin 2 → EReal}
    {i j : Fin 2} {p : ℝ} (hw : w i = ⊤) (hm : 0 ≤ marginalB v i j) (b : ℝ) :
    IsDominantSecond v w i j p b ↔ b = marginalB v i j :=
  isDominantSecond_iff hm le_rfl (hw ▸ le_top) (fun _ _ => Or.inr rfl) b

/-! ### The example -/

/-- The values of the example (Krishna, p. 235), with `s` in place of `x¹(ab)`. The table has `s =
16`. -/
def salesValues (s : ℝ) : Fin 2 → PackageValue (Fin 2) := ![twoGoods 14 3 s, twoGoods 8 4 12]

/-- No budget constraints. -/
noncomputable def noBudgets : Fin 2 → EReal := fun _ => ⊤

/-- The budgets `13` and `11` of the example (Krishna, p. 236). -/
noncomputable def exBudgets : Fin 2 → EReal := ![((13 : ℝ) : EReal), ((11 : ℝ) : EReal)]

/-- The values of `b` in the second auction. -/
theorem marginalB_sales (s : ℝ) :
    marginalB (salesValues s) 0 0 = s - 14 ∧ marginalB (salesValues s) 0 1 = 3 ∧
      marginalB (salesValues s) 1 0 = 4 ∧ marginalB (salesValues s) 1 1 = 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [marginalB, salesValues, heldAfter, twoGoods]
  norm_num

/-- The final payoffs of bidder 1 in terms of the prices in the second auction. -/
theorem secondPay_zero (s p b c : ℝ) :
    secondPay (salesValues s) 0 0 p b c = clockPay (fun q => s - p - q) (fun _ => 14 - p) b c ∧
      secondPay (salesValues s) 0 1 p b c = clockPay (fun q => 3 - q) (fun _ => 0) b c := by
  constructor <;> simp [secondPay, salesValues, heldAfter, spentAfter, twoGoods]

/-- The final payoffs of bidder 2 in terms of the prices in the second auction. -/
theorem secondPay_one (s p b c : ℝ) :
    secondPay (salesValues s) 1 1 p b c = clockPay (fun q => 12 - p - q) (fun _ => 8 - p) b c ∧
      secondPay (salesValues s) 1 0 p b c = clockPay (fun q => 4 - q) (fun _ => 0) b c := by
  constructor <;> simp [secondPay, salesValues, heldAfter, spentAfter, twoGoods]

/-! ### No budgets -/

/-- The first auction without budgets, given dominant play in the second one. Bidder 1 gets `14 - p`
if he wins `a` at the price `p` and `0` otherwise. Bidder 2 gets `9 - p` if he wins `a` at the price
`p` and `18 - s` otherwise. -/
theorem firstPay_noBudgets {s : ℝ} (hs' : s < 18) {β : Fin 2 → Fin 2 → ℝ → ℝ}
    (hβ : ∀ i j p, 0 ≤ p → β i j p = marginalB (salesValues s) i j) {b c : ℝ} (hb : 0 ≤ b)
    (hc : 0 ≤ c) :
    firstPay (salesValues s) β 0 b c = clockPay (fun p => 14 - p) (fun _ => 0) b c ∧
      firstPay (salesValues s) β 1 b c = clockPay (fun p => 9 - p) (fun _ => 18 - s) b c := by
  obtain ⟨m00, m01, m10, m11⟩ := marginalB_sales s
  have r0 : rival 0 = 1 := by decide
  have r1 : rival 1 = 0 := by decide
  constructor
  · refine clockPay_congr (fun _ => ?_) (fun _ => ?_)
    · simp only [r0]
      rw [hβ 0 0 c hc, hβ 1 0 c hc, m00, m10, (secondPay_zero s c _ _).1,
        clockPay_lose (by linarith)]
    · simp only [r0]
      rw [hβ 0 1 b hb, hβ 1 1 b hb, m01, m11, (secondPay_zero s b _ _).2,
        clockPay_lose (by norm_num)]
  · refine clockPay_congr (fun _ => ?_) (fun _ => ?_)
    · simp only [r1]
      rw [hβ 1 1 c hc, hβ 0 1 c hc, m01, m11, (secondPay_one s c _ _).1,
        clockPay_win (by norm_num)]
      ring
    · simp only [r1]
      rw [hβ 1 0 b hb, hβ 0 0 b hb, m00, m10, (secondPay_one s b _ _).2,
        clockPay_win (by linarith)]
      ring

/-- Without budgets, for `14 ≤ s < 18`, the only equilibrium drop-out prices for `a` are `14` and `s
- 9`. Bidder 1 wins `a` at the price `s - 9`, bidder 2 wins `b` at the price `s - 14`, and the
revenue is `2s - 23`. An equilibrium exists. -/
theorem noBudgets_equilibrium {s : ℝ} (hs : 14 ≤ s) (hs' : s < 18) :
    (∃ d β, IsSequentialEq (salesValues s) noBudgets d β) ∧
      ∀ d β, IsSequentialEq (salesValues s) noBudgets d β →
        d 0 = 14 ∧ d 1 = s - 9 ∧ β 0 0 (d 1) = s - 14 ∧ β 1 0 (d 1) = 4 ∧
          salesRevenue d β = 2 * s - 23 := by
  obtain ⟨m00, m01, m10, m11⟩ := marginalB_sales s
  have hm : ∀ i j, 0 ≤ marginalB (salesValues s) i j := by
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · rw [m00]; linarith
    · rw [m01]; norm_num
    · rw [m10]; norm_num
    · rw [m11]; norm_num
  have hdom0 : ∀ b c : ℝ, clockPay (fun p => 14 - p) (fun _ => 0) b c ≤
      clockPay (fun p => 14 - p) (fun _ => 0) 14 c := fun b c =>
    clockPay_dominant (afford := fun _ => True) (by norm_num) (fun _ _ => Or.inr (by norm_num))
      trivial c
  have hdom1 : ∀ b c : ℝ, clockPay (fun p => 9 - p) (fun _ => 18 - s) b c ≤
      clockPay (fun p => 9 - p) (fun _ => 18 - s) (s - 9) c := fun b c =>
    clockPay_dominant (afford := fun _ => True) (by linarith) (fun _ _ => Or.inr (by ring))
      trivial c
  constructor
  · let β : Fin 2 → Fin 2 → ℝ → ℝ := fun i j _ => marginalB (salesValues s) i j
    have hβ : ∀ i j p, 0 ≤ p → β i j p = marginalB (salesValues s) i j := fun _ _ _ _ => rfl
    let d : Fin 2 → ℝ := ![14, s - 9]
    have hd : ∀ i, 0 ≤ d i := Fin.forall_fin_two.2
      ⟨by simp [d], by change 0 ≤ s - 9; linarith⟩
    have hbest : ∀ i b c, 0 ≤ b → 0 ≤ c →
        firstPay (salesValues s) β i b c ≤ firstPay (salesValues s) β i (d i) c := by
      refine Fin.forall_fin_two.2 ⟨fun b c hb hc => ?_, fun b c hb hc => ?_⟩
      · rw [(firstPay_noBudgets hs' hβ hb hc).1, (firstPay_noBudgets hs' hβ (hd 0) hc).1]
        exact hdom0 b c
      · rw [(firstPay_noBudgets hs' hβ hb hc).2, (firstPay_noBudgets hs' hβ (hd 1) hc).2]
        exact hdom1 b c
    exact ⟨d, β, hd, fun _ => le_top,
      fun i j p _ _ => (claim_16_second_bid_top rfl (hm i j) _).2 rfl,
      fun i b hb _ => hbest i b _ hb (hd _),
      fun i b hb _ h c hc hc' => le_antisymm (hbest i b c hb hc) (h c hc hc')⟩
  · intro d β h
    have hβ : ∀ i j p, 0 ≤ p → β i j p = marginalB (salesValues s) i j := fun i j p hp =>
      (claim_16_second_bid_top rfl (hm i j) _).1 (h.second i j p hp fun _ => le_top)
    have hs9 : 0 ≤ s - 9 := by linarith
    have hd0 : d 0 = 14 := by
      by_contra hne
      obtain ⟨c, hc, -, hlt⟩ := clockPay_strict (A := 14) (C := 0) (t := 14)
        (afford := fun _ => True) (by norm_num) (fun _ _ => Or.inr (by norm_num)) trivial hne
      have hc0 : 0 ≤ c := (le_min (h.nonneg 0) (by norm_num)).trans hc.le
      have := h.undominated 0 14 (by norm_num) le_top (fun c hc _ => by
        rw [(firstPay_noBudgets hs' hβ (h.nonneg 0) hc).1,
          (firstPay_noBudgets hs' hβ (by norm_num) hc).1]
        exact hdom0 _ _) c hc0 le_top
      rw [(firstPay_noBudgets hs' hβ (h.nonneg 0) hc0).1,
        (firstPay_noBudgets hs' hβ (by norm_num) hc0).1] at this
      exact absurd this hlt.ne'
    have hd1 : d 1 = s - 9 := by
      by_contra hne
      obtain ⟨c, hc, -, hlt⟩ := clockPay_strict (A := 9) (C := 18 - s) (t := s - 9)
        (afford := fun _ => True) (by linarith) (fun _ _ => Or.inr (by ring)) trivial hne
      have hc0 : 0 ≤ c := (le_min (h.nonneg 1) hs9).trans hc.le
      have := h.undominated 1 (s - 9) hs9 le_top (fun c hc _ => by
        rw [(firstPay_noBudgets hs' hβ (h.nonneg 1) hc).2,
          (firstPay_noBudgets hs' hβ hs9 hc).2]
        exact hdom1 _ _) c hc0 le_top
      rw [(firstPay_noBudgets hs' hβ (h.nonneg 1) hc0).2,
        (firstPay_noBudgets hs' hβ hs9 hc0).2] at this
      exact absurd this hlt.ne'
    have b0 : β 0 0 (d 1) = s - 14 := (hβ 0 0 _ (h.nonneg 1)).trans m00
    have b1 : β 1 0 (d 1) = 4 := (hβ 1 0 _ (h.nonneg 1)).trans m10
    refine ⟨hd0, hd1, b0, b1, ?_⟩
    have hlt : d 1 < d 0 := by rw [hd0, hd1]; linarith
    simp only [salesRevenue, hlt, ↓reduceIte]
    rw [b0, b1, hd1, min_eq_left (by linarith)]
    ring

/-- **Claim, corrected** (Krishna, p. 236): without budgets, and with `x¹(ab) = 17`, bidder 1 wins
`a` at the price `8`, bidder 2 wins `b` at the price `3`, and the revenue is `11`, in every
equilibrium. -/
theorem claim_16_no_budgets :
    (∃ d β, IsSequentialEq (salesValues 17) noBudgets d β) ∧
      ∀ d β, IsSequentialEq (salesValues 17) noBudgets d β →
        d 1 < d 0 ∧ d 1 = 8 ∧ β 0 0 8 = 3 ∧ β 0 0 8 < β 1 0 8 ∧ salesRevenue d β = 11 := by
  obtain ⟨h1, h2⟩ := noBudgets_equilibrium (s := 17) (by norm_num) (by norm_num)
  refine ⟨h1, fun d β h => ?_⟩
  obtain ⟨d0, d1, b0, b1, hr⟩ := h2 d β h
  norm_num at d1 b0 hr
  rw [d1] at b0 b1
  exact ⟨by rw [d0, d1]; norm_num, d1, b0, by rw [b0, b1]; norm_num, hr⟩

/-- **The claim on p. 236 is false as printed** (Krishna): with the table's `x¹(ab) = 16` and no
budgets, the prices are `7` and `2`, and the revenue is `9` and not `11`, in every equilibrium. -/
theorem claim_16_no_budgets_printed_false :
    (∃ d β, IsSequentialEq (salesValues 16) noBudgets d β) ∧
      ∀ d β, IsSequentialEq (salesValues 16) noBudgets d β →
        d 1 < d 0 ∧ d 1 = 7 ∧ β 0 0 7 = 2 ∧ β 0 0 7 < β 1 0 7 ∧ salesRevenue d β = 9 := by
  obtain ⟨h1, h2⟩ := noBudgets_equilibrium (s := 16) (by norm_num) (by norm_num)
  refine ⟨h1, fun d β h => ?_⟩
  obtain ⟨d0, d1, b0, b1, hr⟩ := h2 d β h
  norm_num at d1 b0 hr
  rw [d1] at b0 b1
  exact ⟨by rw [d0, d1]; norm_num, d1, b0, by rw [b0, b1]; norm_num, hr⟩

/-! ### Budgets -/

/-- The drop-out prices in the second auction with the budgets `13` and `11`. -/
noncomputable def budgetBid (s : ℝ) : Fin 2 → Fin 2 → ℝ → ℝ := fun i j p =>
  min (![13, 11] i - spentAfter i j p) (marginalB (salesValues s) i j)

/-- Bidder 2's payoff from winning `a` at the price `p` with the budgets `13` and `11`. For `p < 8`
he can still outbid bidder 1 in the second auction. -/
noncomputable def winPayTwo (p : ℝ) : ℝ := if p < 8 then 9 - p else if p = 8 then 1 / 2 else 8 - p

/-- Winning `a` at the price `p` gives bidder 2 at most `9 - p`. -/
theorem winPayTwo_le (p : ℝ) : winPayTwo p ≤ 9 - p := by
  unfold winPayTwo; split_ifs <;> linarith

/-- The budgets are respected iff the prices are at most `13` and `11`. -/
theorem exBudgets_iff (b : ℝ) :
    ((b : EReal) ≤ exBudgets 0 ↔ b ≤ 13) ∧ ((b : EReal) ≤ exBudgets 1 ↔ b ≤ 11) :=
  ⟨EReal.coe_le_coe_iff, EReal.coe_le_coe_iff⟩

/-- `budgetBid` gives the weakly dominant prices of the second auction after every possible result
of the first one, and there are no others. -/
theorem budgetBid_iff {s : ℝ} (hs : 14 ≤ s) (i j : Fin 2) {p : ℝ} (hp' : p ≤ 11)
    (b : ℝ) : IsDominantSecond (salesValues s) exBudgets i j p b ↔ b = budgetBid s i j p := by
  obtain ⟨m00, m01, m10, m11⟩ := marginalB_sales s
  have hm : 0 ≤ marginalB (salesValues s) i j := by
    revert i j
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · rw [m00]; linarith
    · rw [m01]; norm_num
    · rw [m10]; norm_num
    · rw [m11]; norm_num
  have hsp : spentAfter i j p ≤ 11 := by unfold spentAfter; split_ifs <;> linarith
  revert i
  refine Fin.forall_fin_two.2 ⟨fun hm hsp => ?_, fun hm hsp => ?_⟩
  · exact claim_16_second_bid (ω := 13) rfl hm (by linarith) b
  · exact claim_16_second_bid (ω := 11) rfl hm hsp b

/-- The values of `budgetBid`. -/
theorem budgetBid_eq (s p : ℝ) :
    budgetBid s 0 0 p = min (13 - p) (s - 14) ∧ budgetBid s 0 1 p = 3 ∧
      budgetBid s 1 0 p = 4 ∧ budgetBid s 1 1 p = min (11 - p) 4 := by
  obtain ⟨m00, m01, m10, m11⟩ := marginalB_sales s
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [budgetBid, m00, spentAfter]
  · simp [budgetBid, m01, spentAfter]; norm_num
  · simp [budgetBid, m10, spentAfter]; norm_num
  · simp [budgetBid, m11, spentAfter]

/-- The first auction with the budgets `13` and `11`, given dominant play in the second one. Bidder
1 gets `14 - p` if he wins `a` at the price `p`, and `max 0 (p - 8)` if he loses it at the price
`p`. If bidder 2 loses `a` at the price `p`, he buys `b` for bidder 1's drop-out price `min (13 - p)
(s - 14)`. -/
theorem firstPay_budgets {s : ℝ} (hs' : s < 18) {β : Fin 2 → Fin 2 → ℝ → ℝ}
    (hβ : ∀ i j p, 0 ≤ p → p ≤ 11 → β i j p = budgetBid s i j p) {b c : ℝ} (hb : 0 ≤ b)
    (hc : 0 ≤ c) :
    (c ≤ 11 → firstPay (salesValues s) β 0 b c =
      clockPay (fun p => 14 - p) (fun p => max 0 (p - 8)) b c) ∧
    (b ≤ 11 → firstPay (salesValues s) β 1 b c =
      clockPay winPayTwo (fun p => 4 - min (13 - p) (s - 14)) b c) := by
  have r0 : rival 0 = 1 := by decide
  have r1 : rival 1 = 0 := by decide
  constructor
  · intro hc1
    refine clockPay_congr (fun _ => ?_) (fun hbc => ?_)
    · obtain ⟨e1, e2, e3, e4⟩ := budgetBid_eq s c
      simp only [r0]
      rw [hβ 0 0 c hc hc1, hβ 1 0 c hc hc1, e1, e3, (secondPay_zero s c _ _).1,
        clockPay_lose ((min_le_right _ _).trans_lt (by linarith))]
    · have hb1 := hbc.trans hc1
      obtain ⟨e1, e2, e3, e4⟩ := budgetBid_eq s b
      simp only [r0]
      rw [hβ 0 1 b hb hb1, hβ 1 1 b hb hb1, e2, e4, (secondPay_zero s b _ _).2]
      rcases lt_trichotomy b 8 with h | rfl | h
      · rw [clockPay_lose (lt_min (by linarith) (by norm_num)), max_eq_left (by linarith)]
      · norm_num [clockPay]
      · have h3 : min (11 - b) 4 = 11 - b := min_eq_left (by linarith)
        rw [h3, clockPay_win (by linarith), max_eq_right (by linarith)]
        ring
  · intro hb1
    refine clockPay_congr (fun hcb => ?_) (fun _ => ?_)
    · have hc1 := hcb.trans hb1
      obtain ⟨e1, e2, e3, e4⟩ := budgetBid_eq s c
      simp only [r1]
      rw [hβ 1 1 c hc hc1, hβ 0 1 c hc hc1, e2, e4, (secondPay_one s c _ _).1]
      rcases lt_trichotomy c 8 with h | rfl | h
      · rw [clockPay_win (lt_min (by linarith) (by norm_num))]
        simp only [winPayTwo, h, ↓reduceIte]
        ring
      · norm_num [clockPay, winPayTwo]
      · have h3 : min (11 - c) 4 = 11 - c := min_eq_left (by linarith)
        rw [h3, clockPay_lose (by linarith)]
        simp only [winPayTwo, not_lt.2 h.le, h.ne', ↓reduceIte]
    · obtain ⟨e1, e2, e3, e4⟩ := budgetBid_eq s b
      simp only [r1]
      rw [hβ 1 0 b hb hb1, hβ 0 0 b hb hb1, e1, e3, (secondPay_one s b _ _).2,
        clockPay_win ((min_le_right _ _).trans_lt (by linarith))]

/-- **Claim** (Krishna, p. 236): as long as the price of `a` is at most `11`, it is not in bidder
1's interest to drop out. Staying in until the end is weakly dominant for him in the first auction:
winning `a` at `p ≤ 11` gives at least `3`, and dropping out gives at most `3`. -/
theorem claim_16_stay_in (b : ℝ) {c : ℝ} (hc : c ≤ 11) :
    clockPay (fun p => 14 - p) (fun p => max 0 (p - 8)) b c ≤ 14 - c := by
  rcases lt_trichotomy c b with h | rfl | h
  · rw [clockPay_win h]
  · rw [clockPay_tie]
    have : max 0 (c - 8) ≤ 14 - c := max_le (by linarith) (by linarith)
    linarith
  · rw [clockPay_lose h]
    exact max_le (by linarith) (by linarith)

/-- In every equilibrium with the budgets `13` and `11` bidder 1 stays in the first auction at least
until the price `11`. -/
theorem budgets_bidder_one {s : ℝ} (hs' : s < 18) {d : Fin 2 → ℝ}
    {β : Fin 2 → Fin 2 → ℝ → ℝ} (h : IsSequentialEq (salesValues s) exBudgets d β)
    (hβ : ∀ i j p, 0 ≤ p → p ≤ 11 → β i j p = budgetBid s i j p) : 11 ≤ d 0 := by
  have r0 : rival 0 = 1 := by decide
  by_contra hlt
  rw [not_le] at hlt
  have h1 := h.undominated 0 13 (by norm_num) ((exBudgets_iff 13).1.2 le_rfl) (fun c hc hc' => by
    rw [r0] at hc'
    have hc1 := (exBudgets_iff c).2.1 hc'
    rw [(firstPay_budgets hs' hβ (h.nonneg 0) hc).1 hc1,
      (firstPay_budgets hs' hβ (by norm_num) hc).1 hc1, clockPay_win (b := 13) (by linarith)]
    exact claim_16_stay_in _ hc1) 11 (by norm_num)
      (by rw [r0]; exact (exBudgets_iff 11).2.2 le_rfl)
  rw [(firstPay_budgets hs' hβ (h.nonneg 0) (by norm_num)).1 le_rfl,
    (firstPay_budgets hs' hβ (by norm_num) (by norm_num)).1 le_rfl,
    clockPay_win (b := 13) (by norm_num), clockPay_lose hlt] at h1
  have h2 : max 0 (d 0 - 8) < 3 := max_lt (by norm_num) (by linarith)
  linarith

/-- Dominant play in the second auction, as it follows from an equilibrium. -/
theorem budgets_second {s : ℝ} (hs : 14 ≤ s) {d : Fin 2 → ℝ} {β : Fin 2 → Fin 2 → ℝ → ℝ}
    (h : IsSequentialEq (salesValues s) exBudgets d β) :
    ∀ i j p, 0 ≤ p → p ≤ 11 → β i j p = budgetBid s i j p := fun i j p hp hp' =>
  (budgetBid_iff hs i j hp' _).1 (h.second i j p hp (Fin.forall_fin_two.2
    ⟨(exBudgets_iff p).1.2 (by linarith), (exBudgets_iff p).2.2 hp'⟩))

/-- An equilibrium with the budgets `13` and `11`: bidder 1 stays in the first auction as long as he
can, and bidder 2's price `d₂` is a best response to this which no price weakly dominates. -/
theorem budgets_exists {s : ℝ} (hs : 14 ≤ s) (hs' : s < 18) {d₂ : ℝ} (h0 : 0 ≤ d₂) (h1 : d₂ ≤ 11)
    (hbest : ∀ b, 0 ≤ b → b ≤ 11 → 4 - min (13 - b) (s - 14) ≤ 4 - min (13 - d₂) (s - 14))
    (hund : ∀ b, 0 ≤ b → b ≤ 11 →
      (∀ c, 0 ≤ c → c ≤ 13 →
        clockPay winPayTwo (fun p => 4 - min (13 - p) (s - 14)) d₂ c ≤
          clockPay winPayTwo (fun p => 4 - min (13 - p) (s - 14)) b c) →
      ∀ c, 0 ≤ c → c ≤ 13 →
        clockPay winPayTwo (fun p => 4 - min (13 - p) (s - 14)) b c =
          clockPay winPayTwo (fun p => 4 - min (13 - p) (s - 14)) d₂ c) :
    IsSequentialEq (salesValues s) exBudgets ![13, d₂] (budgetBid s) := by
  have r0 : rival 0 = 1 := by decide
  have r1 : rival 1 = 0 := by decide
  have hβ : ∀ i j p, 0 ≤ p → p ≤ 11 → budgetBid s i j p = budgetBid s i j p :=
    fun _ _ _ _ _ => rfl
  have hd0 : (![13, d₂] : Fin 2 → ℝ) 0 = 13 := rfl
  have hd1 : (![13, d₂] : Fin 2 → ℝ) 1 = d₂ := rfl
  have hdom : ∀ b c, 0 ≤ b → 0 ≤ c → c ≤ 11 → firstPay (salesValues s) (budgetBid s) 0 b c ≤
      firstPay (salesValues s) (budgetBid s) 0 13 c := fun b c hb hc hc1 => by
    rw [(firstPay_budgets hs' hβ hb hc).1 hc1, (firstPay_budgets hs' hβ (by norm_num) hc).1 hc1,
      clockPay_win (b := 13) (by linarith)]
    exact claim_16_stay_in b hc1
  refine ⟨Fin.forall_fin_two.2 ⟨by rw [hd0]; norm_num, by rwa [hd1]⟩,
    Fin.forall_fin_two.2 ⟨(exBudgets_iff _).1.2 le_rfl, (exBudgets_iff _).2.2 h1⟩,
    fun i j p hp hp' => (budgetBid_iff hs i j ((exBudgets_iff p).2.1 (hp' 1)) _).2 rfl,
    Fin.forall_fin_two.2 ⟨fun b hb _ => ?_, fun b hb hb' => ?_⟩,
    Fin.forall_fin_two.2 ⟨fun b hb _ h c hc hc' => ?_, fun b hb hb' h c hc hc' => ?_⟩⟩
  · rw [r0, hd0, hd1]; exact hdom b d₂ hb h0 h1
  · have hb1 := (exBudgets_iff b).2.1 hb'
    rw [r1, hd0, hd1, (firstPay_budgets hs' hβ hb (by norm_num)).2 hb1,
      (firstPay_budgets hs' hβ h0 (by norm_num)).2 h1, clockPay_lose (by linarith),
      clockPay_lose (by linarith)]
    exact hbest b hb hb1
  · rw [r0] at hc'
    exact le_antisymm (hdom b c hb hc ((exBudgets_iff c).2.1 hc')) (h c hc (by rwa [r0]))
  · have hb1 := (exBudgets_iff b).2.1 hb'
    rw [r1] at hc' h
    rw [hd1, (firstPay_budgets hs' hβ hb hc).2 hb1, (firstPay_budgets hs' hβ h0 hc).2 h1]
    refine hund b hb hb1 (fun c hc hc' => ?_) c hc ((exBudgets_iff c).1.1 hc')
    have := h c hc ((exBudgets_iff c).1.2 hc')
    rwa [hd1, (firstPay_budgets hs' hβ hb hc).2 hb1, (firstPay_budgets hs' hβ h0 hc).2 h1] at this

/-- **Claim, corrected** (Krishna, p. 236): with the budgets `13` and `11`, and with `x¹(ab) = 17`,
bidder 1 wins `a` at the price `11`, bidder 2 wins `b` at the price `2`, and the revenue is `13`, in
every equilibrium. Bidder 2 stays in the first auction until his budget is exhausted, beyond his
value `8` of `a`. So the budgets raise the revenue from `11` to `13`. -/
theorem claim_16_budgets :
    (∃ d β, IsSequentialEq (salesValues 17) exBudgets d β) ∧
      ∀ d β, IsSequentialEq (salesValues 17) exBudgets d β →
        d 1 < d 0 ∧ d 1 = 11 ∧ β 0 0 11 = 2 ∧ β 0 0 11 < β 1 0 11 ∧ salesRevenue d β = 13 := by
  constructor
  · refine ⟨_, _, budgets_exists (s := 17) (d₂ := 11) (by norm_num) (by norm_num) (by norm_num)
      le_rfl (fun b _ hb => ?_) fun b _ hb h => ?_⟩
    · have h1 : (2 : ℝ) ≤ min (13 - b) (17 - 14) := le_min (by linarith) (by norm_num)
      have h2 : min ((13 : ℝ) - 11) (17 - 14) = 2 := by norm_num
      linarith
    · -- against a rival who stays in until `13`, only `b = 11` does as well as `11`
      have h1 := h 13 (by norm_num) le_rfl
      rw [clockPay_lose (by norm_num), clockPay_lose (by linarith)] at h1
      have h2 : min ((13 : ℝ) - 11) (17 - 14) = 2 := by norm_num
      have h3 : b = 11 := by
        refine le_antisymm hb ?_
        by_contra hlt
        have : (2 : ℝ) < min (13 - b) (17 - 14) := lt_min (by linarith) (by norm_num)
        linarith
      intro c _ _
      rw [h3]
  · intro d β h
    have r1 : rival 1 = 0 := by decide
    have hβ := budgets_second (by norm_num) h
    have hs' : (17 : ℝ) < 18 := by norm_num
    have hd0 := budgets_bidder_one hs' h hβ
    have hd1n := h.nonneg 1
    have hd1 := (exBudgets_iff (d 1)).2.1 (h.afford 1)
    have hnash : ∀ b, 0 ≤ b → b ≤ 11 →
        clockPay winPayTwo (fun p => 4 - min (13 - p) (17 - 14)) b (d 0) ≤
          clockPay winPayTwo (fun p => 4 - min (13 - p) (17 - 14)) (d 1) (d 0) := by
      intro b hb hb1
      have := h.nash 1 b hb ((exBudgets_iff b).2.2 hb1)
      rwa [r1, (firstPay_budgets hs' hβ hb (h.nonneg 0)).2 hb1,
        (firstPay_budgets hs' hβ hd1n (h.nonneg 0)).2 hd1] at this
    have hd0' : 11 < d 0 := by
      refine lt_of_le_of_ne hd0 fun he => ?_
      rcases hd1.eq_or_lt with h11 | h11
      · -- at a tie at `11` bidder 2 prefers to drop out at `0`
        have := hnash 0 le_rfl (by norm_num)
        rw [h11, ← he, clockPay_lose (by norm_num), clockPay_tie] at this
        norm_num [winPayTwo] at this
      · -- against `11` bidder 2 always wants to stay in a little longer
        set b := (max (d 1) 10 + 11) / 2 with hb
        have h10 : max (d 1) 10 < 11 := max_lt h11 (by norm_num)
        have hb1 : b < 11 := by rw [hb]; linarith
        have hb2 : d 1 < b := by
          have := le_max_left (d 1) 10; rw [hb]; linarith
        have hb3 : 10 < b := by
          have := le_max_right (d 1) 10; rw [hb]; linarith
        have := hnash b (by linarith) hb1.le
        rw [← he, clockPay_lose hb1, clockPay_lose h11] at this
        have h4 : min (13 - b) (17 - 14) = 13 - b := min_eq_left (by linarith)
        have h5 : 13 - b < min (13 - d 1) (17 - 14) := lt_min (by linarith) (by linarith)
        linarith
    have hd1' : d 1 = 11 := by
      refine le_antisymm hd1 ?_
      by_contra hlt
      have := hnash 11 (by norm_num) le_rfl
      rw [clockPay_lose hd0', clockPay_lose (hd1.trans_lt hd0')] at this
      have h4 : min ((13 : ℝ) - 11) (17 - 14) = 2 := by norm_num
      have h5 : (2 : ℝ) < min (13 - d 1) (17 - 14) := lt_min (by linarith) (by norm_num)
      linarith
    have b0 : β 0 0 11 = 2 := by
      rw [hβ 0 0 11 (by norm_num) le_rfl, (budgetBid_eq 17 11).1]; norm_num
    have b1 : β 1 0 11 = 4 := by
      rw [hβ 1 0 11 (by norm_num) le_rfl, (budgetBid_eq 17 11).2.2.1]
    have hlt : d 1 < d 0 := hd1' ▸ hd0'
    refine ⟨hlt, hd1', b0, by rw [b0, b1]; norm_num, ?_⟩
    simp only [salesRevenue, hlt, ↓reduceIte]
    rw [hd1', b0, b1]; norm_num

/-- **The claim on p. 236 is false as printed** (Krishna): with the table's `x¹(ab) = 16`, the
budgets `13` and `11` do not change anything. In every equilibrium the prices are `7` and `2`,
bidder 2 does not overbid, and the revenue is `9` and not `13`. The reason is that bidder 1, once he
holds `a`, bids only `2` for `b`, which his residual budget always allows. -/
theorem claim_16_budgets_printed_false :
    (∃ d β, IsSequentialEq (salesValues 16) exBudgets d β) ∧
      ∀ d β, IsSequentialEq (salesValues 16) exBudgets d β →
        d 1 < d 0 ∧ d 1 = 7 ∧ β 0 0 7 = 2 ∧ β 0 0 7 < β 1 0 7 ∧ salesRevenue d β = 9 := by
  have hL : ∀ b : ℝ, b ≤ 11 → 4 - min (13 - b) (16 - 14) = 2 := fun b hb => by
    have : min (13 - b) (16 - 14) = 2 := by
      rw [min_eq_right (by linarith)]; norm_num
    rw [this]; norm_num
  have hW7 : ∀ c : ℝ, c < 8 → winPayTwo c = 9 - c := fun c hc => by
    simp only [winPayTwo, hc, ↓reduceIte]
  -- dropping out at `7` is weakly dominant for bidder 2
  have hdom : ∀ b c, b ≤ 11 →
      clockPay winPayTwo (fun p => 4 - min (13 - p) (16 - 14)) b c ≤
        clockPay winPayTwo (fun p => 4 - min (13 - p) (16 - 14)) 7 c := by
    intro b c hb
    have hc := winPayTwo_le c
    rcases lt_trichotomy c 7 with h | rfl | h
    · rw [clockPay_win h, hW7 c (by linarith)]
      rcases lt_trichotomy c b with k | rfl | k
      · rw [clockPay_win k]; exact hc
      · rw [clockPay_tie, hL c hb]; linarith
      · rw [clockPay_lose k, hL b hb]; linarith
    · rw [clockPay_tie, hL 7 (by norm_num), hW7 7 (by norm_num)]
      rcases lt_trichotomy 7 b with k | rfl | k
      · rw [clockPay_win k]; linarith
      · rw [clockPay_tie, hL 7 (by norm_num)]; linarith
      · rw [clockPay_lose k, hL b hb]; norm_num
    · rw [clockPay_lose h, hL 7 (by norm_num)]
      rcases lt_trichotomy c b with k | rfl | k
      · rw [clockPay_win k]; linarith
      · rw [clockPay_tie, hL c hb]; linarith
      · rw [clockPay_lose k, hL b hb]
  constructor
  · refine ⟨_, _, budgets_exists (s := 16) (d₂ := 7) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (fun b _ hb => ?_) fun b _ hb h c hc hc' =>
        le_antisymm (hdom b c hb) (h c hc hc')⟩
    rw [hL b hb, hL 7 (by norm_num)]
  · intro d β h
    have r1 : rival 1 = 0 := by decide
    have hβ := budgets_second (by norm_num) h
    have hs' : (16 : ℝ) < 18 := by norm_num
    have hd0 := budgets_bidder_one hs' h hβ
    have hd1n := h.nonneg 1
    have hd1 := (exBudgets_iff (d 1)).2.1 (h.afford 1)
    have hund : ∀ c, 0 ≤ c → c ≤ 13 →
        clockPay winPayTwo (fun p => 4 - min (13 - p) (16 - 14)) 7 c =
          clockPay winPayTwo (fun p => 4 - min (13 - p) (16 - 14)) (d 1) c := by
      intro c hc hc'
      have := h.undominated 1 7 (by norm_num) ((exBudgets_iff 7).2.2 (by norm_num))
        (fun c hc _ => by
          rw [(firstPay_budgets hs' hβ hd1n hc).2 hd1,
            (firstPay_budgets hs' hβ (by norm_num) hc).2 (by norm_num)]
          exact hdom _ _ hd1) c hc (by rw [r1]; exact (exBudgets_iff c).1.2 hc')
      rwa [(firstPay_budgets hs' hβ hd1n hc).2 hd1,
        (firstPay_budgets hs' hβ (by norm_num) hc).2 (by norm_num)] at this
    have hd1' : d 1 = 7 := by
      rcases lt_trichotomy (d 1) 7 with k | k | k
      · have := hund ((d 1 + 7) / 2) (by linarith) (by linarith)
        rw [clockPay_win (by linarith), clockPay_lose (by linarith), hL _ hd1,
          hW7 _ (by linarith)] at this
        linarith
      · exact k
      · set m := min (d 1) 8 with hm
        have h1 : 7 < m := lt_min k (by norm_num)
        have h2 : m ≤ d 1 := min_le_left _ _
        have h3 : m ≤ 8 := min_le_right _ _
        have := hund ((m + 7) / 2) (by linarith) (by linarith)
        rw [clockPay_lose (by linarith), clockPay_win (by linarith), hL 7 (by norm_num),
          hW7 _ (by linarith)] at this
        linarith
    have b0 : β 0 0 7 = 2 := by
      rw [hβ 0 0 7 (by norm_num) (by norm_num), (budgetBid_eq 16 7).1]; norm_num
    have b1 : β 1 0 7 = 4 := by
      rw [hβ 1 0 7 (by norm_num) (by norm_num), (budgetBid_eq 16 7).2.2.1]
    have hlt : d 1 < d 0 := by rw [hd1']; linarith
    refine ⟨hlt, hd1', b0, by rw [b0, b1]; norm_num, ?_⟩
    simp only [salesRevenue, hlt, ↓reduceIte]
    rw [hd1', b0, b1]; norm_num

/-! ### One object -/

/-- **Claim** (Krishna, p. 236): overbidding and an increase in revenue through budgets cannot occur
if a single object is sold. In an English auction for one object, a bidder with value `m` and budget
`ω` has the weakly dominant drop-out price `min ω m ≤ m`, and every other affordable price is weakly
dominated by it. The resulting price is at most the price `min m₁ m₂` without budgets. -/
theorem claim_16_single_object {m ω : ℝ} (hm : 0 ≤ m) (hω : 0 ≤ ω) :
    (0 ≤ min ω m ∧ min ω m ≤ ω ∧ min ω m ≤ m) ∧
      (∀ b, 0 ≤ b → b ≤ ω → b ≠ min ω m →
        (∀ c, clockPay (fun q => m - q) (fun _ => 0) b c ≤
          clockPay (fun q => m - q) (fun _ => 0) (min ω m) c) ∧
        ∃ c, 0 ≤ c ∧ clockPay (fun q => m - q) (fun _ => 0) b c <
          clockPay (fun q => m - q) (fun _ => 0) (min ω m) c) ∧
      ∀ m' ω' : ℝ, min (min ω m) (min ω' m') ≤ min m m' := by
  have h1 : min ω m ≤ m - 0 := by rw [sub_zero]; exact min_le_right _ _
  have h2 : ∀ b, b ≤ ω → b ≤ min ω m ∨ min ω m = m - 0 := fun b hb => by
    rcases le_total ω m with h | h
    · left; rwa [min_eq_left h]
    · right; rw [min_eq_right h, sub_zero]
  refine ⟨⟨le_min hω hm, min_le_left _ _, min_le_right _ _⟩, fun b hb0 hb hne => ⟨fun c =>
    clockPay_dominant (afford := fun b => b ≤ ω) h1 h2 hb c, ?_⟩, fun m' ω' =>
      min_le_min (min_le_right _ _) (min_le_right _ _)⟩
  obtain ⟨c, hc, -, hlt⟩ := clockPay_strict (afford := fun b => b ≤ ω) h1 h2 hb hne
  exact ⟨c, (le_min hb0 (le_min hω hm)).trans hc.le, hlt⟩

end Krishna.NonidenticalObjects

set_option linter.style.longLine false
#print axioms Krishna.NonidenticalObjects.PackageValue
#print axioms Krishna.NonidenticalObjects.IsPackageValue
#print axioms Krishna.NonidenticalObjects.IsPackageValue.mk
#print axioms Krishna.NonidenticalObjects.IsPackageValue.empty
#print axioms Krishna.NonidenticalObjects.IsPackageValue.mono
#print axioms Krishna.NonidenticalObjects.IsPackageValue.nonneg
#print axioms Krishna.NonidenticalObjects.isPackageValue_zero
#print axioms Krishna.NonidenticalObjects.IsTypeSet
#print axioms Krishna.NonidenticalObjects.IsTypeSet.mk
#print axioms Krishna.NonidenticalObjects.IsTypeSet.closed
#print axioms Krishna.NonidenticalObjects.IsTypeSet.convex
#print axioms Krishna.NonidenticalObjects.IsTypeSet.zero_mem
#print axioms Krishna.NonidenticalObjects.IsTypeSet.value
#print axioms Krishna.NonidenticalObjects.isTypeSet_all
#print axioms Krishna.NonidenticalObjects.IsTypeSet.smul_mem
#print axioms Krishna.NonidenticalObjects.IsAllocation
#print axioms Krishna.NonidenticalObjects.IsAllocation.mk
#print axioms Krishna.NonidenticalObjects.IsAllocation.cover
#print axioms Krishna.NonidenticalObjects.IsAllocation.disj
#print axioms Krishna.NonidenticalObjects.Allocation
#print axioms Krishna.NonidenticalObjects.ofAssign
#print axioms Krishna.NonidenticalObjects.mem_ofAssign
#print axioms Krishna.NonidenticalObjects.exists_owner
#print axioms Krishna.NonidenticalObjects.owner
#print axioms Krishna.NonidenticalObjects.mem_alloc_iff
#print axioms Krishna.NonidenticalObjects.allocationEquiv
#print axioms Krishna.NonidenticalObjects.exists_assign
#print axioms Krishna.NonidenticalObjects.claim_16_card_allocations
#print axioms Krishna.NonidenticalObjects.giveAll
#print axioms Krishna.NonidenticalObjects.giveAll_self
#print axioms Krishna.NonidenticalObjects.giveAll_of_ne
#print axioms Krishna.NonidenticalObjects.nonempty_allocation
#print axioms Krishna.NonidenticalObjects.welfare
#print axioms Krishna.NonidenticalObjects.othersWelfare
#print axioms Krishna.NonidenticalObjects.IsEfficient
#print axioms Krishna.NonidenticalObjects.maxWelfare
#print axioms Krishna.NonidenticalObjects.welfare_eq
#print axioms Krishna.NonidenticalObjects.othersWelfare_update
#print axioms Krishna.NonidenticalObjects.welfare_update
#print axioms Krishna.NonidenticalObjects.welfare_update_zero
#print axioms Krishna.NonidenticalObjects.welfare_le_max
#print axioms Krishna.NonidenticalObjects.exists_efficient
#print axioms Krishna.NonidenticalObjects.equation_16_2
#print axioms Krishna.NonidenticalObjects.isEfficient_iff
#print axioms Krishna.NonidenticalObjects.maxWelfare_le
#print axioms Krishna.NonidenticalObjects.maxWelfare_eq_of
#print axioms Krishna.NonidenticalObjects.sum_le_maxWelfare
#print axioms Krishna.NonidenticalObjects.maxWelfare_nonneg
#print axioms Krishna.NonidenticalObjects.maxWelfare_zero_eq_others
#print axioms Krishna.NonidenticalObjects.othersWelfare_le
#print axioms Krishna.NonidenticalObjects.claim_16_absent
#print axioms Krishna.NonidenticalObjects.AllocationRule
#print axioms Krishna.NonidenticalObjects.EfficientOn
#print axioms Krishna.NonidenticalObjects.exists_efficient_rule
#print axioms Krishna.NonidenticalObjects.vcgPay
#print axioms Krishna.NonidenticalObjects.update_mem
#print axioms Krishna.NonidenticalObjects.equation_16_4
#print axioms Krishna.NonidenticalObjects.equation_16_5
#print axioms Krishna.NonidenticalObjects.equation_16_5_truthful
#print axioms Krishna.NonidenticalObjects.maxWelfare_zero_le
#print axioms Krishna.NonidenticalObjects.vcgPay_nonneg
#print axioms Krishna.NonidenticalObjects.vcgPay_le
#print axioms Krishna.NonidenticalObjects.claim_16_empty_pays_zero
#print axioms Krishna.NonidenticalObjects.vcgRevenue
#print axioms Krishna.NonidenticalObjects.vcgRevenue_eq
#print axioms Krishna.NonidenticalObjects.ray_integral
#print axioms Krishna.NonidenticalObjects.dot
#print axioms Krishna.NonidenticalObjects.dot_smul
#print axioms Krishna.NonidenticalObjects.dot_zero
#print axioms Krishna.NonidenticalObjects.ray_envelope
#print axioms Krishna.NonidenticalObjects.DirectMechanism
#print axioms Krishna.NonidenticalObjects.DirectMechanism.mk
#print axioms Krishna.NonidenticalObjects.DirectMechanism.alloc
#print axioms Krishna.NonidenticalObjects.DirectMechanism.pay
#print axioms Krishna.NonidenticalObjects.allocProb
#print axioms Krishna.NonidenticalObjects.interimPay
#print axioms Krishna.NonidenticalObjects.interimPayoff
#print axioms Krishna.NonidenticalObjects.IsRegular
#print axioms Krishna.NonidenticalObjects.IsRegular.mk
#print axioms Krishna.NonidenticalObjects.IsRegular.meas
#print axioms Krishna.NonidenticalObjects.IsRegular.integ
#print axioms Krishna.NonidenticalObjects.IsCarried
#print axioms Krishna.NonidenticalObjects.IsIC
#print axioms Krishna.NonidenticalObjects.IsIR
#print axioms Krishna.NonidenticalObjects.IsCarried.ae_all
#print axioms Krishna.NonidenticalObjects.measurable_alloc_comp
#print axioms Krishna.NonidenticalObjects.integrable_alloc_comp
#print axioms Krishna.NonidenticalObjects.integral_value_eq
#print axioms Krishna.NonidenticalObjects.interimPayoff_eq
#print axioms Krishna.NonidenticalObjects.allocProb_nonneg_sum
#print axioms Krishna.NonidenticalObjects.equation_16_1
#print axioms Krishna.NonidenticalObjects.allocProb_congr
#print axioms Krishna.NonidenticalObjects.proposition_16_1
#print axioms Krishna.NonidenticalObjects.RandomMechanism
#print axioms Krishna.NonidenticalObjects.RandomMechanism.mk
#print axioms Krishna.NonidenticalObjects.RandomMechanism.lottery
#print axioms Krishna.NonidenticalObjects.RandomMechanism.pay
#print axioms Krishna.NonidenticalObjects.RandomMechanism.nonneg
#print axioms Krishna.NonidenticalObjects.RandomMechanism.sum_one
#print axioms Krishna.NonidenticalObjects.RandomMechanism.value
#print axioms Krishna.NonidenticalObjects.RandomMechanism.allocProb
#print axioms Krishna.NonidenticalObjects.RandomMechanism.interimPay
#print axioms Krishna.NonidenticalObjects.RandomMechanism.interimPayoff
#print axioms Krishna.NonidenticalObjects.RandomMechanism.IsRegular
#print axioms Krishna.NonidenticalObjects.RandomMechanism.IsRegular.mk
#print axioms Krishna.NonidenticalObjects.RandomMechanism.IsRegular.meas
#print axioms Krishna.NonidenticalObjects.RandomMechanism.IsRegular.integ
#print axioms Krishna.NonidenticalObjects.RandomMechanism.IsIC
#print axioms Krishna.NonidenticalObjects.RandomMechanism.integrable_lottery
#print axioms Krishna.NonidenticalObjects.RandomMechanism.interimPayoff_eq
#print axioms Krishna.NonidenticalObjects.footnote_16_1_payoff
#print axioms Krishna.NonidenticalObjects.footnote_16_1
#print axioms Krishna.NonidenticalObjects.vcg
#print axioms Krishna.NonidenticalObjects.vcg_strategyProof
#print axioms Krishna.NonidenticalObjects.claim_16_dominant
#print axioms Krishna.NonidenticalObjects.oneGood
#print axioms Krishna.NonidenticalObjects.isPackageValue_oneGood
#print axioms Krishna.NonidenticalObjects.welfare_oneGood
#print axioms Krishna.NonidenticalObjects.isEfficient_oneGood
#print axioms Krishna.NonidenticalObjects.update_oneGood
#print axioms Krishna.NonidenticalObjects.oneGood_zero
#print axioms Krishna.NonidenticalObjects.equation_16_5_printed_false
#print axioms Krishna.NonidenticalObjects.measurable_value
#print axioms Krishna.NonidenticalObjects.measurableSet_efficient
#print axioms Krishna.NonidenticalObjects.exists_measurable_rule
#print axioms Krishna.NonidenticalObjects.measurable_joint
#print axioms Krishna.NonidenticalObjects.measurable_vcgPay
#print axioms Krishna.NonidenticalObjects.vcg_isRegular
#print axioms Krishna.NonidenticalObjects.interimPayoff_mono
#print axioms Krishna.NonidenticalObjects.claim_16_vcg_ic
#print axioms Krishna.NonidenticalObjects.vcg_payoff_eq
#print axioms Krishna.NonidenticalObjects.claim_16_vcg_ir
#print axioms Krishna.NonidenticalObjects.measurable_maxWelfare
#print axioms Krishna.NonidenticalObjects.integrable_gain
#print axioms Krishna.NonidenticalObjects.efficient_ray
#print axioms Krishna.NonidenticalObjects.efficient_subgradient
#print axioms Krishna.NonidenticalObjects.efficient_ray_dot
#print axioms Krishna.NonidenticalObjects.efficient_payoff_eq
#print axioms Krishna.NonidenticalObjects.efficient_payoff_ge
#print axioms Krishna.NonidenticalObjects.proposition_16_2
#print axioms Krishna.NonidenticalObjects.NoTies
#print axioms Krishna.NonidenticalObjects.proposition_16_2_noTies
#print axioms Krishna.NonidenticalObjects.measurePreserving_report
#print axioms Krishna.NonidenticalObjects.integral_report
#print axioms Krishna.NonidenticalObjects.expectedRevenue
#print axioms Krishna.NonidenticalObjects.integrable_own_value
#print axioms Krishna.NonidenticalObjects.integrable_vcgPay
#print axioms Krishna.NonidenticalObjects.proposition_16_2_revenue
#print axioms Krishna.NonidenticalObjects.proposition_16_2_printed_false
#print axioms Krishna.NonidenticalObjects.uniformGood
#print axioms Krishna.NonidenticalObjects.measurable_oneGood
#print axioms Krishna.NonidenticalObjects.eq_oneGood
#print axioms Krishna.NonidenticalObjects.noTies_instance
#print axioms Krishna.NonidenticalObjects.footnote_16_1_efficient
#print axioms Krishna.NonidenticalObjects.IsSubstitutes
#print axioms Krishna.NonidenticalObjects.IsSubmodular
#print axioms Krishna.NonidenticalObjects.IsComplements
#print axioms Krishna.NonidenticalObjects.IsSupermodular
#print axioms Krishna.NonidenticalObjects.IsSubadditive
#print axioms Krishna.NonidenticalObjects.IsSuperadditive
#print axioms Krishna.NonidenticalObjects.IsAdditive
#print axioms Krishna.NonidenticalObjects.IsSubstitutes.marginal_le
#print axioms Krishna.NonidenticalObjects.equation_16_7
#print axioms Krishna.NonidenticalObjects.problem_16_3
#print axioms Krishna.NonidenticalObjects.isComplements_iff_neg
#print axioms Krishna.NonidenticalObjects.equation_16_9
#print axioms Krishna.NonidenticalObjects.claim_16_subadditive
#print axioms Krishna.NonidenticalObjects.claim_16_superadditive
#print axioms Krishna.NonidenticalObjects.claim_16_additive
#print axioms Krishna.NonidenticalObjects.claim_16_unrelated
#print axioms Krishna.NonidenticalObjects.claim_16_identical
#print axioms Krishna.NonidenticalObjects.bundleValue
#print axioms Krishna.NonidenticalObjects.isPackageValue_bundle
#print axioms Krishna.NonidenticalObjects.exists_bundle
#print axioms Krishna.NonidenticalObjects.bundle_unique
#print axioms Krishna.NonidenticalObjects.bundleValue_univ
#print axioms Krishna.NonidenticalObjects.unbundle
#print axioms Krishna.NonidenticalObjects.IsBundled
#print axioms Krishna.NonidenticalObjects.isBundled_iff
#print axioms Krishna.NonidenticalObjects.welfare_unbundle
#print axioms Krishna.NonidenticalObjects.claim_16_constrained_efficient
#print axioms Krishna.NonidenticalObjects.maxWelfare_bundle_le
#print axioms Krishna.NonidenticalObjects.bundle_update_zero
#print axioms Krishna.NonidenticalObjects.maxWelfare_discrete
#print axioms Krishna.NonidenticalObjects.revenue_discrete
#print axioms Krishna.NonidenticalObjects.alloc_eq_giveAll
#print axioms Krishna.NonidenticalObjects.welfare_giveAll
#print axioms Krishna.NonidenticalObjects.claim_16_second_price
#print axioms Krishna.NonidenticalObjects.singleBundle
#print axioms Krishna.NonidenticalObjects.singleBundle_parts
#print axioms Krishna.NonidenticalObjects.two_buyers_absent
#print axioms Krishna.NonidenticalObjects.two_buyers_revenue
#print axioms Krishna.NonidenticalObjects.equation_16_10
#print axioms Krishna.NonidenticalObjects.single_bundle_revenue
#print axioms Krishna.NonidenticalObjects.proposition_16_3
#print axioms Krishna.NonidenticalObjects.proposition_16_3_individually
#print axioms Krishna.NonidenticalObjects.proposition_16_3_strict
#print axioms Krishna.NonidenticalObjects.proposition_16_3_printed_false
#print axioms Krishna.NonidenticalObjects.twoGoods
#print axioms Krishna.NonidenticalObjects.isPackageValue_twoGoods
#print axioms Krishna.NonidenticalObjects.twoGoods_apply
#print axioms Krishna.NonidenticalObjects.twoGoods_zero
#print axioms Krishna.NonidenticalObjects.twoGoods_iff
#print axioms Krishna.NonidenticalObjects.welfare_twoGoods
#print axioms Krishna.NonidenticalObjects.update_twoGoods
#print axioms Krishna.NonidenticalObjects.giveTwo
#print axioms Krishna.NonidenticalObjects.owner_giveTwo
#print axioms Krishna.NonidenticalObjects.eq_giveTwo
#print axioms Krishna.NonidenticalObjects.maxWelfare_twoGoods
#print axioms Krishna.NonidenticalObjects.single_bundle_second_price
#print axioms Krishna.NonidenticalObjects.exValues
#print axioms Krishna.NonidenticalObjects.example_16_1_complements
#print axioms Krishna.NonidenticalObjects.example_16_1_welfare
#print axioms Krishna.NonidenticalObjects.example_16_1
#print axioms Krishna.NonidenticalObjects.claim_16_bundling_inefficient
#print axioms Krishna.NonidenticalObjects.claim_16_three_buyers
#print axioms Krishna.NonidenticalObjects.lowRevenueValues
#print axioms Krishna.NonidenticalObjects.problem_16_1_a
#print axioms Krishna.NonidenticalObjects.problem_16_1_b
#print axioms Krishna.NonidenticalObjects.usedPackage
#print axioms Krishna.NonidenticalObjects.usedValue
#print axioms Krishna.NonidenticalObjects.usedValues
#print axioms Krishna.NonidenticalObjects.usedValuesLiteral
#print axioms Krishna.NonidenticalObjects.usedAlloc
#print axioms Krishna.NonidenticalObjects.used_arith
#print axioms Krishna.NonidenticalObjects.usedPackage_bounds
#print axioms Krishna.NonidenticalObjects.problem_16_2_general
#print axioms Krishna.NonidenticalObjects.problem_16_2_a
#print axioms Krishna.NonidenticalObjects.problem_16_2_a_literal
#print axioms Krishna.NonidenticalObjects.IsLPFeasible
#print axioms Krishna.NonidenticalObjects.IsLPFeasible.mk
#print axioms Krishna.NonidenticalObjects.IsLPFeasible.nonneg
#print axioms Krishna.NonidenticalObjects.IsLPFeasible.buyer
#print axioms Krishna.NonidenticalObjects.IsLPFeasible.object
#print axioms Krishna.NonidenticalObjects.IsIPFeasible
#print axioms Krishna.NonidenticalObjects.objective
#print axioms Krishna.NonidenticalObjects.pair_le_one
#print axioms Krishna.NonidenticalObjects.allocVar
#print axioms Krishna.NonidenticalObjects.allocVar_eq_one
#print axioms Krishna.NonidenticalObjects.allocVar_feasible
#print axioms Krishna.NonidenticalObjects.equation_16_11
#print axioms Krishna.NonidenticalObjects.claim_16_size
#print axioms Krishna.NonidenticalObjects.welfare_additive
#print axioms Krishna.NonidenticalObjects.claim_16_additive_alloc
#print axioms Krishna.NonidenticalObjects.claim_16_identical_alloc
#print axioms Krishna.NonidenticalObjects.IsAdjacentOnly
#print axioms Krishna.NonidenticalObjects.block
#print axioms Krishna.NonidenticalObjects.mem_block
#print axioms Krishna.NonidenticalObjects.truncValue
#print axioms Krishna.NonidenticalObjects.prefixWelfare
#print axioms Krishna.NonidenticalObjects.prefixWelfare_add_le
#print axioms Krishna.NonidenticalObjects.objectPrice
#print axioms Krishna.NonidenticalObjects.sum_objectPrice
#print axioms Krishna.NonidenticalObjects.value_le_prices
#print axioms Krishna.NonidenticalObjects.objective_le_maxWelfare
#print axioms Krishna.NonidenticalObjects.claim_16_linear_order
#print axioms Krishna.NonidenticalObjects.claim_16_linear_order_unique
#print axioms Krishna.NonidenticalObjects.adjacentPairs
#print axioms Krishna.NonidenticalObjects.adjacentValue
#print axioms Krishna.NonidenticalObjects.adjacentValue_spec
#print axioms Krishna.NonidenticalObjects.cyclePackage
#print axioms Krishna.NonidenticalObjects.cycleVar
#print axioms Krishna.NonidenticalObjects.cycleVar_feasible
#print axioms Krishna.NonidenticalObjects.objective_cycleVar
#print axioms Krishna.NonidenticalObjects.claim_16_linear_order_printed_false
#print axioms Krishna.NonidenticalObjects.claim_16_relaxation_gap
#print axioms Krishna.NonidenticalObjects.clockPay
#print axioms Krishna.NonidenticalObjects.clockPay_win
#print axioms Krishna.NonidenticalObjects.clockPay_lose
#print axioms Krishna.NonidenticalObjects.clockPay_tie
#print axioms Krishna.NonidenticalObjects.clockPay_congr
#print axioms Krishna.NonidenticalObjects.clockPay_dominant
#print axioms Krishna.NonidenticalObjects.clockPay_strict
#print axioms Krishna.NonidenticalObjects.rival
#print axioms Krishna.NonidenticalObjects.heldAfter
#print axioms Krishna.NonidenticalObjects.spentAfter
#print axioms Krishna.NonidenticalObjects.marginalB
#print axioms Krishna.NonidenticalObjects.secondPay
#print axioms Krishna.NonidenticalObjects.IsDominantSecond
#print axioms Krishna.NonidenticalObjects.IsDominantSecond.mk
#print axioms Krishna.NonidenticalObjects.IsDominantSecond.nonneg
#print axioms Krishna.NonidenticalObjects.IsDominantSecond.afford
#print axioms Krishna.NonidenticalObjects.IsDominantSecond.best
#print axioms Krishna.NonidenticalObjects.firstPay
#print axioms Krishna.NonidenticalObjects.IsSequentialEq
#print axioms Krishna.NonidenticalObjects.IsSequentialEq.mk
#print axioms Krishna.NonidenticalObjects.IsSequentialEq.nonneg
#print axioms Krishna.NonidenticalObjects.IsSequentialEq.afford
#print axioms Krishna.NonidenticalObjects.IsSequentialEq.second
#print axioms Krishna.NonidenticalObjects.IsSequentialEq.nash
#print axioms Krishna.NonidenticalObjects.IsSequentialEq.undominated
#print axioms Krishna.NonidenticalObjects.salesRevenue
#print axioms Krishna.NonidenticalObjects.isDominantSecond_iff
#print axioms Krishna.NonidenticalObjects.claim_16_second_bid
#print axioms Krishna.NonidenticalObjects.claim_16_second_bid_top
#print axioms Krishna.NonidenticalObjects.salesValues
#print axioms Krishna.NonidenticalObjects.noBudgets
#print axioms Krishna.NonidenticalObjects.exBudgets
#print axioms Krishna.NonidenticalObjects.marginalB_sales
#print axioms Krishna.NonidenticalObjects.secondPay_zero
#print axioms Krishna.NonidenticalObjects.secondPay_one
#print axioms Krishna.NonidenticalObjects.firstPay_noBudgets
#print axioms Krishna.NonidenticalObjects.noBudgets_equilibrium
#print axioms Krishna.NonidenticalObjects.claim_16_no_budgets
#print axioms Krishna.NonidenticalObjects.claim_16_no_budgets_printed_false
#print axioms Krishna.NonidenticalObjects.budgetBid
#print axioms Krishna.NonidenticalObjects.winPayTwo
#print axioms Krishna.NonidenticalObjects.winPayTwo_le
#print axioms Krishna.NonidenticalObjects.exBudgets_iff
#print axioms Krishna.NonidenticalObjects.budgetBid_iff
#print axioms Krishna.NonidenticalObjects.budgetBid_eq
#print axioms Krishna.NonidenticalObjects.firstPay_budgets
#print axioms Krishna.NonidenticalObjects.claim_16_stay_in
#print axioms Krishna.NonidenticalObjects.budgets_bidder_one
#print axioms Krishna.NonidenticalObjects.budgets_second
#print axioms Krishna.NonidenticalObjects.budgets_exists
#print axioms Krishna.NonidenticalObjects.claim_16_budgets
#print axioms Krishna.NonidenticalObjects.claim_16_budgets_printed_false
#print axioms Krishna.NonidenticalObjects.claim_16_single_object
