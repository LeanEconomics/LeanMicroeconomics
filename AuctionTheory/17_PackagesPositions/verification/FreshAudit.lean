import KrishnaNonidenticalObjects.Substitutes
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import KrishnaNonidenticalObjects.Packages
import KrishnaNonidenticalObjects.BundlingExamples
import Mathlib.Algebra.Order.Interval.Finset.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Finset.SuccPred
import KrishnaNonidenticalObjects.VCGMechanism
import KrishnaPrivateValues.EnglishAuction
import KrishnaFoundations.IncompleteInformation
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Gross substitutes

Krishna, *Auction Theory*, §17.1.2, pp. 241-242, and Problem 17.2, p. 247.

* `IsDemand x p S`: the package `S` maximises the net profit `x(S) - ∑_{a ∈ S} p_a`.
* `GrossSubstitutes`: the condition of p. 242, for nonnegative prices. `GrossSubstitutesAll` is the
  same condition for all real prices; for monotone values the two are equivalent
  (`grossSubstitutes_iff_all`).
* `grossSubstitutes_of_exchange`: a sufficient condition by exchanges of objects, which gives
  `claim_17_identical`, the case of identical objects with declining marginal values.
* `problem_17_2`: gross substitutes implies the substitutes condition (16.6).
* `claim_17_stronger`: the converse fails, so gross substitutes is strictly stronger.
-/

namespace Krishna.PackagesPositions

open Krishna.NonidenticalObjects

variable {K : Type*}

/-- The profit from the package `S` at the item prices `p` (Krishna, p. 241). -/
def netProfit (x : PackageValue K) (p : K → ℝ) (S : Finset K) : ℝ := x S - ∑ a ∈ S, p a

/-- Krishna, p. 241: `S` belongs to the demand `D(p)` of a buyer with values `x` at the item
prices `p`. -/
def IsDemand (x : PackageValue K) (p : K → ℝ) (S : Finset K) : Prop :=
  ∀ T, netProfit x p T ≤ netProfit x p S

/-- Krishna, p. 242: the *gross substitutes* condition. If prices rise from `p` to `p'`, then for
every demanded package `S` there is a package demanded at `p'` that contains all objects of `S`
whose prices did not change. Prices are nonnegative. -/
def GrossSubstitutes (x : PackageValue K) : Prop :=
  ∀ p p' : K → ℝ, (∀ a, 0 ≤ p a) → (∀ a, p a ≤ p' a) → ∀ S, IsDemand x p S →
    ∃ S', IsDemand x p' S' ∧ ∀ a ∈ S, p a = p' a → a ∈ S'

/-- The gross substitutes condition for all price vectors, also with negative prices. -/
def GrossSubstitutesAll (x : PackageValue K) : Prop :=
  ∀ p p' : K → ℝ, (∀ a, p a ≤ p' a) → ∀ S, IsDemand x p S →
    ∃ S', IsDemand x p' S' ∧ ∀ a ∈ S, p a = p' a → a ∈ S'

/-- The condition for all prices implies the one for nonnegative prices. -/
theorem GrossSubstitutesAll.nonneg {x : PackageValue K} (h : GrossSubstitutesAll x) :
    GrossSubstitutes x := fun p p' _ hp => h p p' hp

/-- There are finitely many packages, so demand is never empty. -/
theorem exists_isDemand [Finite K] (x : PackageValue K) (p : K → ℝ) : ∃ S, IsDemand x p S := by
  have := Fintype.ofFinite K
  exact Finite.exists_max fun S => netProfit x p S

variable [DecidableEq K]

/-- Adding an object to a package. -/
theorem netProfit_insert (x : PackageValue K) (p : K → ℝ) {S : Finset K} {a : K} (ha : a ∉ S) :
    netProfit x p (insert a S) = netProfit x p S + (x (insert a S) - x S) - p a := by
  rw [netProfit, netProfit, Finset.sum_insert ha]; ring

/-- Removing an object from a package. -/
theorem netProfit_erase (x : PackageValue K) (p : K → ℝ) {S : Finset K} {a : K} (ha : a ∈ S) :
    netProfit x p (S.erase a) = netProfit x p S + (x (S.erase a) - x S) + p a := by
  rw [netProfit, netProfit, ← Finset.add_sum_erase S p ha]; ring

/-- An object that is cheap enough is always demanded. -/
theorem IsDemand.mem_of_lt {x : PackageValue K} {p : K → ℝ} {S : Finset K} (h : IsDemand x p S)
    {a : K} (ha : p a < x (insert a S) - x S) : a ∈ S := by
  by_contra hn
  have := h (insert a S)
  rw [netProfit_insert x p hn] at this
  linarith

/-- An object that is too expensive is never demanded. -/
theorem IsDemand.notMem_of_lt {x : PackageValue K} {p : K → ℝ} {S : Finset K}
    (h : IsDemand x p S) {a : K} (ha : x S - x (S.erase a) < p a) : a ∉ S := by
  intro hn
  have := h (S.erase a)
  rw [netProfit_erase x p hn] at this
  linarith

/-! ### Negative prices -/

omit [DecidableEq K] in
/-- With monotone values, raising negative prices to `0` keeps every demanded package demanded. -/
theorem IsDemand.max_zero [Finite K] {x : PackageValue K} (hx : IsPackageValue x) {p : K → ℝ}
    {S : Finset K} (h : IsDemand x p S) : IsDemand x (fun a => max (p a) 0) S := by
  classical
  have := Fintype.ofFinite K
  let N : Finset K := Finset.univ.filter fun a => p a < 0
  have key : ∀ T : Finset K, N ⊆ T →
      netProfit x (fun a => max (p a) 0) T = netProfit x p T + ∑ a ∈ N, p a := by
    intro T hT
    have h1 : ∑ a ∈ T, max (p a) 0 = ∑ a ∈ T, p a - ∑ a ∈ N, p a := by
      rw [← Finset.sum_sdiff hT, ← Finset.sum_sdiff (f := p) hT, add_sub_cancel_right]
      rw [Finset.sum_eq_zero (s := N) fun a ha => max_eq_right (Finset.mem_filter.1 ha).2.le,
        add_zero]
      refine Finset.sum_congr rfl fun a ha => max_eq_left ?_
      by_contra hn
      exact (Finset.mem_sdiff.1 ha).2 (Finset.mem_filter.2 ⟨Finset.mem_univ a, not_le.1 hn⟩)
    rw [netProfit, netProfit, h1]; ring
  have hN : N ⊆ S := fun a ha => h.mem_of_lt
    ((Finset.mem_filter.1 ha).2.trans_le (sub_nonneg.2 (hx.mono _ _ (Finset.subset_insert a S))))
  intro T
  have h1 := h (T ∪ N)
  have h2 := key (T ∪ N) Finset.subset_union_right
  have h3 := key S hN
  have h4 : netProfit x (fun a => max (p a) 0) T ≤
      netProfit x (fun a => max (p a) 0) (T ∪ N) := by
    have h5 : ∑ a ∈ T ∪ N, max (p a) 0 = ∑ a ∈ T, max (p a) 0 := by
      refine (Finset.sum_subset Finset.subset_union_left fun a ha hT => ?_).symm
      exact max_eq_right (Finset.mem_filter.1 ((Finset.mem_union.1 ha).resolve_left hT)).2.le
    rw [netProfit, netProfit, h5]
    linarith [hx.mono T (T ∪ N) Finset.subset_union_left]
  linarith

omit [DecidableEq K] in
/-- For monotone values, a package demanded at the prices `max(p, 0)` can be completed to a package
demanded at `p` by the objects with a negative price. -/
theorem isDemand_of_max_zero [Finite K] {x : PackageValue K} (hx : IsPackageValue x) {p : K → ℝ}
    {S : Finset K} (h : IsDemand x (fun a => max (p a) 0) S) : ∃ T, S ⊆ T ∧ IsDemand x p T := by
  classical
  have := Fintype.ofFinite K
  let N : Finset K := Finset.univ.filter fun a => p a < 0
  refine ⟨S ∪ N, Finset.subset_union_left, ?_⟩
  obtain ⟨D, hD⟩ := exists_isDemand x p
  have h1 := h D
  have h2 : ∀ T : Finset K, netProfit x (fun a => max (p a) 0) T + ∑ a ∈ T, max (p a) 0 = x T :=
    fun T => by rw [netProfit]; ring
  have h3 : ∑ a ∈ D, p a ≥ ∑ a ∈ D, max (p a) 0 + ∑ a ∈ N, p a := by
    have : ∑ a ∈ D, p a = ∑ a ∈ D, max (p a) 0 + ∑ a ∈ D, min (p a) 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [max_add_min, add_zero]
    have h4 : ∑ a ∈ D, min (p a) 0 ≥ ∑ a ∈ D ∪ N, min (p a) 0 := by
      rw [ge_iff_le, ← Finset.sum_sdiff (Finset.subset_union_left (s₁ := D) (s₂ := N))]
      have := Finset.sum_nonpos (s := (D ∪ N) \ D) (f := fun a => min (p a) 0)
        fun a _ => min_le_right _ _
      linarith
    have h5 : ∑ a ∈ D ∪ N, min (p a) 0 = ∑ a ∈ N, p a := by
      rw [← Finset.sum_subset (Finset.subset_union_right (s₁ := D) (s₂ := N)) fun a _ hn => ?_]
      · exact Finset.sum_congr rfl fun a ha => min_eq_left (Finset.mem_filter.1 ha).2.le
      · refine min_eq_right ?_
        by_contra hc
        exact hn (Finset.mem_filter.2 ⟨Finset.mem_univ a, not_le.1 hc⟩)
    linarith
  have h6 : ∑ a ∈ S ∪ N, p a = ∑ a ∈ S, max (p a) 0 + ∑ a ∈ N, p a := by
    rw [← Finset.sdiff_union_self_eq_union, Finset.sum_union Finset.sdiff_disjoint]
    congr 1
    rw [← Finset.sum_subset (Finset.sdiff_subset (s := S) (t := N)) fun a ha hn => ?_]
    · refine Finset.sum_congr rfl fun a ha => (max_eq_left ?_).symm
      by_contra hc
      exact (Finset.mem_sdiff.1 ha).2 (Finset.mem_filter.2 ⟨Finset.mem_univ a, not_le.1 hc⟩)
    · have : a ∈ N := by
        by_contra hc
        exact hn (Finset.mem_sdiff.2 ⟨ha, hc⟩)
      exact max_eq_right (Finset.mem_filter.1 this).2.le
  intro T
  refine (hD T).trans ?_
  have h7 := hx.mono S (S ∪ N) Finset.subset_union_left
  have h8 := h2 D
  have h9 := h2 S
  rw [netProfit, netProfit]
  linarith

omit [DecidableEq K] in
/-- For monotone values it does not matter whether negative prices are allowed in the gross
substitutes condition. -/
theorem grossSubstitutes_iff_all [Finite K] {x : PackageValue K} (hx : IsPackageValue x) :
    GrossSubstitutes x ↔ GrossSubstitutesAll x := by
  classical
  refine ⟨fun h p p' hp S hS => ?_, GrossSubstitutesAll.nonneg⟩
  obtain ⟨S', hS', hsub⟩ := h (fun a => max (p a) 0) (fun a => max (p' a) 0)
    (fun a => le_max_right _ _) (fun a => max_le_max (hp a) le_rfl) S (hS.max_zero hx)
  obtain ⟨T, hT, hd⟩ := isDemand_of_max_zero hx hS'
  exact ⟨T, hd, fun a ha he => hT (hsub a ha (by rw [he]))⟩

/-! ### Exchanges of objects -/

/-- An exchange property: if `a` is in `S` but not in `T`, then either giving `a` to `T` or swapping
`a` for some object of `T` that is not in `S` does not lower the total value of the two packages. -/
def HasExchange (x : PackageValue K) : Prop :=
  ∀ (S T : Finset K) (a : K), a ∈ S → a ∉ T →
    x S + x T ≤ x (S.erase a) + x (insert a T) ∨
      ∃ b ∈ T, b ∉ S ∧ x S + x T ≤ x (insert b (S.erase a)) + x (insert a (T.erase b))

/-- The exchange property implies the gross substitutes condition, for all prices. -/
theorem grossSubstitutes_of_exchange [Finite K] {x : PackageValue K} (h : HasExchange x) :
    GrossSubstitutesAll x := by
  classical
  have := Fintype.ofFinite K
  intro p p' hp S hS
  let E : Finset K := S.filter fun a => p a = p' a
  obtain ⟨T, hT, hmax⟩ := (Finset.univ.filter fun T => IsDemand x p' T).exists_max_image
    (fun T => (E ∩ T).card) (by
      obtain ⟨T, hT⟩ := exists_isDemand x p'
      exact ⟨T, by simpa using hT⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT hmax
  refine ⟨T, hT, fun a ha he => ?_⟩
  by_contra hn
  have haE : a ∈ E := Finset.mem_filter.2 ⟨ha, he⟩
  rcases h S T a ha hn with h1 | ⟨b, hb, hbS, h1⟩
  · have h2 := hS (S.erase a)
    have h3 := netProfit_erase x p ha
    have h4 := netProfit_insert x p' hn
    have h5 : IsDemand x p' (insert a T) := fun U => (hT U).trans (by linarith)
    have h6 := hmax _ h5
    rw [Finset.inter_insert_of_mem haE, Finset.card_insert_of_notMem (by simp [hn])] at h6
    omega
  · have hba : b ≠ a := fun h => hn (h ▸ hb)
    have h2 := hS (insert b (S.erase a))
    rw [netProfit_insert x p (by simp [hbS]), netProfit_erase x p ha] at h2
    have h4 := netProfit_insert x p' (S := T.erase b) (a := a) (by simp [hn])
    rw [netProfit_erase x p' hb] at h4
    have h5 : IsDemand x p' (insert a (T.erase b)) := fun U =>
      (hT U).trans (by linarith [hp b])
    have h6 := hmax _ h5
    have h7 : E ∩ T.erase b = E ∩ T := by
      ext c
      simp only [Finset.mem_inter, Finset.mem_erase]
      refine ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun hc => ?_, h.2⟩⟩
      exact hbS (hc ▸ (Finset.mem_filter.1 h.1).1)
    rw [Finset.inter_insert_of_mem haE, h7, Finset.card_insert_of_notMem (by simp [hn])] at h6
    omega

/-- Declining marginal values, compared at a distance. -/
theorem marginal_antitone {n : ℕ} {f : ℕ → ℝ}
    (hf : ∀ k, k + 2 ≤ n → f (k + 2) - f (k + 1) ≤ f (k + 1) - f k) {j k : ℕ} (hjk : j ≤ k)
    (hk : k + 1 ≤ n) : f (k + 1) - f k ≤ f (j + 1) - f j := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (hf k hk).trans (ih (by omega))

/-- Identical objects with declining marginal values have the exchange property. -/
theorem hasExchange_identical [Fintype K] {f : ℕ → ℝ}
    (hf : ∀ k, k + 2 ≤ Fintype.card K → f (k + 2) - f (k + 1) ≤ f (k + 1) - f k) :
    HasExchange fun S : Finset K => f S.card := by
  intro S T a ha hn
  have hpos : 0 < S.card := Finset.card_pos.2 ⟨a, ha⟩
  have hS := Finset.card_le_univ S
  rcases lt_or_ge T.card S.card with hlt | hge
  · left
    beta_reduce
    rw [Finset.card_erase_of_mem ha, Finset.card_insert_of_notMem hn]
    have h := marginal_antitone hf (j := T.card) (k := S.card - 1) (by omega) (by omega)
    rw [Nat.sub_add_cancel hpos] at h
    linarith
  · right
    have : ∃ b ∈ T, b ∉ S := by
      by_contra hc
      have hsub : T ⊆ S := fun b hb => by
        by_contra h
        exact hc ⟨b, hb, h⟩
      exact hn (Finset.eq_of_subset_of_card_le hsub hge ▸ ha)
    obtain ⟨b, hb, hbS⟩ := this
    refine ⟨b, hb, hbS, le_of_eq ?_⟩
    beta_reduce
    rw [Finset.card_insert_of_notMem (by simp [hbS]), Finset.card_erase_of_mem ha,
      Finset.card_insert_of_notMem (by simp [hn]), Finset.card_erase_of_mem hb,
      Nat.sub_add_cancel hpos, Nat.sub_add_cancel (Finset.card_pos.2 ⟨b, hb⟩)]

omit [DecidableEq K] in
/-- The value vector `0` satisfies the gross substitutes condition. -/
theorem grossSubstitutes_zero [Finite K] : GrossSubstitutesAll (0 : PackageValue K) := by
  classical exact grossSubstitutes_of_exchange fun _ _ _ _ _ => Or.inl le_rfl

omit [DecidableEq K] in
/-- Additive values satisfy the gross substitutes condition. -/
theorem grossSubstitutes_additive [Finite K] {x : PackageValue K} (hx : IsAdditive x) :
    GrossSubstitutesAll x := by
  classical
  refine grossSubstitutes_of_exchange fun S T a ha hn => Or.inl (le_of_eq ?_)
  rw [hx S, hx T, hx (S.erase a), hx (insert a T), Finset.sum_insert hn,
    ← Finset.add_sum_erase S _ ha]
  ring

/-! ### Problem 17.2 -/

omit [DecidableEq K] in
/-- Two values differ by less than this bound. -/
theorem exists_bound [Finite K] (x : PackageValue K) : ∃ M : ℝ, ∀ S T, x S - x T < M := by
  have := Fintype.ofFinite K
  obtain ⟨S, hS⟩ := Finite.exists_max x
  obtain ⟨T, hT⟩ := Finite.exists_min x
  exact ⟨x S - x T + 1, fun U V => by linarith [hS U, hT V]⟩

/-- **Problem 17.2** (Krishna, p. 247) without monotone values: the gross substitutes condition for
all prices implies the substitutes condition (16.6). -/
theorem problem_17_2_all [Finite K] {x : PackageValue K} (h : GrossSubstitutesAll x) :
    IsSubstitutes x := by
  classical
  intro a S T haS haT hST
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨M, hM⟩ := exists_bound x
  obtain ⟨r, h1, h2⟩ := exists_between hlt
  let p : K → ℝ := fun b => if b = a then r else if b ∈ T then -M else M
  let p' : K → ℝ := fun b => if b = a then r else if b ∈ S then -M else M
  have hM0 : 0 < M := by simpa using hM ∅ ∅
  have hpa : p a = r := by simp [p]
  have hpa' : p' a = r := by simp [p']
  have hpp : ∀ b, p b ≤ p' b := fun b => by
    simp only [p, p']
    split_ifs with h1 h2 h3 h3
    · exact le_rfl
    · exact le_rfl
    · linarith
    · exact absurd (hST.subset h3) h2
    · exact le_rfl
  obtain ⟨U, hU⟩ := exists_isDemand x p
  have hTU : T ⊆ U := fun b hb => hU.mem_of_lt (by
    have : p b = -M := by simp [p, hb, ne_of_mem_of_not_mem hb haT]
    rw [this]
    linarith [hM U (insert b U)])
  have hUT : U ⊆ insert a T := fun b hb => by
    by_contra hn
    simp only [Finset.mem_insert, not_or] at hn
    refine hU.notMem_of_lt ?_ hb
    have : p b = M := by simp [p, hn]
    rw [this]
    exact hM _ _
  have hD : IsDemand x p (insert a T) := by
    by_cases haU : a ∈ U
    · rwa [← Finset.Subset.antisymm hUT (Finset.insert_subset haU hTU)]
    · have : U = T := Finset.Subset.antisymm (fun b hb =>
        (Finset.mem_insert.1 (hUT hb)).resolve_left fun h => haU (h ▸ hb)) hTU
      intro V
      refine (hU V).trans ?_
      rw [this, netProfit_insert x p haT, hpa]
      linarith
  obtain ⟨V, hV, hsub⟩ := h p p' hpp _ hD
  have haV : a ∈ V := hsub a (Finset.mem_insert_self a T) (hpa.trans hpa'.symm)
  have hSV : S ⊆ V := fun b hb => hsub b (Finset.mem_insert_of_mem (hST.subset hb)) (by
    simp [p, p', hb, hST.subset hb])
  have hVS : V ⊆ insert a S := fun b hb => by
    by_contra hn
    simp only [Finset.mem_insert, not_or] at hn
    refine hV.notMem_of_lt ?_ hb
    have : p' b = M := by simp [p', hn]
    rw [this]
    exact hM _ _
  rw [Finset.Subset.antisymm hVS (Finset.insert_subset haV hSV)] at hV
  have := hV S
  rw [netProfit_insert x p' haS, hpa'] at this
  linarith

/-- **Problem 17.2** (Krishna, p. 247): the gross substitutes condition implies the substitutes
condition (16.6), and equivalently the submodularity (16.7) of the values. Values are monotone, as
in Chapter 16. -/
theorem problem_17_2 [Finite K] {x : PackageValue K} (hx : IsPackageValue x)
    (h : GrossSubstitutes x) : IsSubstitutes x ∧ IsSubmodular x := by
  have := problem_17_2_all ((grossSubstitutes_iff_all hx).1 h)
  exact ⟨this, (equation_16_7 x).1 this⟩

omit [DecidableEq K] in
/-- **Claim** (Krishna, p. 242): if the objects are identical, the gross substitutes condition holds
if and only if marginal values decline. -/
theorem claim_17_identical [Fintype K] (f : ℕ → ℝ) :
    GrossSubstitutesAll (fun S : Finset K => f S.card) ↔
      ∀ k, k + 2 ≤ Fintype.card K → f (k + 2) - f (k + 1) ≤ f (k + 1) - f k := by
  classical exact ⟨fun h => (claim_16_identical f).1 (problem_17_2_all h),
    fun h => grossSubstitutes_of_exchange (hasExchange_identical h)⟩

/-! ### The converse fails -/

/-- Values of three objects that are submodular but violate the gross substitutes condition: single
objects are worth `8`, the pairs `16`, `12`, `12` and all three objects `16`. -/
def threeGoods : PackageValue (Fin 3) := fun S =>
  if S = ∅ then 0 else if S.card = 1 then 8 else if S = {0, 2} ∨ S = {1, 2} then 12 else 16

/-- **Claim** (Krishna, p. 242): the gross substitutes condition is strictly stronger than the
substitutes condition (16.6). There are monotone values with `x(∅) = 0` that satisfy (16.6) but not
the gross substitutes condition: when the first object becomes more expensive, demand switches from
the first two objects to the third, although the price of the second did not change. -/
theorem claim_17_stronger :
    IsPackageValue threeGoods ∧ IsSubstitutes threeGoods ∧ ¬ GrossSubstitutes threeGoods := by
  have v : ∀ S : Finset (Fin 3), threeGoods S = ((if S = ∅ then 0 else if S.card = 1 then 8
      else if S = {0, 2} ∨ S = {1, 2} then 12 else 16 : ℤ) : ℝ) := by
    intro S; unfold threeGoods; split_ifs <;> norm_num
  refine ⟨⟨by simp [threeGoods], fun S T h => ?_⟩, fun a S T haS haT hST => ?_, fun h => ?_⟩
  · rw [v, v, Int.cast_le]
    revert S T
    decide
  · rw [v, v, v, v, ← Int.cast_sub, ← Int.cast_sub, Int.cast_le]
    revert a S T
    decide
  · have n : ∀ (q : Fin 3 → ℤ) (S : Finset (Fin 3)), netProfit threeGoods (fun a => (q a : ℝ)) S =
        (((if S = ∅ then 0 else if S.card = 1 then 8 else if S = {0, 2} ∨ S = {1, 2} then 12
          else 16) - ∑ a ∈ S, q a : ℤ) : ℝ) := by
      intro q S; rw [netProfit, v]; push_cast; rfl
    obtain ⟨S', hS', hsub⟩ := h (fun a => ((![6, 6, 5] : Fin 3 → ℤ) a : ℝ))
      (fun a => ((![8, 6, 5] : Fin 3 → ℤ) a : ℝ))
      (fun a => by fin_cases a <;> simp) (fun a => by fin_cases a <;> norm_num) {0, 1} (fun T => by
        rw [n, n, Int.cast_le]
        revert T
        decide)
    have h1 : (1 : Fin 3) ∈ S' := hsub 1 (by simp) (by simp)
    have h2 := hS' {2}
    rw [n, n, Int.cast_le] at h2
    clear hS' hsub
    revert S'
    decide

end Krishna.PackagesPositions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The indirect utility of packages

Preparation for Lemma 17.1 of Krishna, *Auction Theory*, p. 242.

* `indirectUtility x p`: the maximal profit `V(p) = max_S (x(S) - ∑_{a ∈ S} p_a)` at item prices.
* `indirectUtility_drop`: under the gross substitutes condition, raising the price of an object
  costs the buyer more if the other prices are higher.
* `indirectUtility_submodular`: hence `V` is submodular in the prices.
-/

namespace Krishna.PackagesPositions

open Krishna.NonidenticalObjects

variable {K : Type*} [Finite K]

/-- The maximal profit of a buyer with values `x` at the item prices `p`. -/
noncomputable def indirectUtility (x : PackageValue K) (p : K → ℝ) : ℝ :=
  ⨆ S : Finset K, netProfit x p S

/-- No package gives more than the maximal profit. -/
theorem netProfit_le (x : PackageValue K) (p : K → ℝ) (S : Finset K) :
    netProfit x p S ≤ indirectUtility x p := by
  have := Fintype.ofFinite K
  exact le_ciSup (f := fun S => netProfit x p S) (Set.finite_range _).bddAbove S

/-- Demanded packages attain the maximal profit. -/
theorem IsDemand.eq_indirect {x : PackageValue K} {p : K → ℝ} {S : Finset K}
    (h : IsDemand x p S) : indirectUtility x p = netProfit x p S :=
  le_antisymm (ciSup_le h) (netProfit_le x p S)

omit [Finite K] in
/-- A bound on all profits bounds the maximal profit. -/
theorem indirectUtility_le {x : PackageValue K} {p : K → ℝ} {c : ℝ}
    (h : ∀ S, netProfit x p S ≤ c) : indirectUtility x p ≤ c := ciSup_le h

/-- The maximal profit is nonnegative, since a buyer can buy nothing. -/
theorem indirectUtility_nonneg {x : PackageValue K} (hx : x ∅ = 0) (p : K → ℝ) :
    0 ≤ indirectUtility x p := by
  have := netProfit_le x p ∅
  simpa [netProfit, hx] using this

/-- The maximal profit falls if prices rise. -/
theorem indirectUtility_anti (x : PackageValue K) {p q : K → ℝ} (h : ∀ a, p a ≤ q a) :
    indirectUtility x q ≤ indirectUtility x p :=
  indirectUtility_le fun S => le_trans
    (sub_le_sub_left (Finset.sum_le_sum fun a _ => h a) _) (netProfit_le x p S)

variable [DecidableEq K]

omit [Finite K] in
/-- The price of a package that does not contain `a` does not depend on the price of `a`. -/
theorem netProfit_update_of_notMem (x : PackageValue K) (p : K → ℝ) {S : Finset K} {a : K}
    (ha : a ∉ S) (t : ℝ) : netProfit x (Function.update p a t) S = netProfit x p S := by
  rw [netProfit, netProfit, Finset.sum_congr rfl fun b hb =>
    Function.update_of_ne (ne_of_mem_of_not_mem hb ha) t p]

omit [Finite K] in
/-- A package with `a` costs `t - p_a` more if the price of `a` changes to `t`. -/
theorem netProfit_update_of_mem (x : PackageValue K) (p : K → ℝ) {S : Finset K} {a : K}
    (ha : a ∈ S) (t : ℝ) :
    netProfit x (Function.update p a t) S = netProfit x p S - (t - p a) := by
  have h : ∑ b ∈ S.erase a, Function.update p a t b = ∑ b ∈ S.erase a, p b :=
    Finset.sum_congr rfl fun b hb => Function.update_of_ne (Finset.ne_of_mem_erase hb) t p
  rw [netProfit, netProfit, ← Finset.add_sum_erase S _ ha, ← Finset.add_sum_erase S p ha, h,
    Function.update_self]
  ring

/-- Raising one price by `t - p_a` lowers the maximal profit by at most that much. -/
theorem indirectUtility_update_ge (x : PackageValue K) (p : K → ℝ) {a : K} {t : ℝ}
    (ht : p a ≤ t) :
    indirectUtility x p - (t - p a) ≤ indirectUtility x (Function.update p a t) := by
  obtain ⟨S, hS⟩ := exists_isDemand x p
  rw [hS.eq_indirect]
  refine le_trans ?_ (netProfit_le x _ S)
  by_cases ha : a ∈ S
  · rw [netProfit_update_of_mem x p ha]
  · rw [netProfit_update_of_notMem x p ha]; linarith

/-- Under the gross substitutes condition, an increase of the price of `a` costs more if the prices
of the other objects are higher. -/
theorem indirectUtility_drop {x : PackageValue K} (hx : GrossSubstitutes x) {p p' : K → ℝ}
    (h0 : ∀ a, 0 ≤ p a) (hp : ∀ a, p a ≤ p' a) {a : K} (ha : p a = p' a) {r : ℝ} (hr : p a ≤ r) :
    indirectUtility x p - indirectUtility x (Function.update p a r) ≤
      indirectUtility x p' - indirectUtility x (Function.update p' a r) := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨s, h1, h2⟩ := exists_between hlt
  have hup : ∀ (q : K → ℝ) {t u : ℝ}, t ≤ u →
      ∀ b, Function.update q a t b ≤ Function.update q a u b := fun q t u htu b => by
    by_cases hb : b = a
    · subst hb; simpa using htu
    · simp [Function.update_of_ne hb]
  have hs0 : 0 < s := by
    refine lt_of_le_of_lt (sub_nonneg.2 (indirectUtility_anti x fun b => ?_)) h1
    by_cases hb : b = a
    · subst hb; simpa [← ha] using hr
    · simp [Function.update_of_ne hb]
  have hsr : p a + s ≤ r := by
    have := indirectUtility_update_ge x p hr
    linarith
  obtain ⟨S, hS⟩ := exists_isDemand x (Function.update p a (p a + s))
  have haS : a ∈ S := by
    by_contra hn
    have e1 := hS.eq_indirect
    rw [netProfit_update_of_notMem x p hn] at e1
    have e2 := netProfit_le x (Function.update p a r) S
    rw [netProfit_update_of_notMem x p hn] at e2
    have e3 := indirectUtility_update_ge x p (a := a) (t := p a + s) (by linarith)
    linarith
  obtain ⟨S', hS', hsub⟩ := hx _ (Function.update p' a (p a + s)) (fun b => by
      by_cases hb : b = a
      · subst hb; simpa using add_nonneg (h0 b) hs0.le
      · simpa [Function.update_of_ne hb] using h0 b) (fun b => by
      by_cases hb : b = a
      · subst hb; simp
      · simpa [Function.update_of_ne hb] using hp b) S hS
  have haS' : a ∈ S' := hsub a haS (by simp)
  have e1 := hS'.eq_indirect
  rw [netProfit_update_of_mem x p' haS'] at e1
  have e2 := netProfit_le x p' S'
  have e3 := indirectUtility_anti x (hup p' hsr)
  linarith

omit [DecidableEq K] in
/-- Under the gross substitutes condition the maximal profit is a submodular function of the
prices, on the nonnegative prices. -/
theorem indirectUtility_submodular {x : PackageValue K} (hx : GrossSubstitutes x) {p q : K → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a) :
    indirectUtility x (fun a => max (p a) (q a)) + indirectUtility x (fun a => min (p a) (q a)) ≤
      indirectUtility x p + indirectUtility x q := by
  classical
  have := Fintype.ofFinite K
  have key : ∀ A : Finset K,
      indirectUtility x (fun a => min (p a) (q a)) -
          indirectUtility x (fun a => if a ∈ A then p a else min (p a) (q a)) ≤
        indirectUtility x q - indirectUtility x (fun a => if a ∈ A then max (p a) (q a)
          else q a) := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp
    | insert a A ha ih =>
      have e1 : (fun b => if b ∈ insert a A then p b else min (p b) (q b)) =
          Function.update (fun b => if b ∈ A then p b else min (p b) (q b)) a (p a) := by
        funext b
        by_cases hb : b = a
        · subst hb; simp
        · simp [hb]
      have e2 : (fun b => if b ∈ insert a A then max (p b) (q b) else q b) =
          Function.update (fun b => if b ∈ A then max (p b) (q b) else q b) a
            (max (p a) (q a)) := by
        funext b
        by_cases hb : b = a
        · subst hb; simp
        · simp [hb]
      rw [e1, e2]
      rcases le_total (p a) (q a) with h | h
      · have e3 : (min (p a) (q a)) = p a := min_eq_left h
        rw [Function.update_eq_self_iff.2 (by simp [ha, e3]),
          Function.update_eq_self_iff.2 (by simp [ha, max_eq_right h])]
        exact ih
      · rw [max_eq_left h]
        have := indirectUtility_drop hx (a := a) (r := p a)
          (p := fun b => if b ∈ A then p b else min (p b) (q b))
          (p' := fun b => if b ∈ A then max (p b) (q b) else q b)
          (fun b => by
            split_ifs
            · exact hp b
            · exact le_min (hp b) (hq b))
          (fun b => by
            split_ifs
            · exact le_max_left _ _
            · exact min_le_right _ _)
          (by simp [ha, min_eq_right h]) (by simp [ha])
        linarith
  have := key Finset.univ
  simp only [Finset.mem_univ, ↓reduceIte] at this
  linarith

end Krishna.PackagesPositions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Prices that nearly support an efficient allocation

Preparation for Lemma 17.1 of Krishna, *Auction Theory*, p. 242.

If all buyers satisfy the gross substitutes condition and one of them has no use for the objects,
then for every `ε > 0` there are nonnegative item prices and an allocation in which the package of
each buyer is optimal for him up to `ε` times the number of objects (`exists_near_equilibrium`).
This is the ascending process of Kelso and Crawford. All objects are assigned to the buyer without
use for them at price `0`. A buyer can keep his objects at their prices `p_a`, and has to pay
`p_a + ε` for the others. By the gross substitutes condition some package demanded at these prices
contains what he already has, so nobody ever returns an object. When a buyer takes over objects,
their prices rise by `ε`. Prices are bounded by the marginal values, so the process stops.
-/

namespace Krishna.PackagesPositions

open Krishna.NonidenticalObjects

variable {ι K : Type*} [DecidableEq ι]

/-- The prices that buyer `i` faces if `σ` assigns the objects: those he has cost `p_a`, the others
`p_a + ε`. -/
def facedPrice (ε : ℝ) (p : K → ℝ) (σ : K → ι) (i : ι) (a : K) : ℝ :=
  if σ a = i then p a else p a + ε

/-- The state of the ascending process: every buyer demands some package that contains all the
objects assigned to him, at the prices he faces. -/
structure IsProcessState (x : ι → PackageValue K) (ε : ℝ) (p : K → ℝ) (σ : K → ι) : Prop where
  nonneg : ∀ a, 0 ≤ p a
  keep : ∀ i, ∃ T, IsDemand (x i) (facedPrice ε p σ i) T ∧ ∀ a, σ a = i → a ∈ T

/-- The process can start at zero prices, with all objects assigned to a buyer who has no use for
them. -/
theorem processState_start [Finite K] {x : ι → PackageValue K} {i₀ : ι} (h : x i₀ = 0) (ε : ℝ) :
    IsProcessState x ε 0 fun _ => i₀ := by
  have := Fintype.ofFinite K
  refine ⟨fun a => le_rfl, fun i => ?_⟩
  by_cases hi : i₀ = i
  · subst hi
    refine ⟨Finset.univ, fun T => ?_, fun a _ => Finset.mem_univ a⟩
    simp [netProfit, h, facedPrice]
  · obtain ⟨T, hT⟩ := exists_isDemand (x i) (facedPrice ε 0 (fun _ : K => i₀) i)
    exact ⟨T, hT, fun a ha => absurd ha hi⟩

/-- One step of the process: if the package of some buyer is not optimal for him, he takes over
objects from others, and the sum of the prices rises by at least `ε`. -/
theorem processState_step [Fintype K] {x : ι → PackageValue K}
    (hx : ∀ i, GrossSubstitutes (x i)) {ε : ℝ} (hε : 0 < ε) {p : K → ℝ} {σ : K → ι}
    (h : IsProcessState x ε p σ) {i : ι}
    (hi : ¬ IsDemand (x i) (facedPrice ε p σ i) (Finset.univ.filter fun a => σ a = i)) :
    ∃ p' σ', IsProcessState x ε p' σ' ∧ ∑ a, p a + ε ≤ ∑ a, p' a := by
  classical
  obtain ⟨T, hT, hsub⟩ := h.keep i
  have hne : ∃ b ∈ T, σ b ≠ i := by
    by_contra hc
    refine hi ?_
    have : (Finset.univ.filter fun a => σ a = i) = T := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hsub a, fun ha => ?_⟩
      by_contra hn
      exact hc ⟨a, ha, hn⟩
    rw [this]; exact hT
  let σ' : K → ι := fun a => if a ∈ T then i else σ a
  let p' : K → ℝ := fun a => if a ∈ T ∧ σ a ≠ i then p a + ε else p a
  have hp' : ∀ a, p a ≤ p' a := fun a => by
    simp only [p']; split_ifs <;> linarith
  refine ⟨p', σ', ⟨fun a => (h.nonneg a).trans (hp' a), fun j => ?_⟩, ?_⟩
  · by_cases hj : j = i
    · subst hj
      have he : facedPrice ε p' σ' j = facedPrice ε p σ j := by
        funext a
        simp only [facedPrice, p', σ']
        by_cases ha : a ∈ T
        · by_cases hs : σ a = j <;> simp [ha, hs]
        · have hs : σ a ≠ j := fun hs => ha (hsub a hs)
          simp [ha, hs]
      rw [he]
      refine ⟨T, hT, fun a ha => ?_⟩
      by_contra hn
      simp only [σ', hn, ↓reduceIte] at ha
      exact hn (hsub a ha)
    · obtain ⟨U, hU, hUs⟩ := h.keep j
      obtain ⟨U', hU', hs⟩ := hx j (facedPrice ε p σ j) (facedPrice ε p' σ' j)
        (fun a => by
          have := h.nonneg a
          simp only [facedPrice]; split_ifs <;> linarith)
        (fun a => by
          have := hp' a
          simp only [facedPrice]
          split_ifs with h1 h2
          · exact this
          · linarith
          · rename_i h2
            simp only [σ'] at h2
            by_cases ha : a ∈ T
            · simp only [ha, ↓reduceIte] at h2
              exact absurd h2.symm hj
            · simp only [ha, ↓reduceIte] at h2
              exact absurd h2 h1
          · linarith) U hU
      refine ⟨U', hU', fun a ha => ?_⟩
      have haT : a ∉ T := fun hc => by
        simp only [σ', hc, ↓reduceIte] at ha
        exact hj ha.symm
      have ha' : σ a = j := by simpa only [σ', haT, ↓reduceIte] using ha
      exact hs a (hUs a ha') (by simp [facedPrice, ha', ha, p', haT])
  · obtain ⟨b, hb, hbi⟩ := hne
    rw [← Finset.add_sum_erase _ p (Finset.mem_univ b),
      ← Finset.add_sum_erase _ p' (Finset.mem_univ b)]
    have h1 : p' b = p b + ε := by simp [p', hb, hbi]
    have h2 : ∑ a ∈ Finset.univ.erase b, p a ≤ ∑ a ∈ Finset.univ.erase b, p' a :=
      Finset.sum_le_sum fun a _ => hp' a
    linarith

variable [Fintype ι]

omit [DecidableEq ι] in
/-- **Approximate competitive equilibrium.** If all buyers satisfy the gross substitutes condition
and buyer `i₀` has no use for the objects, then for every `ε > 0` there are nonnegative item prices
and an allocation such that the package of every buyer is optimal for him up to `ε` times the number
of objects. -/
theorem exists_near_equilibrium [Fintype K] [DecidableEq K] {x : ι → PackageValue K}
    (hx : ∀ i, GrossSubstitutes (x i)) {i₀ : ι} (h0 : x i₀ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : K → ℝ, (∀ a, 0 ≤ p a) ∧ ∃ A : Allocation ι K,
      ∀ i, indirectUtility (x i) p ≤ netProfit (x i) p (A.1 i) + ε * Fintype.card K := by
  classical
  choose M hM using fun i => exists_bound (x i)
  have hM0 : ∀ i, 0 < M i := fun i => by simpa using hM i ∅ ∅
  have hbd : ∀ p σ, IsProcessState x ε p σ → ∑ a, p a ≤ Fintype.card K * ∑ i, M i := by
    intro p σ h
    have : ∀ a, p a ≤ ∑ i, M i := fun a => by
      obtain ⟨T, hT, hsub⟩ := h.keep (σ a)
      have h1 : p a ≤ M (σ a) := by
        by_contra hc
        refine hT.notMem_of_lt (a := a) ?_ (hsub a rfl)
        have he : facedPrice ε p σ (σ a) a = p a := by simp [facedPrice]
        rw [he]
        exact (hM _ _ _).trans (not_le.1 hc)
      exact h1.trans (Finset.single_le_sum (fun i _ => (hM0 i).le) (Finset.mem_univ _))
    calc ∑ a, p a ≤ ∑ _a : K, ∑ i, M i := Finset.sum_le_sum fun a _ => this a
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hstep : ∀ n : ℕ, ∃ p σ, IsProcessState x ε p σ ∧
      ((∀ i, IsDemand (x i) (facedPrice ε p σ i) (Finset.univ.filter fun a => σ a = i)) ∨
        n * ε ≤ ∑ a, p a) := by
    intro n
    induction n with
    | zero => exact ⟨0, _, processState_start h0 ε, Or.inr (by simp)⟩
    | succ n ih =>
      obtain ⟨p, σ, h, hor⟩ := ih
      by_cases hf : ∀ i, IsDemand (x i) (facedPrice ε p σ i) (Finset.univ.filter fun a => σ a = i)
      · exact ⟨p, σ, h, Or.inl hf⟩
      · obtain ⟨i, hi⟩ := not_forall.1 hf
        obtain ⟨p', σ', h', hs⟩ := processState_step hx hε h hi
        refine ⟨p', σ', h', Or.inr ?_⟩
        have := hor.resolve_left hf
        push_cast
        linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((Fintype.card K * ∑ i, M i) / ε)
  obtain ⟨p, σ, h, hor⟩ := hstep n
  have hfin := hor.resolve_right fun hc => by
    rw [div_lt_iff₀ hε] at hn
    linarith [hbd p σ h]
  refine ⟨p, h.nonneg, ofAssign σ, fun i => indirectUtility_le fun T => ?_⟩
  have h1 := hfin i T
  have h2 : netProfit (x i) (facedPrice ε p σ i) (Finset.univ.filter fun a => σ a = i) =
      netProfit (x i) p ((ofAssign σ).1 i) := by
    simp only [netProfit, ofAssign]
    congr 1
    exact Finset.sum_congr rfl fun a ha => by simp [facedPrice, (Finset.mem_filter.1 ha).2]
  have h3 : netProfit (x i) p T - ε * Fintype.card K ≤ netProfit (x i) (facedPrice ε p σ i) T := by
    have h4 : ∑ a ∈ T, facedPrice ε p σ i a ≤ ∑ a ∈ T, p a + T.card * ε := by
      rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      simp only [facedPrice]; split_ifs <;> linarith
    have h5 : (T.card : ℝ) * ε ≤ Fintype.card K * ε :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ T) hε.le
    rw [netProfit, netProfit]
    linarith
  linarith

end Krishna.PackagesPositions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The surplus of coalitions of bidders

Krishna, *Auction Theory*, §17.1.2, p. 242, and Problem 17.4, p. 248.

* `surplus x I` is the book's `w(I)`: the maximum over the allocations `S` of all the objects to all
  the bidders of `∑_{i ∈ I} xⁱ(Sⁱ)`. Objects that go to bidders outside `I` add nothing.
* `surplus_univ`, `surplus_erase`: `w(N) = W(x)` and `w(N \ i) = W(0, x⁻ⁱ)`.
* `equation_17_1`: the payoff in the VCG mechanism is `w(N) - w(N \ i)`.
* `lemma_17_1`: if all bidders satisfy the gross substitutes condition, `w` is submodular. The book
  omits the proof.
* `problem_17_4`: the case of identical objects and identical buyers.

**The proof of Lemma 17.1.** For nonnegative item prices `p` the *dual value*
`∑_{i ∈ I} Vᵢ(p) + ∑_a p_a`, where `Vᵢ` is the maximal profit at the prices `p`, is at least `w(I)`.
If `I` is not the set of all bidders, the dual value is arbitrarily close to `w(I)` for some prices
(`exists_dual_price`), by the ascending process of the module `PriceProcess`. Take such prices `p`
for `I ∪ i` and `q` for `I ∪ j`. Then the prices `max(p, q)` for `I ∪ i ∪ j` and `min(p, q)` for `I`
give the inequality, since each `Vᵢ` is submodular and falls if prices rise. Monotone values are not
needed.
-/

namespace Krishna.PackagesPositions

open Krishna.NonidenticalObjects

variable {ι K : Type*} [Fintype ι] [Fintype K] [DecidableEq K]

/-- Krishna, p. 242: the maximal surplus `w(I)` attainable by the bidders in `I` from an optimal
allocation of all the objects. -/
noncomputable def surplus (x : ι → PackageValue K) (I : Finset ι) : ℝ :=
  ⨆ A : Allocation ι K, ∑ i ∈ I, x i (A.1 i)

/-- No allocation gives the bidders in `I` more than `w(I)`. -/
theorem le_surplus (x : ι → PackageValue K) (I : Finset ι) (A : Allocation ι K) :
    ∑ i ∈ I, x i (A.1 i) ≤ surplus x I := by
  classical
  exact le_ciSup (f := fun A : Allocation ι K => ∑ i ∈ I, x i (A.1 i))
    (Set.finite_range _).bddAbove A

/-- The maximum in the definition of `w(I)` is attained. -/
theorem exists_surplus [Nonempty ι] (x : ι → PackageValue K) (I : Finset ι) :
    ∃ A : Allocation ι K, ∑ i ∈ I, x i (A.1 i) = surplus x I := by
  classical
  have := nonempty_allocation (ι := ι) (K := K)
  exact exists_eq_ciSup_of_finite (f := fun A : Allocation ι K => ∑ i ∈ I, x i (A.1 i))

/-- A bound for all allocations bounds `w(I)`. -/
theorem surplus_le [Nonempty ι] {x : ι → PackageValue K} {I : Finset ι} {c : ℝ}
    (h : ∀ A : Allocation ι K, ∑ i ∈ I, x i (A.1 i) ≤ c) : surplus x I ≤ c := by
  have := nonempty_allocation (ι := ι) (K := K)
  exact ciSup_le h

/-- The surplus of the empty coalition is `0`. -/
@[simp] theorem surplus_empty (x : ι → PackageValue K) : surplus x ∅ = 0 := by
  simp [surplus]

/-- Krishna, p. 242: `w(N) = W(x)`. -/
theorem surplus_univ (x : ι → PackageValue K) : surplus x Finset.univ = maxWelfare x := rfl

/-- Krishna, p. 242: `w(N \ i) = W(0, x⁻ⁱ)`. -/
theorem surplus_erase [DecidableEq ι] (x : ι → PackageValue K) (i : ι) :
    surplus x (Finset.univ.erase i) = maxWelfare (Function.update x i 0) := by
  simp only [surplus, maxWelfare, welfare_update_zero, othersWelfare]

/-- With nonnegative values the surplus does not fall if the coalition grows. -/
theorem surplus_mono [Nonempty ι] {x : ι → PackageValue K} (hx : ∀ i S, 0 ≤ x i S)
    {I J : Finset ι} (h : I ⊆ J) : surplus x I ≤ surplus x J :=
  surplus_le fun A => (Finset.sum_le_sum_of_subset_of_nonneg h fun i _ _ => hx i _).trans
    (le_surplus x J A)

/-- A single bidder gets the best package. -/
theorem surplus_singleton {x : ι → PackageValue K} {i : ι}
    (hx : IsPackageValue (x i)) : surplus x {i} = x i Finset.univ := by
  classical
  have : Nonempty ι := ⟨i⟩
  refine le_antisymm (surplus_le fun A => ?_) ?_
  · rw [Finset.sum_singleton]; exact hx.mono _ _ (Finset.subset_univ _)
  · have := le_surplus x {i} (giveAll i)
    rwa [Finset.sum_singleton, giveAll_self] at this

/-- Krishna, p. 242: the payoff of buyer `i` in the VCG mechanism in terms of `w`: his marginal
contribution to the total surplus. -/
noncomputable def vcgPayoff [DecidableEq ι] (x : ι → PackageValue K) (i : ι) : ℝ :=
  surplus x Finset.univ - surplus x (Finset.univ.erase i)

/-- **Equation (17.1)** (Krishna, p. 242): the payoff (not the payment) of buyer `i` in the VCG
mechanism of Chapter 16 is `w(N) - w(N \ i)`, whatever efficient allocations the mechanism
selects. -/
theorem equation_17_1 [DecidableEq ι] {X : ι → Set (PackageValue K)} {S : AllocationRule ι K}
    (hS : EfficientOn X S) (h0 : ∀ i, 0 ∈ X i) {x : ι → PackageValue K} (hx : ∀ i, x i ∈ X i)
    (i : ι) : x i ((S x).1 i) - vcgPay S x i = vcgPayoff x i := by
  rw [equation_16_5_truthful hS h0 hx i, vcgPayoff, surplus_univ, surplus_erase]

/-- The payoff in the VCG mechanism is nonnegative for nonnegative values. -/
theorem vcgPayoff_nonneg [DecidableEq ι] {x : ι → PackageValue K} (hx : ∀ i S, 0 ≤ x i S) (i : ι) :
    0 ≤ vcgPayoff x i := by
  have : Nonempty ι := ⟨i⟩
  exact sub_nonneg.2 (surplus_mono hx (Finset.erase_subset _ _))

/-! ### Duality -/

/-- The objects in the packages of an allocation are all the objects. -/
theorem sum_alloc (A : Allocation ι K) (p : K → ℝ) :
    ∑ i, ∑ a ∈ A.1 i, p a = ∑ a, p a := by
  classical
  rw [← A.2.cover, Finset.sum_biUnion fun i _ j _ hij => A.2.disj i j hij]

/-- Weak duality: at nonnegative prices, the maximal profits of the bidders in `I` and the prices of
all objects add up to at least `w(I)`. -/
theorem surplus_le_dual [Nonempty ι] (x : ι → PackageValue K) (I : Finset ι) {p : K → ℝ}
    (hp : ∀ a, 0 ≤ p a) :
    surplus x I ≤ ∑ i ∈ I, indirectUtility (x i) p + ∑ a, p a := by
  refine surplus_le fun A => ?_
  have h1 : ∑ i ∈ I, ∑ a ∈ A.1 i, p a ≤ ∑ a, p a := by
    rw [← sum_alloc A p]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
      Finset.sum_nonneg fun a _ => hp a
  have h2 : ∑ i ∈ I, x i (A.1 i) ≤ ∑ i ∈ I, (indirectUtility (x i) p + ∑ a ∈ A.1 i, p a) :=
    Finset.sum_le_sum fun i _ => by
      have := netProfit_le (x i) p (A.1 i)
      rw [netProfit] at this
      linarith
  rw [Finset.sum_add_distrib] at h2
  linarith

/-- Strong duality up to `δ`, for coalitions that do not contain all bidders: under the gross
substitutes condition there are nonnegative prices at which the dual value exceeds `w(I)` by at most
`δ`. -/
theorem exists_dual_price {x : ι → PackageValue K} (hx : ∀ i, GrossSubstitutes (x i))
    {I : Finset ι} {i₀ : ι} (hI : i₀ ∉ I) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : K → ℝ, (∀ a, 0 ≤ p a) ∧
      ∑ i ∈ I, indirectUtility (x i) p + ∑ a, p a ≤ surplus x I + δ := by
  classical
  let c : ℝ := Fintype.card ι * Fintype.card K
  have hc : 0 ≤ c := by positivity
  let y : ι → PackageValue K := fun i => if i ∈ I then x i else 0
  have hyI : ∀ i ∈ I, y i = x i := fun i hi => by simp [y, hi]
  have hyO : ∀ i, i ∉ I → y i = 0 := fun i hi => by simp [y, hi]
  have hy : ∀ i, GrossSubstitutes (y i) := fun i => by
    by_cases hi : i ∈ I
    · rw [hyI i hi]; exact hx i
    · rw [hyO i hi]; exact grossSubstitutes_zero.nonneg
  obtain ⟨p, hp, A, hA⟩ := exists_near_equilibrium hy (hyO i₀ hI) (ε := δ / (c + 1))
    (by positivity)
  refine ⟨p, hp, ?_⟩
  have h1 : ∑ i, indirectUtility (y i) p ≤
      ∑ i, y i (A.1 i) - ∑ a, p a + c * (δ / (c + 1)) := by
    refine (Finset.sum_le_sum fun i _ => hA i).trans (le_of_eq ?_)
    simp only [netProfit]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_alloc A p, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    ring
  have h2 : ∑ i ∈ I, indirectUtility (x i) p ≤ ∑ i, indirectUtility (y i) p := by
    rw [← Finset.sum_subset (Finset.subset_univ I) fun i _ hi => ?_]
    · exact Finset.sum_le_sum fun i hi => by rw [hyI i hi]
    · refine le_antisymm (indirectUtility_le fun S => ?_)
        (indirectUtility_nonneg (by rw [hyO i hi]; rfl) p)
      rw [hyO i hi, netProfit, Pi.zero_apply, zero_sub, neg_nonpos]
      exact Finset.sum_nonneg fun a _ => hp a
  have h3 : ∑ i, y i (A.1 i) = ∑ i ∈ I, x i (A.1 i) := by
    rw [← Finset.sum_subset (Finset.subset_univ I) fun i _ hi => by rw [hyO i hi]; rfl]
    exact Finset.sum_congr rfl fun i hi => by rw [hyI i hi]
  have h4 := le_surplus x I A
  have h5 : c * (δ / (c + 1)) ≤ δ := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-! ### Lemma 17.1 -/

omit [Fintype ι] in
/-- To prove that a set function has decreasing marginal values it is enough to compare the marginal
value of `i` before and after adding one other element `j`. -/
theorem isSubstitutes_of_pairs [DecidableEq ι] {w : Finset ι → ℝ}
    (h : ∀ (I : Finset ι) (i j : ι), i ∉ I → j ∉ I → i ≠ j →
      w (insert i (insert j I)) - w (insert j I) ≤ w (insert i I) - w I) :
    IsSubstitutes w := by
  have key : ∀ (D I : Finset ι) (i : ι), Disjoint I D → i ∉ I → i ∉ D →
      w (insert i (I ∪ D)) - w (I ∪ D) ≤ w (insert i I) - w I := by
    intro D
    induction D using Finset.induction_on with
    | empty => intro I i _ _ _; simp
    | insert j D hj ih =>
      intro I i hd hi hiD
      rw [Finset.disjoint_insert_right] at hd
      simp only [Finset.mem_insert, not_or] at hiD
      rw [Finset.union_insert]
      exact (h (I ∪ D) i j (by simp [hi, hiD.2]) (by simp [hd.1, hj]) hiD.1).trans
        (ih I i hd.2 hi hiD.2)
  intro i I J hi hj hIJ
  have := key (J \ I) I i Finset.disjoint_sdiff hi fun hc => hj (Finset.mem_sdiff.1 hc).1
  rwa [Finset.union_sdiff_of_subset hIJ.subset] at this

/-- **Lemma 17.1** (Krishna, p. 242): if all bidders satisfy the gross substitutes condition, the
surplus function `w` is submodular: for `I ⊂ J` and `i ∉ J`,
`w(I ∪ i) - w(I) ≥ w(J ∪ i) - w(J)`. The coalition `I` may be empty. Neither monotone values nor
`x(∅) = 0` is needed. The book omits the proof. -/
theorem lemma_17_1 [DecidableEq ι] {x : ι → PackageValue K} (hx : ∀ i, GrossSubstitutes (x i))
    {I J : Finset ι} {i : ι} (hIJ : I ⊂ J) (hi : i ∉ J) :
    surplus x (insert i J) - surplus x J ≤ surplus x (insert i I) - surplus x I := by
  refine isSubstitutes_of_pairs (w := surplus x) (fun I i j hi hj hij => ?_) i I J
    (fun h => hi (hIJ.subset h)) hi hIJ
  have : Nonempty ι := ⟨i⟩
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨p, hp, h1⟩ := exists_dual_price hx (I := insert i I) (i₀ := j)
    (by simp [hj, hij.symm]) (half_pos hδ)
  obtain ⟨q, hq, h2⟩ := exists_dual_price hx (I := insert j I) (i₀ := i)
    (by simp [hi, hij]) (half_pos hδ)
  have h3 := surplus_le_dual x (insert i (insert j I)) (p := fun a => max (p a) (q a))
    fun a => le_max_of_le_left (hp a)
  have h4 := surplus_le_dual x I (p := fun a => min (p a) (q a)) fun a => le_min (hp a) (hq a)
  rw [Finset.sum_insert hi] at h1
  rw [Finset.sum_insert hj] at h2
  rw [Finset.sum_insert (by simp [hi, hij]), Finset.sum_insert hj] at h3
  have h5 := indirectUtility_anti (x i) (p := p) (q := fun a => max (p a) (q a))
    fun a => le_max_left _ _
  have h6 := indirectUtility_anti (x j) (p := q) (q := fun a => max (p a) (q a))
    fun a => le_max_right _ _
  have h7 := Finset.sum_le_sum (s := I) fun k _ => indirectUtility_submodular (hx k) hp hq
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h7
  have h8 : ∑ a, max (p a) (q a) + ∑ a, min (p a) (q a) = ∑ a, p a + ∑ a, q a := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => max_add_min _ _
  linarith

/-- **Lemma 17.1** (Krishna, p. 242) in the form (16.7): `w(I ∪ J) + w(I ∩ J) ≤ w(I) + w(J)`. -/
theorem lemma_17_1_lattice [DecidableEq ι] {x : ι → PackageValue K}
    (hx : ∀ i, GrossSubstitutes (x i)) : IsSubmodular (surplus x) :=
  (equation_16_7 _).1 fun _ _ _ _ hJ hIJ => lemma_17_1 hx hIJ hJ

/-- What Proposition 17.1 needs from Lemma 17.1: bidder `i` adds at least his payoff in the VCG
mechanism to the surplus of every coalition. -/
theorem vcgPayoff_le_marginal [DecidableEq ι] {x : ι → PackageValue K}
    (hx : IsSubstitutes (surplus x)) {I : Finset ι} {i : ι} (hi : i ∉ I) :
    vcgPayoff x i ≤ surplus x (insert i I) - surplus x I := by
  have h1 : I ⊆ Finset.univ.erase i := fun j hj =>
    Finset.mem_erase.2 ⟨fun h => hi (h ▸ hj), Finset.mem_univ j⟩
  rcases h1.eq_or_ssubset with h | h
  · rw [vcgPayoff, h, Finset.insert_erase (Finset.mem_univ i)]
  · have := hx i I _ hi (Finset.notMem_erase i _) h
    rwa [Finset.insert_erase (Finset.mem_univ i)] at this

/-! ### Problem 17.4 -/

/-- Krishna, Problem 17.4: the surplus `w(I)` of the first `I` of `N` identical buyers when `k`
identical units are allotted, where `x(s)` is the value of `s` units. An allocation is a vector
`(s¹, …, sᴺ)` of numbers of units that add up to `k`. -/
noncomputable def identicalSurplus (x : ℕ → ℝ) (k N I : ℕ) : ℝ :=
  ⨆ s : {s : Fin N → ℕ // ∑ i, s i = k}, ∑ i : Fin N with i.1 < I, x (s.1 i)

omit [Fintype K] [DecidableEq K] in
/-- Every vector of numbers of units that add up to `k` comes from an assignment of the units. -/
theorem exists_counts {N k : ℕ} (s : Fin N → ℕ) (hs : ∑ i, s i = k) :
    ∃ A : Allocation (Fin N) (Fin k), ∀ i, (A.1 i).card = s i := by
  let e : Fin k ≃ Σ i, Fin (s i) := Fintype.equivOfCardEq (by simp [hs])
  refine ⟨ofAssign fun a => (e a).1, fun i => ?_⟩
  have h1 : (Finset.univ.filter fun a => (e a).1 = i).card = Fintype.card (Fin (s i)) := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr ((e.subtypeEquiv fun _ => Iff.rfl).trans (Equiv.sigmaSubtype i))
  rw [Fintype.card_fin] at h1
  exact h1

omit [Fintype K] [DecidableEq K] in
/-- The surplus of Problem 17.4 is the surplus function of §17.1.2 for identical objects and
identical buyers. -/
theorem identicalSurplus_eq (x : ℕ → ℝ) (k N I : ℕ) :
    identicalSurplus x k N I =
      surplus (fun (_ : Fin N) (S : Finset (Fin k)) => x S.card)
        (Finset.univ.filter fun i => i.1 < I) := by
  rw [identicalSurplus, surplus, iSup, iSup]
  congr 1
  ext r
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨A, hA⟩ := exists_counts s.1 s.2
    exact ⟨A, by simp only [hA]⟩
  · rintro ⟨A, rfl⟩
    refine ⟨⟨fun i => (A.1 i).card, ?_⟩, rfl⟩
    rw [← Finset.card_biUnion fun i _ j _ hij => A.2.disj i j hij, A.2.cover, Finset.card_univ,
      Fintype.card_fin]

/-- With identical buyers it does not matter which buyer joins a coalition. -/
theorem surplus_swap [DecidableEq ι] (v : PackageValue K) {I : Finset ι} {i j : ι} (hi : i ∉ I)
    (hj : j ∉ I) : surplus (fun _ : ι => v) (insert i I) ≤ surplus (fun _ => v) (insert j I) := by
  have : Nonempty ι := ⟨i⟩
  refine surplus_le fun A => ?_
  let B : Allocation ι K := ⟨fun k => A.1 (Equiv.swap i j k), ⟨by
    rw [← A.2.cover]
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨k, hk⟩ => ⟨_, hk⟩, fun ⟨k, hk⟩ => ⟨Equiv.swap i j k, by simpa using hk⟩⟩,
    fun k l hkl => A.2.disj _ _ fun h => hkl ((Equiv.swap i j).injective h)⟩⟩
  refine le_trans (le_of_eq ?_) (le_surplus _ _ B)
  rw [Finset.sum_insert hi, Finset.sum_insert hj]
  simp only [B, Equiv.swap_apply_right]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hk hi) (ne_of_mem_of_not_mem hk hj)]

omit [Fintype K] [DecidableEq K] in
/-- **Problem 17.4** (Krishna, p. 248): with `k` identical units, `N` identical buyers and
decreasing marginal values, `w(I + 1) - w(I) ≥ w(J + 1) - w(J)` for `I < J < N`. This is Lemma 17.1
for identical objects and identical buyers, as the note in the problem says. -/
theorem problem_17_4 {x : ℕ → ℝ} {k N : ℕ}
    (hx : ∀ s, s + 2 ≤ k → x (s + 2) - x (s + 1) ≤ x (s + 1) - x s) {I J : ℕ} (hIJ : I < J)
    (hJ : J < N) :
    identicalSurplus x k N (J + 1) - identicalSurplus x k N J ≤
      identicalSurplus x k N (I + 1) - identicalSurplus x k N I := by
  have hgs : GrossSubstitutes fun S : Finset (Fin k) => x S.card :=
    ((claim_17_identical x).2 (by simpa using hx)).nonneg
  have hset : ∀ M (hM : M < N), (Finset.univ.filter fun i : Fin N => i.1 < M + 1) =
      insert ⟨M, hM⟩ (Finset.univ.filter fun i : Fin N => i.1 < M) := fun M hM => by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have h1 := lemma_17_1 (x := fun (_ : Fin N) (S : Finset (Fin k)) => x S.card) (fun _ => hgs)
    (I := Finset.univ.filter fun i : Fin N => i.1 < I)
    (J := Finset.univ.filter fun i : Fin N => i.1 < J) (i := ⟨J, hJ⟩)
    (Finset.ssubset_iff_subset_ne.2 ⟨fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega, fun h => by
      have : (⟨I, hIJ.trans hJ⟩ : Fin N) ∈ Finset.univ.filter fun i : Fin N => i.1 < I := by
        rw [h]; simpa using hIJ
      simp at this⟩) (by simp)
  have h2 := surplus_swap (fun S : Finset (Fin k) => x S.card)
    (I := Finset.univ.filter fun i : Fin N => i.1 < I) (i := ⟨J, hJ⟩) (j := ⟨I, hIJ.trans hJ⟩)
    (by simpa using hIJ.le) (by simp)
  rw [identicalSurplus_eq, identicalSurplus_eq, identicalSurplus_eq, identicalSurplus_eq,
    hset J hJ, hset I (hIJ.trans hJ)]
  linarith

end Krishna.PackagesPositions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The ascending proxy auction

Krishna, *Auction Theory*, §17.1.1, pp. 240-241, and p. 244.

* `IsSellerRule`: after each round the seller chooses an allocation that maximises the sum of the
  bids, with a fixed tie-breaking rule. The sum of the bids `∑ᵢ bⁱ(Sⁱ)` is `welfare b S`.
* `minBid`, `IsProxyRun`: the minimum bids and the rounds of proxy bidding. All bids start at `0`.
  In every round each proxy bids the minimum bid on packages that are most profitable at the
  minimum bids for the reported values. If several packages are most profitable, a proxy may bid on
  any of them; all results hold for every such choice.
* `proxyBids`: the run in which proxies bid on all most profitable packages; `proxyBids_isRun`.
* `IsFinalRound`: no bid was raised. `exists_finalRound`: the auction ends, within
  `∑ᵢ ∑_S max(zⁱ(S), 0) / ε` rounds.
* `profitLevel`: the highest profit `π` of a bidder at his current bids over all packages. By
  `bid_ge` and `bid_gap`, his bid on a package `S` is at least `z(S) - π`, and it is at most
  `z(S) - π + ε` unless it is `0`. This is the book's `β(S | z) = max(z(S) - π, 0)`, up to `ε`.
* `final_profit`: at the end the profit of a bidder is his profit level, up to `ε`.
* `equation_17_3`: the lower bound for the revenue.
-/

namespace Krishna.PackagesPositions

open Krishna.NonidenticalObjects

variable {ι K : Type*} [Fintype ι] [Fintype K] [DecidableEq K]

/-! ### The rules -/

/-- Krishna, p. 240: a rule by which the seller selects, for all bids `b`, an allocation that
maximises the revenue `∑ᵢ bⁱ(Sⁱ)`. The rule includes the fixed way of breaking ties. -/
def IsSellerRule (sel : AllocationRule ι K) : Prop := ∀ b, IsEfficient b (sel b)

/-- A seller's rule exists. -/
theorem exists_sellerRule [Nonempty ι] : ∃ sel : AllocationRule ι K, IsSellerRule sel := by
  classical
  obtain ⟨sel, h⟩ := exists_efficient_rule (ι := ι) (K := K)
  exact ⟨sel, fun b => h (fun _ => Set.univ) b fun _ => Set.mem_univ _⟩

omit [Fintype ι] [Fintype K] in
/-- Krishna, p. 241: the minimum bid of bidder `i` on the package `S` in the next round, if `b` are
the current bids and `A` is the provisional allocation: his current bid if `S` is his provisional
package, and `ε` more otherwise. -/
def minBid (ε : ℝ) (b : ι → PackageValue K) (A : ι → Finset K) (i : ι) (S : Finset K) : ℝ :=
  if S = A i then b i S else b i S + ε

variable (sel : AllocationRule ι K) (z : ι → PackageValue K) (ε : ℝ)
  (b : ℕ → ι → PackageValue K) in
/-- Krishna, p. 241: `b t` are the bids at the end of round `t` of the ascending proxy auction with
the reports `z` and the increment `ε`. All bids start at `0`. In each round the proxy of bidder `i`
selects a nonempty set `M` of packages with the highest profit at the minimum bids. He bids the
minimum bid on each of them if this does not exceed the reported value, and leaves the other bids
unchanged. -/
structure IsProxyRun : Prop where
  start : b 0 = 0
  step : ∀ t i, ∃ M : Finset (Finset K), M.Nonempty ∧
    (∀ S ∈ M, ∀ T, z i T - minBid ε (b t) (sel (b t)).1 i T ≤
      z i S - minBid ε (b t) (sel (b t)).1 i S) ∧
    ∀ S, b (t + 1) i S = if S ∈ M ∧ minBid ε (b t) (sel (b t)).1 i S ≤ z i S then
      minBid ε (b t) (sel (b t)).1 i S else b t i S

/-- Krishna, p. 240: the auction ends after a round in which no bid was raised. -/
def IsFinalRound (b : ℕ → ι → PackageValue K) (T : ℕ) : Prop := b (T + 1) = b T

/-- Krishna, p. 240: the payoff of bidder `i` with the values `x i` at the bids `b`: the value of
the package that the seller awards to him less his bid on it. -/
def proxyPayoff (sel : AllocationRule ι K) (x b : ι → PackageValue K) (i : ι) : ℝ :=
  x i ((sel b).1 i) - b i ((sel b).1 i)

open Classical in
/-- The ascending proxy auction in which proxies bid on all most profitable packages. -/
noncomputable def proxyBids (sel : AllocationRule ι K) (z : ι → PackageValue K) (ε : ℝ) :
    ℕ → ι → PackageValue K
  | 0 => 0
  | t + 1 => fun i S =>
    if (∀ T, z i T - minBid ε (proxyBids sel z ε t) (sel (proxyBids sel z ε t)).1 i T ≤
        z i S - minBid ε (proxyBids sel z ε t) (sel (proxyBids sel z ε t)).1 i S) ∧
      minBid ε (proxyBids sel z ε t) (sel (proxyBids sel z ε t)).1 i S ≤ z i S then
      minBid ε (proxyBids sel z ε t) (sel (proxyBids sel z ε t)).1 i S
    else proxyBids sel z ε t i S

/-- `proxyBids` is a run of the ascending proxy auction. -/
theorem proxyBids_isRun (sel : AllocationRule ι K) (z : ι → PackageValue K) (ε : ℝ) :
    IsProxyRun sel z ε (proxyBids sel z ε) := by
  classical
  refine ⟨rfl, fun t i => ⟨Finset.univ.filter fun S => ∀ T,
    z i T - minBid ε (proxyBids sel z ε t) (sel (proxyBids sel z ε t)).1 i T ≤
      z i S - minBid ε (proxyBids sel z ε t) (sel (proxyBids sel z ε t)).1 i S, ?_, ?_, ?_⟩⟩
  · obtain ⟨S, hS⟩ := Finite.exists_max fun S =>
      z i S - minBid ε (proxyBids sel z ε t) (sel (proxyBids sel z ε t)).1 i S
    exact ⟨S, by simpa using hS⟩
  · intro S hS
    exact (Finset.mem_filter.1 hS).2
  · intro S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [proxyBids]

/-! ### Bids in the course of the auction -/

variable {sel : AllocationRule ι K} {z : ι → PackageValue K} {ε : ℝ} {b : ℕ → ι → PackageValue K}

omit [Fintype ι] [Fintype K] in
/-- The minimum bid is between the current bid and the current bid plus `ε`. -/
theorem minBid_mem (hε : 0 ≤ ε) (c : ι → PackageValue K) (A : ι → Finset K) (i : ι)
    (S : Finset K) : c i S ≤ minBid ε c A i S ∧ minBid ε c A i S ≤ c i S + ε := by
  unfold minBid; split_ifs <;> constructor <;> linarith

/-- Bids never fall. -/
theorem IsProxyRun.le_succ (h : IsProxyRun sel z ε b) (hε : 0 ≤ ε) (t : ℕ) (i : ι)
    (S : Finset K) : b t i S ≤ b (t + 1) i S := by
  obtain ⟨M, -, -, hM⟩ := h.step t i
  rw [hM S]
  split_ifs
  · exact (minBid_mem hε _ _ i S).1
  · exact le_rfl

/-- Bids are nonnegative. -/
theorem IsProxyRun.nonneg (h : IsProxyRun sel z ε b) (hε : 0 ≤ ε) (t : ℕ) (i : ι)
    (S : Finset K) : 0 ≤ b t i S := by
  induction t with
  | zero => rw [h.start]; exact le_rfl
  | succ t ih => exact ih.trans (h.le_succ hε t i S)

/-- A positive bid does not exceed the reported value. -/
theorem IsProxyRun.le_value (h : IsProxyRun sel z ε b) (t : ℕ) (i : ι) (S : Finset K) :
    b t i S ≤ max (z i S) 0 := by
  induction t with
  | zero => rw [h.start]; exact le_max_right _ _
  | succ t ih =>
    obtain ⟨M, -, -, hM⟩ := h.step t i
    rw [hM S]
    split_ifs with h1
    · exact h1.2.trans (le_max_left _ _)
    · exact ih

/-- Nobody bids for nothing. -/
theorem IsProxyRun.empty (h : IsProxyRun sel z ε b) (hε : 0 ≤ ε) {i : ι} (hz : z i ∅ = 0) (t : ℕ) :
    b t i ∅ = 0 :=
  le_antisymm (by simpa [hz] using h.le_value t i ∅) (h.nonneg hε t i ∅)

/-- A round that is not final raises some bid by `ε`, so the sum of all bids grows by `ε`. -/
theorem IsProxyRun.sum_succ (h : IsProxyRun sel z ε b) (hε : 0 ≤ ε) {t : ℕ}
    (ht : ¬ IsFinalRound b t) : ∑ i, ∑ S, b t i S + ε ≤ ∑ i, ∑ S, b (t + 1) i S := by
  classical
  have : ∃ i S, b (t + 1) i S ≠ b t i S := by
    by_contra hc
    push Not at hc
    exact ht (funext fun i => funext fun S => hc i S)
  obtain ⟨i, S, hiS⟩ := this
  have h1 : b (t + 1) i S = b t i S + ε := by
    obtain ⟨M, -, -, hM⟩ := h.step t i
    rw [hM S] at hiS ⊢
    split_ifs at hiS ⊢ with h1
    · unfold minBid at hiS ⊢
      split_ifs at hiS ⊢ with h2
      · exact absurd rfl hiS
      · rfl
    · exact absurd rfl hiS
  have h2 : ∑ T, b t i T + ε ≤ ∑ T, b (t + 1) i T := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ S),
      ← Finset.add_sum_erase _ (b (t + 1) i) (Finset.mem_univ S), h1]
    have := Finset.sum_le_sum (s := Finset.univ.erase S) fun T _ => h.le_succ hε t i T
    linarith
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => ∑ T, b (t + 1) j T) (Finset.mem_univ i)]
  have := Finset.sum_le_sum (s := Finset.univ.erase i) fun j _ =>
    Finset.sum_le_sum (s := Finset.univ) fun T _ => h.le_succ hε t j T
  linarith

/-- **The ascending proxy auction ends** (Krishna, p. 240): there is a first round `T` after which
no bid is raised, and `T ε` is at most the sum of all positive reported values. -/
theorem IsProxyRun.exists_finalRound (h : IsProxyRun sel z ε b) (hε : 0 < ε) :
    ∃ T : ℕ, IsFinalRound b T ∧ (∀ t < T, ¬ IsFinalRound b t) ∧
      T * ε ≤ ∑ i, ∑ S, max (z i S) 0 := by
  classical
  have key : ∀ n : ℕ, (∀ t < n, ¬ IsFinalRound b t) → n * ε ≤ ∑ i, ∑ S, b n i S := by
    intro n
    induction n with
    | zero => intro _; simp [h.start]
    | succ n ih =>
      intro hn
      have h1 := ih fun t ht => hn t (by omega)
      have h2 := h.sum_succ hε.le (hn n (by omega))
      push_cast
      linarith
  have hb : ∀ n : ℕ, ∑ i, ∑ S, b n i S ≤ ∑ i, ∑ S, max (z i S) 0 := fun n =>
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun S _ => h.le_value n i S
  have hex : ∃ T, IsFinalRound b T := by
    by_contra hc
    push Not at hc
    obtain ⟨n, hn⟩ := exists_nat_gt ((∑ i, ∑ S, max (z i S) 0) / ε)
    rw [div_lt_iff₀ hε] at hn
    linarith [key n fun t _ => hc t, hb n]
  exact ⟨Nat.find hex, Nat.find_spec hex, fun t ht => Nat.find_min hex ht,
    (key _ fun t ht => Nat.find_min hex ht).trans (hb _)⟩

/-! ### Profit levels -/

/-- The profit level of a bidder with the reported values `z` and the bids `c`: the highest profit
`z(S) - c(S)` over all packages. This is the book's `π` in the formula `max(x(S) - π, 0)` for the
bids of a proxy (Krishna, p. 244). -/
noncomputable def profitLevel (z c : PackageValue K) : ℝ := ⨆ S, (z S - c S)

omit [Fintype K] [DecidableEq K] in
/-- The bid on `S` is at least `z(S) - π`. -/
theorem bid_ge [Finite K] (z c : PackageValue K) (S : Finset K) : z S - profitLevel z c ≤ c S := by
  have := Fintype.ofFinite K
  have : z S - c S ≤ profitLevel z c :=
    le_ciSup (f := fun S => z S - c S) (Set.finite_range _).bddAbove S
  linarith

omit [Fintype K] [DecidableEq K] in
/-- Some package attains the profit level. -/
theorem exists_profitLevel [Finite K] (z c : PackageValue K) :
    ∃ S, z S - c S = profitLevel z c := by
  have := Fintype.ofFinite K
  exact exists_eq_ciSup_of_finite

omit [Fintype ι] [Fintype K] in
/-- The most profitable package at the minimum bids yields at least the profit level less `ε`, and
at least the profit of the provisional package. -/
theorem best_ge [Finite K] (hε : 0 ≤ ε) (c : ι → PackageValue K) (A : ι → Finset K) (i : ι)
    {S : Finset K}
    (hS : ∀ T, z i T - minBid ε c A i T ≤ z i S - minBid ε c A i S) :
    profitLevel (z i) (c i) - ε ≤ z i S - minBid ε c A i S ∧
      z i (A i) - c i (A i) ≤ z i S - minBid ε c A i S := by
  obtain ⟨T, hT⟩ := exists_profitLevel (z i) (c i)
  constructor
  · have := (minBid_mem hε c A i T).2
    linarith [hS T]
  · have := hS (A i)
    simpa [minBid] using this

/-- The profit level never rises. -/
theorem IsProxyRun.level_succ (h : IsProxyRun sel z ε b) (hε : 0 ≤ ε) (t : ℕ) (i : ι) :
    profitLevel (z i) (b (t + 1) i) ≤ profitLevel (z i) (b t i) := by
  obtain ⟨S, hS⟩ := exists_profitLevel (z i) (b (t + 1) i)
  have := bid_ge (z i) (b t i) S
  linarith [h.le_succ hε t i S]

/-- A bid that is not `0` leaves the bidder at least his profit level less `ε`. -/
theorem IsProxyRun.bid_gap (h : IsProxyRun sel z ε b) (hε : 0 ≤ ε) (t : ℕ) (i : ι) (S : Finset K)
    (hS : 0 < b t i S) : profitLevel (z i) (b t i) - ε ≤ z i S - b t i S := by
  induction t with
  | zero => rw [h.start] at hS; exact absurd hS (lt_irrefl _)
  | succ t ih =>
    have h1 := h.level_succ hε t i
    obtain ⟨M, -, hbest, hM⟩ := h.step t i
    rw [hM S] at hS ⊢
    split_ifs at hS ⊢ with h2
    · linarith [(best_ge hε (b t) (sel (b t)).1 i (hbest S h2.1)).1]
    · linarith [ih hS]

/-- **Claim** (Krishna, p. 244), with `ε` taken into account: with the profit level `π`, the bid of
a proxy on the package `S` lies between `max(z(S) - π, 0)` and `max(z(S) - π + ε, 0)`. The book
neglects `ε` and has equality. -/
theorem claim_17_proxy_bids (h : IsProxyRun sel z ε b) (hε : 0 ≤ ε) (t : ℕ) (i : ι)
    (S : Finset K) : max (z i S - profitLevel (z i) (b t i)) 0 ≤ b t i S ∧
      b t i S ≤ max (z i S - profitLevel (z i) (b t i) + ε) 0 := by
  refine ⟨max_le (bid_ge _ _ S) (h.nonneg hε t i S), ?_⟩
  rcases (h.nonneg hε t i S).eq_or_lt with h0 | h0
  · rw [← h0]; exact le_max_right _ _
  · exact le_max_of_le_left (by linarith [h.bid_gap hε t i S h0])

/-- At the end, a bidder with nonnegative reported values gets his profit level up to `ε`. -/
theorem IsProxyRun.final_profit (h : IsProxyRun sel z ε b) (hε : 0 < ε) {T : ℕ}
    (hT : IsFinalRound b T) {i : ι} (hz : ∀ S, 0 ≤ z i S) :
    profitLevel (z i) (b T i) - ε ≤ proxyPayoff sel z (b T) i ∧
      proxyPayoff sel z (b T) i ≤ profitLevel (z i) (b T i) := by
  refine ⟨?_, by unfold proxyPayoff; linarith [bid_ge (z i) (b T i) ((sel (b T)).1 i)]⟩
  obtain ⟨M, ⟨S, hS⟩, hbest, hM⟩ := h.step T i
  have h1 := best_ge hε.le (b T) (sel (b T)).1 i (hbest S hS)
  have h2 := h.le_value T i ((sel (b T)).1 i)
  rw [max_eq_left (hz _)] at h2
  have h3 := hM S
  rw [hT] at h3
  have h4 : minBid ε (b T) (sel (b T)).1 i S ≤ z i S := by linarith [h1.2]
  simp only [hS, h4, and_self, ↓reduceIte] at h3
  have h5 : S = (sel (b T)).1 i := by
    by_contra hn
    simp only [minBid, hn, ↓reduceIte] at h3
    linarith
  have h6 := h1.1
  rw [← h3, h5] at h6
  exact h6

/-! ### The seller's revenue -/

/-- **Equation (17.3)** (Krishna, p. 244) for every coalition `I`: at nonnegative bids the revenue
is at least `w(I) - ∑_{j ∈ I} πʲ`, where `πʲ` is the profit level of bidder `j`. This holds in
every round, and for any bids. -/
theorem revenue_ge (hsel : IsSellerRule sel) {c : ι → PackageValue K} (hc : ∀ i S, 0 ≤ c i S)
    [Nonempty ι] (I : Finset ι) :
    surplus z I - ∑ j ∈ I, profitLevel (z j) (c j) ≤ welfare c (sel c).1 := by
  classical
  obtain ⟨A, hA⟩ := exists_surplus z I
  refine le_trans ?_ (hsel c A)
  rw [← hA, ← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum fun j _ => bid_ge (z j) (c j) (A.1 j)).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hc j _

/-- **Equation (17.3)** (Krishna, p. 244): the revenue and the profit levels of the bidders other
than `i` add up to at least `w(N \ i)`, in every round and whatever bidder `i` reported. -/
theorem equation_17_3 [DecidableEq ι] (hsel : IsSellerRule sel) (x : ι → PackageValue K) (i : ι)
    (h : IsProxyRun sel z ε b) (hε : 0 ≤ ε) (t : ℕ) :
    surplus x (Finset.univ.erase i) ≤ welfare (b t) (sel (b t)).1 +
      ∑ j ∈ Finset.univ.erase i, profitLevel (x j) (b t j) := by
  have : Nonempty ι := ⟨i⟩
  have := revenue_ge (z := x) hsel (h.nonneg hε t) (Finset.univ.erase i)
  linarith

/-- An upper bound for the revenue: if `I` contains all bidders with a positive winning bid, then
the revenue is at most `w(I) - ∑_{j ∈ I} (πʲ - ε)`. -/
theorem IsProxyRun.revenue_le (h : IsProxyRun sel z ε b) (hε : 0 ≤ ε) (t : ℕ) {I : Finset ι}
    (hI : ∀ j, j ∈ I ↔ 0 < b t j ((sel (b t)).1 j)) :
    welfare (b t) (sel (b t)).1 ≤ surplus z I - ∑ j ∈ I, (profitLevel (z j) (b t j) - ε) := by
  have h1 : welfare (b t) (sel (b t)).1 = ∑ j ∈ I, b t j ((sel (b t)).1 j) := by
    refine (Finset.sum_subset (Finset.subset_univ I) fun j _ hj => ?_).symm
    rw [hI, not_lt] at hj
    exact le_antisymm hj (h.nonneg hε t j _)
  have h2 := le_surplus z I (sel (b t))
  have h3 := Finset.sum_le_sum fun j (hj : j ∈ I) => h.bid_gap hε t j _ ((hI j).1 hj)
  rw [Finset.sum_sub_distrib (f := fun j => z j _)] at h3
  linarith

end Krishna.PackagesPositions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Equilibrium of the ascending proxy auction

Krishna, *Auction Theory*, §17.1.3, pp. 243-244.

The book neglects the bid increment `ε`. Here it is taken into account. With `N` bidders:

* `proxyPayoff_le`: if the others report truthfully, no report gives bidder `i` more than his
  payoff in the VCG mechanism plus `(N - 1) ε`. This holds for all nonnegative values.
* `proxyPayoff_ge`: if the surplus function is submodular and all report truthfully, bidder `i` gets
  at least his payoff in the VCG mechanism less `N ε`.
* `proxy_efficient`: for all reports the final allocation maximises the reported welfare up to
  `N ε`.
* `proposition_17_1`: under the gross substitutes condition truthful reporting is an ex post
  equilibrium up to `2 N ε`, with the VCG payoffs up to `N ε`.
* `proposition_17_1_limit`: for every `δ > 0` and all small enough increments, the final allocation
  is exactly efficient, payoffs and payments are within `δ` of the VCG mechanism, and no bidder can
  gain more than `δ` by misreporting.
* `claim_17_provisional_winner`: the step of the proof that a bidder whose profit level is below his
  VCG payoff is a provisional winner.
-/

namespace Krishna.PackagesPositions

open Krishna.NonidenticalObjects

variable {ι K : Type*} [Fintype ι] [Fintype K] [DecidableEq K]
  {sel : AllocationRule ι K} {ε : ℝ} {b : ℕ → ι → PackageValue K}

/-- The number of the bidders other than `i`, times `ε`. -/
theorem sum_erase_const [DecidableEq ι] (i : ι) (c : ℝ) :
    ∑ _j ∈ Finset.univ.erase i, c = (Fintype.card ι - 1) * c := by
  have : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    nsmul_eq_mul, Nat.cast_sub this, Nat.cast_one]

/-- **No report is much better than the VCG payoff** (Krishna, p. 244): if the bidders other than
`i` report truthfully, then for *every* report of bidder `i` his final payoff is at most
`w(N) - w(N \ i) + (N - 1) ε`. Values are nonnegative; neither gross substitutes nor
submodularity is needed. -/
theorem proxyPayoff_le [DecidableEq ι] (hsel : IsSellerRule sel) {x z : ι → PackageValue K}
    (hx : ∀ j S, 0 ≤ x j S) {i : ι} (hz : ∀ j ≠ i, z j = x j) (hε : 0 < ε)
    (h : IsProxyRun sel z ε b) {T : ℕ} (hT : IsFinalRound b T) :
    proxyPayoff sel x (b T) i ≤ vcgPayoff x i + (Fintype.card ι - 1) * ε := by
  have h1 := equation_17_3 hsel x i h hε.le T
  have h2 : ∑ j ∈ Finset.univ.erase i, (profitLevel (x j) (b T j) - ε) ≤
      ∑ j ∈ Finset.univ.erase i, proxyPayoff sel x (b T) j := Finset.sum_le_sum fun j hj => by
    have hzj := hz j (Finset.ne_of_mem_erase hj)
    have := (h.final_profit hε hT (i := j) fun S => by rw [hzj]; exact hx j S).1
    rwa [proxyPayoff, hzj] at this
  rw [Finset.sum_sub_distrib, sum_erase_const] at h2
  have h3 := le_surplus x Finset.univ (sel (b T))
  have h4 : ∑ j, x j ((sel (b T)).1 j) =
      ∑ j, proxyPayoff sel x (b T) j + welfare (b T) (sel (b T)).1 := by
    rw [welfare, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [proxyPayoff]; ring
  rw [h4, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h3
  rw [vcgPayoff]
  linarith

/-- If bidder `i` holds no positive winning bid in round `t`, his profit level is at least his VCG
payoff less `(N - 1) ε`. -/
theorem level_ge_of_loser [DecidableEq ι] (hsel : IsSellerRule sel) {x : ι → PackageValue K}
    (hw : IsSubstitutes (surplus x)) (hε : 0 ≤ ε) (h : IsProxyRun sel x ε b) {t : ℕ} {i : ι}
    (hi : ¬ 0 < b t i ((sel (b t)).1 i)) :
    vcgPayoff x i - (Fintype.card ι - 1) * ε ≤ profitLevel (x i) (b t i) := by
  classical
  have : Nonempty ι := ⟨i⟩
  let I : Finset ι := Finset.univ.filter fun j => 0 < b t j ((sel (b t)).1 j)
  have hiI : i ∉ I := by simpa [I] using hi
  have h1 := h.revenue_le hε t (I := I) (by simp [I])
  have h2 := revenue_ge (z := x) hsel (h.nonneg hε t) (insert i I)
  rw [Finset.sum_insert hiI] at h2
  have h3 := vcgPayoff_le_marginal hw hiI
  have h4 : ∑ _j ∈ I, ε ≤ ∑ _j ∈ Finset.univ.erase i, ε :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_erase.2
      ⟨fun hc => hiI (hc ▸ hj), Finset.mem_univ j⟩) fun _ _ _ => hε
  rw [sum_erase_const] at h4
  rw [Finset.sum_sub_distrib] at h1
  linarith

/-- **Claim** (Krishna, p. 243), with `ε` taken into account: if in some round the profit level of
bidder `i` is below his VCG payoff by more than `(N - 1) ε`, then `i` is a provisional winner, with
a positive bid. -/
theorem claim_17_provisional_winner [DecidableEq ι] (hsel : IsSellerRule sel)
    {x : ι → PackageValue K} (hx0 : ∀ i, x i ∅ = 0) (hgs : ∀ i, GrossSubstitutes (x i))
    (hε : 0 ≤ ε) (h : IsProxyRun sel x ε b) {t : ℕ} {i : ι}
    (hi : profitLevel (x i) (b t i) < vcgPayoff x i - (Fintype.card ι - 1) * ε) :
    0 < b t i ((sel (b t)).1 i) ∧ (sel (b t)).1 i ≠ ∅ := by
  have h1 : 0 < b t i ((sel (b t)).1 i) := by
    by_contra hn
    exact absurd (level_ge_of_loser hsel (fun _ _ _ _ hJ hIJ => lemma_17_1 hgs hIJ hJ) hε h hn)
      (not_le.2 hi)
  refine ⟨h1, fun he => ?_⟩
  rw [he, h.empty hε (hx0 i)] at h1
  exact lt_irrefl _ h1

/-- Krishna, p. 243: a truthful proxy never makes a bid that leaves the bidder less than his VCG
payoff minus `N ε`. -/
theorem bid_profit_ge [DecidableEq ι] (hsel : IsSellerRule sel) {x : ι → PackageValue K}
    (hw : IsSubstitutes (surplus x)) (hε : 0 ≤ ε) (h : IsProxyRun sel x ε b) (t : ℕ) (i : ι)
    (S : Finset K) (hS : 0 < b t i S) :
    vcgPayoff x i - Fintype.card ι * ε ≤ x i S - b t i S := by
  induction t generalizing S with
  | zero => rw [h.start] at hS; exact absurd hS (lt_irrefl _)
  | succ t ih =>
    obtain ⟨M, -, hbest, hM⟩ := h.step t i
    rw [hM S] at hS ⊢
    split_ifs at hS ⊢ with h2
    · have h3 := best_ge hε (b t) (sel (b t)).1 i (hbest S h2.1)
      by_cases hw' : 0 < b t i ((sel (b t)).1 i)
      · linarith [ih _ hw']
      · linarith [level_ge_of_loser hsel hw hε h hw']
    · exact ih S hS

/-- **Truthful reports give at least the VCG payoffs** (Krishna, p. 243), up to `N ε`, if the
surplus function is submodular. -/
theorem proxyPayoff_ge [DecidableEq ι] (hsel : IsSellerRule sel) {x : ι → PackageValue K}
    (hx : ∀ j S, 0 ≤ x j S) (hw : IsSubstitutes (surplus x)) (hε : 0 < ε)
    (h : IsProxyRun sel x ε b) {T : ℕ} (hT : IsFinalRound b T) (i : ι) :
    vcgPayoff x i - Fintype.card ι * ε ≤ proxyPayoff sel x (b T) i := by
  by_cases hi : 0 < b T i ((sel (b T)).1 i)
  · exact bid_profit_ge hsel hw hε.le h T i _ hi
  · linarith [level_ge_of_loser hsel hw hε.le h hi, (h.final_profit hε hT (hx i)).1]

/-- **The final allocation is nearly efficient** for the reported values: its reported welfare is at
least `W(z) - N ε`. This holds for all nonnegative reports, without gross substitutes. -/
theorem proxy_efficient [Nonempty ι] (hsel : IsSellerRule sel) {z : ι → PackageValue K}
    (hz : ∀ j S, 0 ≤ z j S) (hε : 0 < ε) (h : IsProxyRun sel z ε b) {T : ℕ}
    (hT : IsFinalRound b T) :
    maxWelfare z - Fintype.card ι * ε ≤ welfare z (sel (b T)).1 := by
  have h1 := revenue_ge (z := z) hsel (h.nonneg hε.le T) Finset.univ
  have h2 : ∑ j, (profitLevel (z j) (b T j) - ε) ≤ ∑ j, proxyPayoff sel z (b T) j :=
    Finset.sum_le_sum fun j _ => (h.final_profit hε hT (hz j)).1
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  have h4 : welfare z (sel (b T)).1 =
      ∑ j, proxyPayoff sel z (b T) j + welfare (b T) (sel (b T)).1 := by
    rw [welfare, welfare, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [proxyPayoff]; ring
  rw [surplus_univ] at h1
  linarith

/-- **Proposition 17.1** (Krishna, p. 243) with the bid increment `ε` taken into account. All `N`
bidders satisfy the gross substitutes condition. If they report truthfully to their proxies, then
at the end of the ascending proxy auction the payoff of every bidder is within `N ε` of his payoff
in the VCG mechanism, and the welfare is within `N ε` of the maximal welfare. Truthful reporting is
an *ex post* equilibrium up to `2 N ε`: for all values of the others, and whatever bidder `i`
reports, he gains at most `2 N ε`. The auction ends for all reports
(`IsProxyRun.exists_finalRound`). -/
theorem proposition_17_1 [DecidableEq ι] (hsel : IsSellerRule sel) {x : ι → PackageValue K}
    (hx : ∀ i, IsPackageValue (x i)) (hgs : ∀ i, GrossSubstitutes (x i)) (hε : 0 < ε)
    (h : IsProxyRun sel x ε b) {T : ℕ} (hT : IsFinalRound b T) :
    (∀ i, |proxyPayoff sel x (b T) i - vcgPayoff x i| ≤ Fintype.card ι * ε) ∧
      maxWelfare x - Fintype.card ι * ε ≤ welfare x (sel (b T)).1 ∧
      ∀ (i : ι) (z : PackageValue K) (b' : ℕ → ι → PackageValue K) (T' : ℕ),
        IsProxyRun sel (Function.update x i z) ε b' → IsFinalRound b' T' →
          proxyPayoff sel x (b' T') i ≤ proxyPayoff sel x (b T) i + 2 * Fintype.card ι * ε := by
  have hw : IsSubstitutes (surplus x) := fun _ _ _ _ hJ hIJ => lemma_17_1 hgs hIJ hJ
  have hx0 := fun j S => (hx j).nonneg S
  refine ⟨fun i => ?_, ?_, fun i z b' T' h' hT' => ?_⟩
  · have h1 := proxyPayoff_ge hsel hx0 hw hε h hT i
    have h2 := proxyPayoff_le hsel hx0 (i := i) (fun _ _ => rfl) hε h hT
    rw [abs_le]
    constructor <;> linarith
  · rcases isEmpty_or_nonempty ι with hι | hι
    · have h1 : ∀ A, welfare x A = 0 := fun A => by simp [welfare]
      simp [maxWelfare, h1]
    · exact proxy_efficient hsel hx0 hε h hT
  · have h1 := proxyPayoff_ge hsel hx0 hw hε h hT i
    have h2 := proxyPayoff_le hsel hx0 (i := i)
      (fun j hj => Function.update_of_ne hj z x) hε h' hT'
    linarith

/-- An allocation that is not efficient loses at least some fixed amount. -/
theorem exists_welfare_gap (x : ι → PackageValue K) : ∃ g : ℝ, 0 < g ∧
    ∀ A : Allocation ι K, maxWelfare x - g < welfare x A.1 → IsEfficient x A := by
  classical
  let F : Finset (Allocation ι K) := Finset.univ.filter fun A => ¬ IsEfficient x A
  have hlt : ∀ A ∈ F, 0 < maxWelfare x - welfare x A.1 := fun A hA => by
    refine sub_pos.2 (lt_of_le_of_ne (welfare_le_max x A) fun h => ?_)
    exact (Finset.mem_filter.1 hA).2 (isEfficient_iff.2 h)
  rcases F.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun A _ => ?_⟩
    by_contra hA
    exact Finset.notMem_empty A (h ▸ Finset.mem_filter.2 ⟨Finset.mem_univ A, hA⟩)
  · obtain ⟨B, hB, hmin⟩ := F.exists_min_image (fun A => maxWelfare x - welfare x A.1) h
    refine ⟨_, hlt B hB, fun A hA => ?_⟩
    by_contra hn
    have := hmin A (Finset.mem_filter.2 ⟨Finset.mem_univ A, hn⟩)
    linarith

/-- **Proposition 17.1** (Krishna, p. 243), the precise meaning of "the minimum bid increment is
small and can be neglected". All bidders satisfy the gross substitutes condition. For every `δ > 0`
there is an `ε₀ > 0` such that for every increment `ε < ε₀`, every seller's rule and every course of
the proxy auction with truthful reports:

* the final allocation is exactly efficient, so it is an allocation that the VCG mechanism can
  select;
* the payoffs are within `δ` of those in the VCG mechanism, and the payments are within `δ` of those
  in the VCG mechanism if it selects the same efficient allocation;
* no bidder can gain more than `δ` by any misreport. -/
theorem proposition_17_1_limit [DecidableEq ι] {x : ι → PackageValue K}
    (hx : ∀ i, IsPackageValue (x i)) (hgs : ∀ i, GrossSubstitutes (x i)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ sel : AllocationRule ι K, IsSellerRule sel →
      ∀ b, IsProxyRun sel x ε b → ∀ T, IsFinalRound b T →
        IsEfficient x (sel (b T)) ∧
        (∀ i, |proxyPayoff sel x (b T) i - vcgPayoff x i| ≤ δ) ∧
        (∀ (X : ι → Set (PackageValue K)) (S : AllocationRule ι K), EfficientOn X S →
          (∀ i, 0 ∈ X i) → (∀ i, x i ∈ X i) → S x = sel (b T) →
            ∀ i, |b T i ((sel (b T)).1 i) - vcgPay S x i| ≤ δ) ∧
        ∀ (i : ι) (z : PackageValue K) (b' : ℕ → ι → PackageValue K) (T' : ℕ),
          IsProxyRun sel (Function.update x i z) ε b' → IsFinalRound b' T' →
            proxyPayoff sel x (b' T') i ≤ proxyPayoff sel x (b T) i + δ := by
  obtain ⟨g, hg, hgap⟩ := exists_welfare_gap x
  let N : ℝ := Fintype.card ι
  have hN : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨min g δ / (2 * N + 1), by positivity, fun ε hε hlt sel hsel b h T hT => ?_⟩
  rw [lt_div_iff₀ (by positivity)] at hlt
  have h1 := min_le_left g δ
  have h2 := min_le_right g δ
  have h3 : 0 ≤ N * ε := by positivity
  obtain ⟨hp, he, hd⟩ := proposition_17_1 hsel hx hgs hε h hT
  have hp' : ∀ i, |proxyPayoff sel x (b T) i - vcgPayoff x i| ≤ δ := fun i =>
    (hp i).trans (by change N * ε ≤ δ; nlinarith)
  refine ⟨hgap _ (lt_of_lt_of_le ?_ he), hp', fun X S hS h0 hX hST i => ?_,
    fun i z b' T' h' hT' => (hd i z b' T' h' hT').trans ?_⟩
  · change maxWelfare x - g < maxWelfare x - N * ε
    nlinarith
  · have h4 := equation_17_1 hS h0 hX i
    have h5 := hp' i
    rw [← h4, hST, proxyPayoff, abs_sub_comm] at h5
    convert h5 using 2
    ring
  · change proxyPayoff sel x (b T) i + 2 * N * ε ≤ _
    nlinarith

/-- **Proposition 17.1** (Krishna, p. 243) when the efficient allocation is unique: for small
increments the proxy auction with truthful reports ends with the allocation of the VCG mechanism,
and with payments within `δ` of the VCG payments. -/
theorem proposition_17_1_unique [DecidableEq ι] {x : ι → PackageValue K}
    (hx : ∀ i, IsPackageValue (x i)) (hgs : ∀ i, GrossSubstitutes (x i))
    (hu : ∀ A B : Allocation ι K, IsEfficient x A → IsEfficient x B → A = B)
    {X : ι → Set (PackageValue K)} {S : AllocationRule ι K} (hS : EfficientOn X S)
    (h0 : ∀ i, 0 ∈ X i) (hX : ∀ i, x i ∈ X i) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ sel : AllocationRule ι K, IsSellerRule sel →
      ∀ b, IsProxyRun sel x ε b → ∀ T, IsFinalRound b T →
        sel (b T) = S x ∧ ∀ i, |b T i ((sel (b T)).1 i) - vcgPay S x i| ≤ δ := by
  obtain ⟨ε₀, h1, h2⟩ := proposition_17_1_limit hx hgs hδ
  refine ⟨ε₀, h1, fun ε hε hlt sel hsel b h T hT => ?_⟩
  obtain ⟨h3, -, h4, -⟩ := h2 ε hε hlt sel hsel b h T hT
  have h5 := hu _ _ h3 (hS x hX)
  exact ⟨h5, h4 X S hS h0 hX h5.symm⟩

end Krishna.PackagesPositions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Two objects: the bid increment, and auctions without package bids

Krishna, *Auction Theory*, pp. 243-244, and Problem 17.1, p. 247.

* `proposition_17_1_printed_false`: for a fixed positive increment the statement of Proposition 17.1
  is not exactly true. There are gross substitutes values for which truthful reporting does not give
  the VCG payoff, and for which a bidder gains by misreporting.
* `claim_17_provisional_winner_printed_false`: with the payoffs as defined on p. 240, where losers
  get `0`, a payoff below the VCG payoff does not make a bidder a provisional winner. The proof of
  the proposition needs the profit level instead.
* `problem_17_1`: without package bids there are no prices at which all bidders are content.
-/

namespace Krishna.PackagesPositions

open Krishna.NonidenticalObjects

/-! ### Two objects -/

/-- Two objects satisfy the gross substitutes condition if and only if the pair is worth at most the
sum of the values of the objects. -/
theorem grossSubstitutes_twoGoods {a b ab : ℝ} :
    GrossSubstitutesAll (twoGoods a b ab) ↔ ab ≤ a + b := by
  refine ⟨fun h => (twoGoods_iff a b ab).2.1 (problem_17_2_all h), fun h => ?_⟩
  have hS : ∀ S : Finset (Fin 2), S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0, 1} := by decide
  refine grossSubstitutes_of_exchange fun S T c hc hn => ?_
  rcases hS S with rfl | rfl | rfl | rfl <;> rcases hS T with rfl | rfl | rfl | rfl <;>
    fin_cases c <;> simp at hc hn <;>
    first
    | (left; simp [twoGoods, Finset.erase_insert_eq_erase]; done)
    | (left; simp [twoGoods, Finset.erase_insert_eq_erase]; linarith)
    | (right; refine ⟨1, by simp, by simp, ?_⟩; simp [twoGoods]; linarith)
    | (right; refine ⟨0, by simp, by simp, ?_⟩; simp [twoGoods]; linarith)

/-- A seller's rule with a fixed order of preference: it selects `A` if that maximises the revenue,
otherwise `B` if that does, and otherwise some other maximiser. -/
theorem exists_priorityRule {ι K : Type*} [Fintype ι] [Fintype K] [DecidableEq K] [Nonempty ι]
    (A B : Allocation ι K) : ∃ sel : AllocationRule ι K, IsSellerRule sel ∧
      (∀ b, IsEfficient b A → sel b = A) ∧
      ∀ b, ¬ IsEfficient b A → IsEfficient b B → sel b = B := by
  classical
  obtain ⟨sel, hsel⟩ := exists_sellerRule (ι := ι) (K := K)
  refine ⟨fun b => if IsEfficient b A then A else if IsEfficient b B then B else sel b,
    fun b => ?_, fun b h => by simp [h], fun b h h' => by simp [h, h']⟩
  dsimp only
  split_ifs with h1 h2
  · exact h1
  · exact h2
  · exact hsel b

/-- A round of proxy bidding with integer data and increment `1`, for given bidding sets `M`. -/
def IntegerRound (z b b' : Fin 2 → Finset (Fin 2) → ℤ) (A : Fin 2 → Finset (Fin 2))
    (M : Fin 2 → Finset (Finset (Fin 2))) : Prop :=
  ∀ i, (M i).Nonempty ∧
    (∀ S ∈ M i, ∀ T, z i T - (if T = A i then b i T else b i T + 1) ≤
      z i S - (if S = A i then b i S else b i S + 1)) ∧
    ∀ S, b' i S = if S ∈ M i ∧ (if S = A i then b i S else b i S + 1) ≤ z i S then
      (if S = A i then b i S else b i S + 1) else b i S

/-- A run of the proxy auction with integer data that stops after one round. -/
theorem isProxyRun_of_integer {sel : AllocationRule (Fin 2) (Fin 2)}
    {z c : Fin 2 → Finset (Fin 2) → ℤ} {A B : Allocation (Fin 2) (Fin 2)}
    {M M' : Fin 2 → Finset (Finset (Fin 2))} (hA : sel 0 = A)
    (hB : sel (fun i S => (c i S : ℝ)) = B) (h1 : IntegerRound z 0 c A.1 M)
    (h2 : IntegerRound z c c B.1 M') :
    IsProxyRun sel (fun i S => (z i S : ℝ)) 1 (fun t => if t = 0 then 0 else fun i S => (c i S : ℝ))
      ∧ IsFinalRound (fun t => if t = 0 then 0 else fun (i : Fin 2) (S : Finset (Fin 2)) =>
        (c i S : ℝ)) 1 := by
  have key : ∀ (b b' : Fin 2 → Finset (Fin 2) → ℤ) (C : Fin 2 → Finset (Fin 2))
      (N : Fin 2 → Finset (Finset (Fin 2))), IntegerRound z b b' C N → ∀ i,
      ∃ M : Finset (Finset (Fin 2)), M.Nonempty ∧
      (∀ S ∈ M, ∀ T, (z i T : ℝ) - minBid 1 (fun i S => (b i S : ℝ)) C i T ≤
        z i S - minBid 1 (fun i S => (b i S : ℝ)) C i S) ∧
      ∀ S, (b' i S : ℝ) = if S ∈ M ∧ minBid 1 (fun i S => (b i S : ℝ)) C i S ≤ z i S then
        minBid 1 (fun i S => (b i S : ℝ)) C i S else b i S := by
    intro b b' C N h i
    obtain ⟨g1, g2, g3⟩ := h i
    have hm : ∀ S, minBid 1 (fun i S => (b i S : ℝ)) C i S =
        ((if S = C i then b i S else b i S + 1 : ℤ) : ℝ) := fun S => by
      unfold minBid; split_ifs <;> push_cast <;> rfl
    refine ⟨N i, g1, fun S hS T => ?_, fun S => ?_⟩
    · rw [hm, hm]; exact_mod_cast g2 S hS T
    · rw [hm, g3 S]
      simp only [Int.cast_le]
      split_ifs <;> rfl
  refine ⟨⟨rfl, fun t i => ?_⟩, rfl⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have h := key 0 c A.1 M h1 i
    have h0 : (fun (i : Fin 2) (S : Finset (Fin 2)) => (((0 : Fin 2 → Finset (Fin 2) → ℤ) i S : ℤ) :
        ℝ)) = 0 := by funext i S; simp
    rw [h0] at h
    simpa [hA] using h
  · have h := key c c B.1 M' h2 i
    simpa [ht.ne', hB] using h

/-- The true values of the example for Proposition 17.1, as integers: bidder `0` values the objects
at `2` and `0` and the pair at `2`; bidder `1` values them at `1` and `3` and the pair at `3`. -/
def smallValues : Fin 2 → Finset (Fin 2) → ℤ := fun i S =>
  if i = 0 then if 0 ∈ S then 2 else 0
  else if 1 ∈ S then 3 else if 0 ∈ S then 1 else 0

/-- The report with which bidder `0` gains: `2` and `1` for the objects and `3` for the pair. -/
def smallReport : Finset (Fin 2) → ℤ := fun S =>
  (if 0 ∈ S then 2 else 0) + if 1 ∈ S then 1 else 0

/-- The values of the example in the notation for two objects. -/
theorem smallValues_eq : (fun i S => (smallValues i S : ℝ)) =
    fun i => twoGoods (![2, 1] i) (![0, 3] i) (![2, 3] i) := by
  funext i S
  fin_cases i <;> simp only [smallValues, twoGoods] <;> split_ifs <;> simp_all

/-- The payoffs of bidder `0` in the VCG mechanism of the example is `2`. -/
theorem smallValues_vcg : vcgPayoff (fun i S => (smallValues i S : ℝ)) 0 = 2 := by
  rw [vcgPayoff, surplus_univ, surplus_erase, smallValues_eq, update_twoGoods]
  have h1 := (maxWelfare_twoGoods (a := ![(2 : ℝ), 1]) (b := ![0, 3]) (ab := ![2, 3]) (c := 5) 0 1
    (by simp; norm_num) (fun p q => by fin_cases p <;> fin_cases q <;> simp <;> norm_num)).1
  have h2 := (maxWelfare_twoGoods (a := Function.update ![(2 : ℝ), 1] 0 0)
    (b := Function.update ![(0 : ℝ), 3] 0 0) (ab := Function.update ![(2 : ℝ), 3] 0 0) (c := 3) 1 1
    (by simp) (fun p q => by fin_cases p <;> fin_cases q <;> simp)).1
  rw [h1, h2]; norm_num

/-- The integer values of the example satisfy the standing assumptions and gross substitutes. -/
theorem smallValues_ok : (∀ i, IsPackageValue fun S => (smallValues i S : ℝ)) ∧
    ∀ i, GrossSubstitutes fun S => (smallValues i S : ℝ) := by
  have h : ∀ i, (fun S => (smallValues i S : ℝ)) =
      twoGoods (![2, 1] i) (![0, 3] i) (![2, 3] i) := fun i => congrFun smallValues_eq i
  constructor <;> intro i <;> rw [h]
  · fin_cases i <;> exact isPackageValue_twoGoods (by simp) (by simp) (by simp) (by simp)
  · refine (grossSubstitutes_twoGoods.2 ?_).nonneg
    fin_cases i <;> simp

/-- **Proposition 17.1 as printed fails for a fixed positive increment** (Krishna, p. 243). In the
example with the increment `1` and a suitable tie-breaking rule, all bidders satisfy the gross
substitutes condition. With truthful reports the auction ends after one round and bidder `0` gets
`1`, while his payoff in the VCG mechanism is `2`. With the report `smallReport` he gets `2`. So the
proposition holds only up to multiples of the increment. -/
theorem proposition_17_1_printed_false :
    ∃ (x : Fin 2 → PackageValue (Fin 2)) (z : PackageValue (Fin 2))
      (sel : AllocationRule (Fin 2) (Fin 2)) (b b' : ℕ → Fin 2 → PackageValue (Fin 2)) (T T' : ℕ),
      (∀ i, IsPackageValue (x i)) ∧ (∀ i, GrossSubstitutes (x i)) ∧ IsPackageValue z ∧
      IsSellerRule sel ∧ IsProxyRun sel x 1 b ∧ IsFinalRound b T ∧
      IsProxyRun sel (Function.update x 0 z) 1 b' ∧ IsFinalRound b' T' ∧
      proxyPayoff sel x (b T) 0 = 1 ∧ vcgPayoff x 0 = 2 ∧ proxyPayoff sel x (b' T') 0 = 2 := by
  let A : Allocation (Fin 2) (Fin 2) := giveTwo 1 0
  let B : Allocation (Fin 2) (Fin 2) := giveTwo 0 1
  obtain ⟨sel, hsel, hA, hB⟩ := exists_priorityRule A B
  let x : Fin 2 → Finset (Fin 2) → ℤ := smallValues
  let c : Fin 2 → Finset (Fin 2) → ℤ := fun i S =>
    if i = 0 then if 0 ∈ S then 1 else 0 else if 1 ∈ S then 1 else 0
  let c' : Fin 2 → Finset (Fin 2) → ℤ := fun i S =>
    if i = 0 then if 0 ∈ S ∧ 1 ∈ S then 1 else 0 else if 1 ∈ S then 1 else 0
  let z : Fin 2 → Finset (Fin 2) → ℤ := Function.update smallValues 0 smallReport
  have hA1 : A.1 = ![{1}, {0}] := by decide
  have hB1 : B.1 = ![{0}, {1}] := by decide
  have hw : ∀ (d : Fin 2 → Finset (Fin 2) → ℤ) (C : Allocation (Fin 2) (Fin 2)),
      welfare (fun i S => (d i S : ℝ)) C.1 = ((d 0 (C.1 0) + d 1 (C.1 1) : ℤ) : ℝ) := fun d C => by
    rw [welfare, Fin.sum_univ_two]; push_cast; rfl
  have hall : ∀ C : Allocation (Fin 2) (Fin 2), ∃ p q, C = giveTwo p q := fun C =>
    ⟨_, _, eq_giveTwo rfl rfl⟩
  have he : ∀ d : Fin 2 → Finset (Fin 2) → ℤ,
      (∀ p q : Fin 2, d 0 ((giveTwo p q).1 0) + d 1 ((giveTwo p q).1 1) ≤ d 0 {0} + d 1 {1}) →
      d 0 {1} + d 1 {0} < d 0 {0} + d 1 {1} → sel (fun i S => (d i S : ℝ)) = B := by
    intro d h1 h2
    refine hB _ (fun h => ?_) fun C => ?_
    · have := h B
      rw [hw, hw, hA1, hB1, Int.cast_le] at this
      exact absurd this (not_le.2 h2)
    · obtain ⟨p, q, rfl⟩ := hall C
      rw [hw, hw, hB1, Int.cast_le]
      exact h1 p q
  have h0 : sel 0 = A := hA _ fun C => by simp [welfare]
  have hc : sel (fun i S => (c i S : ℝ)) = B := he c (by decide) (by decide)
  have hc' : sel (fun i S => (c' i S : ℝ)) = B := he c' (by decide) (by decide)
  obtain ⟨r1, r2⟩ := isProxyRun_of_integer (z := x) (c := c)
    (M := ![{{0}, {0, 1}}, {{1}, {0, 1}}]) (M' := ![{{0}}, {{1}}]) h0 hc
    (by rw [hA1]; unfold IntegerRound; decide) (by rw [hB1]; unfold IntegerRound; decide)
  obtain ⟨r3, r4⟩ := isProxyRun_of_integer (z := z) (c := c')
    (M := ![{{0, 1}}, {{1}, {0, 1}}]) (M' := ![{{0}}, {{1}}]) h0 hc'
    (by rw [hA1]; unfold IntegerRound; decide) (by rw [hB1]; unfold IntegerRound; decide)
  have hz : (fun i S => (z i S : ℝ)) = Function.update (fun i S => (x i S : ℝ)) 0
      fun S => (smallReport S : ℝ) := by
    funext i S
    by_cases hi : i = 0
    · subst hi; simp [z]
    · simp [z, x, Function.update_of_ne hi]
  rw [hz] at r3
  refine ⟨_, _, sel, _, _, 1, 1, smallValues_ok.1, smallValues_ok.2, ⟨by simp [smallReport], ?_⟩,
    hsel, r1, r2, r3, r4, ?_, smallValues_vcg, ?_⟩
  · intro S T h
    rw [Int.cast_le]
    revert S T
    decide
  · simp only [proxyPayoff, one_ne_zero, ↓reduceIte]
    rw [hc, hB1]
    simp [c, smallValues]
    norm_num
  · simp only [proxyPayoff, one_ne_zero, ↓reduceIte]
    rw [hc', hB1]
    simp [c', smallValues]

/-- **A step of the printed proof of Proposition 17.1 is imprecise** (Krishna, p. 243). On p. 240
the provisional payoff of a bidder who is not a provisional winner is defined as `0`. With this
definition a payoff below the VCG payoff does not imply that the bidder is a provisional winner: in
the example, if the first provisional allocation gives everything to bidder `1`, then the payoff of
bidder `0` is `0 < 2`, and he has won nothing. The claim holds for the profit level instead
(`claim_17_provisional_winner`). -/
theorem claim_17_provisional_winner_printed_false :
    ∃ (x : Fin 2 → PackageValue (Fin 2)) (sel : AllocationRule (Fin 2) (Fin 2))
      (b : ℕ → Fin 2 → PackageValue (Fin 2)), (∀ i, IsPackageValue (x i)) ∧
      (∀ i, GrossSubstitutes (x i)) ∧ IsSellerRule sel ∧ IsProxyRun sel x 1 b ∧
      proxyPayoff sel x (b 0) 0 < vcgPayoff x 0 ∧ (sel (b 0)).1 0 = ∅ := by
  obtain ⟨sel, hsel, hA, -⟩ := exists_priorityRule (giveAll 1 : Allocation (Fin 2) (Fin 2))
    (giveAll 1)
  have h0 : sel 0 = giveAll 1 := hA _ fun C => by simp [welfare]
  have h1 : (giveAll 1 : Allocation (Fin 2) (Fin 2)).1 0 = ∅ := giveAll_of_ne (by decide)
  refine ⟨_, sel, proxyBids sel _ 1, smallValues_ok.1, smallValues_ok.2, hsel,
    proxyBids_isRun sel _ 1, ?_, ?_⟩
  · rw [smallValues_vcg]
    simp only [proxyPayoff, proxyBids]
    rw [h0, h1]
    simp [smallValues]
  · simp only [proxyBids]
    rw [h0, h1]

/-! ### Problem 17.1 -/

/-- An outcome of an ascending auction in which bidders bid on individual objects only, with final
prices `p`, allocation `A` and increment `ε`. Every bidder is *content*: his package gives him at
least the profit of any other package when each object of the other package costs the final price
plus `ε`. The price of a package is the sum of the prices of its objects. -/
def IsItemOutcome {ι K : Type*} (x : ι → PackageValue K) (ε : ℝ) (A : ι → Finset K)
    (p : K → ℝ) : Prop :=
  ∀ i T, x i T - ∑ a ∈ T, p a - ε * (T.card : ℝ) ≤ x i (A i) - ∑ a ∈ A i, p a

/-- The values of Problem 17.1 (Krishna, p. 247). -/
def exposureValues (y z : ℝ) : Fin 2 → PackageValue (Fin 2) := fun i =>
  twoGoods (![y, 2] i) (![z, 2] i) (![2, 2] i)

/-- **Problem 17.1** (Krishna, p. 247): for `0 ≤ y < 1` and `z < 1` the maximal welfare is
`2 + max(y, z)`, and it is reached if bidder 1 gets the object that he values more and bidder 2 the
other one. If bidders can bid on the objects only individually, then for small increments there are
no prices at which every bidder is content with the efficient allocation, or with any other. Bidder
1 would have to pay less than `1` for his object and see a price above `1` for the other one, but
bidder 2 regards the objects as equivalent. -/
theorem problem_17_1 {y z : ℝ} (hy : 0 ≤ y) (hy1 : y < 1) (hz1 : z < 1) :
    maxWelfare (exposureValues y z) = 2 + max y z ∧
      (IsEfficient (exposureValues y z) (giveTwo 0 1) ↔ z ≤ y) ∧
      (IsEfficient (exposureValues y z) (giveTwo 1 0) ↔ y ≤ z) ∧
      ∀ ε, 0 ≤ ε → 2 * ε < 1 - max y z → ∀ (A : Allocation (Fin 2) (Fin 2)) (p : Fin 2 → ℝ),
        ¬ IsItemOutcome (exposureValues y z) ε A.1 p := by
  have hw : ∀ p q : Fin 2, welfare (exposureValues y z) (giveTwo p q).1 =
      if p = q then 2 else ![y, 2] p + ![z, 2] q := fun p q => by
    have := welfare_twoGoods ![y, 2] ![z, 2] ![2, 2] (giveTwo p q)
    rw [(owner_giveTwo p q).1, (owner_giveTwo p q).2] at this
    unfold exposureValues
    rw [this]
    fin_cases p <;> simp
  have hle : ∀ C : Allocation (Fin 2) (Fin 2),
      welfare (exposureValues y z) C.1 ≤ 2 + max y z := fun C => by
    rw [eq_giveTwo (A := C) rfl rfl, hw]
    have h1 := le_max_left y z
    have h2 := le_max_right y z
    generalize owner C 0 = p
    generalize owner C 1 = q
    have h3 : y + 2 ≤ 2 + max y z := by linarith
    fin_cases p <;> fin_cases q <;> simp [hy, h2, h3]
  have h01 : welfare (exposureValues y z) (giveTwo 0 1).1 = 2 + y := by
    rw [hw]; simp [add_comm]
  have h10 : welfare (exposureValues y z) (giveTwo 1 0).1 = 2 + z := by
    rw [hw]; simp
  have hW : maxWelfare (exposureValues y z) = 2 + max y z := by
    rcases le_total z y with h | h
    · exact (maxWelfare_eq_of (giveTwo 0 1) (by rw [h01, max_eq_left h]) hle).1
    · exact (maxWelfare_eq_of (giveTwo 1 0) (by rw [h10, max_eq_right h]) hle).1
  refine ⟨hW, ?_, ?_, fun ε hε hlt A p hA => ?_⟩
  · rw [isEfficient_iff, hW, h01, add_right_inj, eq_comm, max_eq_left_iff]
  · rw [isEfficient_iff, hW, h10, add_right_inj, eq_comm, max_eq_right_iff]
  · have g1 := le_max_left y z
    have g2 := le_max_right y z
    have hS : (A.1 0 = ∅ ∧ A.1 1 = {0, 1}) ∨ (A.1 0 = {0} ∧ A.1 1 = {1}) ∨
        (A.1 0 = {1} ∧ A.1 1 = {0}) ∨ (A.1 0 = {0, 1} ∧ A.1 1 = ∅) := by
      rw [eq_giveTwo (A := A) rfl rfl]
      generalize owner A 0 = p
      generalize owner A 1 = q
      revert p q
      decide
    have e0 : ∀ i, exposureValues y z i ∅ = 0 := fun i => by simp [exposureValues, twoGoods]
    have e1 : ∀ i, exposureValues y z i {0} = ![y, 2] i := fun i => by
      simp [exposureValues, twoGoods]
    have e2 : ∀ i, exposureValues y z i {1} = ![z, 2] i := fun i => by
      simp [exposureValues, twoGoods]
    have e3 : ∀ i, exposureValues y z i {0, 1} = 2 := fun i => by
      fin_cases i <;> simp [exposureValues, twoGoods]
    have c0 := fun i => hA i ∅
    have c1 := fun i => hA i {0}
    have c2 := fun i => hA i {1}
    have c3 := fun i => hA i {0, 1}
    simp only [e0, e1, e2, e3, Finset.sum_empty, Finset.card_empty, Finset.sum_singleton,
      Finset.card_singleton, Finset.card_pair (show (0 : Fin 2) ≠ 1 by decide),
      Finset.sum_pair (show (0 : Fin 2) ≠ 1 by decide)] at c0 c1 c2 c3
    rcases hS with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
    · have a0 := c0 0
      have a1 := c1 0
      have a2 := c2 0
      have a3 := c3 0
      have b0 := c0 1
      have b1 := c1 1
      have b2 := c2 1
      have b3 := c3 1
      rw [h0] at a0 a1 a2 a3
      rw [h1] at b0 b1 b2 b3
      simp [e0, e1, e2, e3] at a0 a1 a2 a3 b0 b1 b2 b3
      linarith

/-- **Problem 17.1** (Krishna, p. 247), the contrast: the ascending proxy auction with package bids
reaches a welfare of at least `2 + max(y, z) - 2 ε` with truthful reports. -/
theorem problem_17_1_packages {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (hy1 : y < 1) (hz1 : z < 1)
    {sel : AllocationRule (Fin 2) (Fin 2)} (hsel : IsSellerRule sel) {ε : ℝ} (hε : 0 < ε)
    {b : ℕ → Fin 2 → PackageValue (Fin 2)} (h : IsProxyRun sel (exposureValues y z) ε b) {T : ℕ}
    (hT : IsFinalRound b T) :
    2 + max y z - 2 * ε ≤ welfare (exposureValues y z) (sel (b T)).1 := by
  have hy2 : y ≤ 2 := by linarith
  have hz2 : z ≤ 2 := by linarith
  have h1 := proxy_efficient hsel (fun j S => (show IsPackageValue (exposureValues y z j) from
    isPackageValue_twoGoods (by fin_cases j <;> simp [hy]) (by fin_cases j <;> simp [hz])
      (by fin_cases j <;> simp [hy2]) (by fin_cases j <;> simp [hz2])).nonneg S) hε h hT
  rw [(problem_17_1 hy hy1 hz1).1] at h1
  simpa using h1

/-- **Problem 17.1** (Krishna, p. 247): the end point `y = 1` must be excluded. For `y = 1` both
bidders are content with the efficient allocation at the prices `(1, 1)`. -/
theorem problem_17_1_endpoint {z : ℝ} (hz : z ≤ 1) :
    IsEfficient (exposureValues 1 z) (giveTwo 0 1) ∧
      IsItemOutcome (exposureValues 1 z) 0 (giveTwo 0 1).1 fun _ => 1 := by
  constructor
  · refine (maxWelfare_twoGoods (a := ![1, 2]) (b := ![z, 2]) (ab := ![2, 2]) (c := 3) 0 1
      (by simp; norm_num) fun p q => ?_).2
    have h2 : 2 + z ≤ 3 := by linarith
    have h3 : (2 : ℝ) ≤ 3 := by norm_num
    have h4 : (1 : ℝ) + 2 = 3 := by norm_num
    fin_cases p <;> fin_cases q <;> simp [h2, h3, h4]
  · intro i T
    have hS : ∀ S : Finset (Fin 2), S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0, 1} := by decide
    have h0 : (giveTwo 0 1 : Allocation (Fin 2) (Fin 2)).1 = ![{0}, {1}] := by decide
    rw [h0]
    rcases hS T with rfl | rfl | rfl | rfl <;> fin_cases i <;>
      simp [exposureValues, twoGoods]
    all_goals linarith

end Krishna.PackagesPositions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The proxy auction with complements

Krishna, *Auction Theory*, Problem 17.3, pp. 247-248. The values are those of Problem 16.2: bidder
1 has use only for `a₁ b₁`, bidders 2 and 3 for `a₂ b₂`, bidder 4 for `b₁ b₂` and bidder 5 for
`a₁ a₂`. Bidders are numbered `0, …, 4` in the code.

* `problem_17_3_a`: every bidder violates the gross substitutes condition.
* `problem_17_3_b`: truthful reporting is not an equilibrium. For every increment `ε ≤ 1/2` bidder 1
  gains at least `5 - 7 ε` by reporting the value `6 ε` for his package instead of `10`.

**Why bidder 1 gains.** The bidders 1 and 3 together outbid 4 and 5. Whenever 4 and 5 are ahead, the
bids of 1, 2 and 3 all rise. Whenever 1 is ahead with 2 or 3, those of 4 and 5 rise, and possibly
that of the loser among 2 and 3. So as long as bidder 1 bids less than about `5`, the highest bid of
2 and 3 is at most the bid of 1 plus that of 4 (`IsRace.invariant`). To beat the final bids
`10 + 10` of 4 and 5, bidder 1 must therefore bid at least about `5`. If he reports a value close
to `0`, then the competition of 2 and 3 with 4 and 5 lifts the bid of bidder 3 to about `20`, and
bidder 1 gets his package for almost nothing.

`problem_17_3_b` is for the values as printed, where all other packages are worth `0`. For these
values it covers every way in which proxies break ties. `problem_17_3_b_monotone` is for the
monotone values of §16.1, where larger packages are worth as much, if proxies bid on all most
profitable packages.
-/

namespace Krishna.PackagesPositions

open Krishna.NonidenticalObjects

/-! ### Problem 17.3 a -/

/-- **Problem 17.3 a** (Krishna, p. 248) for any values between the printed ones and those with free
disposal: no bidder satisfies the gross substitutes condition. At the price `1` for the first object
of his package and `0` for the second he demands the package; if the price of the second object
rises to `30`, he does not demand the first object any more. -/
theorem not_grossSubstitutes_used {x : PackageValue (Fin 4)} {i : Fin 5} (h0 : x ∅ = 0)
    (h1 : ∀ S, x S ≤ usedValues i S) (h2 : x (usedPackage i) = usedValue i) :
    ¬ GrossSubstitutes x := by
  intro h
  obtain ⟨a, c, hac, hp⟩ : ∃ a c, a ≠ c ∧ usedPackage i = {a, c} := by
    fin_cases i
    · exact ⟨0, 2, by decide, rfl⟩
    · exact ⟨1, 3, by decide, rfl⟩
    · exact ⟨1, 3, by decide, rfl⟩
    · exact ⟨2, 3, by decide, rfl⟩
    · exact ⟨0, 1, by decide, rfl⟩
  have hv : 10 ≤ usedValue i ∧ usedValue i ≤ 25 := by
    fin_cases i <;> simp [usedValue] <;> norm_num
  have hx : ∀ S, x S ≤ 25 := fun S => (h1 S).trans (by
    unfold usedValues; split_ifs <;> linarith [hv.1, hv.2])
  have hx' : ∀ S, ¬ usedPackage i ⊆ S → x S ≤ 0 := fun S hS =>
    (h1 S).trans (by simp [usedValues, hS])
  have hge : ∀ (q : Fin 4 → ℝ) (S : Finset (Fin 4)) (d : Fin 4), (∀ d, 0 ≤ q d) → d ∈ S →
      q d ≤ ∑ d ∈ S, q d := fun q S d hq hd => Finset.single_le_sum (fun d _ => hq d) hd
  let p : Fin 4 → ℝ := fun d => if d = a then 1 else if d = c then 0 else 30
  let p' : Fin 4 → ℝ := fun d => if d = a then 1 else 30
  have hp0 : ∀ d, 0 ≤ p d := fun d => by simp only [p]; split_ifs <;> norm_num
  have hp0' : ∀ d, 0 ≤ p' d := fun d => by simp only [p']; split_ifs <;> norm_num
  have hprof : netProfit x p {a, c} = usedValue i - 1 := by
    rw [netProfit, ← hp, h2, hp, Finset.sum_pair hac]
    simp [p, hac.symm]
  have hD : IsDemand x p {a, c} := fun S => by
    rw [hprof, netProfit]
    by_cases hS : usedPackage i ⊆ S
    · have hle : x S ≤ usedValue i := (h1 S).trans (by simp [usedValues, hS])
      have := hge p S a hp0 (hS (by rw [hp]; simp))
      simp only [p, ↓reduceIte] at this
      simp only [p]
      linarith
    · have := hx' S hS
      have := Finset.sum_nonneg fun d (_ : d ∈ S) => hp0 d
      linarith [hv.1]
  obtain ⟨S, hS, hsub⟩ := h p p' hp0 (fun d => by
    simp only [p, p']; split_ifs <;> norm_num) _ hD
  have ha : a ∈ S := hsub a (by simp) (by simp [p, p'])
  have h3 := hS ∅
  rw [netProfit, netProfit, h0, Finset.sum_empty] at h3
  by_cases hc : c ∈ S
  · have := hge p' S c hp0' hc
    simp only [p', hac.symm, ↓reduceIte] at this
    simp only [p'] at h3
    linarith [hx S]
  · have h4 := hx' S fun hn => hc (hn (by rw [hp]; simp))
    have := hge p' S a hp0' ha
    simp only [p', ↓reduceIte] at this
    simp only [p'] at h3
    linarith

/-- The values are nonnegative. -/
theorem usedValue_pos (i : Fin 5) : 0 < usedValue i := by fin_cases i <;> simp [usedValue]

/-- The printed values are between `0` and those with free disposal. -/
theorem usedValuesLiteral_mem (i : Fin 5) (S : Finset (Fin 4)) :
    0 ≤ usedValuesLiteral i S ∧ usedValuesLiteral i S ≤ usedValues i S := by
  have := usedValue_pos i
  by_cases h : S = usedPackage i
  · simp [usedValuesLiteral, usedValues, h, this.le]
  · by_cases h' : usedPackage i ⊆ S <;> simp [usedValuesLiteral, usedValues, h, h', this.le]

/-- **Problem 17.3 a** (Krishna, p. 248): the gross substitutes condition is violated for every
bidder, both for the values as printed and for the monotone values with free disposal. -/
theorem problem_17_3_a (i : Fin 5) :
    ¬ GrossSubstitutes (usedValuesLiteral i) ∧ ¬ GrossSubstitutes (usedValues i) := by
  have hne : ∅ ≠ usedPackage i ∧ ¬ usedPackage i ⊆ ∅ := by revert i; decide
  exact ⟨not_grossSubstitutes_used (i := i) (by simp [usedValuesLiteral, hne.1])
      (fun S => (usedValuesLiteral_mem i S).2) (by simp [usedValuesLiteral]),
    not_grossSubstitutes_used (i := i) (by simp [usedValues, hne.2]) (fun S => le_rfl)
      (by simp [usedValues])⟩

/-! ### The race between the two coalitions -/

/-- The course of the auction in Problem 17.3 in terms of the bids `β t i` of the bidders on the
packages that they have use for. `H t i` says that bidder `i` holds such a package. -/
structure IsRace (ε : ℝ) (β : ℕ → Fin 5 → ℝ) (H : ℕ → Fin 5 → Prop) : Prop where
  start : β 0 = 0
  mono : ∀ t i, β t i ≤ β (t + 1) i
  le_add : ∀ t i, β (t + 1) i ≤ β t i + ε
  rise : ∀ t i, ¬ H t i → β t i + ε < usedValue i → β (t + 1) i = β t i + ε
  conflict : ∀ t, H t 3 ∨ H t 4 → ¬ H t 0
  revenue : ∀ t, ¬ H t 3 → ¬ H t 4 →
    β t 3 + β t 4 ≤ β t 0 + β t 1 ∨ β t 3 + β t 4 ≤ β t 0 + β t 2

/-- As long as bidder 1 bids less than `5 - ε`, the bids of 2 and of 3 are at most the bid of 1 plus
the bid of 4, or of 5. -/
theorem IsRace.invariant {ε : ℝ} {β : ℕ → Fin 5 → ℝ} {H : ℕ → Fin 5 → Prop} (h : IsRace ε β H)
    (hε : 0 ≤ ε) (t : ℕ) : 5 - ε ≤ β t 0 ∨ (β t 1 ≤ β t 0 + β t 3 ∧ β t 1 ≤ β t 0 + β t 4 ∧
      β t 2 ≤ β t 0 + β t 3 ∧ β t 2 ≤ β t 0 + β t 4) := by
  have u0 : usedValue 0 = 10 := rfl
  have u3 : usedValue 3 = 10 := rfl
  have u4 : usedValue 4 = 10 := rfl
  induction t with
  | zero => right; simp [h.start]
  | succ t ih =>
    have m := h.mono t
    have a1 := h.le_add t 1
    have a2 := h.le_add t 2
    rcases ih with ih | ⟨i1, i2, i3, i4⟩
    · exact Or.inl (ih.trans (m 0))
    · by_cases hH : H t 3 ∨ H t 4
      · by_cases h0 : β t 0 + ε < usedValue 0
        · have := h.rise t 0 (h.conflict t hH) h0
          right
          refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [m 3, m 4]
        · left; linarith [m 0]
      · rw [not_or] at hH
        by_cases h3 : β t 3 + ε < usedValue 3
        · by_cases h4 : β t 4 + ε < usedValue 4
          · have e3 := h.rise t 3 hH.1 h3
            have e4 := h.rise t 4 hH.2 h4
            right
            refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [m 0]
          · left
            rcases h.revenue t hH.1 hH.2 with r | r <;> linarith [m 0]
        · left
          rcases h.revenue t hH.1 hH.2 with r | r <;> linarith [m 0]

/-- If bidder 1 holds his package at the end, his bid on it is at least `5 - ε`. -/
theorem IsRace.final_bid {ε : ℝ} {β : ℕ → Fin 5 → ℝ} {H : ℕ → Fin 5 → Prop} (h : IsRace ε β H)
    (hε : 0 < ε) {T : ℕ} (hT : β (T + 1) = β T) (h0 : H T 0) : 5 - ε ≤ β T 0 := by
  have u4 : usedValue 4 = 10 := rfl
  have hH : ¬ H T 3 ∧ ¬ H T 4 := not_or.1 fun hc => h.conflict T hc h0
  have h4 : 10 ≤ β T 4 + ε := by
    by_contra hc
    have := h.rise T 4 hH.2 (by linarith)
    rw [hT] at this
    linarith
  rcases h.invariant hε.le T with h1 | ⟨i1, i2, i3, i4⟩
  · exact h1
  · rcases h.revenue T hH.1 hH.2 with r | r <;> linarith

/-- Two bidders who need the same object cannot both hold their packages. -/
theorem used_conflict (A : Allocation (Fin 5) (Fin 4)) {i j : Fin 5} (hij : i ≠ j)
    (h : ∃ a, a ∈ usedPackage i ∧ a ∈ usedPackage j) (hi : usedPackage i ⊆ A.1 i) :
    ¬ usedPackage j ⊆ A.1 j := fun hj => by
  obtain ⟨a, h1, h2⟩ := h
  exact Finset.disjoint_left.1 (A.2.disj i j hij) (hi h1) (hj h2)

/-- The comparison of revenues behind `IsRace.revenue`: if bidders 4 and 5 contribute nothing to the
revenue, and of the bidders 2 and 3 at most one contributes, then their bids on the packages that
they need are not higher than those of the coalition that wins. -/
theorem used_revenue {sel : AllocationRule (Fin 5) (Fin 4)} (hsel : IsSellerRule sel)
    {c : Fin 5 → PackageValue (Fin 4)} (hc0 : ∀ i S, 0 ≤ c i S)
    (hu : ∀ i, c i ((sel c).1 i) ≤ c i (usedPackage i))
    (h12 : c 1 ((sel c).1 1) = 0 ∨ c 2 ((sel c).1 2) = 0)
    (h3 : c 3 ((sel c).1 3) = 0) (h4 : c 4 ((sel c).1 4) = 0) :
    c 3 (usedPackage 3) + c 4 (usedPackage 4) ≤ c 0 (usedPackage 0) + c 1 (usedPackage 1) ∨
      c 3 (usedPackage 3) + c 4 (usedPackage 4) ≤ c 0 (usedPackage 0) + c 2 (usedPackage 2) := by
  have h := hsel c (ofAssign ![4, 4, 3, 3])
  have e3 : (ofAssign ![4, 4, 3, 3] : Allocation (Fin 5) (Fin 4)).1 3 = usedPackage 3 := by decide
  have e4 : (ofAssign ![4, 4, 3, 3] : Allocation (Fin 5) (Fin 4)).1 4 = usedPackage 4 := by decide
  rw [welfare, welfare, Fin.sum_univ_five, Fin.sum_univ_five, e3, e4, h3, h4] at h
  have n0 := hc0 0 ((ofAssign ![4, 4, 3, 3] : Allocation (Fin 5) (Fin 4)).1 0)
  have n1 := hc0 1 ((ofAssign ![4, 4, 3, 3] : Allocation (Fin 5) (Fin 4)).1 1)
  have n2 := hc0 2 ((ofAssign ![4, 4, 3, 3] : Allocation (Fin 5) (Fin 4)).1 2)
  rcases h12 with h1 | h2
  · right; linarith [hu 0, hu 2]
  · left; linarith [hu 0, hu 1]

/-- The report with which bidder 1 gains: a small value `δ` for the package he has use for. -/
def lowReport (δ : ℝ) : PackageValue (Fin 4) := fun S => if usedPackage 0 ⊆ S then δ else 0

/-- **The misreport works.** If the others report values between `0` and those with free disposal,
which agree with the table on the packages they have use for, and bidder 1 reports a function `z`
with `z ≤ δ`, `z(a₁ b₁) = δ` and `z(S) = 0` for packages without use, where `5 ε < δ`, then at the
end of the proxy auction bidder 1 holds a package that contains `a₁ b₁`, and pays at most `δ`. -/
theorem lowReport_wins {sel : AllocationRule (Fin 5) (Fin 4)} (hsel : IsSellerRule sel)
    {x : Fin 5 → PackageValue (Fin 4)} (hx0 : ∀ i S, 0 ≤ x i S)
    (hx1 : ∀ i S, x i S ≤ usedValues i S) (hx2 : ∀ i, x i (usedPackage i) = usedValue i) {δ ε : ℝ}
    {z : PackageValue (Fin 4)} (hz0 : ∀ S, 0 ≤ z S) (hz1 : ∀ S, z S ≤ lowReport δ S)
    (hz2 : z (usedPackage 0) = δ) (hε : 0 < ε) (hδ : 5 * ε < δ)
    {b : ℕ → Fin 5 → PackageValue (Fin 4)} (h : IsProxyRun sel (Function.update x 0 z) ε b) {T : ℕ}
    (hT : IsFinalRound b T) :
    0 < z ((sel (b T)).1 0) ∧ b T 0 ((sel (b T)).1 0) ≤ δ := by
  have hy : ∀ i ≠ 0, Function.update x 0 z i = x i := fun i hi => Function.update_of_ne hi z x
  have hy0 : Function.update x 0 z 0 = z := Function.update_self 0 z x
  have h1 := proxy_efficient hsel (fun j S => by
    by_cases hj : j = 0
    · subst hj; rw [hy0]; exact hz0 S
    · rw [hy j hj]; exact hx0 j S) hε h hT
  have h2 := welfare_le_max (Function.update x 0 z) usedAlloc
  have u : usedAlloc.1 0 = usedPackage 0 ∧ usedAlloc.1 2 = usedPackage 2 := by decide
  have v2 : usedValue 2 = 25 := rfl
  rw [welfare, Fin.sum_univ_five, hy0, hy 1 (by decide), hy 2 (by decide), hy 3 (by decide),
    hy 4 (by decide), u.1, u.2, hx2, hz2, v2] at h2
  rw [welfare, Fin.sum_univ_five, hy0, hy 1 (by decide), hy 2 (by decide), hy 3 (by decide),
    hy 4 (by decide)] at h1
  have h3 := (usedPackage_bounds (sel (b T))).2.1
  simp only at h3
  have h4 : 0 < z ((sel (b T)).1 0) := by
    simp only [Fintype.card_fin] at h1
    push_cast at h1
    linarith [hx0 1 (usedAlloc.1 1), hx0 3 (usedAlloc.1 3), hx0 4 (usedAlloc.1 4),
      hx1 1 ((sel (b T)).1 1), hx1 2 ((sel (b T)).1 2), hx1 3 ((sel (b T)).1 3),
      hx1 4 ((sel (b T)).1 4)]
  refine ⟨h4, ?_⟩
  have h5 := h.le_value T 0 ((sel (b T)).1 0)
  rw [hy0, max_eq_left h4.le] at h5
  refine h5.trans ((hz1 _).trans ?_)
  unfold lowReport
  split_ifs <;> linarith

/-! ### Problem 17.3 b -/

/-- With the printed values the auction is a race: only the bids on the packages of the table are
ever raised. -/
theorem isRace_literal {sel : AllocationRule (Fin 5) (Fin 4)} (hsel : IsSellerRule sel) {ε : ℝ}
    (hε : 0 < ε) {b : ℕ → Fin 5 → PackageValue (Fin 4)}
    (h : IsProxyRun sel usedValuesLiteral ε b) :
    IsRace ε (fun t i => b t i (usedPackage i)) fun t i => (sel (b t)).1 i = usedPackage i := by
  have hz : ∀ t i S, S ≠ usedPackage i → b t i S = 0 := fun t i S hS =>
    le_antisymm (by simpa [usedValuesLiteral, hS] using h.le_value t i S) (h.nonneg hε.le t i S)
  refine ⟨by funext i; simp [h.start], fun t i => h.le_succ hε.le t i _, fun t i => ?_,
    fun t i hH hlt => ?_, fun t hH h0 => ?_, fun t h3 h4 => ?_⟩
  · obtain ⟨M, -, -, hM⟩ := h.step t i
    rw [hM]
    split_ifs
    · exact (minBid_mem hε.le _ _ _ _).2
    · linarith
  · obtain ⟨M, ⟨S, hS⟩, hbest, hM⟩ := h.step t i
    have hm : minBid ε (b t) (sel (b t)).1 i (usedPackage i) = b t i (usedPackage i) + ε := by
      simp [minBid, Ne.symm hH]
    have hSe : S = usedPackage i := by
      by_contra hne
      have h1 := hbest S hS (usedPackage i)
      have h2 := (minBid_mem hε.le (b t) (sel (b t)).1 i S).1
      rw [hm] at h1
      rw [hz t i S hne] at h2
      simp only [usedValuesLiteral, hne, ↓reduceIte] at h1
      linarith
    rw [hM, hm]
    have h3 : usedPackage i ∈ M := hSe ▸ hS
    simp [h3, usedValuesLiteral, hlt.le]
  · rcases hH with hH | hH
    · exact used_conflict (sel (b t)) (i := 3) (j := 0) (by decide) ⟨2, by decide, by decide⟩
        hH.symm.subset h0.symm.subset
    · exact used_conflict (sel (b t)) (i := 4) (j := 0) (by decide) ⟨0, by decide, by decide⟩
        hH.symm.subset h0.symm.subset
  · refine used_revenue hsel (h.nonneg hε.le t) (fun i => ?_) ?_ (hz t 3 _ h3) (hz t 4 _ h4)
    · by_cases hi : (sel (b t)).1 i = usedPackage i
      · rw [hi]
      · rw [hz t i _ hi]; exact h.nonneg hε.le t i _
    · by_cases h1 : (sel (b t)).1 1 = usedPackage 1
      · exact Or.inr (hz t 2 _ fun h2 => used_conflict (sel (b t)) (i := 1) (j := 2) (by decide)
          ⟨1, by decide, by decide⟩ h1.symm.subset h2.symm.subset)
      · exact Or.inl (hz t 1 _ h1)

/-- The payoff of bidder 1 from truthful reports is at most `5 + ε`, with the printed values. -/
theorem truthful_payoff_literal {sel : AllocationRule (Fin 5) (Fin 4)} (hsel : IsSellerRule sel)
    {ε : ℝ} (hε : 0 < ε) {b : ℕ → Fin 5 → PackageValue (Fin 4)}
    (h : IsProxyRun sel usedValuesLiteral ε b) {T : ℕ} (hT : IsFinalRound b T) :
    proxyPayoff sel usedValuesLiteral (b T) 0 ≤ 5 + ε := by
  have h1 := isRace_literal hsel hε h
  by_cases hH : (sel (b T)).1 0 = usedPackage 0
  · have h2 := h1.final_bid hε (T := T) (by funext i; rw [hT]) hH
    have v : usedValue 0 = 10 := rfl
    simp only [proxyPayoff, hH, usedValuesLiteral, ↓reduceIte, v]
    linarith
  · have := h.nonneg hε.le T 0 ((sel (b T)).1 0)
    simp only [proxyPayoff, usedValuesLiteral, hH, ↓reduceIte]
    linarith

/-- **Problem 17.3 b** (Krishna, p. 248), with the values as printed: it is not an equilibrium for
each bidder to report truthfully to his proxy. If the others report truthfully, bidder 1 gains at
least `5 - 7 ε > 0` by reporting the value `6 ε` instead of `10` for `a₁ b₁`. This holds for every
increment `ε ≤ 1/2`, every seller's rule and every way in which the proxies break ties. -/
theorem problem_17_3_b {sel : AllocationRule (Fin 5) (Fin 4)} (hsel : IsSellerRule sel) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) {b b' : ℕ → Fin 5 → PackageValue (Fin 4)}
    (h : IsProxyRun sel usedValuesLiteral ε b) {T : ℕ} (hT : IsFinalRound b T)
    (h' : IsProxyRun sel (Function.update usedValuesLiteral 0
      fun S => if S = usedPackage 0 then 6 * ε else 0) ε b') {T' : ℕ} (hT' : IsFinalRound b' T') :
    proxyPayoff sel usedValuesLiteral (b T) 0 + (5 - 7 * ε) ≤
        proxyPayoff sel usedValuesLiteral (b' T') 0 ∧
      proxyPayoff sel usedValuesLiteral (b T) 0 < proxyPayoff sel usedValuesLiteral (b' T') 0 := by
  have h1 := truthful_payoff_literal hsel hε h hT
  obtain ⟨h2, h3⟩ := lowReport_wins (δ := 6 * ε) hsel (fun i S => (usedValuesLiteral_mem i S).1)
    (fun i S => (usedValuesLiteral_mem i S).2) (fun i => by simp [usedValuesLiteral])
    (fun S => by split_ifs <;> linarith) (fun S => by
      unfold lowReport
      by_cases hS : S = usedPackage 0
      · simp [hS]
      · by_cases hS' : usedPackage 0 ⊆ S <;> simp [hS, hS', hε.le])
    (by simp) hε (by linarith) h' hT'
  have h4 : (sel (b' T')).1 0 = usedPackage 0 := by
    by_contra hn
    simp [hn] at h2
  have v : usedValue 0 = 10 := rfl
  have h5 : 10 - 6 * ε ≤ proxyPayoff sel usedValuesLiteral (b' T') 0 := by
    rw [h4] at h3
    simp only [proxyPayoff, h4, usedValuesLiteral, ↓reduceIte, v]
    linarith
  constructor <;> linarith

/-- With monotone values nobody bids on packages without use for him. -/
theorem proxyBids_useless {sel : AllocationRule (Fin 5) (Fin 4)} {ε : ℝ} (hε : 0 < ε) (t : ℕ)
    (i : Fin 5) {S : Finset (Fin 4)} (hS : ¬ usedPackage i ⊆ S) :
    proxyBids sel usedValues ε t i S = 0 :=
  have h := proxyBids_isRun sel usedValues ε
  le_antisymm (by simpa [usedValues, hS] using h.le_value t i S) (h.nonneg hε.le t i S)

/-- One round with monotone values, if proxies bid on all most profitable packages and if the bids
of bidder `i` on all packages that contain what he needs are equal: these bids rise together if he
holds none of these packages, and stay otherwise. -/
theorem proxyBids_round {sel : AllocationRule (Fin 5) (Fin 4)} {ε : ℝ} (hε : 0 < ε) (t : ℕ)
    (i : Fin 5) (he : ∀ S, usedPackage i ⊆ S →
      proxyBids sel usedValues ε t i S = proxyBids sel usedValues ε t i (usedPackage i))
    (S : Finset (Fin 4)) (hS : usedPackage i ⊆ S) :
    proxyBids sel usedValues ε (t + 1) i S =
      if ¬ usedPackage i ⊆ (sel (proxyBids sel usedValues ε t)).1 i ∧
          proxyBids sel usedValues ε t i (usedPackage i) + ε ≤ usedValue i then
        proxyBids sel usedValues ε t i (usedPackage i) + ε
      else proxyBids sel usedValues ε t i (usedPackage i) := by
  have hz : ∀ S, ¬ usedPackage i ⊆ S → proxyBids sel usedValues ε t i S = 0 := fun S hS =>
    proxyBids_useless hε t i hS
  rw [proxyBids]
  generalize hb : proxyBids sel usedValues ε t = c at *
  generalize sel c = A at *
  have hv : ∀ T, usedPackage i ⊆ T → usedValues i T = usedValue i := fun T hT => by
    simp [usedValues, hT]
  have hv0 : ∀ T, ¬ usedPackage i ⊆ T → usedValues i T = 0 := fun T hT => by
    simp [usedValues, hT]
  by_cases hA : usedPackage i ⊆ A.1 i
  · simp only [hA, not_true_eq_false, false_and, ↓reduceIte]
    by_cases hSA : S = A.1 i
    · have : minBid ε c A.1 i S = c i S := by simp [minBid, hSA]
      rw [this, ite_self, he S hS]
    · have h1 : minBid ε c A.1 i S = c i S + ε := by simp [minBid, hSA]
      have h2 : ¬ ∀ T, usedValues i T - minBid ε c A.1 i T ≤
          usedValues i S - minBid ε c A.1 i S := fun hc => by
        have := hc (A.1 i)
        have h3 : minBid ε c A.1 i (A.1 i) = c i (A.1 i) := by simp [minBid]
        rw [h1, h3, hv _ hA, hv _ hS, he _ hA, he _ hS] at this
        linarith
      simp only [h2, false_and, ↓reduceIte]
      exact he S hS
  · have hm : ∀ T, usedPackage i ⊆ T → minBid ε c A.1 i T = c i (usedPackage i) + ε :=
      fun T hT => by
        have : T ≠ A.1 i := fun hc => hA (hc ▸ hT)
        simp [minBid, this, he T hT]
    simp only [hA, not_false_eq_true, true_and, hm S hS, hv S hS]
    by_cases hle : c i (usedPackage i) + ε ≤ usedValue i
    · have h2 : ∀ T, usedValues i T - minBid ε c A.1 i T ≤
          usedValue i - (c i (usedPackage i) + ε) := fun T => by
        by_cases hT : usedPackage i ⊆ T
        · rw [hm T hT, hv T hT]
        · have := (minBid_mem hε.le c A.1 i T).1
          rw [hz T hT] at this
          rw [hv0 T hT]
          linarith
      simp only [h2, implies_true, hle, and_self, ↓reduceIte]
    · simp only [hle, and_false, ↓reduceIte]
      exact he S hS

/-- With monotone values, if proxies bid on all most profitable packages, the bids of a bidder on
all the packages that contain what he needs are always equal. -/
theorem proxyBids_equal {sel : AllocationRule (Fin 5) (Fin 4)} {ε : ℝ} (hε : 0 < ε) (t : ℕ)
    (i : Fin 5) (S : Finset (Fin 4)) (hS : usedPackage i ⊆ S) :
    proxyBids sel usedValues ε t i S = proxyBids sel usedValues ε t i (usedPackage i) := by
  induction t generalizing S with
  | zero => rfl
  | succ t ih =>
    rw [proxyBids_round hε t i ih S hS, proxyBids_round hε t i ih _ (Finset.Subset.refl _)]

/-- With monotone values the auction is the same race, if proxies bid on all most profitable
packages. -/
theorem isRace_monotone {sel : AllocationRule (Fin 5) (Fin 4)} (hsel : IsSellerRule sel) {ε : ℝ}
    (hε : 0 < ε) : IsRace ε (fun t i => proxyBids sel usedValues ε t i (usedPackage i))
      fun t i => usedPackage i ⊆ (sel (proxyBids sel usedValues ε t)).1 i := by
  have h := proxyBids_isRun sel usedValues ε
  have hr := fun t i => proxyBids_round (sel := sel) hε t i (proxyBids_equal hε t i) _
    (Finset.Subset.refl _)
  refine ⟨rfl, fun t i => h.le_succ hε.le t i _, fun t i => ?_, fun t i hH hlt => ?_,
    fun t hH => ?_, fun t h3 h4 => ?_⟩
  · rw [hr]
    split_ifs <;> linarith
  · rw [hr]
    simp [hH, hlt.le]
  · rcases hH with hH | hH
    · exact used_conflict _ (i := 3) (j := 0) (by decide) ⟨2, by decide, by decide⟩ hH
    · exact used_conflict _ (i := 4) (j := 0) (by decide) ⟨0, by decide, by decide⟩ hH
  · refine used_revenue hsel (h.nonneg hε.le t) (fun i => ?_) ?_ (proxyBids_useless hε t 3 h3)
      (proxyBids_useless hε t 4 h4)
    · by_cases hi : usedPackage i ⊆ (sel (proxyBids sel usedValues ε t)).1 i
      · rw [proxyBids_equal hε t i _ hi]
      · rw [proxyBids_useless hε t i hi]; exact h.nonneg hε.le t i _
    · by_cases h1 : usedPackage 1 ⊆ (sel (proxyBids sel usedValues ε t)).1 1
      · exact Or.inr (proxyBids_useless hε t 2 (used_conflict _ (i := 1) (j := 2) (by decide)
          ⟨1, by decide, by decide⟩ h1))
      · exact Or.inl (proxyBids_useless hε t 1 h1)

/-- **Problem 17.3 b** (Krishna, p. 248) for the monotone values with free disposal, if proxies bid
on all most profitable packages: truthful reporting is not an equilibrium. If the others report
truthfully, bidder 1 gains at least `5 - 7 ε > 0` by reporting the value `6 ε` instead of `10`, for
every increment `ε ≤ 1/2`. -/
theorem problem_17_3_b_monotone {sel : AllocationRule (Fin 5) (Fin 4)} (hsel : IsSellerRule sel)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) {T T' : ℕ}
    (hT : IsFinalRound (proxyBids sel usedValues ε) T)
    (hT' : IsFinalRound (proxyBids sel (Function.update usedValues 0 (lowReport (6 * ε))) ε) T') :
    proxyPayoff sel usedValues (proxyBids sel usedValues ε T) 0 + (5 - 7 * ε) ≤ proxyPayoff sel
        usedValues (proxyBids sel (Function.update usedValues 0 (lowReport (6 * ε))) ε T') 0 ∧
      proxyPayoff sel usedValues (proxyBids sel usedValues ε T) 0 < proxyPayoff sel
        usedValues (proxyBids sel (Function.update usedValues 0 (lowReport (6 * ε))) ε T') 0 := by
  have v : usedValue 0 = 10 := rfl
  have h1 : proxyPayoff sel usedValues (proxyBids sel usedValues ε T) 0 ≤ 5 + ε := by
    by_cases hH : usedPackage 0 ⊆ (sel (proxyBids sel usedValues ε T)).1 0
    · have h2 := (isRace_monotone hsel hε).final_bid hε (T := T) (by funext i; rw [hT]) hH
      simp only [proxyPayoff, usedValues, hH, ↓reduceIte, v]
      rw [proxyBids_equal hε T 0 _ hH]
      linarith
    · have := (proxyBids_isRun sel usedValues ε).nonneg hε.le T 0
        ((sel (proxyBids sel usedValues ε T)).1 0)
      simp only [proxyPayoff, usedValues, hH, ↓reduceIte] at this ⊢
      linarith
  have hx0 : ∀ i S, 0 ≤ usedValues i S := fun i S =>
    (usedValuesLiteral_mem i S).1.trans (usedValuesLiteral_mem i S).2
  obtain ⟨h2, h3⟩ := lowReport_wins (δ := 6 * ε) hsel hx0 (fun i S => le_rfl)
    (fun i => by simp [usedValues]) (fun S => by unfold lowReport; split_ifs <;> linarith)
    (fun S => le_rfl) (by simp [lowReport]) hε (by linarith) (proxyBids_isRun sel _ ε) hT'
  have h4 : usedPackage 0 ⊆
      (sel (proxyBids sel (Function.update usedValues 0 (lowReport (6 * ε))) ε T')).1 0 := by
    by_contra hn
    simp [lowReport, hn] at h2
  have h5 : 10 - 6 * ε ≤ proxyPayoff sel usedValues
      (proxyBids sel (Function.update usedValues 0 (lowReport (6 * ε))) ε T') 0 := by
    simp only [proxyPayoff]
    have h6 : usedValues 0 ((sel (proxyBids sel (Function.update usedValues 0
        (lowReport (6 * ε))) ε T')).1 0) = 10 := by
      simp only [usedValues, h4, ↓reduceIte, v]
    rw [h6]
    linarith
  constructor <;> linarith

end Krishna.PackagesPositions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# VCG payoffs and the core

Krishna, *Auction Theory*, Chapter Notes, p. 248: the statements about the core of the cooperative
game defined by the surplus function `w`. The players are the seller and the bidders. A coalition of
the seller and the bidders in `I` is worth `w(I)`, and a coalition without the seller is worth `0`.

* `claim_17_core_largest`: the VCG payoff of a *bidder* is the largest payoff that he gets in any
  core allocation.
* `claim_17_core_seller`: the VCG revenue is a *lower* bound for the seller's payoff in the core,
  and her largest core payoff is `w(N)`. The book says that the VCG payoff is the largest core
  payoff also for the seller; `claim_17_core_seller_printed_false`.
* `claim_17_core_vcg`: under the gross substitutes condition the VCG payoffs lie in the core.
* `proxy_near_core`: for all values, the outcome of the ascending proxy auction with truthful
  reports is in the core up to a multiple of `ε`.
-/

namespace Krishna.PackagesPositions

open Krishna.NonidenticalObjects

variable {ι K : Type*} [Fintype ι] [Fintype K] [DecidableEq K]

/-- The core of the game among the seller and the bidders (Krishna, p. 248): the payoff `r` of the
seller and the payoffs `u` of the bidders divide `w(N)`, and no coalition can improve upon them. -/
structure IsCore (w : Finset ι → ℝ) (r : ℝ) (u : ι → ℝ) : Prop where
  total : r + ∑ i, u i = w Finset.univ
  bidders : ∀ i, 0 ≤ u i
  coalition : ∀ I : Finset ι, w I ≤ r + ∑ i ∈ I, u i

/-- Giving everything to the seller is a core allocation, for nonnegative values. -/
theorem isCore_seller [Nonempty ι] {x : ι → PackageValue K} (hx : ∀ i S, 0 ≤ x i S) :
    IsCore (surplus x) (surplus x Finset.univ) 0 :=
  ⟨by simp, fun _ => le_rfl, fun I => by simpa using surplus_mono hx (Finset.subset_univ I)⟩

/-- **Claim** (Krishna, p. 248): the payoff of bidder `i` in the VCG mechanism is the largest payoff
that he obtains in any core allocation, and there is a core allocation in which he obtains it. -/
theorem claim_17_core_largest [DecidableEq ι] {x : ι → PackageValue K} (hx : ∀ i S, 0 ≤ x i S)
    (i : ι) : (∀ r u, IsCore (surplus x) r u → u i ≤ vcgPayoff x i) ∧
      ∃ r u, IsCore (surplus x) r u ∧ u i = vcgPayoff x i := by
  have : Nonempty ι := ⟨i⟩
  constructor
  · intro r u h
    have h1 := h.total
    have h2 := h.coalition (Finset.univ.erase i)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1
    rw [vcgPayoff]
    linarith
  · refine ⟨surplus x (Finset.univ.erase i), Pi.single i (vcgPayoff x i), ⟨?_, fun j => ?_,
      fun I => ?_⟩, by simp⟩
    · rw [Finset.sum_pi_single']
      simp [vcgPayoff]
    · by_cases hj : j = i
      · subst hj; simpa using vcgPayoff_nonneg hx j
      · simp [hj]
    · rw [Finset.sum_pi_single']
      by_cases hi : i ∈ I
      · simp only [hi, ↓reduceIte, vcgPayoff, add_sub_cancel]
        exact surplus_mono hx (Finset.subset_univ I)
      · simp only [hi, ↓reduceIte, add_zero]
        exact surplus_mono hx fun j hj =>
          Finset.mem_erase.2 ⟨fun h => hi (h ▸ hj), Finset.mem_univ j⟩

/-- The seller's revenue in the VCG mechanism is `w(N)` less the VCG payoffs of the bidders. -/
theorem vcgRevenue_eq_surplus [DecidableEq ι] {X : ι → Set (PackageValue K)}
    {S : AllocationRule ι K} (hS : EfficientOn X S) (h0 : ∀ i, 0 ∈ X i) {x : ι → PackageValue K}
    (hx : ∀ i, x i ∈ X i) :
    vcgRevenue S x = surplus x Finset.univ - ∑ i, vcgPayoff x i := by
  simp only [← equation_17_1 hS h0 hx, Finset.sum_sub_distrib, vcgRevenue]
  rw [surplus_univ, equation_16_2 (hS x hx), welfare]
  ring

/-- **Claim** (Krishna, p. 248), corrected for the seller: in every core allocation she gets at
least her revenue in the VCG mechanism, `w(N) - ∑ᵢ πⁱ`, and at most `w(N)`, which she can obtain. -/
theorem claim_17_core_seller [DecidableEq ι] [Nonempty ι] {x : ι → PackageValue K}
    (hx : ∀ i S, 0 ≤ x i S) :
    (∀ r u, IsCore (surplus x) r u → surplus x Finset.univ - ∑ i, vcgPayoff x i ≤ r ∧
      r ≤ surplus x Finset.univ) ∧ IsCore (surplus x) (surplus x Finset.univ) 0 := by
  refine ⟨fun r u h => ⟨?_, ?_⟩, isCore_seller hx⟩
  · have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      (claim_17_core_largest hx i).1 r u h
    linarith [h.total]
  · linarith [h.total, Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h.bidders i]

/-- **The claim for the seller is false as printed** (Krishna, p. 248): the VCG payoff of the seller
is not the largest payoff that she can obtain in the core. In the example all bidders satisfy the
gross substitutes condition, and there is a core allocation that gives her more than the revenue of
the VCG mechanism. -/
theorem claim_17_core_seller_printed_false :
    ∃ x : Fin 2 → PackageValue (Fin 2), (∀ i, IsPackageValue (x i)) ∧
      (∀ i, GrossSubstitutes (x i)) ∧ ∃ r u, IsCore (surplus x) r u ∧
        ∀ S : AllocationRule (Fin 2) (Fin 2), EfficientOn (fun _ => Set.univ) S →
          vcgRevenue S x < r := by
  have h0 := fun i S => (smallValues_ok.1 i).nonneg S
  refine ⟨_, smallValues_ok.1, smallValues_ok.2, _, _, isCore_seller h0, fun S hS => ?_⟩
  rw [vcgRevenue_eq_surplus hS (fun _ => Set.mem_univ _) fun _ => Set.mem_univ _,
    Fin.sum_univ_two, smallValues_vcg]
  linarith [vcgPayoff_nonneg h0 1]

/-- If `w` is submodular, a set `D` of additional bidders adds at least their VCG payoffs. -/
theorem sum_vcgPayoff_le [DecidableEq ι] {x : ι → PackageValue K}
    (hw : IsSubstitutes (surplus x)) (I D : Finset ι) (hD : Disjoint I D) :
    ∑ i ∈ D, vcgPayoff x i ≤ surplus x (I ∪ D) - surplus x I := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert i D hi ih =>
    rw [Finset.disjoint_insert_right] at hD
    have := vcgPayoff_le_marginal hw (I := I ∪ D) (i := i) (by simp [hD.1, hi])
    rw [Finset.sum_insert hi, Finset.union_insert]
    linarith [ih hD.2]

/-- **Claim** (Krishna, p. 248): under the gross substitutes condition the vector of VCG payoffs,
with the VCG revenue for the seller, lies in the core. -/
theorem claim_17_core_vcg [DecidableEq ι] {x : ι → PackageValue K} (hx : ∀ i S, 0 ≤ x i S)
    (hgs : ∀ i, GrossSubstitutes (x i)) :
    IsCore (surplus x) (surplus x Finset.univ - ∑ i, vcgPayoff x i) (vcgPayoff x) := by
  refine ⟨by ring, fun i => vcgPayoff_nonneg hx i, fun I => ?_⟩
  have h := sum_vcgPayoff_le (fun _ _ _ _ hJ hIJ => lemma_17_1 hgs hIJ hJ) I Iᶜ disjoint_compl_right
  rw [Finset.union_compl] at h
  have := Finset.sum_add_sum_compl I (vcgPayoff x)
  linarith

/-- For all nonnegative values, truthful reports in the ascending proxy auction lead to the core up
to multiples of `ε`: the revenue and the final payoffs of the bidders in `I` add up to at least
`w(I) - |I| ε`. -/
theorem proxy_near_core [Nonempty ι] {sel : AllocationRule ι K} (hsel : IsSellerRule sel)
    {x : ι → PackageValue K} (hx : ∀ i S, 0 ≤ x i S) {ε : ℝ} (hε : 0 < ε)
    {b : ℕ → ι → PackageValue K} (h : IsProxyRun sel x ε b) {T : ℕ} (hT : IsFinalRound b T)
    (I : Finset ι) : surplus x I - I.card * ε ≤
      welfare (b T) (sel (b T)).1 + ∑ i ∈ I, proxyPayoff sel x (b T) i := by
  have h1 := revenue_ge (z := x) hsel (h.nonneg hε.le T) I
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ I) => (h.final_profit hε hT (hx i)).1
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h2
  linarith

end Krishna.PackagesPositions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Positions and the VCG mechanism

Krishna, *Auction Theory*, §17.2, pp. 244-245.

* `IsPositions α K`: the values `α₁ > α₂ > … > α_K > 0` of the positions; `α_k = 0` for `k > K`.
* `posValue`: positions as objects in the sense of Chapter 16. A bidder with value `v` can use only
  one position, so a set of positions is worth `v` times the value of the best of them.
* `IsRanking x e`: the bidders are renamed `e 1, e 2, …, e N` in decreasing order of `x`.
* `positionPay`: the right-hand side of (17.4), `∑_{j=i+1}^{K+1} (α_{j-1} - α_j) xʲ`.
* `menu_optimal`: at these prices everybody prefers the position that corresponds to his rank.

Allocation and payments of the VCG mechanism are derived in the module `PositionsVCG`.
-/

namespace Krishna.PackagesPositions

open Krishna.NonidenticalObjects

/-- Krishna, p. 244: the values of the positions: `α₁ > α₂ > … > α_K > 0`. By convention `α_k = 0`
for `k > K`; the number `α 0` has no meaning. -/
structure IsPositions (α : ℕ → ℝ) (K : ℕ) : Prop where
  pos : ∀ k, 1 ≤ k → k ≤ K → 0 < α k
  anti : ∀ k, 1 ≤ k → k < K → α (k + 1) < α k
  zero : ∀ k, K < k → α k = 0

/-- An example with three positions. -/
theorem isPositions_example : IsPositions (fun k => if k ≤ 3 then 4 - (k : ℝ) else 0) 3 := by
  refine ⟨fun k h1 h2 => ?_, fun k h1 h2 => ?_, fun k h => by simp [not_le.2 h]⟩
  · have : (k : ℝ) ≤ 3 := by exact_mod_cast h2
    simp only [h2, ↓reduceIte]; linarith
  · have h3 : k ≤ 3 := h2.le
    have h4 : k + 1 ≤ 3 := h2
    simp only [h3, h4, ↓reduceIte]; push_cast; linarith

variable {α : ℕ → ℝ} {K : ℕ}

/-- The values of positions are nonnegative. -/
theorem IsPositions.nonneg (h : IsPositions α K) {k : ℕ} (hk : 1 ≤ k) : 0 ≤ α k := by
  rcases le_or_gt k K with h1 | h1
  · exact (h.pos k hk h1).le
  · exact (h.zero k h1).ge

/-- A lower position is worth strictly less, up to position `K`. -/
theorem IsPositions.lt_succ (h : IsPositions α K) {k : ℕ} (hk : 1 ≤ k) (hK : k ≤ K) :
    α (k + 1) < α k := by
  rcases hK.lt_or_eq with h1 | h1
  · exact h.anti k hk h1
  · subst h1; rw [h.zero _ (Nat.lt_succ_self _)]; exact h.pos _ hk le_rfl

/-- The values of positions do not increase. -/
theorem IsPositions.le_of_le (h : IsPositions α K) {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    α k ≤ α j := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    refine le_trans ?_ ih
    rcases le_or_gt k K with h1 | h1
    · exact (h.lt_succ (hj.trans hk) h1).le
    · rw [h.zero _ h1, h.zero _ (h1.trans (Nat.lt_succ_self k))]

/-! ### The price menu -/

/-- The payment for position `k` that is generated by a list `y` of values:
`∑_{j=k}^{K} (α_j - α_{j+1}) y_j`. -/
def menuPrice (α : ℕ → ℝ) (K : ℕ) (y : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc k K, (α j - α (j + 1)) * y j

/-- Beyond position `K` nothing is paid. -/
theorem menuPrice_of_lt {y : ℕ → ℝ} {k : ℕ} (h : K < k) : menuPrice α K y k = 0 := by
  rw [menuPrice, Finset.Icc_eq_empty (not_le.2 h), Finset.sum_empty]

/-- The payments for adjacent positions. -/
theorem menuPrice_step {y : ℕ → ℝ} {k : ℕ} (h : k ≤ K) :
    menuPrice α K y k = (α k - α (k + 1)) * y k + menuPrice α K y (k + 1) := by
  rw [menuPrice, menuPrice, ← Finset.insert_Icc_add_one_left_eq_Icc h, Finset.sum_insert (by simp)]

/-- The payments are nonnegative for nonnegative values. -/
theorem menuPrice_nonneg (hα : IsPositions α K) {y : ℕ → ℝ} (hy : ∀ j, 1 ≤ j → j ≤ K → 0 ≤ y j)
    {k : ℕ} (hk : 1 ≤ k) : 0 ≤ menuPrice α K y k :=
  Finset.sum_nonneg fun j hj => by
    rw [Finset.mem_Icc] at hj
    exact mul_nonneg (sub_nonneg.2 (hα.lt_succ (hk.trans hj.1) hj.2).le) (hy j (hk.trans hj.1) hj.2)

/-- The gain from position `k` over position `k + 1`. -/
theorem menu_diff (hα : IsPositions α K) (y : ℕ → ℝ) (v : ℝ) (k : ℕ) :
    (α k * v - menuPrice α K y k) - (α (k + 1) * v - menuPrice α K y (k + 1)) =
      if k ≤ K then (α k - α (k + 1)) * (v - y k) else 0 := by
  split_ifs with h
  · rw [menuPrice_step h]; ring
  · rw [not_le] at h
    rw [menuPrice_of_lt h, menuPrice_of_lt (h.trans (Nat.lt_succ_self k)), hα.zero _ h,
      hα.zero _ (h.trans (Nat.lt_succ_self k))]
    ring

/-- **Everybody prefers the position of his rank**: if `v` is at most `y_j` for `j < r` and at least
`y_j` for `r ≤ j ≤ K`, then at the prices of the menu no position is better than position `r` for a
bidder with value `v`. For `r > K` this means that he prefers to get no position. -/
theorem menu_optimal (hα : IsPositions α K) {y : ℕ → ℝ} {v : ℝ} {r : ℕ} (hr : 1 ≤ r)
    (h1 : ∀ j, 1 ≤ j → j < r → v ≤ y j) (h2 : ∀ j, r ≤ j → j ≤ K → y j ≤ v) {k : ℕ} (hk : 1 ≤ k) :
    α k * v - menuPrice α K y k ≤ α r * v - menuPrice α K y r := by
  rcases le_total r k with h | h
  · induction k, h using Nat.le_induction with
    | base => exact le_rfl
    | succ k hrk ih =>
      have hd := menu_diff hα y v k
      split_ifs at hd with hK
      · have := mul_nonneg (sub_nonneg.2 (hα.lt_succ (hr.trans hrk) hK).le)
          (sub_nonneg.2 (h2 k hrk hK))
        linarith [ih (hr.trans hrk)]
      · linarith [ih (hr.trans hrk)]
  · induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ k hkr ih =>
      have hd := menu_diff hα y v k
      have := ih (Nat.le_succ_of_le hk)
      split_ifs at hd with hK
      · have := mul_nonneg (sub_nonneg.2 (hα.lt_succ hk hK).le) (sub_nonneg.2 (h1 k hk hkr))
        linarith
      · linarith

/-- If the values `y_j` for `j ≥ r` are strictly below `v`, then positions below `r` are strictly
worse than position `r`. (The next higher position `r - 1` may be equally good.) -/
theorem menu_strict (hα : IsPositions α K) {y : ℕ → ℝ} {v : ℝ} {r : ℕ} (hr : 1 ≤ r)
    (h1 : ∀ j, 1 ≤ j → j < r → v ≤ y j) (h2 : ∀ j, r ≤ j → j ≤ K → y j < v) {k : ℕ}
    (hkK : k ≤ K) (hk : r < k) :
    α k * v - menuPrice α K y k < α r * v - menuPrice α K y r := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hmK : m ≤ K := by omega
  have hd := menu_diff hα y v m
  simp only [hmK, ↓reduceIte] at hd
  have := mul_pos (sub_pos.2 (hα.lt_succ (by omega) hmK)) (sub_pos.2 (h2 m (by omega) hmK))
  linarith [menu_optimal hα hr h1 (fun j a b => (h2 j a b).le) (k := m) (by omega)]

/-- The right-hand side of **(17.4)** (Krishna, p. 245):
`∑_{j=i+1}^{K+1} (α_{j-1} - α_j) x^j`, where `x^j` is the `j`-th highest value. -/
def positionPay (α : ℕ → ℝ) (K : ℕ) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc (i + 1) (K + 1), (α (j - 1) - α j) * x j

/-- The payments (17.4) form the menu generated by the values `x², x³, …`. -/
theorem positionPay_eq_menu (α : ℕ → ℝ) (K : ℕ) (x : ℕ → ℝ) (i : ℕ) :
    positionPay α K x i = menuPrice α K (fun j => x (j + 1)) i := by
  rw [positionPay, menuPrice, ← Finset.map_add_right_Icc, Finset.sum_map]
  simp

/-! ### Positions as objects -/

/-- Positions as objects (Krishna, pp. 239, 244): the positions `1, …, K` are the elements of
`Fin K`, and position `a + 1` belongs to `a`. A bidder with value `v` can use at most one position,
so the value of a set of positions is `v` times the value of the best of them, and `0` for the
empty set. -/
def posValue (α : ℕ → ℝ) (K : ℕ) (v : ℝ) : PackageValue (Fin K) := fun S =>
  if h : S.Nonempty then v * α (S.min' h + 1) else 0

/-- The value of a single position. -/
theorem posValue_singleton (v : ℝ) (a : Fin K) : posValue α K v {a} = v * α (a + 1) := by
  simp [posValue]

/-- The value of no position. -/
theorem posValue_empty (v : ℝ) : posValue α K v ∅ = 0 := by simp [posValue]

/-- A bidder with value `0`. -/
theorem posValue_zero : posValue α K 0 = 0 := by
  funext S; simp [posValue]

/-- The values of sets of positions satisfy the standing assumptions of Chapter 16. -/
theorem isPackageValue_pos (hα : IsPositions α K) {v : ℝ} (hv : 0 ≤ v) :
    IsPackageValue (posValue α K v) := by
  refine ⟨posValue_empty v, fun S T hST => ?_⟩
  by_cases hS : S.Nonempty
  · have hT : T.Nonempty := hS.mono hST
    simp only [posValue, hS, hT, ↓reduceDIte]
    refine mul_le_mul_of_nonneg_left (hα.le_of_le (by omega) ?_) hv
    have := Finset.min'_subset hS hST
    omega
  · by_cases hT : T.Nonempty
    · simp only [posValue, hS, hT, ↓reduceDIte]
      exact mul_nonneg hv (hα.nonneg (by omega))
    · simp [posValue, hS, hT]

/-! ### Ranking the bidders -/

variable {ι : Type*} [Fintype ι]

/-- Krishna, pp. 244-245: renaming the bidders as `e 1, e 2, …, e N` such that
`x(e 1) ≥ x(e 2) ≥ … ≥ x(e N)`. -/
structure IsRanking (x : ι → ℝ) (e : ℕ → ι) : Prop where
  inj : ∀ j k, 1 ≤ j → j ≤ Fintype.card ι → 1 ≤ k → k ≤ Fintype.card ι → e j = e k → j = k
  anti : ∀ j k, 1 ≤ j → j ≤ k → k ≤ Fintype.card ι → x (e k) ≤ x (e j)

/-- The renaming reaches all bidders. -/
theorem IsRanking.image [DecidableEq ι] {x : ι → ℝ} {e : ℕ → ι} (h : IsRanking x e) :
    (Finset.Icc 1 (Fintype.card ι)).image e = Finset.univ := by
  refine Finset.eq_univ_of_card _ ?_
  rw [Finset.card_image_of_injOn, Nat.card_Icc, Nat.add_sub_cancel]
  intro j hj k hk hjk
  rw [Finset.mem_coe, Finset.mem_Icc] at hj hk
  exact h.inj j k hj.1 hj.2 hk.1 hk.2 hjk

/-- Every bidder has a rank. -/
theorem IsRanking.exists_rank {x : ι → ℝ} {e : ℕ → ι} (h : IsRanking x e) (i : ι) :
    ∃ r, 1 ≤ r ∧ r ≤ Fintype.card ι ∧ e r = i := by
  classical
  have : i ∈ (Finset.Icc 1 (Fintype.card ι)).image e := by rw [h.image]; exact Finset.mem_univ i
  obtain ⟨r, hr, he⟩ := Finset.mem_image.1 this
  rw [Finset.mem_Icc] at hr
  exact ⟨r, hr.1, hr.2, he⟩

/-- Summation over the bidders in the order of their ranks. -/
theorem IsRanking.sum_eq {x : ι → ℝ} {e : ℕ → ι} (h : IsRanking x e) (f : ι → ℝ) :
    ∑ i, f i = ∑ r ∈ Finset.Icc 1 (Fintype.card ι), f (e r) := by
  classical
  rw [← h.image, Finset.sum_image]
  intro j hj k hk hjk
  rw [Finset.mem_coe, Finset.mem_Icc] at hj hk
  exact h.inj j k hj.1 hj.2 hk.1 hk.2 hjk

/-- The bidders can always be renamed in decreasing order. -/
theorem exists_ranking [Nonempty ι] (x : ι → ℝ) : ∃ e : ℕ → ι, IsRanking x e := by
  let N := Fintype.card ι
  let f : Fin N ≃ ι := (Fintype.equivFin ι).symm
  let g : Fin N → ℝ := fun j => -x (f j)
  let s : Equiv.Perm (Fin N) := Tuple.sort g
  have hs : Monotone (g ∘ s) := Tuple.monotone_sort g
  have hN : 0 < N := Fintype.card_pos
  refine ⟨fun k => f (s ⟨(k - 1) % N, Nat.mod_lt _ hN⟩), fun j k hj1 hj2 hk1 hk2 h => ?_,
    fun j k hj hjk hk => ?_⟩
  · have h1 := congrArg Fin.val (s.injective (f.injective h))
    simp only at h1
    rw [Nat.mod_eq_of_lt (show j - 1 < N by omega),
      Nat.mod_eq_of_lt (show k - 1 < N by omega)] at h1
    omega
  · have h1 : (⟨(j - 1) % N, Nat.mod_lt _ hN⟩ : Fin N) ≤ ⟨(k - 1) % N, Nat.mod_lt _ hN⟩ := by
      rw [Fin.mk_le_mk, Nat.mod_eq_of_lt (show j - 1 < N by omega),
        Nat.mod_eq_of_lt (show k - 1 < N by omega)]
      omega
    have := hs h1
    simp only [g, Function.comp_apply] at this
    linarith

/-! ### The VCG mechanism -/

variable [DecidableEq ι]

/-- The allocation that gives position `k` to the bidder `e k` (Krishna, p. 245). -/
def posAlloc (K : ℕ) (e : ℕ → ι) : Allocation ι (Fin K) := ofAssign fun a => e (a + 1)

/-- The bidder with rank `r` gets position `r`, or nothing if `r > K`. -/
theorem posAlloc_apply {x : ι → ℝ} {e : ℕ → ι} (h : IsRanking x e) (hK : K < Fintype.card ι)
    {r : ℕ} (hr : 1 ≤ r) (hrN : r ≤ Fintype.card ι) :
    (∀ a : Fin K, a ∈ (posAlloc K e).1 (e r) ↔ a.1 + 1 = r) ∧
      ∀ v, posValue α K v ((posAlloc K e).1 (e r)) = if r ≤ K then v * α r else 0 := by
  have h1 : ∀ a : Fin K, a ∈ (posAlloc K e).1 (e r) ↔ a.1 + 1 = r := fun a => by
    rw [posAlloc, mem_ofAssign]
    refine ⟨fun ha => ?_, fun ha => by rw [ha]⟩
    have := a.2
    exact h.inj _ _ (by omega) (by omega) hr hrN ha
  refine ⟨h1, fun v => ?_⟩
  split_ifs with hrK
  · have : (posAlloc K e).1 (e r) = {⟨r - 1, by omega⟩} := by
      ext a
      rw [h1, Finset.mem_singleton, Fin.ext_iff]
      simp only
      omega
    rw [this, posValue_singleton]
    simp only
    rw [Nat.sub_add_cancel hr]
  · have : (posAlloc K e).1 (e r) = ∅ := by
      ext a
      have := a.2
      simp only [h1, Finset.notMem_empty, iff_false]
      omega
    rw [this, posValue_empty]

end Krishna.PackagesPositions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The VCG mechanism for positions

Krishna, *Auction Theory*, §17.2, p. 245.

The VCG mechanism of Chapter 16 is applied to the values `posValue α K xⁱ` of sets of positions. The
payments (17.4), taken as prices of the positions, support the allocation in which the bidder with
the `r`-th highest value gets position `r`: everybody prefers the position of his rank. The bidders
below rank `r` are also indifferent between their position and the next higher one at these prices.
So if bidder `r` leaves, the same prices support the allocation in which they all move up by one.
Comparing the two gives the VCG payoffs.

* `positions_efficient`: the assortative allocation is efficient.
* `vcgPayoff_positions`: the VCG payoff of the bidder with rank `r` is `α_r x^r` less (17.4).
* `equation_17_4`: the VCG payments, if values are different. The efficient allocation is then
  unique, also among the allocations that give several positions to one bidder.
* `vcgPay_positions`: with ties, the payments of a VCG mechanism that selects the allocation.
* `claim_17_vcg_dominant`: reporting one's value is weakly dominant.
-/

namespace Krishna.PackagesPositions

open Krishna.NonidenticalObjects

variable {α : ℕ → ℝ} {K : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The payments (17.4) as prices of the positions. -/
def positionPrices (α : ℕ → ℝ) (K : ℕ) (x : ι → ℝ) (e : ℕ → ι) (a : Fin K) : ℝ :=
  positionPay α K (fun j => x (e j)) (a + 1)

omit [Fintype ι] [DecidableEq ι] in
/-- The profit from a package that consists of position `k` only, or of nothing if `k > K`. -/
theorem netProfit_position (hα : IsPositions α K) (x : ι → ℝ) (e : ℕ → ι) (v : ℝ) {k : ℕ}
    (hk : 1 ≤ k) {S : Finset (Fin K)} (hS : ∀ a, a ∈ S ↔ a.1 + 1 = k) :
    netProfit (posValue α K v) (positionPrices α K x e) S =
      α k * v - positionPay α K (fun j => x (e j)) k := by
  rcases le_or_gt k K with h | h
  · have : S = {⟨k - 1, by omega⟩} := by
      ext a
      rw [hS, Finset.mem_singleton, Fin.ext_iff]
      simp only
      omega
    rw [this, netProfit, posValue_singleton, Finset.sum_singleton, positionPrices]
    simp only
    rw [Nat.sub_add_cancel hk, mul_comm]
  · have : S = ∅ := by
      ext a
      have := a.2
      simp only [hS, Finset.notMem_empty, iff_false]
      omega
    rw [this, netProfit, posValue_empty, Finset.sum_empty, hα.zero k h, positionPay_eq_menu,
      menuPrice_of_lt h]
    ring

omit [Fintype ι] [DecidableEq ι] in
/-- The prices are nonnegative. -/
theorem positionPay_nonneg (hα : IsPositions α K) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (e : ℕ → ι)
    {k : ℕ} (hk : 1 ≤ k) : 0 ≤ positionPay α K (fun j => x (e j)) k := by
  rw [positionPay_eq_menu]
  exact menuPrice_nonneg hα (fun j _ _ => hx _) hk

omit [DecidableEq ι] in
/-- At the prices (17.4) no set of positions is better for the bidder with rank `r` than position
`r` alone, or nothing if `r > K`. -/
theorem netProfit_le_rank (hα : IsPositions α K) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {e : ℕ → ι}
    (h : IsRanking x e) (hK : K < Fintype.card ι) {r : ℕ} (hr : 1 ≤ r) (hrN : r ≤ Fintype.card ι)
    (S : Finset (Fin K)) :
    netProfit (posValue α K (x (e r))) (positionPrices α K x e) S ≤
      α r * x (e r) - positionPay α K (fun j => x (e j)) r := by
  have key : ∀ k, 1 ≤ k → α k * x (e r) - positionPay α K (fun j => x (e j)) k ≤
      α r * x (e r) - positionPay α K (fun j => x (e j)) r := fun k hk => by
    rw [positionPay_eq_menu, positionPay_eq_menu]
    exact menu_optimal hα hr (fun j h1 h2 => h.anti _ _ (by omega) (by omega) hrN)
      (fun j h1 h2 => h.anti _ _ hr (by omega) (by omega)) hk
  by_cases hS : S.Nonempty
  · refine le_trans ?_ (key (S.min' hS + 1) (by omega))
    have h1 := Finset.single_le_sum (f := positionPrices α K x e)
      (fun a _ => positionPay_nonneg hα hx e (Nat.succ_pos a.1)) (S.min'_mem hS)
    rw [positionPrices] at h1
    simp only [netProfit, posValue, hS, ↓reduceDIte]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have := key (K + 1) (by omega)
    rw [hα.zero _ (Nat.lt_succ_self K), positionPay_eq_menu, menuPrice_of_lt (Nat.lt_succ_self K)]
      at this
    rw [hS, netProfit, posValue_empty, Finset.sum_empty]
    linarith

omit [DecidableEq ι] in
/-- The maximal profit of the bidder with rank `r` at the prices (17.4). -/
theorem indirectUtility_rank (hα : IsPositions α K) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {e : ℕ → ι}
    (h : IsRanking x e) (hK : K < Fintype.card ι) {r : ℕ} (hr : 1 ≤ r)
    (hrN : r ≤ Fintype.card ι) :
    indirectUtility (posValue α K (x (e r))) (positionPrices α K x e) =
      α r * x (e r) - positionPay α K (fun j => x (e j)) r := by
  classical
  refine le_antisymm (indirectUtility_le (netProfit_le_rank hα hx h hK hr hrN)) ?_
  rw [← netProfit_position hα x e (x (e r)) hr (posAlloc_apply (α := α) h hK hr hrN).1]
  exact netProfit_le _ _ _

omit [DecidableEq ι] in
/-- If every bidder in `I` gets an optimal package at the prices `p` and the others get nothing,
then the surplus of `I` is attained. -/
theorem surplus_eq_of_support {L : Type*} [Fintype L] [DecidableEq L] {x : ι → PackageValue L}
    {I : Finset ι} {p : L → ℝ} (hp : ∀ a, 0 ≤ p a) (A : Allocation ι L)
    (hA : ∀ i ∈ I, netProfit (x i) p (A.1 i) = indirectUtility (x i) p)
    (h0 : ∀ i, i ∉ I → A.1 i = ∅) :
    ∑ i ∈ I, x i (A.1 i) = surplus x I ∧
      surplus x I = ∑ i ∈ I, indirectUtility (x i) p + ∑ a, p a := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hI : I = ∅ := Finset.eq_empty_of_isEmpty I
    have hL : IsEmpty L := ⟨fun a => by obtain ⟨i, -⟩ := exists_owner A a; exact hι.false i⟩
    subst hI; simp
  · have h1 : ∑ i ∈ I, x i (A.1 i) = ∑ i ∈ I, indirectUtility (x i) p + ∑ a, p a := by
      rw [← sum_alloc A p, ← Finset.sum_subset (Finset.subset_univ I) fun i _ hi => by
        rw [h0 i hi, Finset.sum_empty], ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi => by rw [← hA i hi, netProfit]; ring
    have h2 := le_surplus x I A
    have h3 := surplus_le_dual x I hp
    constructor <;> linarith

/-- **Claim** (Krishna, p. 245): the social surplus is maximised by giving position `k` to the
bidder with the `k`-th highest value. The maximal surplus is the sum of the profits and the prices
at the prices (17.4). -/
theorem positions_support (hα : IsPositions α K) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {e : ℕ → ι}
    (h : IsRanking x e) (hK : K < Fintype.card ι) :
    IsEfficient (fun i => posValue α K (x i)) (posAlloc K e) ∧
      surplus (fun i => posValue α K (x i)) Finset.univ =
        ∑ i, indirectUtility (posValue α K (x i)) (positionPrices α K x e) +
          ∑ a, positionPrices α K x e a := by
  have h1 := surplus_eq_of_support (x := fun i => posValue α K (x i)) (I := Finset.univ)
    (p := positionPrices α K x e) (fun a => positionPay_nonneg hα hx e (Nat.succ_pos a.1))
    (posAlloc K e) (fun i _ => by
      obtain ⟨r, hr, hrN, rfl⟩ := h.exists_rank i
      rw [indirectUtility_rank hα hx h hK hr hrN]
      exact netProfit_position hα x e (x (e r)) hr (posAlloc_apply (α := α) h hK hr hrN).1)
    fun i hi => absurd (Finset.mem_univ i) hi
  exact ⟨isEfficient_iff.2 (h1.1.trans (surplus_univ _)), h1.2⟩

/-- **Claim** (Krishna, p. 245): it is efficient to give position `1` to the bidder with the highest
value, position `2` to the bidder with the second highest value, and so on. -/
theorem positions_efficient (hα : IsPositions α K) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {e : ℕ → ι}
    (h : IsRanking x e) (hK : K < Fintype.card ι) :
    IsEfficient (fun i => posValue α K (x i)) (posAlloc K e) :=
  (positions_support hα hx h hK).1

/-- The surplus without the bidder with rank `r`: all bidders below him move up by one position. -/
theorem surplus_without_rank (hα : IsPositions α K) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {e : ℕ → ι}
    (h : IsRanking x e) (hK : K < Fintype.card ι) {r : ℕ} (hr : 1 ≤ r)
    (hrN : r ≤ Fintype.card ι) :
    surplus (fun i => posValue α K (x i)) (Finset.univ.erase (e r)) =
      ∑ i ∈ Finset.univ.erase (e r), indirectUtility (posValue α K (x i))
        (positionPrices α K x e) + ∑ a, positionPrices α K x e a := by
  let B : Allocation ι (Fin K) :=
    ofAssign fun a => if a.1 + 1 < r then e (a + 1) else e (a + 2)
  have hB : ∀ s, 1 ≤ s → s ≤ Fintype.card ι → ∀ a : Fin K, a ∈ B.1 (e s) ↔
      (a.1 + 1 < r ∧ a.1 + 1 = s) ∨ (r ≤ a.1 + 1 ∧ a.1 + 2 = s) := fun s hs hsN a => by
    have := a.2
    rw [mem_ofAssign]
    split_ifs with h1
    · refine ⟨fun h2 => Or.inl ⟨h1, h.inj _ _ (by omega) (by omega) hs hsN h2⟩, fun h2 => ?_⟩
      rcases h2 with h2 | h2
      · rw [h2.2]
      · omega
    · refine ⟨fun h2 => Or.inr ⟨by omega, h.inj _ _ (by omega) (by omega) hs hsN h2⟩, fun h2 => ?_⟩
      rcases h2 with h2 | h2
      · omega
      · rw [h2.2]
  refine (surplus_eq_of_support (x := fun i => posValue α K (x i))
    (p := positionPrices α K x e) (fun a => positionPay_nonneg hα hx e (Nat.succ_pos a.1)) B
    (fun i hi => ?_) fun i hi => ?_).2
  · obtain ⟨s, hs, hsN, rfl⟩ := h.exists_rank i
    have hsr : s ≠ r := fun hc => (Finset.mem_erase.1 hi).1 (by rw [hc])
    rw [indirectUtility_rank hα hx h hK hs hsN]
    rcases lt_or_gt_of_ne hsr with h1 | h1
    · exact netProfit_position hα x e (x (e s)) hs fun a => by rw [hB s hs hsN]; omega
    · obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
      rw [netProfit_position hα x e (x (e (m + 1))) (k := m) (by omega) fun a => by
        rw [hB _ hs hsN]; omega]
      have h2 := menu_diff hα (fun j => x (e (j + 1))) (x (e (m + 1))) m
      simp only [sub_self, mul_zero, ite_self] at h2
      rw [positionPay_eq_menu, positionPay_eq_menu]
      linarith
  · have : i = e r := by
      by_contra hc
      exact hi (Finset.mem_erase.2 ⟨hc, Finset.mem_univ i⟩)
    subst this
    ext a
    rw [hB r hr hrN]
    simp only [Finset.notMem_empty, iff_false]
    omega

/-- **The VCG payoffs for positions** (Krishna, p. 245): the bidder with rank `r` has the VCG payoff
`α_r x^r - ∑_{j=r+1}^{K+1} (α_{j-1} - α_j) x^j`. For `r > K` this is `0`. Ties are allowed. -/
theorem vcgPayoff_positions (hα : IsPositions α K) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {e : ℕ → ι}
    (h : IsRanking x e) (hK : K < Fintype.card ι) {r : ℕ} (hr : 1 ≤ r)
    (hrN : r ≤ Fintype.card ι) :
    vcgPayoff (fun i => posValue α K (x i)) (e r) =
      α r * x (e r) - positionPay α K (fun j => x (e j)) r := by
  rw [vcgPayoff, (positions_support hα hx h hK).2, surplus_without_rank hα hx h hK hr hrN,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (e r)), indirectUtility_rank hα hx h hK hr hrN]
  ring

/-- The VCG payments of a mechanism that selects the allocation `posAlloc K e`, also if some values
are equal: the bidder with rank `r` pays (17.4), which is `0` for `r > K`. -/
theorem vcgPay_positions (hα : IsPositions α K) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {e : ℕ → ι}
    (h : IsRanking x e) (hK : K < Fintype.card ι) {X : ι → Set (PackageValue (Fin K))}
    {S : AllocationRule ι (Fin K)} (hS : EfficientOn X S) (h0 : ∀ i, 0 ∈ X i)
    (hX : ∀ i, posValue α K (x i) ∈ X i)
    (hSx : S (fun i => posValue α K (x i)) = posAlloc K e) {r : ℕ} (hr : 1 ≤ r)
    (hrN : r ≤ Fintype.card ι) :
    vcgPay S (fun i => posValue α K (x i)) (e r) = positionPay α K (fun j => x (e j)) r := by
  have h1 := equation_17_1 hS h0 hX (e r)
  rw [vcgPayoff_positions hα hx h hK hr hrN, hSx,
    (posAlloc_apply (α := α) h hK hr hrN).2] at h1
  split_ifs at h1 with h2
  · linarith
  · rw [hα.zero r (not_le.1 h2)] at h1
    linarith

/-- If the values of the bidders are different, the efficient allocation is unique. -/
theorem positions_unique (hα : IsPositions α K) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hinj : Function.Injective x) {e : ℕ → ι} (h : IsRanking x e) (hK : K < Fintype.card ι)
    {A : Allocation ι (Fin K)} (hA : IsEfficient (fun i => posValue α K (x i)) A) :
    A = posAlloc K e := by
  have hstrict : ∀ j k, 1 ≤ j → j < k → k ≤ Fintype.card ι → x (e k) < x (e j) :=
    fun j k hj hjk hk => lt_of_le_of_ne (h.anti j k hj hjk.le hk) fun hc => by
      have := h.inj _ _ (by omega) hk hj (by omega) (hinj hc)
      omega
  have hp : ∀ a, 0 ≤ positionPrices α K x e a := fun a =>
    positionPay_nonneg hα hx e (Nat.succ_pos a.1)
  have hopt : ∀ i, netProfit (posValue α K (x i)) (positionPrices α K x e) (A.1 i) =
      indirectUtility (posValue α K (x i)) (positionPrices α K x e) := by
    have h1 := (positions_support hα hx h hK).2
    rw [surplus_univ, ← isEfficient_iff.1 hA, welfare, ← sum_alloc A, ← sub_eq_iff_eq_add,
      ← Finset.sum_sub_distrib] at h1
    have h2 := (Finset.sum_eq_sum_iff_of_le fun i _ =>
      netProfit_le (posValue α K (x i)) (positionPrices α K x e) (A.1 i)).1 h1
    exact fun i => h2 i (Finset.mem_univ i)
  have hhold : ∀ r, 1 ≤ r → r ≤ K → ∀ a : Fin K, a.1 + 1 = r → a ∈ A.1 (e r) := by
    intro r
    induction r using Nat.strong_induction_on with | _ r ih => ?_
    intro hr hrK a har
    have h1 := hopt (e r)
    rw [indirectUtility_rank hα hx h hK hr (by omega)] at h1
    have hs : ∀ k, k ≤ K → r < k → α k * x (e r) - positionPay α K (fun j => x (e j)) k <
        α r * x (e r) - positionPay α K (fun j => x (e j)) r := fun k hkK hk => by
      rw [positionPay_eq_menu, positionPay_eq_menu]
      exact menu_strict hα hr (fun j a b => h.anti _ _ (by omega) (by omega) (by omega))
        (fun j a b => hstrict _ _ hr (by omega) (by omega)) hkK hk
    have hne : (A.1 (e r)).Nonempty := by
      by_contra hc
      rw [Finset.not_nonempty_iff_eq_empty] at hc
      rw [hc, netProfit, posValue_empty, Finset.sum_empty] at h1
      have h2 := menu_diff hα (fun j => x (e (j + 1))) (x (e r)) r
      simp only [hrK, ↓reduceIte] at h2
      have h3 := mul_pos (sub_pos.2 (hα.lt_succ hr hrK))
        (sub_pos.2 (hstrict r (r + 1) hr (by omega) (by omega)))
      have h4 := netProfit_le_rank hα hx h hK (r := r + 1) (by omega) (by omega) ∅
      have h5 := mul_le_mul_of_nonneg_left (hstrict r (r + 1) hr (by omega) (by omega)).le
        (hα.nonneg (k := r + 1) (by omega))
      rw [netProfit, posValue_empty, Finset.sum_empty, positionPay_eq_menu] at h4
      rw [positionPay_eq_menu] at h1
      linarith
    have hmem := (A.1 (e r)).min'_mem hne
    have h2 : (A.1 (e r)).min' hne + 1 = r := by
      rcases lt_trichotomy (((A.1 (e r)).min' hne).1 + 1) r with hc | hc | hc
      · exfalso
        have h3 := ih _ hc (by omega) (by omega) _ rfl
        rw [mem_alloc_iff] at h3 hmem
        have := h.inj _ _ (by omega) (by omega) hr (by omega) (h3.symm.trans hmem)
        omega
      · exact hc
      · exfalso
        have h3 := hs _ (by omega) hc
        have h4 := Finset.single_le_sum (f := positionPrices α K x e) (fun a _ => hp a) hmem
        simp only [netProfit, posValue, hne, ↓reduceDIte] at h1
        rw [positionPrices] at h4
        linarith
    have h3 : a = (A.1 (e r)).min' hne := Fin.ext (by omega)
    rw [h3]
    exact hmem
  refine Subtype.ext (funext fun i => Finset.ext fun a => ?_)
  have h1 := hhold (a + 1) (by omega) (by omega) a rfl
  rw [mem_alloc_iff] at h1
  rw [mem_alloc_iff, posAlloc, mem_ofAssign, ← h1]

/-- **Equation (17.4)** (Krishna, p. 245): rename the bidders so that `x¹ > x² > … > x^N`. The VCG
mechanism of Chapter 16 gives position `i` to bidder `i` for `i ≤ K`, whose payment is
`∑_{j=i+1}^{K+1} (α_{j-1} - α_j) x^j`. A bidder `i > K` gets no position and pays nothing. This is
the *total* payment for the position, not the payment per unit. -/
theorem equation_17_4 (hα : IsPositions α K) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hinj : Function.Injective x) {e : ℕ → ι} (h : IsRanking x e) (hK : K < Fintype.card ι)
    {X : ι → Set (PackageValue (Fin K))} {S : AllocationRule ι (Fin K)} (hS : EfficientOn X S)
    (h0 : ∀ i, 0 ∈ X i) (hX : ∀ i, posValue α K (x i) ∈ X i) {i : ℕ} (hi : 1 ≤ i)
    (hiN : i ≤ Fintype.card ι) :
    (∀ a : Fin K, a ∈ (S fun j => posValue α K (x j)).1 (e i) ↔ a.1 + 1 = i) ∧
      vcgPay S (fun j => posValue α K (x j)) (e i) =
        ∑ j ∈ Finset.Icc (i + 1) (K + 1), (α (j - 1) - α j) * x (e j) ∧
      (K < i → vcgPay S (fun j => posValue α K (x j)) (e i) = 0) := by
  have h1 := positions_unique hα hx hinj h hK (hS _ hX)
  have h2 := vcgPay_positions hα hx h hK hS h0 hX h1 hi hiN
  refine ⟨by rw [h1]; exact (posAlloc_apply (α := α) h hK hi hiN).1, h2, fun hc => ?_⟩
  rw [h2, positionPay_eq_menu, menuPrice_of_lt hc]

/-- **Claim** (Krishna, p. 245): in the VCG mechanism for positions it is a weakly dominant strategy
to report one's value truthfully, for all reports of the others. -/
theorem claim_17_vcg_dominant (hα : IsPositions α K) {S : AllocationRule ι (Fin K)}
    (hS : EfficientOn (fun _ => {z | IsPackageValue z}) S) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (i : ι)
    {z : ℝ} (hz : 0 ≤ z) :
    let y : ι → PackageValue (Fin K) := fun j => posValue α K (x j)
    let y' : ι → PackageValue (Fin K) := Function.update y i (posValue α K z)
    y i ((S y').1 i) - vcgPay S y' i ≤ y i ((S y).1 i) - vcgPay S y i :=
  claim_16_dominant hS (fun j => isPackageValue_pos hα (hx j)) (isPackageValue_pos hα hz)

end Krishna.PackagesPositions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The generalised English auction

Krishna, *Auction Theory*, §17.2, pp. 245-246: the rules of the auction and the strategies.

The states of the auction and the strategies are those of the English auction of Chapter 1
(`ClockState`, `EnglishStrategy`): the public information is who dropped out and at what price, and
the current price. A strategy names the price at which the bidder will drop out if nobody else does
so before; a price below the current one means dropping out at once. Whenever somebody drops out,
the others can revise their plans.

* Bidders drop out one at a time. If several plan to leave at the same price, a tie-breaking rule
  selects one of them, and the others may revise their plans at the new history. The book neglects
  ties; all results hold for every tie-breaking rule (`IsTieRule`).
* The bidder who drops out when `k` bidders are active gets position `k` if `k ≤ K`, at the price
  per unit at which the previous bidder dropped out. The last bidder gets position `1`.
* `positionStrategy` is the strategy (17.5)-(17.6). `equation_17_6_indifferent` is the indifference
  that characterises it, and `positionBid_strictMono` says that it increases with the value.
-/

namespace Krishna.PackagesPositions

open Krishna.NonidenticalObjects Krishna.PrivateValues

variable {ι : Type*} [Fintype ι]

/-! ### The rules -/

open Classical in
/-- The active bidders who plan to drop out first. -/
noncomputable def firstLeavers (σ : ι → EnglishStrategy ι) (s : ClockState ι) : Finset ι :=
  (active s).filter fun i => planned σ s i = lowestExit σ s (active s)

/-- A tie-breaking rule selects one of the bidders who drop out at the same price. It may depend on
the history. -/
def IsTieRule (τ : ClockState ι → Finset ι → ι) : Prop := ∀ s T, T.Nonempty → τ s T ∈ T

omit [Fintype ι] in
/-- Tie-breaking rules exist. -/
theorem exists_tieRule [Nonempty ι] : ∃ τ : ClockState ι → Finset ι → ι, IsTieRule τ := by
  classical
  refine ⟨fun _ T => if h : T.Nonempty then h.choose else Classical.arbitrary ι, fun _ T h => ?_⟩
  simp only [h, ↓reduceDIte]
  exact h.choose_spec

/-- The bidder who drops out next. -/
noncomputable def leaver (τ : ClockState ι → Finset ι → ι) (σ : ι → EnglishStrategy ι)
    (s : ClockState ι) : ι := τ s (firstLeavers σ s)

open Classical in
/-- One round of the generalised English auction: the price rises until the next bidder drops
out. -/
noncomputable def positionStep (τ : ClockState ι → Finset ι → ι) (σ : ι → EnglishStrategy ι)
    (s : ClockState ι) : ClockState ι :=
  ⟨fun i => if i = leaver τ σ s then some (lowestExit σ s (active s)) else s.exit i,
    lowestExit σ s (active s)⟩

/-- The state after `n` bidders have dropped out. -/
noncomputable def positionStage (τ : ClockState ι → Finset ι → ι) (σ : ι → EnglishStrategy ι) :
    ℕ → ClockState ι
  | 0 => englishStart ι
  | n + 1 => positionStep τ σ (positionStage τ σ n)

/-- Krishna, p. 245: the bidder who gets position `k`: the one who drops out when `k` bidders are
active. For `k = 1` it is the bidder who remains at the end. For `k > K` there is no position. -/
noncomputable def positionWinner (τ : ClockState ι → Finset ι → ι) (σ : ι → EnglishStrategy ι)
    (k : ℕ) : ι := leaver τ σ (positionStage τ σ (Fintype.card ι - k))

/-- Krishna, p. 245: the price per unit of position `k`, which is the price at which the previous
bidder dropped out, when `k + 1` bidders were active. The book writes `p^{k+1}` or `b^{k+1}`. -/
noncomputable def unitPrice (τ : ClockState ι → Finset ι → ι) (σ : ι → EnglishStrategy ι)
    (k : ℕ) : ℝ := (positionStage τ σ (Fintype.card ι - k)).price

open Classical in
/-- The payoff of bidder `i` with value `v` in the generalised English auction: `α_k (v - p)` if he
gets position `k` at the price `p` per unit. For `k > K` this is `0`, since `α_k = 0`. -/
noncomputable def clockPayoff (α : ℕ → ℝ) (τ : ClockState ι → Finset ι → ι)
    (σ : ι → EnglishStrategy ι) (i : ι) (v : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (Fintype.card ι),
    if positionWinner τ σ k = i then α k * (v - unitPrice τ σ k) else 0

open Classical in
/-- The total payment of bidder `i`: `α_k p` if he gets position `k` at the price `p` per unit. -/
noncomputable def clockPayment (α : ℕ → ℝ) (τ : ClockState ι → Finset ι → ι)
    (σ : ι → EnglishStrategy ι) (i : ι) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (Fintype.card ι),
    if positionWinner τ σ k = i then α k * unitPrice τ σ k else 0

/-! ### The course of the auction -/

variable {τ : ClockState ι → Finset ι → ι}

/-- The next leaver is active, and nobody plans to leave earlier. -/
theorem leaver_spec (hτ : IsTieRule τ) (σ : ι → EnglishStrategy ι) {s : ClockState ι}
    (h : (active s).Nonempty) : leaver τ σ s ∈ active s ∧
      planned σ s (leaver τ σ s) = lowestExit σ s (active s) := by
  classical
  obtain ⟨i, hi, he⟩ := exists_lowestExit σ s h
  have := hτ s (firstLeavers σ s) ⟨i, Finset.mem_filter.2 ⟨hi, he.symm⟩⟩
  exact Finset.mem_filter.1 this

/-- After a round all but the leaver are still active. -/
theorem active_step [DecidableEq ι] (σ : ι → EnglishStrategy ι) (s : ClockState ι) :
    active (positionStep τ σ s) = (active s).erase (leaver τ σ s) := by
  ext i
  rw [mem_active, Finset.mem_erase, mem_active, positionStep]
  by_cases h : i = leaver τ σ s <;> simp [h]

/-- After `n` rounds `N - n` bidders are active. -/
theorem card_active (hτ : IsTieRule τ) (σ : ι → EnglishStrategy ι) {n : ℕ}
    (hn : n ≤ Fintype.card ι) :
    (active (positionStage τ σ n)).card = Fintype.card ι - n := by
  classical
  induction n with
  | zero => rw [positionStage, active_englishStart, Finset.card_univ, Nat.sub_zero]
  | succ n ih =>
    have h1 := ih (by omega)
    have h2 : (active (positionStage τ σ n)).Nonempty := Finset.card_pos.1 (by omega)
    rw [positionStage, active_step, Finset.card_erase_of_mem (leaver_spec hτ σ h2).1, h1]
    omega

/-- While `k ≥ 1` bidders are active, the one who drops out next is among them. -/
theorem positionWinner_active (hτ : IsTieRule τ) (σ : ι → EnglishStrategy ι) {k : ℕ} (hk : 1 ≤ k)
    (hkN : k ≤ Fintype.card ι) :
    positionWinner τ σ k ∈ active (positionStage τ σ (Fintype.card ι - k)) ∧
      ∀ i ∈ active (positionStage τ σ (Fintype.card ι - k)),
        planned σ (positionStage τ σ (Fintype.card ι - k)) (positionWinner τ σ k) ≤
          planned σ (positionStage τ σ (Fintype.card ι - k)) i := by
  have h1 := card_active hτ σ (n := Fintype.card ι - k) (by omega)
  have h2 := leaver_spec hτ σ (s := positionStage τ σ (Fintype.card ι - k))
    (Finset.card_pos.1 (by omega))
  exact ⟨h2.1, fun i hi => h2.2.trans_le (lowestExit_le σ _ hi)⟩

/-- The state with `k` active bidders follows from the state with `k + 1`. -/
theorem stage_pred (σ : ι → EnglishStrategy ι) {k : ℕ} (hk : k + 1 ≤ Fintype.card ι) :
    positionStage τ σ (Fintype.card ι - k) =
      positionStep τ σ (positionStage τ σ (Fintype.card ι - (k + 1))) := by
  have : Fintype.card ι - k = (Fintype.card ι - (k + 1)) + 1 := by omega
  rw [this]; rfl

/-- The active bidders after one more exit. -/
theorem active_pred [DecidableEq ι] (σ : ι → EnglishStrategy ι) {k : ℕ}
    (hk : k + 1 ≤ Fintype.card ι) :
    active (positionStage τ σ (Fintype.card ι - k)) =
      (active (positionStage τ σ (Fintype.card ι - (k + 1)))).erase
        (positionWinner τ σ (k + 1)) := by
  rw [stage_pred σ hk, active_step]; rfl

/-- The price of position `k` is the exit price of the bidder who gets position `k + 1`. -/
theorem unitPrice_pred (hτ : IsTieRule τ) (σ : ι → EnglishStrategy ι) {k : ℕ}
    (hk : k + 1 ≤ Fintype.card ι) :
    unitPrice τ σ k = planned σ (positionStage τ σ (Fintype.card ι - (k + 1)))
      (positionWinner τ σ (k + 1)) := by
  have h1 := card_active hτ σ (n := Fintype.card ι - (k + 1)) (by omega)
  rw [unitPrice, stage_pred σ hk, positionWinner,
    (leaver_spec hτ σ (Finset.card_pos.1 (by omega))).2]
  rfl

/-- Active sets shrink. -/
theorem active_mono (σ : ι → EnglishStrategy ι) {j k : ℕ} (hjk : j ≤ k)
    (hk : k ≤ Fintype.card ι) :
    active (positionStage τ σ (Fintype.card ι - j)) ⊆
      active (positionStage τ σ (Fintype.card ι - k)) := by
  classical
  induction k, hjk using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ k _ ih =>
    refine (ih (by omega)).trans ?_
    rw [active_pred σ hk]
    exact Finset.erase_subset _ _

/-- Different positions go to different bidders. -/
theorem positionWinner_inj (hτ : IsTieRule τ) (σ : ι → EnglishStrategy ι) {j k : ℕ} (hj : 1 ≤ j)
    (hjN : j ≤ Fintype.card ι) (hk : 1 ≤ k) (hkN : k ≤ Fintype.card ι)
    (h : positionWinner τ σ j = positionWinner τ σ k) : j = k := by
  classical
  have key : ∀ j k, 1 ≤ j → j < k → k ≤ Fintype.card ι →
      positionWinner τ σ j ≠ positionWinner τ σ k := by
    intro j k hj hjk hk he
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have h1 := active_mono (τ := τ) σ (show j ≤ m by omega) (by omega)
      (positionWinner_active hτ σ hj (by omega)).1
    rw [active_pred σ hk, he] at h1
    exact Finset.notMem_erase _ _ h1
  rcases lt_trichotomy j k with h1 | h1 | h1
  · exact absurd h (key j k hj h1 hkN)
  · exact h1
  · exact absurd h.symm (key k j hk h1 hjN)

/-- Every bidder drops out once, or remains at the end. -/
theorem exists_position (hτ : IsTieRule τ) (σ : ι → EnglishStrategy ι) (i : ι) :
    ∃ k, 1 ≤ k ∧ k ≤ Fintype.card ι ∧ positionWinner τ σ k = i := by
  classical
  have h : (Finset.Icc 1 (Fintype.card ι)).image (positionWinner τ σ) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_image_of_injOn, Nat.card_Icc, Nat.add_sub_cancel]
    intro j hj k hk hjk
    rw [Finset.mem_coe, Finset.mem_Icc] at hj hk
    exact positionWinner_inj hτ σ hj.1 hj.2 hk.1 hk.2 hjk
  have h1 := Finset.mem_univ i
  rw [← h] at h1
  obtain ⟨k, hk, he⟩ := Finset.mem_image.1 h1
  rw [Finset.mem_Icc] at hk
  exact ⟨k, hk.1, hk.2, he⟩

/-- The payoff of the bidder who gets position `k`. -/
theorem clockPayoff_eq (hτ : IsTieRule τ) (α : ℕ → ℝ) (σ : ι → EnglishStrategy ι) {k : ℕ}
    (hk : 1 ≤ k) (hkN : k ≤ Fintype.card ι) (v : ℝ) :
    clockPayoff α τ σ (positionWinner τ σ k) v = α k * (v - unitPrice τ σ k) ∧
      clockPayment α τ σ (positionWinner τ σ k) = α k * unitPrice τ σ k := by
  classical
  have h : ∀ f : ℕ → ℝ, (∑ j ∈ Finset.Icc 1 (Fintype.card ι),
      if positionWinner τ σ j = positionWinner τ σ k then f j else 0) = f k := fun f => by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j hj hne
      rw [Finset.mem_Icc] at hj
      have : positionWinner τ σ j ≠ positionWinner τ σ k := fun he =>
        hne (positionWinner_inj hτ σ hj.1 hj.2 hk hkN he)
      simp [this]
    · intro hc
      exact absurd (Finset.mem_Icc.2 ⟨hk, hkN⟩) hc
  constructor
  · rw [clockPayoff]; convert h fun j => α j * (v - unitPrice τ σ j)
  · rw [clockPayment]; convert h fun j => α j * unitPrice τ σ j

/-! ### The strategies (17.5) and (17.6) -/

/-- **Equations (17.5) and (17.6)** (Krishna, p. 246): the drop-out price `β_k(x, p)` of a bidder
with value `x` when `k` bidders are active and the last one dropped out at the price `p`: it is `x`
if `k > K`, and `x - (α_k / α_{k-1}) (x - p)` if `k ≤ K`. -/
noncomputable def positionBid (α : ℕ → ℝ) (K k : ℕ) (x p : ℝ) : ℝ :=
  if K < k then x else x - α k / α (k - 1) * (x - p)

/-- The strategy `β = (β_N, …, β_2)` of (17.5) and (17.6) for a bidder with value `x`. It depends
only on the number of active bidders and on the last drop-out price, which is the current price. -/
noncomputable def positionStrategy (ι : Type*) [Fintype ι] (α : ℕ → ℝ) (K : ℕ) (x : ℝ) :
    EnglishStrategy ι := fun s => positionBid α K (active s).card x s.price

variable {α : ℕ → ℝ} {K : ℕ}

/-- **Claim** (Krishna, p. 246): with the drop-out price `β_k(x, p)` a bidder with value `x` is
indifferent between position `k` at the price `p` and position `k - 1` at the price `β_k(x, p)`.
This also holds for `k > K`, where position `k` is worth nothing. -/
theorem equation_17_6_indifferent (hα : IsPositions α K) {k : ℕ} (hk : 2 ≤ k) (x p : ℝ) :
    α (k - 1) * (x - positionBid α K k x p) = α k * (x - p) := by
  unfold positionBid
  split_ifs with h
  · rw [hα.zero k h]; ring
  · have := hα.pos (k - 1) (by omega) (by omega)
    field_simp
    ring

/-- The slope of `β_k`. -/
theorem positionBid_eq (hα : IsPositions α K) {k : ℕ} (hk : 2 ≤ k) :
    ∃ ρ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ x p, positionBid α K k x p = (1 - ρ) * x + ρ * p := by
  unfold positionBid
  by_cases h : K < k
  · exact ⟨0, le_rfl, one_pos, fun x p => by simp [h]⟩
  · have h1 := hα.pos (k - 1) (by omega) (by omega)
    have h2 := hα.lt_succ (k := k - 1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at h2
    exact ⟨α k / α (k - 1), div_nonneg (hα.nonneg (by omega)) h1.le, (div_lt_one h1).2 h2,
      fun x p => by simp only [h, ↓reduceIte]; ring⟩

/-- **Claim** (Krishna, p. 246): `β_k(x, p)` is a strictly increasing function of `x`. -/
theorem positionBid_strictMono (hα : IsPositions α K) {k : ℕ} (hk : 2 ≤ k) (p : ℝ) :
    StrictMono fun x => positionBid α K k x p := by
  obtain ⟨ρ, -, h1, h⟩ := positionBid_eq hα hk
  intro x y hxy
  simp only [h]
  have := mul_lt_mul_of_pos_left hxy (sub_pos.2 h1)
  linarith

/-- The prescribed drop-out price is between the current price and the value, if the current price
does not exceed the value. Otherwise it is below the current price: the bidder leaves at once. -/
theorem positionBid_mem (hα : IsPositions α K) {k : ℕ} (hk : 2 ≤ k) {x p : ℝ} :
    (p ≤ x → p ≤ positionBid α K k x p ∧ positionBid α K k x p ≤ x) ∧
      (x < p → positionBid α K k x p ≤ p) := by
  obtain ⟨ρ, h0, h1, h⟩ := positionBid_eq hα hk
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · rw [h]
    constructor <;> nlinarith
  · rw [h]
    nlinarith

/-- The price of a position when a bidder with value `x` who follows the strategy has dropped out,
in terms of total payments: `α_{k-1} β_k(x, p) = (α_{k-1} - α_k) x + α_k p` (Krishna, p. 247). -/
theorem positionBid_total (hα : IsPositions α K) {k : ℕ} (hk : 2 ≤ k) (x p : ℝ) :
    α (k - 1) * positionBid α K k x p = (α (k - 1) - α k) * x + α k * p := by
  have := equation_17_6_indifferent hα hk x p
  linarith

end Krishna.PackagesPositions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Equilibrium of the generalised English auction

Krishna, *Auction Theory*, Proposition 17.2, pp. 245-247.

* `followers_state`: as long as only bidders who follow the strategy (17.5)-(17.6) have dropped
  out, they have left in the order of their values, and the total price of each position is (17.4)
  for the values of those who left.
* `deviation_payoff`: a bidder whose rivals follow the strategy can only choose his position from a
  fixed menu of positions and prices, whatever he does.
* `proposition_17_2_equilibrium`: the strategy is an ex post equilibrium against all
  history-dependent deviations.
* `proposition_17_2_outcome`, `proposition_17_2`: the allocation is efficient and the payments are
  those of the VCG mechanism.
* `positionGame`, `proposition_17_2_noRegret`: the statement for the game of incomplete information,
  with any joint distribution of the values.

Values are nonnegative; the book takes them from `[0, 1]`. Ties are allowed, and are broken by any
rule. It is needed that there are fewer positions than bidders, as the book assumes.
-/

namespace Krishna.PackagesPositions

open Krishna.NonidenticalObjects Krishna.PrivateValues Krishna.Foundations

variable {ι : Type*} [Fintype ι] {τ : ClockState ι → Finset ι → ι} {α : ℕ → ℝ} {K : ℕ}

/-- **The course of the auction while followers drop out.** Suppose that the bidders in `F` follow
the strategy (17.5)-(17.6), and that all who dropped out before `k` bidders remained belong to `F`.
Then the current price does not exceed the value of any active follower, all who left have lower or
equal values than he has, and the total price of position `k` is
`∑_{j=k+1}^{K+1} (α_{j-1} - α_j) x^j`, where `x^j` is the value of the bidder who left when `j` were
active. -/
theorem followers_state (hτ : IsTieRule τ) (hα : IsPositions α K) (hK : K < Fintype.card ι)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {σ : ι → EnglishStrategy ι} {F : ι → Prop}
    (hF : ∀ j, F j → σ j = positionStrategy ι α K (x j)) {k : ℕ} (hk : 1 ≤ k)
    (hkN : k ≤ Fintype.card ι)
    (hw : ∀ m, k < m → m ≤ Fintype.card ι → F (positionWinner τ σ m)) :
    (∀ a ∈ active (positionStage τ σ (Fintype.card ι - k)), F a → unitPrice τ σ k ≤ x a ∧
      ∀ m, k < m → m ≤ Fintype.card ι → x (positionWinner τ σ m) ≤ x a) ∧
      α k * unitPrice τ σ k = positionPay α K (fun j => x (positionWinner τ σ j)) k := by
  classical
  induction hkN using Nat.decreasingInduction with
  | self =>
    have h0 : unitPrice τ σ (Fintype.card ι) = 0 := by
      rw [unitPrice, Nat.sub_self]; rfl
    refine ⟨fun a _ _ => ⟨by rw [h0]; exact hx a, fun m h1 h2 => absurd h1 (by omega)⟩, ?_⟩
    rw [h0, positionPay_eq_menu, menuPrice_of_lt hK, mul_zero]
  | of_succ k hkN ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega) fun m h1 h2 => hw m (by omega) h2
    have hact := positionWinner_active hτ σ (k := k + 1) (by omega) hkN
    have hcard := card_active hτ σ (n := Fintype.card ι - (k + 1)) (by omega)
    have hcard' : Fintype.card ι - (Fintype.card ι - (k + 1)) = k + 1 := by omega
    rw [hcard'] at hcard
    have hplan : ∀ a ∈ active (positionStage τ σ (Fintype.card ι - (k + 1))), F a →
        planned σ (positionStage τ σ (Fintype.card ι - (k + 1))) a =
          positionBid α K (k + 1) (x a) (unitPrice τ σ (k + 1)) := fun a ha hFa => by
      rw [planned, hF a hFa, positionStrategy, hcard]
      exact max_eq_right ((positionBid_mem hα (by omega)).1 (ih1 a ha hFa).1).1
    have hFl := hw (k + 1) (by omega) hkN
    have hprice : unitPrice τ σ k = positionBid α K (k + 1) (x (positionWinner τ σ (k + 1)))
        (unitPrice τ σ (k + 1)) := by
      rw [unitPrice_pred hτ σ hkN, hplan _ hact.1 hFl]
    constructor
    · intro a ha hFa
      rw [active_pred σ hkN] at ha
      have ha' := Finset.mem_of_mem_erase ha
      have h1 : x (positionWinner τ σ (k + 1)) ≤ x a := by
        have h2 := hact.2 a ha'
        rw [hplan _ hact.1 hFl, hplan a ha' hFa] at h2
        exact (positionBid_strictMono hα (by omega) _).le_iff_le.1 h2
      refine ⟨?_, fun m hm hmN => ?_⟩
      · rw [hprice]
        exact ((positionBid_mem hα (by omega)).1 (ih1 _ hact.1 hFl).1).2.trans h1
      · rcases (Nat.succ_le_of_lt hm).eq_or_lt with h2 | h2
        · rw [← h2]; exact h1
        · exact (ih1 a ha' hFa).2 m h2 hmN
    · have h1 := positionBid_total hα (k := k + 1) (by omega) (x (positionWinner τ σ (k + 1)))
        (unitPrice τ σ (k + 1))
      rw [Nat.add_sub_cancel] at h1
      rw [hprice, h1, ih2, positionPay_eq_menu, positionPay_eq_menu]
      rcases le_or_gt k K with h2 | h2
      · rw [menuPrice_step h2]
      · rw [hα.zero _ h2, hα.zero _ (h2.trans (Nat.lt_succ_self k)), menuPrice_of_lt h2,
          menuPrice_of_lt (h2.trans (Nat.lt_succ_self k))]
        ring

/-- If a set `A` contains the bidders with the highest values, then its lowest value has the rank
`|A|`. -/
theorem IsRanking.lowest {κ : Type*} [Fintype κ] {x : κ → ℝ} {e : ℕ → κ} (h : IsRanking x e)
    {A : Finset κ} {a : κ} (ha : a ∈ A) (hmin : ∀ c ∈ A, x a ≤ x c)
    (hout : ∀ c ∈ A, ∀ l, l ∉ A → x l ≤ x c) : x a = x (e A.card) := by
  classical
  have hpos : 1 ≤ A.card := Finset.card_pos.2 ⟨a, ha⟩
  have hle : A.card ≤ Fintype.card κ := Finset.card_le_univ A
  refine le_antisymm ?_ ?_
  · by_contra hlt
    rw [not_le] at hlt
    have hsub : A ⊆ (Finset.Icc 1 (A.card - 1)).image e := fun c hc => by
      obtain ⟨r, hr, hrN, rfl⟩ := h.exists_rank c
      refine Finset.mem_image.2 ⟨r, Finset.mem_Icc.2 ⟨hr, ?_⟩, rfl⟩
      by_contra hn
      have := h.anti A.card r hpos (by omega) hrN
      linarith [hmin _ hc]
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_image_le (s := Finset.Icc 1 (A.card - 1)) (f := e)
    rw [Nat.card_Icc] at h2
    omega
  · by_contra hlt
    rw [not_le] at hlt
    have hsub : (Finset.Icc 1 A.card).image e ⊆ A.erase a := fun c hc => by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hc
      rw [Finset.mem_Icc] at hr
      have h1 := h.anti r A.card hr.1 hr.2 hle
      refine Finset.mem_erase.2 ⟨fun he => ?_, ?_⟩
      · rw [he] at h1; linarith
      · by_contra hn
        linarith [hout a ha _ hn]
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn fun j hj k hk hjk => by
        rw [Finset.mem_coe, Finset.mem_Icc] at hj hk
        exact h.inj j k hj.1 (by omega) hk.1 (by omega) hjk,
      Nat.card_Icc, Finset.card_erase_of_mem ha] at h1
    omega

/-- Let the rivals of bidder `i` follow the strategy, and let `e` rank them by their values. If `i`
gets position `k`, then the rival who gets position `j + 1 > k` is the one with rank `j`. -/
theorem rival_rank [DecidableEq ι] (hτ : IsTieRule τ) (hα : IsPositions α K)
    (hK : K < Fintype.card ι) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {σ : ι → EnglishStrategy ι} {i : ι}
    (hF : ∀ j, j ≠ i → σ j = positionStrategy ι α K (x j)) {e : ℕ → {j // j ≠ i}}
    (he : IsRanking (fun j : {j // j ≠ i} => x j) e) {k : ℕ} (hk : 1 ≤ k)
    (hi : positionWinner τ σ k = i) {j : ℕ} (hj : k ≤ j) (hjN : j + 1 ≤ Fintype.card ι) :
    x (positionWinner τ σ (j + 1)) = x (e j) := by
  have hne : ∀ m, k < m → m ≤ Fintype.card ι → positionWinner τ σ m ≠ i := fun m h1 h2 hc => by
    have := positionWinner_inj hτ σ hk (by omega) (by omega) h2 (hi.trans hc.symm)
    omega
  have hs := followers_state hτ hα hK hx hF hk (by omega) hne
  have hs1 := followers_state hτ hα hK hx hF (k := j) (by omega) (by omega)
    fun m h1 h2 => hne m (by omega) h2
  have hs2 := followers_state hτ hα hK hx hF (k := j + 1) (by omega) hjN
    fun m h1 h2 => hne m (by omega) h2
  let B := active (positionStage τ σ (Fintype.card ι - (j + 1)))
  have hiB : i ∈ B := by
    have h1 := (positionWinner_active hτ σ hk (by omega)).1
    rw [hi] at h1
    exact active_mono σ (by omega) hjN h1
  have hwB := (positionWinner_active hτ σ (k := j + 1) (by omega) hjN).1
  let A : Finset {j // j ≠ i} := B.subtype fun j => j ≠ i
  have hcard : A.card = j := by
    rw [Finset.card_subtype, Finset.filter_ne' B i, Finset.card_erase_of_mem hiB,
      card_active hτ σ (by omega)]
    omega
  have h1 := he.lowest (A := A) (a := ⟨positionWinner τ σ (j + 1), hne _ (by omega) hjN⟩)
    (Finset.mem_subtype.2 hwB) (fun c hc => ?_) fun c hc l hl => ?_
  · rw [hcard] at h1
    exact h1
  · rw [Finset.mem_subtype] at hc
    by_cases hcw : c.1 = positionWinner τ σ (j + 1)
    · simp only [hcw, le_refl]
    · refine (hs1.1 c.1 ?_ c.2).2 (j + 1) (by omega) hjN
      rw [active_pred σ hjN]
      exact Finset.mem_erase.2 ⟨hcw, hc⟩
  · rw [Finset.mem_subtype] at hc hl
    obtain ⟨m, hm, hmN, hml⟩ := exists_position hτ σ l.1
    have hjm : j + 1 < m := by
      by_contra hn
      refine hl ?_
      rw [← hml]
      exact active_mono σ (by omega) hjN (positionWinner_active hτ σ hm hmN).1
    have := (hs2.1 c.1 hc c.2).2 m hjm hmN
    rwa [hml] at this

/-- **The menu of a deviating bidder** (Krishna, p. 246): if the rivals of bidder `i` follow the
strategy (17.5)-(17.6) and `y₁ ≥ y₂ ≥ …` are their values, then whatever strategy bidder `i` uses,
he gets some position `k`, and his payoff is `α_k xⁱ - ∑_{j=k}^{K} (α_j - α_{j+1}) y_j`. So the
price of each position does not depend on what he does. -/
theorem deviation_payoff [DecidableEq ι] (hτ : IsTieRule τ) (hα : IsPositions α K)
    (hK : K < Fintype.card ι) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {σ : ι → EnglishStrategy ι} {i : ι}
    (hF : ∀ j, j ≠ i → σ j = positionStrategy ι α K (x j)) {e : ℕ → {j // j ≠ i}}
    (he : IsRanking (fun j : {j // j ≠ i} => x j) e) :
    ∃ k, 1 ≤ k ∧ k ≤ Fintype.card ι ∧ positionWinner τ σ k = i ∧
      clockPayoff α τ σ i (x i) = α k * x i - menuPrice α K (fun j => x (e j)) k := by
  obtain ⟨k, hk, hkN, hi⟩ := exists_position hτ σ i
  refine ⟨k, hk, hkN, hi, ?_⟩
  have h1 := (clockPayoff_eq hτ α σ hk hkN (x i)).1
  have h2 := (followers_state hτ hα hK hx hF hk hkN fun m h1 h2 hc => by
    have := positionWinner_inj hτ σ hk hkN (by omega) h2 (hi.trans hc.symm)
    omega).2
  rw [hi] at h1
  rw [h1, mul_sub, h2, positionPay_eq_menu, menuPrice, menuPrice]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_Icc] at hj
  rw [rival_rank hτ hα hK hx hF he hk hi hj.1 (by omega)]

/-- **Proposition 17.2, equilibrium** (Krishna, pp. 245-246): in the generalised English auction
with fewer positions than bidders, the symmetric strategy (17.5)-(17.6) is an *ex post* equilibrium:
for all values, no bidder can gain by any other strategy, which may depend on the whole history,
even if he knew the values of the others. Ties may be broken by any rule. -/
theorem proposition_17_2_equilibrium [DecidableEq ι] (hτ : IsTieRule τ) (hα : IsPositions α K)
    (hK : K < Fintype.card ι) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (i : ι) (d : EnglishStrategy ι) :
    clockPayoff α τ (Function.update (fun j => positionStrategy ι α K (x j)) i d) i (x i) ≤
      clockPayoff α τ (fun j => positionStrategy ι α K (x j)) i (x i) := by
  rcases Nat.eq_zero_or_pos K with h0 | hK0
  · have h1 : ∀ σ : ι → EnglishStrategy ι, clockPayoff α τ σ i (x i) = 0 := fun σ =>
      Finset.sum_eq_zero fun k hk => by
        rw [Finset.mem_Icc] at hk
        rw [hα.zero k (by omega), zero_mul, ite_self]
    rw [h1, h1]
  have hcard : Fintype.card {j // j ≠ i} = Fintype.card ι - 1 := by
    rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ]
  have : Nonempty {j // j ≠ i} := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨e, he⟩ := exists_ranking fun j : {j // j ≠ i} => x j
  obtain ⟨k, hk, -, -, h1⟩ := deviation_payoff (α := α) hτ hα hK hx
    (σ := Function.update (fun j => positionStrategy ι α K (x j)) i d) (i := i)
    (fun j hj => Function.update_of_ne hj _ _) he
  obtain ⟨r, hr, hrN, hi, h2⟩ := deviation_payoff (α := α) hτ hα hK hx
    (σ := fun j => positionStrategy ι α K (x j)) (i := i) (fun j _ => rfl) he
  rw [h1, h2]
  have hs := fun m (h1 : 1 ≤ m) (h2 : m ≤ Fintype.card ι) => followers_state hτ hα hK hx
    (σ := fun j => positionStrategy ι α K (x j)) (F := fun _ => True) (fun j _ => rfl) h1 h2
    fun _ _ _ => trivial
  have hact := positionWinner_active hτ (fun j => positionStrategy ι α K (x j)) hr hrN
  rw [hi] at hact
  refine menu_optimal hα hr (fun j hj hjr => ?_) (fun j hj hjK => ?_) hk
  · -- the rivals who are still active have higher values
    let B := active (positionStage τ (fun j => positionStrategy ι α K (x j)) (Fintype.card ι - r))
    let A : Finset {j // j ≠ i} := B.subtype fun j => j ≠ i
    have hAc : A.card = r - 1 := by
      rw [Finset.card_subtype, Finset.filter_ne' B i, Finset.card_erase_of_mem hact.1,
        card_active hτ _ (by omega)]
      omega
    have hAne : A.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨a, ha, hmin⟩ := A.exists_min_image (fun c => x c) hAne
    have h3 := he.lowest ha hmin fun c hc l hl => by
      rw [Finset.mem_subtype] at hc hl
      obtain ⟨m, hm, hmN, hml⟩ := exists_position hτ (fun j => positionStrategy ι α K (x j)) l.1
      have hrm : r < m := by
        by_contra hn
        refine hl ?_
        rw [← hml]
        exact active_mono _ (by omega) hrN (positionWinner_active hτ _ hm hmN).1
      have := ((hs r hr hrN).1 c.1 hc trivial).2 m hrm hmN
      rwa [hml] at this
    have h4 := he.anti j A.card hj (by omega) (by omega)
    have h5 : x i ≤ x a := by
      rw [Finset.mem_subtype] at ha
      obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
      have h6 := ((hs m (by omega) (by omega)).1 a.1 (by
        rw [active_pred _ hrN, hi]
        exact Finset.mem_erase.2 ⟨a.2, ha⟩) trivial).2 (m + 1) (by omega) hrN
      rwa [hi] at h6
    linarith
  · have h3 := rival_rank hτ hα hK hx (σ := fun j => positionStrategy ι α K (x j)) (i := i)
      (fun j _ => rfl) he hr hi hj (by omega)
    rw [← h3]
    exact ((hs r hr hrN).1 i hact.1 trivial).2 (j + 1) (by omega) (by omega)

/-- Krishna, p. 245: the allocation of the positions in the generalised English auction. -/
noncomputable def clockAlloc [DecidableEq ι] (K : ℕ) (τ : ClockState ι → Finset ι → ι)
    (σ : ι → EnglishStrategy ι) : Allocation ι (Fin K) := posAlloc K (positionWinner τ σ)

/-- **Proposition 17.2, outcome** (Krishna, pp. 246-247): if all bidders follow the strategy
(17.5)-(17.6), positions are allotted in the order of the values, and the total payment for position
`k` is `M^k = ∑_{j=k+1}^{K+1} (α_{j-1} - α_j) x^j`. -/
theorem proposition_17_2_outcome (hτ : IsTieRule τ) (hα : IsPositions α K)
    (hK : K < Fintype.card ι) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    let σ : ι → EnglishStrategy ι := fun j => positionStrategy ι α K (x j)
    IsRanking x (positionWinner τ σ) ∧ ∀ k, 1 ≤ k → k ≤ Fintype.card ι →
      clockPayment α τ σ (positionWinner τ σ k) =
        positionPay α K (fun j => x (positionWinner τ σ j)) k := by
  intro σ
  have hs := fun m (h1 : 1 ≤ m) (h2 : m ≤ Fintype.card ι) => followers_state hτ hα hK hx
    (σ := σ) (F := fun _ => True) (fun j _ => rfl) h1 h2 fun _ _ _ => trivial
  refine ⟨⟨fun j k hj hjN hk hkN h => positionWinner_inj hτ σ hj hjN hk hkN h,
    fun j k hj hjk hkN => ?_⟩, fun k hk hkN => ?_⟩
  · rcases hjk.eq_or_lt with h | h
    · rw [h]
    · exact ((hs j hj (by omega)).1 _
        (positionWinner_active hτ σ hj (by omega)).1 trivial).2 k h hkN
  · rw [(clockPayoff_eq hτ α σ hk hkN 0).2, (hs k hk hkN).2]

/-- **Proposition 17.2** (Krishna, p. 245): the generalised English auction with `K < N` positions
has a symmetric *ex post* equilibrium, given by (17.5) and (17.6). For all values `x` its allocation
of the positions is efficient, and every VCG mechanism that selects this allocation has the same
payments. If the values of the bidders are different, every VCG mechanism selects this
allocation. -/
theorem proposition_17_2 [DecidableEq ι] (hτ : IsTieRule τ) (hα : IsPositions α K)
    (hK : K < Fintype.card ι) :
    (∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → ∀ (i : ι) (d : EnglishStrategy ι),
      clockPayoff α τ (Function.update (fun j => positionStrategy ι α K (x j)) i d) i (x i) ≤
        clockPayoff α τ (fun j => positionStrategy ι α K (x j)) i (x i)) ∧
    ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) →
      let σ : ι → EnglishStrategy ι := fun j => positionStrategy ι α K (x j)
      let y : ι → PackageValue (Fin K) := fun j => posValue α K (x j)
      IsEfficient y (clockAlloc K τ σ) ∧
      ∀ (X : ι → Set (PackageValue (Fin K))) (S : AllocationRule ι (Fin K)), EfficientOn X S →
        (∀ i, 0 ∈ X i) → (∀ i, y i ∈ X i) →
          (S y = clockAlloc K τ σ → ∀ i, clockPayment α τ σ i = vcgPay S y i) ∧
          (Function.Injective x →
            S y = clockAlloc K τ σ ∧ ∀ i, clockPayment α τ σ i = vcgPay S y i) := by
  refine ⟨fun x hx i d => proposition_17_2_equilibrium hτ hα hK hx i d, fun x hx => ?_⟩
  intro σ y
  obtain ⟨h1, h2⟩ := proposition_17_2_outcome hτ hα hK hx
  refine ⟨positions_efficient hα hx h1 hK, fun X S hS h0 hX => ?_⟩
  have key : S y = clockAlloc K τ σ → ∀ i, clockPayment α τ σ i = vcgPay S y i := fun h i => by
    obtain ⟨k, hk, hkN, rfl⟩ := exists_position hτ σ i
    rw [h2 k hk hkN]
    exact (vcgPay_positions hα hx h1 hK hS h0 hX h hk hkN).symm
  refine ⟨key, fun hinj => ?_⟩
  have h3 := positions_unique hα hx hinj h1 hK (hS y hX)
  exact ⟨h3, key h3⟩

/-! ### The game of incomplete information -/

/-- The generalised English auction as a game of incomplete information, as in Appendix F. Values
lie in `V`, such as `[0, 1]`, with any joint distribution; the book assumes independence. -/
noncomputable def positionGame (α : ℕ → ℝ) (τ : ClockState ι → Finset ι → ι) {V : Set ℝ}
    (S : SignalStructure fun _ : ι => V) :
    IncompleteGame (fun _ : ι => EnglishStrategy ι) (fun _ : ι => V) where
  signals := S
  payoff i σ x := clockPayoff α τ σ i (x i)

/-- **Proposition 17.2** (Krishna, p. 245) in the terms of Appendix F: the strategy has the
no-regret property for every distribution of the values. So it is an ex post equilibrium, and in
particular a Bayesian-Nash equilibrium, provided that the expected payoffs exist. -/
theorem proposition_17_2_noRegret [DecidableEq ι] (hτ : IsTieRule τ) (hα : IsPositions α K)
    (hK : K < Fintype.card ι) {V : Set ℝ} (hV : V ⊆ Set.Ici 0)
    (S : SignalStructure fun _ : ι => V) :
    (positionGame α τ S).NoRegret (fun _ x => positionStrategy ι α K x) ∧
      ((positionGame α τ S).InterimIntegrable (fun _ x => positionStrategy ι α K x) →
        (positionGame α τ S).IsExPost fun _ x => positionStrategy ι α K x) := by
  have h : (positionGame α τ S).NoRegret fun _ x => positionStrategy ι α K x := fun i x d =>
    proposition_17_2_equilibrium hτ hα hK (x := fun j => (x j : ℝ)) (fun j => hV (x j).2) i d
  exact ⟨h, fun hint => h.isExPost hint⟩

end Krishna.PackagesPositions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The generalised second-price auction

Krishna, *Auction Theory*, §17.2, pp. 244-245, and Problem 17.5, p. 248.

In the sealed-bid generalised second-price auction (GSP) the bidder with the `k`-th highest bid gets
position `k` and pays the next bid `b^{k+1}` per unit. Ties are broken by any fixed rule: a *ranking
rule* `ρ` gives for all bids `b` an order `ρ b 1, ρ b 2, …` of the bidders with decreasing bids. All
results hold for every ranking rule.

* `claim_17_gsp_nash_iff`: all pure equilibria of the GSP with complete information, for any numbers
  `K < N` of positions and bidders. If the bidder with rank `k` takes a position `m > k`, he pays
  `b^{m+1}`; if he takes a position `m < k`, he pays `b^m`, because he pushes the holder of that
  position down. The bids are an equilibrium if and only if nobody gains by such a move, and nobody
  has a negative payoff.
* `claim_17_gsp_vcg`: the GSP has an equilibrium with the allocation and payments of the VCG
  mechanism.

Problem 17.5 is treated in the module `GSPEquilibria`.
-/

namespace Krishna.PackagesPositions

open Krishna.NonidenticalObjects Krishna.Foundations

variable {ι : Type*} [Fintype ι]

/-! ### Rankings -/

/-- If at least `m` bidders other than the one with rank `k` bid at least `t`, then the `m`-th
highest of the other bids is at least `t`. -/
theorem IsRanking.le_other {b : ι → ℝ} {e : ℕ → ι} (h : IsRanking b e) {k : ℕ} (hk : 1 ≤ k)
    {m : ℕ} (hm : 1 ≤ m) (hmN : m + 1 ≤ Fintype.card ι) {t : ℝ}
    {B : Finset ι} (hB : e k ∉ B) (hcard : m ≤ B.card) (ht : ∀ l ∈ B, t ≤ b l) :
    t ≤ if k ≤ m then b (e (m + 1)) else b (e m) := by
  classical
  by_contra hlt
  have hrank : ∀ q, 1 ≤ q → q ≤ Fintype.card ι → b (e q) < t →
      B ⊆ ((Finset.Icc 1 (q - 1)).erase k).image e := fun q hq hqN hbq l hl => by
    obtain ⟨r, hr, hrN, rfl⟩ := h.exists_rank l
    refine Finset.mem_image.2 ⟨r, Finset.mem_erase.2 ⟨fun hc => ?_, Finset.mem_Icc.2 ⟨hr, ?_⟩⟩, rfl⟩
    · rw [hc] at hl; exact hB hl
    · by_contra hn
      have := h.anti q r hq (by omega) hrN
      linarith [ht _ hl]
  split_ifs at hlt with hkm
  · have h1 := Finset.card_le_card (hrank (m + 1) (by omega) hmN (not_le.1 hlt))
    have h2 := h1.trans Finset.card_image_le
    rw [Nat.add_sub_cancel, Finset.card_erase_of_mem (Finset.mem_Icc.2 ⟨hk, hkm⟩),
      Nat.card_Icc] at h2
    omega
  · have h1 := Finset.card_le_card (hrank m hm (by omega) (not_le.1 hlt))
    have h2 := h1.trans Finset.card_image_le
    have h3 := Finset.card_le_card (Finset.erase_subset k (Finset.Icc 1 (m - 1)))
    rw [Nat.card_Icc] at h3
    omega

/-- If the bidder with rank `k` changes his bid and obtains rank `m`, then the next bid below him is
the old bid of rank `m + 1` if `k ≤ m`, and the old bid of rank `m` if `m < k`. -/
theorem IsRanking.next_bid {b b' : ι → ℝ} {e e' : ℕ → ι} (h : IsRanking b e)
    (h' : IsRanking b' e') {k m : ℕ} (hk : 1 ≤ k) (hkN : k ≤ Fintype.card ι) (hm : 1 ≤ m)
    (hmN : m + 1 ≤ Fintype.card ι) (hkm : e' m = e k) (hb : ∀ j, j ≠ e k → b' j = b j) :
    b' (e' (m + 1)) = if k ≤ m then b (e (m + 1)) else b (e m) := by
  classical
  have hset : ∀ (c : ℕ → ι) (r q : ℕ), (∀ i j, 1 ≤ i → i ≤ Fintype.card ι → 1 ≤ j →
      j ≤ Fintype.card ι → c i = c j → i = j) → 1 ≤ r → r ≤ Fintype.card ι →
      q ≤ Fintype.card ι → c r ∉ ((Finset.Icc 1 q).erase r).image c ∧
        (((Finset.Icc 1 q).erase r).image c).card = ((Finset.Icc 1 q).erase r).card := by
    intro c r q hc hr hrN hq
    constructor
    · intro hmem
      obtain ⟨j, hj, he⟩ := Finset.mem_image.1 hmem
      rw [Finset.mem_erase, Finset.mem_Icc] at hj
      exact hj.1 (hc _ _ hj.2.1 (by omega) hr hrN he)
    · refine Finset.card_image_of_injOn fun i hi j hj hij => ?_
      rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_Icc] at hi hj
      exact hc _ _ hi.2.1 (by omega) hj.2.1 (by omega) hij
  refine le_antisymm ?_ ?_
  · obtain ⟨h1, h2⟩ := hset e' m (m + 1) h'.inj hm (by omega) hmN
    refine h.le_other hk hm hmN (B := ((Finset.Icc 1 (m + 1)).erase m).image e')
      (by rwa [← hkm]) ?_ fun l hl => ?_
    · rw [h2, Finset.card_erase_of_mem (Finset.mem_Icc.2 ⟨hm, by omega⟩), Nat.card_Icc]
      omega
    · rw [← hb l fun hc => h1 (by rw [hkm, ← hc]; exact hl)]
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hl
      rw [Finset.mem_erase, Finset.mem_Icc] at hj
      exact h'.anti j (m + 1) hj.2.1 hj.2.2 hmN
  · have key : ∀ q, q ≤ Fintype.card ι → m ≤ ((Finset.Icc 1 q).erase k).card →
        b (e q) ≤ b' (e' (m + 1)) := fun q hqN hq => by
      obtain ⟨h1, h2⟩ := hset e k q h.inj hk hkN hqN
      have h3 := h'.le_other hm hm hmN (t := b (e q))
        (B := ((Finset.Icc 1 q).erase k).image e) (by rwa [hkm]) (by rwa [h2]) fun l hl => by
          rw [hb l fun hc => h1 (by rw [← hc]; exact hl)]
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hl
          rw [Finset.mem_erase, Finset.mem_Icc] at hj
          exact h.anti j q hj.2.1 hj.2.2 hqN
      rwa [ite_eq_left le_rfl] at h3
    split_ifs with hc
    · refine key (m + 1) hmN ?_
      rw [Finset.card_erase_of_mem (Finset.mem_Icc.2 ⟨hk, by omega⟩), Nat.card_Icc]
      omega
    · refine key m (by omega) ?_
      rw [Finset.erase_eq_of_notMem (by rw [Finset.mem_Icc]; omega), Nat.card_Icc]
      omega

/-- For different bids the ranking is unique. -/
theorem IsRanking.unique {b : ι → ℝ} (hinj : Function.Injective b) {e e' : ℕ → ι}
    (h : IsRanking b e) (h' : IsRanking b e') {k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ Fintype.card ι) :
    e k = e' k := by
  classical
  have key : ∀ {e e' : ℕ → ι}, IsRanking b e → IsRanking b e' → b (e k) ≤ b (e' k) := by
    intro e e' h h'
    by_contra hlt
    rw [not_le] at hlt
    have hsub : (Finset.Icc 1 k).image e ⊆ (Finset.Icc 1 (k - 1)).image e' := fun c hc => by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hc
      rw [Finset.mem_Icc] at hr
      obtain ⟨q, hq, hqN, he⟩ := h'.exists_rank (e r)
      refine Finset.mem_image.2 ⟨q, Finset.mem_Icc.2 ⟨hq, ?_⟩, he⟩
      by_contra hn
      have h1 := h'.anti k q hk (by omega) hqN
      have h2 := h.anti r k hr.1 hr.2 hkN
      rw [he] at h1
      linarith
    have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_image_of_injOn fun i hi j hj hij => by
        rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
        exact h.inj i j hi.1 (by omega) hj.1 (by omega) hij, Nat.card_Icc, Nat.card_Icc] at h1
    omega
  exact hinj (le_antisymm (key h h') (key h' h))

/-- Bids can be prescribed by the rank of the values. -/
theorem IsRanking.exists_bids {x : ι → ℝ} {e : ℕ → ι} (h : IsRanking x e) (β : ℕ → ℝ) :
    ∃ b : ι → ℝ, ∀ r, 1 ≤ r → r ≤ Fintype.card ι → b (e r) = β r := by
  choose r hr using h.exists_rank
  exact ⟨fun i => β (r i), fun q hq hqN => by
    have := hr (e q)
    simp only
    rw [h.inj _ _ this.1 this.2.1 hq hqN this.2.2]⟩

/-- Strictly decreasing bids are ranked by the given order, and they are different. -/
theorem isRanking_of_strict {b x : ι → ℝ} {e : ℕ → ι} (h : IsRanking x e)
    (hb : ∀ r, 1 ≤ r → r < Fintype.card ι → b (e (r + 1)) < b (e r)) :
    IsRanking b e ∧ Function.Injective b := by
  have hs : ∀ j k, 1 ≤ j → j < k → k ≤ Fintype.card ι → b (e k) < b (e j) := by
    intro j k hj hjk
    induction k, hjk using Nat.le_induction with
    | base => exact fun hk => hb j hj hk
    | succ k hjk ih => exact fun hk => (hb k (by omega) hk).trans (ih (by omega))
  refine ⟨⟨h.inj, fun j k hj hjk hk => ?_⟩, fun i l hil => ?_⟩
  · rcases hjk.eq_or_lt with h1 | h1
    · rw [h1]
    · exact (hs j k hj h1 hk).le
  · obtain ⟨j, hj, hjN, rfl⟩ := h.exists_rank i
    obtain ⟨k, hk, hkN, rfl⟩ := h.exists_rank l
    rcases lt_trichotomy j k with h1 | h1 | h1
    · exact absurd hil (hs j k hj h1 hkN).ne'
    · rw [h1]
    · exact absurd hil (hs k j hk h1 hjN).ne

/-! ### The auction -/

/-- A rule that ranks the bidders by their bids and breaks ties in some way. -/
def IsRankingRule (ρ : (ι → ℝ) → ℕ → ι) : Prop := ∀ b, IsRanking b (ρ b)

/-- Ranking rules exist. -/
theorem exists_rankingRule [Nonempty ι] : ∃ ρ : (ι → ℝ) → ℕ → ι, IsRankingRule ρ := by
  choose ρ hρ using fun b : ι → ℝ => exists_ranking b
  exact ⟨ρ, hρ⟩

variable [DecidableEq ι]

/-- The payoff in the generalised second-price auction (Krishna, p. 244): the bidder with the `k`-th
highest bid gets position `k` at the price `b^{k+1}` per unit. For `k > K` the payoff is `0`, since
`α_k = 0`. -/
def gspPayoff (α : ℕ → ℝ) (ρ : (ι → ℝ) → ℕ → ι) (b : ι → ℝ) (i : ι) (v : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (Fintype.card ι), if ρ b k = i then α k * (v - b (ρ b (k + 1))) else 0

/-- The total payment `α_k b^{k+1}` of the bidder with the `k`-th highest bid. -/
def gspPayment (α : ℕ → ℝ) (ρ : (ι → ℝ) → ℕ → ι) (b : ι → ℝ) (i : ι) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (Fintype.card ι), if ρ b k = i then α k * b (ρ b (k + 1)) else 0

/-- Payoff and payment of the bidder with rank `k`. -/
theorem gspPayoff_eq {ρ : (ι → ℝ) → ℕ → ι} (hρ : IsRankingRule ρ) (α : ℕ → ℝ) (b : ι → ℝ) {k : ℕ}
    (hk : 1 ≤ k) (hkN : k ≤ Fintype.card ι) (v : ℝ) :
    gspPayoff α ρ b (ρ b k) v = α k * (v - b (ρ b (k + 1))) ∧
      gspPayment α ρ b (ρ b k) = α k * b (ρ b (k + 1)) := by
  have h : ∀ f : ℕ → ℝ, (∑ j ∈ Finset.Icc 1 (Fintype.card ι),
      if ρ b j = ρ b k then f j else 0) = f k := fun f => by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j hj hne
      rw [Finset.mem_Icc] at hj
      have : ρ b j ≠ ρ b k := fun he => hne ((hρ b).inj _ _ hj.1 hj.2 hk hkN he)
      simp only [this, ↓reduceIte]
    · intro hc
      exact absurd (Finset.mem_Icc.2 ⟨hk, hkN⟩) hc
  exact ⟨h fun j => α j * (v - b (ρ b (j + 1))), h fun j => α j * b (ρ b (j + 1))⟩

/-- An equilibrium of the generalised second-price auction with complete information: the bids are
nonnegative, and no bidder gains by another nonnegative bid. -/
def IsGSPEquilibrium (α : ℕ → ℝ) (ρ : (ι → ℝ) → ℕ → ι) (x b : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ b i) ∧ ∀ (i : ι) (d : ℝ), 0 ≤ d →
    gspPayoff α ρ (Function.update b i d) i (x i) ≤ gspPayoff α ρ b i (x i)

/-- The generalised second-price auction with complete information as a game in normal form. -/
def gspGame (α : ℕ → ℝ) (ρ : (ι → ℝ) → ℕ → ι) (x : ι → ℝ) : Game ι fun _ => Set.Ici (0 : ℝ) where
  payoff i b := gspPayoff α ρ (fun j => (b j : ℝ)) i (x i)

/-- The equilibria are the Nash equilibria of this game. -/
theorem isGSPEquilibrium_iff_isNash (α : ℕ → ℝ) (ρ : (ι → ℝ) → ℕ → ι) (x : ι → ℝ)
    (b : ι → Set.Ici (0 : ℝ)) :
    IsGSPEquilibrium α ρ x (fun j => (b j : ℝ)) ↔ IsNash (gspGame α ρ x) b := by
  have h : ∀ i (d : Set.Ici (0 : ℝ)), (fun j => ((Function.update b i d j : Set.Ici (0 : ℝ)) : ℝ)) =
      Function.update (fun j => (b j : ℝ)) i d := fun i d => by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  refine ⟨fun h1 i d => ?_, fun h1 => ⟨fun i => (b i).2, fun i d hd => ?_⟩⟩
  · have := h1.2 i d d.2
    rw [← h i d] at this
    exact this
  · have := h1 i ⟨d, hd⟩
    simp only [gspGame] at this
    rw [h i ⟨d, hd⟩] at this
    exact this

variable {α : ℕ → ℝ} {K : ℕ}

/-- **All equilibria of the GSP** (Krishna, Problem 17.5 b, p. 248, for any numbers `K < N` of
positions and bidders). Write `x^k` and `b^k` for the value and the bid of the bidder with the
`k`-th highest bid. Nonnegative bids are an equilibrium if and only if for every rank `k`

* `α_k (x^k - b^{k+1}) ≥ 0`,
* `α_k (x^k - b^{k+1}) ≥ α_m (x^k - b^{m+1})` for all positions `m > k`,
* `α_k (x^k - b^{k+1}) ≥ α_m (x^k - b^m)` for all positions `m < k`.

This holds for every rule that breaks ties. -/
theorem claim_17_gsp_nash_iff (hα : IsPositions α K) (hK : K < Fintype.card ι)
    {ρ : (ι → ℝ) → ℕ → ι} (hρ : IsRankingRule ρ) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {b : ι → ℝ}
    (hb : ∀ i, 0 ≤ b i) :
    IsGSPEquilibrium α ρ x b ↔ ∀ k, 1 ≤ k → k ≤ Fintype.card ι →
      0 ≤ α k * (x (ρ b k) - b (ρ b (k + 1))) ∧
      (∀ m, k < m → m ≤ K →
        α m * (x (ρ b k) - b (ρ b (m + 1))) ≤ α k * (x (ρ b k) - b (ρ b (k + 1)))) ∧
      ∀ m, 1 ≤ m → m < k → m ≤ K →
        α m * (x (ρ b k) - b (ρ b m)) ≤ α k * (x (ρ b k) - b (ρ b (k + 1))) := by
  -- the payoff of the bidder with rank `k` who deviates to the bid `d`
  have hdev : ∀ k, 1 ≤ k → k ≤ Fintype.card ι → ∀ d, ∃ m, 1 ≤ m ∧ m ≤ Fintype.card ι ∧
      ρ (Function.update b (ρ b k) d) m = ρ b k ∧
      gspPayoff α ρ (Function.update b (ρ b k) d) (ρ b k) (x (ρ b k)) = α m * (x (ρ b k) -
        Function.update b (ρ b k) d (ρ (Function.update b (ρ b k) d) (m + 1))) ∧
      (m ≤ K → Function.update b (ρ b k) d (ρ (Function.update b (ρ b k) d) (m + 1)) =
        if k ≤ m then b (ρ b (m + 1)) else b (ρ b m)) := by
    intro k hk hkN d
    obtain ⟨m, hm, hmN, he⟩ := (hρ (Function.update b (ρ b k) d)).exists_rank (ρ b k)
    refine ⟨m, hm, hmN, he, ?_, fun hmK => ?_⟩
    · have := (gspPayoff_eq hρ α (Function.update b (ρ b k) d) hm hmN (x (ρ b k))).1
      rwa [he] at this
    · exact (hρ b).next_bid (hρ _) hk hkN hm (by omega) he fun j hj => Function.update_of_ne hj _ _
  constructor
  · rintro ⟨-, hN⟩ k hk hkN
    rw [← (gspPayoff_eq hρ α b hk hkN (x (ρ b k))).1]
    set u := gspPayoff α ρ b (ρ b k) (x (ρ b k)) with hu
    have h0 : 0 ≤ u := by
      refine le_trans ?_ (hN (ρ b k) 0 le_rfl)
      obtain ⟨m, hm, hmN, he, h1, -⟩ := hdev k hk hkN 0
      rw [h1]
      rcases le_or_gt m K with hmK | hmK
      · have h2 := (hρ (Function.update b (ρ b k) 0)).anti m (m + 1) hm (by omega) (by omega)
        rw [he, Function.update_self] at h2
        exact mul_nonneg (hα.nonneg hm) (by linarith [hx (ρ b k)])
      · rw [hα.zero m hmK, zero_mul]
    -- a bid slightly above the `m`-th highest of the other bids
    have key : ∀ m, 1 ≤ m → m ≤ K →
        α m * (x (ρ b k) - if k ≤ m then b (ρ b (m + 1)) else b (ρ b m)) ≤ u := by
      intro m hm hmK
      set c := if k ≤ m then b (ρ b (m + 1)) else b (ρ b m) with hc
      have hc0 : 0 ≤ c := by rw [hc]; split_ifs <;> exact hb _
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      have hαm := hα.pos m hm hmK
      have hη : 0 < δ / α m := div_pos hδ hαm
      have hηδ : α m * (δ / α m) = δ := mul_div_cancel₀ δ hαm.ne'
      rcases le_or_gt (x (ρ b k)) (c + δ / α m) with h2 | h2
      · have := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 h2) hαm.le
        linarith
      · refine le_trans ?_ (add_le_add_left (hN (ρ b k) (c + δ / α m) (by linarith)) δ)
        obtain ⟨m', hm', hmN', he, h3, -⟩ := hdev k hk hkN (c + δ / α m)
        have hmm : m' ≤ m := by
          by_contra hlt
          rw [not_le] at hlt
          have hr := hρ (Function.update b (ρ b k) (c + δ / α m))
          have hnot : ρ b k ∉ (Finset.Icc 1 m).image
              (ρ (Function.update b (ρ b k) (c + δ / α m))) := fun hmem => by
            obtain ⟨j, hj, hje⟩ := Finset.mem_image.1 hmem
            rw [Finset.mem_Icc] at hj
            have := hr.inj j m' hj.1 (by omega) hm' hmN' (hje.trans he.symm)
            omega
          have h4 := (hρ b).le_other hk hm (by omega) (t := c + δ / α m) hnot (by
            rw [Finset.card_image_of_injOn fun i hi j hj hij => by
                rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
                exact hr.inj i j hi.1 (by omega) hj.1 (by omega) hij, Nat.card_Icc]
            omega) fun l hl => by
              have hne : l ≠ ρ b k := fun hc => hnot (by rwa [hc] at hl)
              rw [← Function.update_of_ne hne (c + δ / α m) b]
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hl
              rw [Finset.mem_Icc] at hj
              have := hr.anti j m' hj.1 (by omega) hmN'
              rwa [he, Function.update_self] at this
          rw [← hc] at h4
          linarith
        have h5 := (hρ (Function.update b (ρ b k) (c + δ / α m))).anti m' (m' + 1) hm' (by omega)
          (by omega)
        rw [he, Function.update_self] at h5
        rw [h3]
        have h6 := mul_le_mul_of_nonneg_right (hα.le_of_le hm' hmm)
          (sub_nonneg.2 h2.le)
        have h7 := mul_le_mul_of_nonneg_left (sub_le_sub_left h5 (x (ρ b k))) (hα.nonneg hm')
        have h8 : α m * (x (ρ b k) - (c + δ / α m)) = α m * (x (ρ b k) - c) - δ := by
          rw [← sub_sub, mul_sub, hηδ]
        linarith
    refine ⟨h0, fun m hkm hmK => ?_, fun m hm hmk hmK => ?_⟩
    · have := key m (by omega) hmK
      rwa [ite_eq_left hkm.le] at this
    · have := key m hm hmK
      rwa [ite_eq_right (not_le.2 hmk)] at this
  · refine fun h => ⟨hb, fun i d _ => ?_⟩
    obtain ⟨k, hk, hkN, rfl⟩ := (hρ b).exists_rank i
    obtain ⟨m, hm, hmN, he, h1, h2⟩ := hdev k hk hkN d
    obtain ⟨h3, h4, h5⟩ := h k hk hkN
    rw [h1, (gspPayoff_eq hρ α b hk hkN (x (ρ b k))).1]
    rcases le_or_gt m K with hmK | hmK
    · rw [h2 hmK]
      split_ifs with hkm
      · rcases hkm.eq_or_lt with h6 | h6
        · rw [← h6]
        · exact h4 m h6 hmK
      · exact h5 m hm (not_le.1 hkm) hmK
    · rw [hα.zero m hmK, zero_mul]
      exact h3

/-- The bids `b^1 = t` and `α_{k-1} b^k = ∑_{j=k}^{K+1} (α_{j-1} - α_j) x^j` for `2 ≤ k ≤ K + 1`,
for which the payments in the GSP are the VCG payments; `b^k = x^k` for `k > K + 1`. These are the
drop-out prices of (17.5) and (17.6):
`b^k = x^k - (α_k / α_{k-1}) (x^k - b^{k+1})`. -/
noncomputable def vcgBid (α : ℕ → ℝ) (K : ℕ) (x : ℕ → ℝ) (t : ℝ) (k : ℕ) : ℝ :=
  if k = 1 then t else if k ≤ K + 1 then positionPay α K x (k - 1) / α (k - 1) else x k

/-- **An equilibrium of the GSP with the VCG outcome** (Krishna, Problem 17.5 a, p. 248, for any
numbers `K < N`, `K ≥ 1`). Let `x^1 > x^2 > … > x^N ≥ 0`. If the bidder with the `k`-th highest
value bids `vcgBid`, and the first one bids any `t ≥ x^1`, then the bids are an equilibrium,
positions are allotted in the order of the values, and all payments are those of the VCG
mechanism. -/
theorem claim_17_gsp_vcg (hα : IsPositions α K) (hK1 : 1 ≤ K) (hK : K < Fintype.card ι)
    {ρ : (ι → ℝ) → ℕ → ι} (hρ : IsRankingRule ρ) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {e : ℕ → ι}
    (he : IsRanking x e) (hinj : Function.Injective x) {t : ℝ} (ht : x (e 1) ≤ t) {b : ι → ℝ}
    (hb : ∀ r, 1 ≤ r → r ≤ Fintype.card ι → b (e r) = vcgBid α K (fun j => x (e j)) t r) :
    IsGSPEquilibrium α ρ x b ∧ ∀ k, 1 ≤ k → k ≤ Fintype.card ι → ρ b k = e k ∧
      gspPayment α ρ b (e k) = positionPay α K (fun j => x (e j)) k := by
  have hstrict : ∀ j k, 1 ≤ j → j < k → k ≤ Fintype.card ι → x (e k) < x (e j) :=
    fun j k hj hjk hk => lt_of_le_of_ne (he.anti j k hj hjk.le hk) fun hc => by
      have := he.inj _ _ (by omega) hk hj (by omega) (hinj hc)
      omega
  -- the bids for the positions
  have hpay : ∀ k, 1 ≤ k → k ≤ K →
      α k * b (e (k + 1)) = positionPay α K (fun j => x (e j)) k := fun k hk hkK => by
    rw [hb (k + 1) (by omega) (by omega), vcgBid]
    simp only [show k + 1 ≠ 1 by omega, show k + 1 ≤ K + 1 by omega, ↓reduceIte,
      Nat.add_sub_cancel]
    exact mul_div_cancel₀ _ (hα.pos k hk hkK).ne'
  have hlast : ∀ k, K + 1 ≤ k → k ≤ Fintype.card ι → b (e k) = x (e k) := fun k hk hkN => by
    rcases hk.eq_or_lt with h | h
    · subst h
      have h1 := hpay K hK1 le_rfl
      rw [positionPay_eq_menu, menuPrice_step le_rfl, menuPrice_of_lt (Nat.lt_succ_self K),
        hα.zero _ (Nat.lt_succ_self K), sub_zero, add_zero] at h1
      exact mul_left_cancel₀ (hα.pos K hK1 le_rfl).ne' h1
    · rw [hb k (by omega) hkN, vcgBid]
      simp only [show k ≠ 1 by omega, show ¬ k ≤ K + 1 by omega, ↓reduceIte]
  have hstep : ∀ k, 2 ≤ k → k ≤ K →
      α (k - 1) * b (e k) = (α (k - 1) - α k) * x (e k) + α k * b (e (k + 1)) := fun k hk hkK => by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have h1 := hpay m (by omega) (by omega)
    have h2 := hpay (m + 1) (by omega) hkK
    rw [positionPay_eq_menu, menuPrice_step (by omega),
      ← positionPay_eq_menu α K (fun j => x (e j)) (m + 1), ← h2] at h1
    rw [Nat.add_sub_cancel]
    exact h1
  have hle : ∀ k, 2 ≤ k → k ≤ Fintype.card ι → b (e k) ≤ x (e k) := by
    intro k hk hkN
    induction hkN using Nat.decreasingInduction with
    | self => exact (hlast _ (by omega) le_rfl).le
    | of_succ k hkN ih =>
      rcases le_or_gt k K with h | h
      · have h1 := hstep k hk h
        have h2 := (ih (by omega)).trans (hstrict k (k + 1) (by omega) (by omega) hkN).le
        have h3 := mul_le_mul_of_nonneg_left h2 (hα.nonneg (k := k) (by omega))
        exact le_of_mul_le_mul_left (by linarith) (hα.pos (k - 1) (by omega) (by omega))
      · exact (hlast k h (by omega)).le
  have hdec : ∀ r, 1 ≤ r → r < Fintype.card ι → b (e (r + 1)) < b (e r) := by
    intro r hr hrN
    have h1 := (hle (r + 1) (by omega) hrN).trans_lt (hstrict r (r + 1) hr (by omega) hrN)
    rcases hr.eq_or_lt with h | h
    · subst h
      rw [hb 1 le_rfl (by omega), vcgBid]
      simp only [↓reduceIte]
      exact h1.trans_le ht
    rcases le_or_gt r K with h2 | h2
    · have h3 := hstep r h h2
      have h4 := hα.lt_succ (k := r - 1) (by omega) (by omega)
      rw [Nat.sub_add_cancel hr] at h4
      have h5 := mul_lt_mul_of_pos_left h1 (sub_pos.2 h4)
      exact lt_of_mul_lt_mul_left (by linarith) (hα.nonneg (k := r - 1) (by omega))
    · rw [hlast r h2 (by omega)]
      exact h1
  obtain ⟨hrank, hbinj⟩ := isRanking_of_strict he hdec
  have hρe : ∀ k, 1 ≤ k → k ≤ Fintype.card ι → ρ b k = e k := fun k hk hkN =>
    (hρ b).unique hbinj hrank hk hkN
  have hb0 : ∀ i, 0 ≤ b i := fun i => by
    obtain ⟨r, hr, hrN, rfl⟩ := he.exists_rank i
    have h1 := hrank.anti r _ hr hrN le_rfl
    rw [hlast _ (by omega) le_rfl] at h1
    exact (hx _).trans h1
  have hopt : ∀ k m, 1 ≤ k → k ≤ Fintype.card ι → 1 ≤ m →
      α m * x (e k) - positionPay α K (fun j => x (e j)) m ≤
        α k * x (e k) - positionPay α K (fun j => x (e j)) k := fun k m hk hkN hm => by
    rw [positionPay_eq_menu, positionPay_eq_menu]
    exact menu_optimal hα hk (fun j h1 h2 => he.anti _ _ (by omega) (by omega) hkN)
      (fun j h1 h2 => he.anti _ _ hk (by omega) (by omega)) hm
  have hval : ∀ k, 1 ≤ k → k ≤ Fintype.card ι → α k * (x (ρ b k) - b (ρ b (k + 1))) =
      α k * x (e k) - positionPay α K (fun j => x (e j)) k := fun k hk hkN => by
    rcases le_or_gt k K with h | h
    · rw [hρe k hk hkN, hρe (k + 1) (by omega) (by omega), mul_sub, hpay k hk h]
    · rw [hα.zero k h, positionPay_eq_menu, menuPrice_of_lt h]; ring
  refine ⟨(claim_17_gsp_nash_iff hα hK hρ hx hb0).2 fun k hk hkN => ⟨?_, ?_, ?_⟩,
    fun k hk hkN => ⟨hρe k hk hkN, ?_⟩⟩
  · rw [hval k hk hkN]
    have := hopt k (K + 1) hk hkN (by omega)
    rw [hα.zero _ (Nat.lt_succ_self K), positionPay_eq_menu,
      menuPrice_of_lt (Nat.lt_succ_self K)] at this
    linarith
  · intro m hkm hmK
    rw [hval k hk hkN, hρe k hk hkN, hρe (m + 1) (by omega) (by omega), mul_sub,
      hpay m (by omega) hmK]
    exact hopt k m hk hkN (by omega)
  · intro m hm hmk hmK
    rw [hval k hk hkN, hρe k hk hkN, hρe m hm (by omega)]
    refine le_trans ?_ (hopt k m hk hkN hm)
    rw [← hpay m hm hmK, mul_sub]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (hdec m hm (by omega)).le (hα.nonneg hm)) _
  · have h1 := (gspPayoff_eq hρ α b hk hkN 0).2
    rw [hρe k hk hkN] at h1
    rw [h1]
    rcases le_or_gt k K with h | h
    · rw [hρe (k + 1) (by omega) (by omega), hpay k hk h]
    · rw [hα.zero k h, zero_mul, positionPay_eq_menu, menuPrice_of_lt h]

end Krishna.PackagesPositions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Equilibria of the generalised second-price auction: Problem 17.5

Krishna, *Auction Theory*, Problem 17.5, p. 248: three positions with `α₁ > α₂ > α₃ > 0`, and four
bidders with commonly known values `x¹ > x² > x³ > x⁴ ≥ 0`.

* `problem_17_5_a`: an equilibrium with the VCG allocation and payments.
* `problem_17_5_b_iff`: all pure equilibria, as the solutions of twelve inequalities.
* `problem_17_5_b_top`, `problem_17_5_b_inefficient`, `problem_17_5_b_not_unique`: the equilibrium
  is not unique. The highest bid can be raised at will. More importantly, there are always
  equilibria with an inefficient allocation, in which bidder 2 gets the first position and bidder
  1 the second.

The bidders are named by the ranking `e` of their values: `e 1` is the bidder with the highest
value.
-/

namespace Krishna.PackagesPositions

open Krishna.NonidenticalObjects

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ℕ → ℝ}

/-- **Problem 17.5 b** (Krishna, p. 248), the highest bid: in the equilibrium of
`problem_17_5_a` the bidder with the highest value can bid any `t ≥ x¹` instead of `x¹`. The outcome
does not change. -/
theorem problem_17_5_b_top (hα : IsPositions α 3) (hN : Fintype.card ι = 4)
    {ρ : (ι → ℝ) → ℕ → ι} (hρ : IsRankingRule ρ) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {e : ℕ → ι}
    (he : IsRanking x e) (hinj : Function.Injective x) {t : ℝ} (ht : x (e 1) ≤ t) {b : ι → ℝ}
    (h1 : b (e 1) = t)
    (h2 : b (e 2) = ((α 1 - α 2) * x (e 2) + (α 2 - α 3) * x (e 3) + α 3 * x (e 4)) / α 1)
    (h3 : b (e 3) = ((α 2 - α 3) * x (e 3) + α 3 * x (e 4)) / α 2) (h4 : b (e 4) = x (e 4)) :
    IsGSPEquilibrium α ρ x b ∧ (∀ k, 1 ≤ k → k ≤ 4 → ρ b k = e k ∧
      gspPayment α ρ b (e k) = positionPay α 3 (fun j => x (e j)) k) := by
  have h0 : α 4 = 0 := hα.zero 4 (by norm_num)
  have hα3 := hα.pos 3 (by norm_num) le_rfl
  have hs : ∀ k, k ≤ 3 → positionPay α 3 (fun j => x (e j)) k =
      (α k - α (k + 1)) * x (e (k + 1)) + positionPay α 3 (fun j => x (e j)) (k + 1) :=
    fun k hk => by rw [positionPay_eq_menu, positionPay_eq_menu, menuPrice_step hk]
  have hs4 : positionPay α 3 (fun j => x (e j)) 4 = 0 := by
    rw [positionPay_eq_menu, menuPrice_of_lt (by norm_num)]
  have p3 := hs 3 le_rfl
  have p2 := hs 2 (by norm_num)
  have p1 := hs 1 (by norm_num)
  norm_num [hs4, h0] at p1 p2 p3
  have := claim_17_gsp_vcg hα (by norm_num) (by omega) hρ hx he hinj ht (b := b) fun r hr hrN => by
    rw [hN] at hrN
    interval_cases r
    · rw [h1]; simp [vcgBid]
    · rw [h2]; simp only [vcgBid]; norm_num; rw [p1, p2, p3]; ring
    · rw [h3]; simp only [vcgBid]; norm_num; rw [p2, p3]
    · rw [h4]; simp only [vcgBid]; norm_num; rw [p3]; field_simp
  rwa [hN] at this

/-- **Problem 17.5 a** (Krishna, p. 248): with three positions, four bidders and complete
information, the bids `b¹ = x¹`, `b² = ((α₁ - α₂) x² + (α₂ - α₃) x³ + α₃ x⁴) / α₁`,
`b³ = ((α₂ - α₃) x³ + α₃ x⁴) / α₂` and `b⁴ = x⁴` are an equilibrium of the GSP. Bidder `k` gets
position `k`, and the total payments are the VCG payments (17.4). -/
theorem problem_17_5_a (hα : IsPositions α 3) (hN : Fintype.card ι = 4)
    {ρ : (ι → ℝ) → ℕ → ι} (hρ : IsRankingRule ρ) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {e : ℕ → ι}
    (he : IsRanking x e) (hinj : Function.Injective x) {b : ι → ℝ} (h1 : b (e 1) = x (e 1))
    (h2 : b (e 2) = ((α 1 - α 2) * x (e 2) + (α 2 - α 3) * x (e 3) + α 3 * x (e 4)) / α 1)
    (h3 : b (e 3) = ((α 2 - α 3) * x (e 3) + α 3 * x (e 4)) / α 2) (h4 : b (e 4) = x (e 4)) :
    IsGSPEquilibrium α ρ x b ∧ (∀ k, 1 ≤ k → k ≤ 4 → ρ b k = e k ∧
      gspPayment α ρ b (e k) = positionPay α 3 (fun j => x (e j)) k) :=
  problem_17_5_b_top hα hN hρ hx he hinj le_rfl h1 h2 h3 h4

/-- **Problem 17.5 b** (Krishna, p. 248): *all* pure equilibria of the GSP with three positions and
four bidders. Let `y_k` and `b_k` be the value and the bid of the bidder with the `k`-th highest
bid. Nonnegative bids are an equilibrium if and only if they satisfy the following inequalities. The
bidder in each position does not want one of the other positions, or none. -/
theorem problem_17_5_b_iff (hα : IsPositions α 3) (hN : Fintype.card ι = 4)
    {ρ : (ι → ℝ) → ℕ → ι} (hρ : IsRankingRule ρ) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {b : ι → ℝ}
    (hb : ∀ i, 0 ≤ b i) {y β : ℕ → ℝ} (hy : ∀ k, y k = x (ρ b k)) (hβ : ∀ k, β k = b (ρ b k)) :
    IsGSPEquilibrium α ρ x b ↔
      (0 ≤ α 1 * (y 1 - β 2) ∧ α 2 * (y 1 - β 3) ≤ α 1 * (y 1 - β 2) ∧
        α 3 * (y 1 - β 4) ≤ α 1 * (y 1 - β 2)) ∧
      (0 ≤ α 2 * (y 2 - β 3) ∧ α 1 * (y 2 - β 1) ≤ α 2 * (y 2 - β 3) ∧
        α 3 * (y 2 - β 4) ≤ α 2 * (y 2 - β 3)) ∧
      (0 ≤ α 3 * (y 3 - β 4) ∧ α 1 * (y 3 - β 1) ≤ α 3 * (y 3 - β 4) ∧
        α 2 * (y 3 - β 2) ≤ α 3 * (y 3 - β 4)) ∧
      (α 1 * (y 4 - β 1) ≤ 0 ∧ α 2 * (y 4 - β 2) ≤ 0 ∧ α 3 * (y 4 - β 3) ≤ 0) := by
  have h0 : α 4 = 0 := hα.zero 4 (by norm_num)
  rw [claim_17_gsp_nash_iff hα (by omega) hρ hx hb, hN]
  simp only [← hy, ← hβ]
  constructor
  · intro h
    have a1 := h 1 (by norm_num) (by norm_num)
    have a2 := h 2 (by norm_num) (by norm_num)
    have a3 := h 3 (by norm_num) (by norm_num)
    have a4 := h 4 (by norm_num) (by norm_num)
    have b1 := a4.2.2 1 (by norm_num) (by norm_num) (by norm_num)
    have b2 := a4.2.2 2 (by norm_num) (by norm_num) (by norm_num)
    have b3 := a4.2.2 3 (by norm_num) (by norm_num) (by norm_num)
    rw [h0, zero_mul] at b1 b2 b3
    exact ⟨⟨a1.1, a1.2.1 2 (by norm_num) (by norm_num), a1.2.1 3 (by norm_num) (by norm_num)⟩,
      ⟨a2.1, a2.2.2 1 (by norm_num) (by norm_num) (by norm_num),
        a2.2.1 3 (by norm_num) (by norm_num)⟩,
      ⟨a3.1, a3.2.2 1 (by norm_num) (by norm_num) (by norm_num),
        a3.2.2 2 (by norm_num) (by norm_num) (by norm_num)⟩, b1, b2, b3⟩
  · rintro ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩, d1, d2, d3⟩ k hk hk4
    interval_cases k
    · refine ⟨a1, fun m h1 h2 => ?_, fun m h1 h2 h3 => by omega⟩
      interval_cases m
      · exact a2
      · exact a3
    · refine ⟨b1, fun m h1 h2 => ?_, fun m h1 h2 h3 => ?_⟩
      · interval_cases m
        exact b3
      · interval_cases m
        exact b2
    · refine ⟨c1, fun m h1 h2 => by omega, fun m h1 h2 h3 => ?_⟩
      interval_cases m
      · exact c2
      · exact c3
    · rw [h0, zero_mul]
      refine ⟨le_rfl, fun m h1 h2 => by omega, fun m h1 h2 h3 => ?_⟩
      interval_cases m
      · exact d1
      · exact d2
      · exact d3

/-- **Problem 17.5 b** (Krishna, p. 248), inefficient equilibria: for all `α₁ > α₂ > α₃ > 0` and
`x¹ > x² > x³ > x⁴ ≥ 0` the GSP has an equilibrium in which bidder 2 gets the first position and
bidder 1 the second. For small `δ > 0` the bids are `x¹` for bidder 2, `x³ + 2 δ` for bidder 1,
`x³ + δ` for bidder 3 and `x³` for bidder 4. To get the first position bidder 1 would have to pay
his value. -/
theorem problem_17_5_b_inefficient (hα : IsPositions α 3) (hN : Fintype.card ι = 4)
    {ρ : (ι → ℝ) → ℕ → ι} (hρ : IsRankingRule ρ) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {e : ℕ → ι}
    (he : IsRanking x e) (hinj : Function.Injective x) :
    ∃ b : ι → ℝ, IsGSPEquilibrium α ρ x b ∧ ρ b 1 = e 2 ∧ ρ b 2 = e 1 ∧ ρ b 3 = e 3 ∧
      ρ b 4 = e 4 ∧ ¬ IsEfficient (fun i => posValue α 3 (x i)) (posAlloc 3 (ρ b)) := by
  have hstrict : ∀ j k, 1 ≤ j → j < k → k ≤ 4 → x (e k) < x (e j) :=
    fun j k hj hjk hk => lt_of_le_of_ne (he.anti j k hj hjk.le (by omega)) fun hc => by
      have := he.inj _ _ (by omega) (by omega) hj (by omega) (hinj hc)
      omega
  have x12 := hstrict 1 2 (by norm_num) (by norm_num) (by norm_num)
  have x23 := hstrict 2 3 (by norm_num) (by norm_num) (by norm_num)
  have x34 := hstrict 3 4 (by norm_num) (by norm_num) (by norm_num)
  have hx4 := hx (e 4)
  have α12 := hα.lt_succ (k := 1) (by norm_num) (by norm_num)
  have α23 := hα.lt_succ (k := 2) (by norm_num) (by norm_num)
  have α3 := hα.pos 3 (by norm_num) le_rfl
  norm_num at α12 α23
  have hα1 : 0 < α 1 := by linarith
  have hα2 : 0 < α 2 := by linarith
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ, 0 < δ ∧ 2 * α 1 * δ ≤ (α 1 - α 2) * (x (e 2) - x (e 3)) ∧
      α 2 * δ ≤ (α 2 - α 3) * (x (e 1) - x (e 3)) := by
    have p1 := mul_pos (sub_pos.2 α12) (sub_pos.2 x23)
    have p2 := mul_pos (sub_pos.2 α23) (sub_pos.2 (x23.trans x12))
    refine ⟨min ((α 1 - α 2) * (x (e 2) - x (e 3)) / (2 * α 1))
      ((α 2 - α 3) * (x (e 1) - x (e 3)) / α 2), lt_min (by positivity) (by positivity), ?_, ?_⟩
    · rw [mul_comm, ← le_div_iff₀ (by positivity)]
      exact min_le_left _ _
    · rw [mul_comm, ← le_div_iff₀ hα2]
      exact min_le_right _ _
  have hδ3 : 2 * δ < x (e 2) - x (e 3) := by
    have h1 := mul_pos hα2 (sub_pos.2 x23)
    exact lt_of_mul_lt_mul_left (a := α 1) (by linarith) hα1.le
  obtain ⟨b, hb⟩ := he.exists_bids fun r =>
    if r = 1 then x (e 3) + 2 * δ else if r = 2 then x (e 1) else if r = 3 then x (e 3) + δ
      else x (e 3)
  rw [hN] at hb
  have b1 := hb 1 (by norm_num) (by norm_num)
  have b2 := hb 2 (by norm_num) (by norm_num)
  have b3 := hb 3 (by norm_num) (by norm_num)
  have b4 := hb 4 (by norm_num) (by norm_num)
  norm_num at b1 b2 b3 b4
  let e' : ℕ → ι := fun r => e (if r = 1 then 2 else if r = 2 then 1 else r)
  have he' : IsRanking (fun _ : ι => (0 : ℝ)) e' := by
    refine ⟨fun j k hj hjN hk hkN h => ?_, fun _ _ _ _ _ => le_rfl⟩
    have := he.inj _ _ (by split_ifs <;> omega) (by split_ifs <;> omega)
      (by split_ifs <;> omega) (by split_ifs <;> omega) h
    split_ifs at this <;> omega
  obtain ⟨hrank, hbinj⟩ := isRanking_of_strict (b := b) he' fun r hr hrN => by
    rw [hN] at hrN
    interval_cases r <;> norm_num [e', b1, b2, b3, b4] <;> linarith
  have hr : ∀ k, 1 ≤ k → k ≤ 4 → ρ b k = e' k := fun k hk hkN =>
    (hρ b).unique hbinj hrank hk (by omega)
  have r1 : ρ b 1 = e 2 := by rw [hr 1 (by norm_num) (by norm_num)]; simp [e']
  have r2 : ρ b 2 = e 1 := by rw [hr 2 (by norm_num) (by norm_num)]; simp [e']
  have r3 : ρ b 3 = e 3 := by rw [hr 3 (by norm_num) (by norm_num)]; simp [e']
  have r4 : ρ b 4 = e 4 := by rw [hr 4 (by norm_num) (by norm_num)]; simp [e']
  have hb0 : ∀ i, 0 ≤ b i := fun i => by
    obtain ⟨r, h1, h2, rfl⟩ := he.exists_rank i
    rw [hN] at h2
    interval_cases r
    · rw [b1]; linarith
    · rw [b2]; linarith
    · rw [b3]; linarith
    · rw [b4]; linarith
  refine ⟨b, ?_, r1, r2, r3, r4, fun hE => ?_⟩
  · rw [problem_17_5_b_iff hα hN hρ hx hb0 (y := fun k => x (ρ b k)) (β := fun k => b (ρ b k))
      (fun _ => rfl) fun _ => rfl]
    simp only [r1, r2, r3, r4, b1, b2, b3, b4]
    have q1 := mul_pos hα2 hδ
    have q2 := mul_pos α3 hδ
    have q3 := mul_pos hα1 hδ
    have q4 := mul_pos α3 (sub_pos.2 (x23.trans x12))
    have q5 := mul_pos α3 (sub_pos.2 x23)
    have q6 := mul_pos hα2 (sub_pos.2 x23)
    have q7 := mul_pos (sub_pos.2 α23) (sub_pos.2 x23)
    have q8 := mul_pos hα1 (sub_pos.2 (x23.trans x12))
    have q9 := mul_pos α3 (sub_pos.2 x34)
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · exact mul_nonpos_of_nonneg_of_nonpos hα1.le (by linarith)
    · exact mul_nonpos_of_nonneg_of_nonpos hα2.le (by linarith)
    · exact mul_nonpos_of_nonneg_of_nonpos α3.le (by linarith)
  · have h1 := positions_unique hα hx hinj he (by omega) hE
    have h2 : (0 : Fin 3) ∈ (posAlloc 3 (ρ b)).1 (e 2) := by
      rw [posAlloc, mem_ofAssign]; exact r1
    rw [h1, posAlloc, mem_ofAssign] at h2
    have := he.inj 1 2 (by norm_num) (by omega) (by norm_num) (by omega) h2
    omega

/-- **Problem 17.5 b** (Krishna, p. 248): the equilibrium of the GSP is not unique. There are always
an equilibrium with the efficient and one with an inefficient allocation of the positions. -/
theorem problem_17_5_b_not_unique (hα : IsPositions α 3) (hN : Fintype.card ι = 4)
    {ρ : (ι → ℝ) → ℕ → ι} (hρ : IsRankingRule ρ) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hinj : Function.Injective x) :
    ∃ b b' : ι → ℝ, IsGSPEquilibrium α ρ x b ∧ IsGSPEquilibrium α ρ x b' ∧
      IsEfficient (fun i => posValue α 3 (x i)) (posAlloc 3 (ρ b)) ∧
      ¬ IsEfficient (fun i => posValue α 3 (x i)) (posAlloc 3 (ρ b')) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨e, he⟩ := exists_ranking x
  obtain ⟨b', h1, -, -, -, -, h2⟩ := problem_17_5_b_inefficient hα hN hρ hx he hinj
  obtain ⟨b, hb⟩ := he.exists_bids (vcgBid α 3 (fun j => x (e j)) (x (e 1)))
  obtain ⟨h3, h4⟩ := claim_17_gsp_vcg hα (by norm_num) (by omega) hρ hx he hinj le_rfl hb
  refine ⟨b, b', h3, h1, ?_, h2⟩
  have h5 : posAlloc 3 (ρ b) = posAlloc 3 e := by
    unfold posAlloc
    congr 1
    funext a
    exact (h4 (a + 1) (by omega) (by omega)).1
  rw [h5]
  exact positions_efficient hα hx he (by omega)

end Krishna.PackagesPositions

set_option linter.style.longLine false
#print axioms Krishna.PackagesPositions.netProfit
#print axioms Krishna.PackagesPositions.IsDemand
#print axioms Krishna.PackagesPositions.GrossSubstitutes
#print axioms Krishna.PackagesPositions.GrossSubstitutesAll
#print axioms Krishna.PackagesPositions.GrossSubstitutesAll.nonneg
#print axioms Krishna.PackagesPositions.exists_isDemand
#print axioms Krishna.PackagesPositions.netProfit_insert
#print axioms Krishna.PackagesPositions.netProfit_erase
#print axioms Krishna.PackagesPositions.IsDemand.mem_of_lt
#print axioms Krishna.PackagesPositions.IsDemand.notMem_of_lt
#print axioms Krishna.PackagesPositions.IsDemand.max_zero
#print axioms Krishna.PackagesPositions.isDemand_of_max_zero
#print axioms Krishna.PackagesPositions.grossSubstitutes_iff_all
#print axioms Krishna.PackagesPositions.HasExchange
#print axioms Krishna.PackagesPositions.grossSubstitutes_of_exchange
#print axioms Krishna.PackagesPositions.marginal_antitone
#print axioms Krishna.PackagesPositions.hasExchange_identical
#print axioms Krishna.PackagesPositions.grossSubstitutes_zero
#print axioms Krishna.PackagesPositions.grossSubstitutes_additive
#print axioms Krishna.PackagesPositions.exists_bound
#print axioms Krishna.PackagesPositions.problem_17_2_all
#print axioms Krishna.PackagesPositions.problem_17_2
#print axioms Krishna.PackagesPositions.claim_17_identical
#print axioms Krishna.PackagesPositions.threeGoods
#print axioms Krishna.PackagesPositions.claim_17_stronger
#print axioms Krishna.PackagesPositions.indirectUtility
#print axioms Krishna.PackagesPositions.netProfit_le
#print axioms Krishna.PackagesPositions.IsDemand.eq_indirect
#print axioms Krishna.PackagesPositions.indirectUtility_le
#print axioms Krishna.PackagesPositions.indirectUtility_nonneg
#print axioms Krishna.PackagesPositions.indirectUtility_anti
#print axioms Krishna.PackagesPositions.netProfit_update_of_notMem
#print axioms Krishna.PackagesPositions.netProfit_update_of_mem
#print axioms Krishna.PackagesPositions.indirectUtility_update_ge
#print axioms Krishna.PackagesPositions.indirectUtility_drop
#print axioms Krishna.PackagesPositions.indirectUtility_submodular
#print axioms Krishna.PackagesPositions.facedPrice
#print axioms Krishna.PackagesPositions.IsProcessState
#print axioms Krishna.PackagesPositions.IsProcessState.mk
#print axioms Krishna.PackagesPositions.IsProcessState.nonneg
#print axioms Krishna.PackagesPositions.IsProcessState.keep
#print axioms Krishna.PackagesPositions.processState_start
#print axioms Krishna.PackagesPositions.processState_step
#print axioms Krishna.PackagesPositions.exists_near_equilibrium
#print axioms Krishna.PackagesPositions.surplus
#print axioms Krishna.PackagesPositions.le_surplus
#print axioms Krishna.PackagesPositions.exists_surplus
#print axioms Krishna.PackagesPositions.surplus_le
#print axioms Krishna.PackagesPositions.surplus_empty
#print axioms Krishna.PackagesPositions.surplus_univ
#print axioms Krishna.PackagesPositions.surplus_erase
#print axioms Krishna.PackagesPositions.surplus_mono
#print axioms Krishna.PackagesPositions.surplus_singleton
#print axioms Krishna.PackagesPositions.vcgPayoff
#print axioms Krishna.PackagesPositions.equation_17_1
#print axioms Krishna.PackagesPositions.vcgPayoff_nonneg
#print axioms Krishna.PackagesPositions.sum_alloc
#print axioms Krishna.PackagesPositions.surplus_le_dual
#print axioms Krishna.PackagesPositions.exists_dual_price
#print axioms Krishna.PackagesPositions.isSubstitutes_of_pairs
#print axioms Krishna.PackagesPositions.lemma_17_1
#print axioms Krishna.PackagesPositions.lemma_17_1_lattice
#print axioms Krishna.PackagesPositions.vcgPayoff_le_marginal
#print axioms Krishna.PackagesPositions.identicalSurplus
#print axioms Krishna.PackagesPositions.exists_counts
#print axioms Krishna.PackagesPositions.identicalSurplus_eq
#print axioms Krishna.PackagesPositions.surplus_swap
#print axioms Krishna.PackagesPositions.problem_17_4
#print axioms Krishna.PackagesPositions.IsSellerRule
#print axioms Krishna.PackagesPositions.exists_sellerRule
#print axioms Krishna.PackagesPositions.minBid
#print axioms Krishna.PackagesPositions.IsProxyRun
#print axioms Krishna.PackagesPositions.IsProxyRun.mk
#print axioms Krishna.PackagesPositions.IsProxyRun.start
#print axioms Krishna.PackagesPositions.IsProxyRun.step
#print axioms Krishna.PackagesPositions.IsFinalRound
#print axioms Krishna.PackagesPositions.proxyPayoff
#print axioms Krishna.PackagesPositions.proxyBids
#print axioms Krishna.PackagesPositions.proxyBids_isRun
#print axioms Krishna.PackagesPositions.minBid_mem
#print axioms Krishna.PackagesPositions.IsProxyRun.le_succ
#print axioms Krishna.PackagesPositions.IsProxyRun.nonneg
#print axioms Krishna.PackagesPositions.IsProxyRun.le_value
#print axioms Krishna.PackagesPositions.IsProxyRun.empty
#print axioms Krishna.PackagesPositions.IsProxyRun.sum_succ
#print axioms Krishna.PackagesPositions.IsProxyRun.exists_finalRound
#print axioms Krishna.PackagesPositions.profitLevel
#print axioms Krishna.PackagesPositions.bid_ge
#print axioms Krishna.PackagesPositions.exists_profitLevel
#print axioms Krishna.PackagesPositions.best_ge
#print axioms Krishna.PackagesPositions.IsProxyRun.level_succ
#print axioms Krishna.PackagesPositions.IsProxyRun.bid_gap
#print axioms Krishna.PackagesPositions.claim_17_proxy_bids
#print axioms Krishna.PackagesPositions.IsProxyRun.final_profit
#print axioms Krishna.PackagesPositions.revenue_ge
#print axioms Krishna.PackagesPositions.equation_17_3
#print axioms Krishna.PackagesPositions.IsProxyRun.revenue_le
#print axioms Krishna.PackagesPositions.sum_erase_const
#print axioms Krishna.PackagesPositions.proxyPayoff_le
#print axioms Krishna.PackagesPositions.level_ge_of_loser
#print axioms Krishna.PackagesPositions.claim_17_provisional_winner
#print axioms Krishna.PackagesPositions.bid_profit_ge
#print axioms Krishna.PackagesPositions.proxyPayoff_ge
#print axioms Krishna.PackagesPositions.proxy_efficient
#print axioms Krishna.PackagesPositions.proposition_17_1
#print axioms Krishna.PackagesPositions.exists_welfare_gap
#print axioms Krishna.PackagesPositions.proposition_17_1_limit
#print axioms Krishna.PackagesPositions.proposition_17_1_unique
#print axioms Krishna.PackagesPositions.grossSubstitutes_twoGoods
#print axioms Krishna.PackagesPositions.exists_priorityRule
#print axioms Krishna.PackagesPositions.IntegerRound
#print axioms Krishna.PackagesPositions.isProxyRun_of_integer
#print axioms Krishna.PackagesPositions.smallValues
#print axioms Krishna.PackagesPositions.smallReport
#print axioms Krishna.PackagesPositions.smallValues_eq
#print axioms Krishna.PackagesPositions.smallValues_vcg
#print axioms Krishna.PackagesPositions.smallValues_ok
#print axioms Krishna.PackagesPositions.proposition_17_1_printed_false
#print axioms Krishna.PackagesPositions.claim_17_provisional_winner_printed_false
#print axioms Krishna.PackagesPositions.IsItemOutcome
#print axioms Krishna.PackagesPositions.exposureValues
#print axioms Krishna.PackagesPositions.problem_17_1
#print axioms Krishna.PackagesPositions.problem_17_1_packages
#print axioms Krishna.PackagesPositions.problem_17_1_endpoint
#print axioms Krishna.PackagesPositions.not_grossSubstitutes_used
#print axioms Krishna.PackagesPositions.usedValue_pos
#print axioms Krishna.PackagesPositions.usedValuesLiteral_mem
#print axioms Krishna.PackagesPositions.problem_17_3_a
#print axioms Krishna.PackagesPositions.IsRace
#print axioms Krishna.PackagesPositions.IsRace.mk
#print axioms Krishna.PackagesPositions.IsRace.start
#print axioms Krishna.PackagesPositions.IsRace.mono
#print axioms Krishna.PackagesPositions.IsRace.le_add
#print axioms Krishna.PackagesPositions.IsRace.rise
#print axioms Krishna.PackagesPositions.IsRace.conflict
#print axioms Krishna.PackagesPositions.IsRace.revenue
#print axioms Krishna.PackagesPositions.IsRace.invariant
#print axioms Krishna.PackagesPositions.IsRace.final_bid
#print axioms Krishna.PackagesPositions.used_conflict
#print axioms Krishna.PackagesPositions.used_revenue
#print axioms Krishna.PackagesPositions.lowReport
#print axioms Krishna.PackagesPositions.lowReport_wins
#print axioms Krishna.PackagesPositions.isRace_literal
#print axioms Krishna.PackagesPositions.truthful_payoff_literal
#print axioms Krishna.PackagesPositions.problem_17_3_b
#print axioms Krishna.PackagesPositions.proxyBids_useless
#print axioms Krishna.PackagesPositions.proxyBids_round
#print axioms Krishna.PackagesPositions.proxyBids_equal
#print axioms Krishna.PackagesPositions.isRace_monotone
#print axioms Krishna.PackagesPositions.problem_17_3_b_monotone
#print axioms Krishna.PackagesPositions.IsCore
#print axioms Krishna.PackagesPositions.IsCore.mk
#print axioms Krishna.PackagesPositions.IsCore.total
#print axioms Krishna.PackagesPositions.IsCore.bidders
#print axioms Krishna.PackagesPositions.IsCore.coalition
#print axioms Krishna.PackagesPositions.isCore_seller
#print axioms Krishna.PackagesPositions.claim_17_core_largest
#print axioms Krishna.PackagesPositions.vcgRevenue_eq_surplus
#print axioms Krishna.PackagesPositions.claim_17_core_seller
#print axioms Krishna.PackagesPositions.claim_17_core_seller_printed_false
#print axioms Krishna.PackagesPositions.sum_vcgPayoff_le
#print axioms Krishna.PackagesPositions.claim_17_core_vcg
#print axioms Krishna.PackagesPositions.proxy_near_core
#print axioms Krishna.PackagesPositions.IsPositions
#print axioms Krishna.PackagesPositions.IsPositions.mk
#print axioms Krishna.PackagesPositions.IsPositions.pos
#print axioms Krishna.PackagesPositions.IsPositions.anti
#print axioms Krishna.PackagesPositions.IsPositions.zero
#print axioms Krishna.PackagesPositions.isPositions_example
#print axioms Krishna.PackagesPositions.IsPositions.nonneg
#print axioms Krishna.PackagesPositions.IsPositions.lt_succ
#print axioms Krishna.PackagesPositions.IsPositions.le_of_le
#print axioms Krishna.PackagesPositions.menuPrice
#print axioms Krishna.PackagesPositions.menuPrice_of_lt
#print axioms Krishna.PackagesPositions.menuPrice_step
#print axioms Krishna.PackagesPositions.menuPrice_nonneg
#print axioms Krishna.PackagesPositions.menu_diff
#print axioms Krishna.PackagesPositions.menu_optimal
#print axioms Krishna.PackagesPositions.menu_strict
#print axioms Krishna.PackagesPositions.positionPay
#print axioms Krishna.PackagesPositions.positionPay_eq_menu
#print axioms Krishna.PackagesPositions.posValue
#print axioms Krishna.PackagesPositions.posValue_singleton
#print axioms Krishna.PackagesPositions.posValue_empty
#print axioms Krishna.PackagesPositions.posValue_zero
#print axioms Krishna.PackagesPositions.isPackageValue_pos
#print axioms Krishna.PackagesPositions.IsRanking
#print axioms Krishna.PackagesPositions.IsRanking.mk
#print axioms Krishna.PackagesPositions.IsRanking.inj
#print axioms Krishna.PackagesPositions.IsRanking.anti
#print axioms Krishna.PackagesPositions.IsRanking.image
#print axioms Krishna.PackagesPositions.IsRanking.exists_rank
#print axioms Krishna.PackagesPositions.IsRanking.sum_eq
#print axioms Krishna.PackagesPositions.exists_ranking
#print axioms Krishna.PackagesPositions.posAlloc
#print axioms Krishna.PackagesPositions.posAlloc_apply
#print axioms Krishna.PackagesPositions.positionPrices
#print axioms Krishna.PackagesPositions.netProfit_position
#print axioms Krishna.PackagesPositions.positionPay_nonneg
#print axioms Krishna.PackagesPositions.netProfit_le_rank
#print axioms Krishna.PackagesPositions.indirectUtility_rank
#print axioms Krishna.PackagesPositions.surplus_eq_of_support
#print axioms Krishna.PackagesPositions.positions_support
#print axioms Krishna.PackagesPositions.positions_efficient
#print axioms Krishna.PackagesPositions.surplus_without_rank
#print axioms Krishna.PackagesPositions.vcgPayoff_positions
#print axioms Krishna.PackagesPositions.vcgPay_positions
#print axioms Krishna.PackagesPositions.positions_unique
#print axioms Krishna.PackagesPositions.equation_17_4
#print axioms Krishna.PackagesPositions.claim_17_vcg_dominant
#print axioms Krishna.PackagesPositions.firstLeavers
#print axioms Krishna.PackagesPositions.IsTieRule
#print axioms Krishna.PackagesPositions.exists_tieRule
#print axioms Krishna.PackagesPositions.leaver
#print axioms Krishna.PackagesPositions.positionStep
#print axioms Krishna.PackagesPositions.positionStage
#print axioms Krishna.PackagesPositions.positionWinner
#print axioms Krishna.PackagesPositions.unitPrice
#print axioms Krishna.PackagesPositions.clockPayoff
#print axioms Krishna.PackagesPositions.clockPayment
#print axioms Krishna.PackagesPositions.leaver_spec
#print axioms Krishna.PackagesPositions.active_step
#print axioms Krishna.PackagesPositions.card_active
#print axioms Krishna.PackagesPositions.positionWinner_active
#print axioms Krishna.PackagesPositions.stage_pred
#print axioms Krishna.PackagesPositions.active_pred
#print axioms Krishna.PackagesPositions.unitPrice_pred
#print axioms Krishna.PackagesPositions.active_mono
#print axioms Krishna.PackagesPositions.positionWinner_inj
#print axioms Krishna.PackagesPositions.exists_position
#print axioms Krishna.PackagesPositions.clockPayoff_eq
#print axioms Krishna.PackagesPositions.positionBid
#print axioms Krishna.PackagesPositions.positionStrategy
#print axioms Krishna.PackagesPositions.equation_17_6_indifferent
#print axioms Krishna.PackagesPositions.positionBid_eq
#print axioms Krishna.PackagesPositions.positionBid_strictMono
#print axioms Krishna.PackagesPositions.positionBid_mem
#print axioms Krishna.PackagesPositions.positionBid_total
#print axioms Krishna.PackagesPositions.followers_state
#print axioms Krishna.PackagesPositions.IsRanking.lowest
#print axioms Krishna.PackagesPositions.rival_rank
#print axioms Krishna.PackagesPositions.deviation_payoff
#print axioms Krishna.PackagesPositions.proposition_17_2_equilibrium
#print axioms Krishna.PackagesPositions.clockAlloc
#print axioms Krishna.PackagesPositions.proposition_17_2_outcome
#print axioms Krishna.PackagesPositions.proposition_17_2
#print axioms Krishna.PackagesPositions.positionGame
#print axioms Krishna.PackagesPositions.proposition_17_2_noRegret
#print axioms Krishna.PackagesPositions.IsRanking.le_other
#print axioms Krishna.PackagesPositions.IsRanking.next_bid
#print axioms Krishna.PackagesPositions.IsRanking.unique
#print axioms Krishna.PackagesPositions.IsRanking.exists_bids
#print axioms Krishna.PackagesPositions.isRanking_of_strict
#print axioms Krishna.PackagesPositions.IsRankingRule
#print axioms Krishna.PackagesPositions.exists_rankingRule
#print axioms Krishna.PackagesPositions.gspPayoff
#print axioms Krishna.PackagesPositions.gspPayment
#print axioms Krishna.PackagesPositions.gspPayoff_eq
#print axioms Krishna.PackagesPositions.IsGSPEquilibrium
#print axioms Krishna.PackagesPositions.gspGame
#print axioms Krishna.PackagesPositions.isGSPEquilibrium_iff_isNash
#print axioms Krishna.PackagesPositions.claim_17_gsp_nash_iff
#print axioms Krishna.PackagesPositions.vcgBid
#print axioms Krishna.PackagesPositions.claim_17_gsp_vcg
#print axioms Krishna.PackagesPositions.problem_17_5_b_top
#print axioms Krishna.PackagesPositions.problem_17_5_a
#print axioms Krishna.PackagesPositions.problem_17_5_b_iff
#print axioms Krishna.PackagesPositions.problem_17_5_b_inefficient
#print axioms Krishna.PackagesPositions.problem_17_5_b_not_unique
