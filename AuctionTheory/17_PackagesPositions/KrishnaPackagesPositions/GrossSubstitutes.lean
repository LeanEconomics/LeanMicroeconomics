/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaNonidenticalObjects.Substitutes
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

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
