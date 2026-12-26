/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaPackagesPositions.GrossSubstitutes
import Mathlib.Order.ConditionallyCompleteLattice.Finset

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
