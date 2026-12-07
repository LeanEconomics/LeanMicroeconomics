/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.SuccessorRank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Independent one-period dividend patterns

Kreps I, Problem 16.7, p. 433. There are as many securities trading at a node as
immediate successors, their next-period dividend vectors are linearly independent,
and they pay nowhere else. These primitive assumptions give a dividend basis.
Actual buy-and-hold portfolios then generate each edge claim; positive state prices
determine its negative initial cost, and chaining the claims proves completeness.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {N S : Type*}

/-- The securities traded at a specified contingency. -/
abbrev TradedSecurity (A : Securities N S) (n : N) := {s : S // A.trades n s}

variable [Fintype N] [Fintype S]

open Classical in
/-- Independent, correctly numerous local dividend vectors replicate any immediate-successor unit
claim by a legitimate portfolio; its negative purchase cost follows from positive state prices. -/
theorem local_dividend_unit_claim (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) {π : N → ℝ}
    (hπ : π ∈ PricingVectors (transferSpace A)) (n : N)
    (hs : ∀ s, A.trades n s → ∀ m, A.dividend m s ≠ 0 → T.predecessor m = some n)
    (hc : Fintype.card (TradedSecurity A n) = Fintype.card (ImmediateSuccessor T n))
    (hi : LinearIndependent ℝ (fun s : TradedSecurity A n =>
      fun m : ImmediateSuccessor T n => A.dividend m.val s.val))
    (j : ImmediateSuccessor T n) :
    ∃ a : ℝ, a < 0 ∧ Pi.single n a + Pi.single j.val 1 ∈ transferSpace A := by
  classical
  let b := basisOfLinearIndependentOfCardEqFinrank'
    (fun s : TradedSecurity A n => fun m : ImmediateSuccessor T n => A.dividend m.val s.val)
    hi (by simpa using hc)
  have hcoe : ∀ s : TradedSecurity A n,
      b s = (fun m : ImmediateSuccessor T n => A.dividend m.val s.val) := by
    intro s
    exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ hi (by simpa using hc)) s
  let c : TradedSecurity A n → ℝ := fun s => b.repr (Pi.single j 1) s
  have hrep : ∀ i : ImmediateSuccessor T n,
      (∑ s : TradedSecurity A n, c s * A.dividend i.val s.val) =
        (Pi.single j 1 : ImmediateSuccessor T n → ℝ) i := by
    intro i
    have h := congrFun (b.sum_repr (Pi.single j 1)) i
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcoe] using h
  let ξ : N → ℝ := ∑ s : TradedSecurity A n,
    c s • transfer A (buyAndHold T n s.val)
  let a := -(∑ s : TradedSecurity A n, c s * A.price n s.val)
  have hξ : ξ ∈ transferSpace A := by
    apply Submodule.sum_mem
    intro s _
    apply Submodule.smul_mem
    exact (mem_transferSpace _ _).mpr ⟨buyAndHold T n s.val,
      buyAndHold_legitimate T A ht s.property, rfl⟩
  have hjn : j.val ≠ n := by
    intro he
    have h := T.earlier j.val n j.property
    rw [he] at h
    exact lt_irrefl _ h
  have hξeq : ξ = Pi.single n a + Pi.single j.val 1 := by
    funext m
    by_cases hm : m = n
    · subst m
      simp [ξ, a, Finset.sum_apply, buyAndHold_transfer T A ht, StrictDescendant,
        Ne.symm hjn, Finset.sum_neg_distrib]
    · by_cases hp : T.predecessor m = some n
      · let i : ImmediateSuccessor T n := ⟨m, hp⟩
        have hd : StrictDescendant T n m :=
          (strictDescendant_step T hp n).mpr (self_mem_ancestry T n)
        simpa [ξ, Finset.sum_apply, buyAndHold_transfer T A ht, hm, hd,
          Pi.single_apply, Subtype.ext_iff, i] using hrep i
      · have hz : ∀ s : TradedSecurity A n, A.dividend m s.val = 0 := by
          intro s
          by_contra he
          exact hp (hs s.val s.property m he)
        have hmj : m ≠ j.val := by
          intro he
          exact hp (he ▸ j.property)
        simp [ξ, Finset.sum_apply, buyAndHold_transfer T A ht, hm, hmj, hz]
  have hvalue := hπ.2 ξ hξ
  rw [hξeq, dotProduct_add, dotProduct_single, dotProduct_single] at hvalue
  refine ⟨a, ?_, hξeq ▸ hξ⟩
  nlinarith [hπ.1 n, hπ.1 j.val]

open Classical in
/-- **Problem 16.7:** local linear independence, the exact number of dividend patterns,
and immediate-successor payout support give complete markets at every viable price system. -/
theorem problem_16_7 (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) (hv : Viable A)
    (hs : ∀ n s, A.trades n s → ∀ m, A.dividend m s ≠ 0 → T.predecessor m = some n)
    (hc : ∀ n, (∃ m, T.predecessor m = some n) →
      Fintype.card (TradedSecurity A n) = Fintype.card (ImmediateSuccessor T n))
    (hi : ∀ n, (∃ m, T.predecessor m = some n) →
      LinearIndependent ℝ (fun s : TradedSecurity A n =>
        fun m : ImmediateSuccessor T n => A.dividend m.val s.val)) :
    Module.finrank ℝ (transferSpace A) = Fintype.card N - 1 := by
  classical
  obtain ⟨π, hπ⟩ := pricing_exists_of_noArbitrage _ (noArbitrage_of_viable hv)
  apply (lemma_16_10 hv T.root).mpr
  apply root_claims_of_edge_claims T
  intro m n hm
  exact local_dividend_unit_claim T A ht hπ n (hs n) (hc n ⟨m, hm⟩)
    (hi n ⟨m, hm⟩) ⟨m, hm⟩

end Kreps.TimeAndUncertainty
