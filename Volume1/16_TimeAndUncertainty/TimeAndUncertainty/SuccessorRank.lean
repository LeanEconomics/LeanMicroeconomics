/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.SubtreeCashFlows
import TimeAndUncertainty.EquilibriumConsequences
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# The lower bound on nondefunct securities

Kreps I, Proposition 16.13, pp. 414–416. Completeness supplies root-financed claims
for each immediate successor. The subtree cash-flow identity derives their liquidation
values from inherited portfolios. Defunct securities have zero successor payoff,
so the successor payoff map restricted to nondefunct securities must be surjective.
The dimension bound then gives the source's necessary number of securities.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {N S : Type*}

/-- The immediate successor contingencies of a node. -/
abbrev ImmediateSuccessor (T : EventTree N) (n : N) := {m : N // T.predecessor m = some n}

/-- A nondefunct security has a nonzero dividend at some strict future contingency. -/
def Nondefunct (T : EventTree N) (A : Securities N S) (n : N) (s : S) : Prop :=
  ∃ m, StrictDescendant T n m ∧ A.dividend m s ≠ 0

/-- The finite security index remaining after the defunct securities are removed. -/
abbrev LiveSecurity (T : EventTree N) (A : Securities N S) (n : N) :=
  {s : S // Nondefunct T A n s}

/-- A successor of a strict successor is a strict successor of the original node. -/
theorem strictDescendant_trans (T : EventTree N) {a b c : N}
    (hab : StrictDescendant T a b) (hbc : StrictDescendant T b c) :
    StrictDescendant T a c := by
  refine ⟨ancestry_trans T hab.1 hbc.1, ?_⟩
  intro he
  have h := (strictDescendant_date_lt T hab).trans (strictDescendant_date_lt T hbc)
  rw [he] at h
  exact lt_irrefl _ h

variable [Fintype N] [Fintype S]

omit [Fintype S] in
/-- Defunct securities have neither a dividend nor continuation value at an immediate successor. -/
theorem defunct_successor_payoff_zero (T : EventTree N) (A : Securities N S) (π : N → ℝ)
    {n : N} {s : S} (hs : ¬ Nondefunct T A n s) (m : ImmediateSuccessor T n) :
    presentValuePrice T A π m.val s + A.dividend m.val s = 0 := by
  classical
  have hz : ∀ k, StrictDescendant T n k → A.dividend k s = 0 := by
    intro k hk
    by_contra he
    exact hs ⟨k, hk, he⟩
  have hnm : StrictDescendant T n m.val :=
    (strictDescendant_step T m.property n).mpr (self_mem_ancestry T n)
  have hv : futureDividendValue T A π m.val s = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : StrictDescendant T m.val k
    · simp [hk, hz k (strictDescendant_trans T hnm hk)]
    · simp [hk]
  simp [presentValuePrice, hv, hz m.val hnm]

open Classical in
/-- Sum the inherited portfolio's successor payoffs using only nondefunct securities. -/
theorem live_successor_payoff_sum (T : EventTree N) (A : Securities N S) (π : N → ℝ)
    (n : N) (v : S → ℝ) (m : ImmediateSuccessor T n) :
    (∑ s, v s * (presentValuePrice T A π m.val s + A.dividend m.val s)) =
      ∑ s : LiveSecurity T A n,
        v s.val * (presentValuePrice T A π m.val s.val + A.dividend m.val s.val) := by
  classical
  apply Finset.sum_congr_set {s | Nondefunct T A n s}
  · intro s hs
    rfl
  · intro s hs
    rw [defunct_successor_payoff_zero T A π hs m, mul_zero]

/-- State-price-weighted immediate-successor payoff of an inherited nondefunct portfolio. -/
noncomputable def successorPayoff (T : EventTree N) (A : Securities N S) (π : N → ℝ)
    (n : N) : (LiveSecurity T A n → ℝ) →ₗ[ℝ] (ImmediateSuccessor T n → ℝ) := by
  classical
  exact
    { toFun := fun v m => π m.val * ∑ s : LiveSecurity T A n,
        v s * (presentValuePrice T A π m.val s.val + A.dividend m.val s.val)
      map_add' := by
        intro v w
        funext m
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
        ring
      map_smul' := by
        intro a v
        funext m
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_assoc, ← Finset.mul_sum]
        ring }

/-- Completeness forces the local payoff map to reach every successor contingent value. -/
theorem successorPayoff_surjective (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) {π : N → ℝ}
    (hπ : π ∈ PricingVectors (transferSpace A))
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1) (n : N) :
    Function.Surjective (successorPayoff T A π n) := by
  classical
  let : Nonempty N := ⟨T.root⟩
  have hv : Viable A := viable_of_pricing hπ
  let L := successorPayoff T A π n
  have hunit : ∀ j : ImmediateSuccessor T n, ∃ v, L v = Pi.single j 1 := by
    intro j
    have hj : j.val ≠ T.root := by
      intro he
      have hp := j.property
      rw [he, T.root_predecessor] at hp
      cases hp
    obtain ⟨a, _, hm⟩ := (lemma_16_10 hv T.root).mp hd j.val hj
    obtain ⟨y, hy, he⟩ := (mem_transferSpace _ _).mp hm
    let v : LiveSecurity T A n → ℝ := fun s => y n s.val
    have hL : L v = Pi.single j (π j.val) := by
      funext i
      have hz := subtree_value_eq_inherited T A ht hπ.1 y i.val
      rw [tradingExtension_transfer T A ht hπ hy, he,
        subtreeValue_root_claim T π a i.property j.property] at hz
      have hpay : π i.val * inheritedValue (tradingExtension T A π) y i.val = L v i := by
        change π i.val * (∑ s, (A.predecessor i.val).elim 0 (fun m => y m s) *
          (presentValuePrice T A π i.val s + A.dividend i.val s)) = _
        rw [ht, i.property]
        simp only [Option.elim_some]
        rw [live_successor_payoff_sum T A π n (y n) i]
        rfl
      rw [hpay] at hz
      simpa only [Pi.single_apply, Subtype.ext_iff] using hz.symm
    refine ⟨(π j.val)⁻¹ • v, ?_⟩
    rw [map_smul, hL]
    funext i
    by_cases hi : i = j <;> simp [hi, (hπ.1 j.val).ne']
  choose v hv using hunit
  intro z
  refine ⟨∑ j, z j • v j, ?_⟩
  change L (∑ j, z j • v j) = z
  rw [map_sum]
  simp_rw [map_smul, hv]
  funext i
  simp [Finset.sum_apply, Pi.single_apply]

open Classical in
/-- Every viable complete market has at least as many nondefunct securities as
immediate successors, even without imposing nonnegativity on the dividend streams. -/
theorem nondefunct_security_bound (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) (hv : Viable A)
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1) (n : N) :
    Fintype.card (ImmediateSuccessor T n) ≤ Fintype.card (LiveSecurity T A n) := by
  obtain ⟨π, hπ⟩ := pricing_exists_of_noArbitrage _ (noArbitrage_of_viable hv)
  have h := LinearMap.finrank_le_finrank_of_surjective
    (successorPayoff_surjective T A ht hπ hd n)
  simpa using h

omit [Fintype N] [Fintype S] in
/-- Under Assumption 16.5 a nonzero future dividend is exactly a strictly positive one. -/
theorem nondefunct_iff_positive (T : EventTree N) (A : Securities N S)
    (hd : ∀ n s, 0 ≤ A.dividend n s) (n : N) (s : S) :
    Nondefunct T A n s ↔ ∃ m, StrictDescendant T n m ∧ 0 < A.dividend m s := by
  constructor
  · rintro ⟨m, hm, hs⟩
    exact ⟨m, hm, lt_of_le_of_ne (hd m s) (Ne.symm hs)⟩
  · rintro ⟨m, hm, hs⟩
    exact ⟨m, hm, hs.ne'⟩

open Classical in
/-- **Proposition 16.13, literal statement:** a viable complete market has at least
as many securities with a strictly positive future dividend as immediate successors. -/
theorem proposition_16_13 (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) (hdiv : ∀ n s, 0 ≤ A.dividend n s)
    (hv : Viable A) (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1) (n : N) :
    Fintype.card (ImmediateSuccessor T n) ≤
      Fintype.card {s : S // ∃ m, StrictDescendant T n m ∧ 0 < A.dividend m s} := by
  have hc : Fintype.card (LiveSecurity T A n) =
      Fintype.card {s : S // ∃ m, StrictDescendant T n m ∧ 0 < A.dividend m s} :=
    Fintype.card_congr (Equiv.subtypeEquivRight (nondefunct_iff_positive T A hdiv n))
  rw [← hc]
  exact nondefunct_security_bound T A ht hv hd n

end Kreps.TimeAndUncertainty
