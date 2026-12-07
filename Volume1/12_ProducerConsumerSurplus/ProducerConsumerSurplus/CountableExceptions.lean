/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ProducerConsumerSurplus.Supply
import Mathlib.Topology.Bases

/-!
# Countably many multivalued prices

Kreps I, p. 293 and Proposition 12.10(b), p. 298. Intervals between two selections
at distinct prices are disjoint. Separability of the real line makes the family
countable. No continuity or single-valuedness premise is imposed on the correspondence.
-/

namespace Kreps.ProducerConsumerSurplus

open ClassicalDemand ConsumerChoice

/-- A real correspondence with separated values has only countably many nontrivial fibers. -/
theorem countable_nontrivial_fibers (S : ℝ → Set ℝ)
    (hsep : ∀ p q, p ≠ q → ∀ a ∈ S p, ∀ b ∈ S p, ∀ c ∈ S q, ∀ d ∈ S q,
      b ≤ c ∨ d ≤ a) : {p | ∃ a ∈ S p, ∃ b ∈ S p, a < b}.Countable := by
  classical
  let B := {p | ∃ a ∈ S p, ∃ b ∈ S p, a < b}
  choose a ha b hb hab using fun p : B => p.property
  have hd : Pairwise (fun p q : B => Disjoint (Set.Ioo (a p) (b p))
      (Set.Ioo (a q) (b q))) := by
    intro p q hpq
    apply Set.disjoint_left.mpr
    intro t ht ht'
    have hpq' : (p : ℝ) ≠ q := fun h => hpq (Subtype.ext h)
    rcases hsep p q hpq' (a p) (ha p) (b p) (hb p) (a q) (ha q) (b q) (hb q) with h | h
    · linarith [ht.2, ht'.1]
    · linarith [ht'.2, ht.1]
  exact (hd.countable_of_isOpen_disjoint (fun _ => isOpen_Ioo)
    (fun p => Set.nonempty_Ioo.mpr (hab p))).to_set

/-- Increasing correspondences have countably many prices admitting distinct selections. -/
theorem countable_increasing_fibers (S : ℝ → Set ℝ)
    (hm : ∀ p q, p < q → ∀ x ∈ S p, ∀ y ∈ S q, x ≤ y) :
    {p | ∃ a ∈ S p, ∃ b ∈ S p, a < b}.Countable := by
  apply countable_nontrivial_fibers
  intro p q hpq a ha b hb c hc d hd
  rcases lt_or_gt_of_ne hpq with h | h
  · exact Or.inl (hm p q h b hb c hc)
  · exact Or.inr (hm q p h d hd a ha)

/-- Decreasing correspondences have countably many prices admitting distinct selections. -/
theorem countable_decreasing_fibers (S : ℝ → Set ℝ)
    (hm : ∀ p q, p < q → ∀ x ∈ S p, ∀ y ∈ S q, y ≤ x) :
    {p | ∃ a ∈ S p, ∃ b ∈ S p, a < b}.Countable := by
  apply countable_nontrivial_fibers
  intro p q hpq a ha b hb c hc d hd
  rcases lt_or_gt_of_ne hpq with h | h
  · exact Or.inr (hm p q h a ha d hd)
  · exact Or.inl (hm q p h c hc b hb)

/-- The output supply correspondence of a firm, projected onto the varying-price good. -/
def OutputSupply {k : ℕ} (Y : Set (Fin k → ℝ)) (p : Fin k → ℝ) (i : Fin k)
    (t : ℝ) : Set ℝ := (fun z => z i) '' ProfitSupply Y (PriceLine p i t)

/-- A firm's output supply is multivalued at at most countably many prices (p. 293). -/
theorem supply_countable_exceptions {k : ℕ} (Y : Set (Fin k → ℝ)) (p : Fin k → ℝ)
    (i : Fin k) : {t | ∃ a ∈ OutputSupply Y p i t,
      ∃ b ∈ OutputSupply Y p i t, a < b}.Countable := by
  apply countable_increasing_fibers
  rintro a b hab _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact proposition_12_2_firm p i hab hx hy

/-- Hicksian demand for the varying-price good, with the target utility fixed. -/
def HicksianGood {k : ℕ} (u : (Fin k → ℝ) → ℝ) (p : Fin k → ℝ) (i : Fin k)
    (v t : ℝ) : Set ℝ := (fun x => x i) '' hicksianDemand u (PriceLine p i t) v

/-- **Proposition 12.10(b):** at most countably many prices have multiple Hicksian quantities. -/
theorem proposition_12_10b {k : ℕ} (u : (Fin k → ℝ) → ℝ) (p : Fin k → ℝ)
    (i : Fin k) (v : ℝ) :
    {t | ∃ a ∈ HicksianGood u p i v t, ∃ b ∈ HicksianGood u p i v t, a < b}.Countable := by
  apply countable_decreasing_fibers
  rintro a b hab _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact proposition_12_10a u p i v hab hx hy

/-- **Proposition 12.10(b), including attainment:** under the primitive consumer assumptions,
the projected Hicksian correspondence is a singleton outside a countable set of positive prices.
Only continuity is needed here; local insatiability is unnecessary for this conclusion. -/
theorem proposition_12_10b_singleton {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    (i : Fin k) (v : ℝ) (hv : ∃ x ∈ nonnegOrthant k, v ≤ u x) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ t, 0 < t → t ∉ E →
      ∃ q, HicksianGood u p i v t = {q} := by
  refine ⟨{t | ∃ a ∈ HicksianGood u p i v t, ∃ b ∈ HicksianGood u p i v t, a < b},
    proposition_12_10b u p i v, ?_⟩
  intro t ht hE
  have hp' : StrictlyPositive (PriceLine p i t) := by
    intro j
    by_cases hj : j = i
    · simpa [PriceLine, hj] using ht
    · simpa [PriceLine, hj] using hp j
  obtain ⟨x, hx⟩ := exercise_3_E_3 hu hp' hv
  have hx' : x i ∈ HicksianGood u p i v t := ⟨x, hx, rfl⟩
  refine ⟨x i, ?_⟩
  ext q
  constructor
  · intro hq
    apply Set.mem_singleton_iff.mpr
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hE ⟨q, hq, x i, hx', hlt⟩
    · exact hE ⟨x i, hx', q, hq, hgt⟩
  · rintro rfl
    exact hx'

end Kreps.ProducerConsumerSurplus
