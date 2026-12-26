/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisLattices.FixedPoints
import Mathlib.Order.WellFounded
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Order

/-!
# Davis's converse of Tarski's fixed-point theorem

Topkis, *Supermodularity and Complementarity*, p. 39, quotes Davis (1955): if every increasing
function from a lattice into itself has a fixed point, then the lattice is complete. The book gives
no proof. This module proves it (`claim_2_5_davis`), and with Corollary 2.5.1 the equivalence
`claim_2_5_davis_iff`.

Outline. If some set `A` has no supremum, Zorn's lemma gives a chain `C` of lower bounds of the
upper bounds of `A`, and then a chain `D` of upper bounds of `C`, such that no element lies between
`C` and `D`. After `C` is replaced by a well-ordered cofinal part and `D` by a dually well-ordered
coinitial part, the function that moves an element below all of `D` to the first element of `C` not
below it, and every other element to the first element of `D` not above it, is increasing and has no
fixed point.
-/

namespace Topkis.Lattices

/-- A chain has a well-ordered cofinal part: a subset `W` such that every property that holds
somewhere on `W` holds at a least place of `W`, and each element of the chain is below some element
of `W`. -/
theorem davis_wellOrdered_cofinal {α : Type*} [PartialOrder α] {C : Set α}
    (hC : IsChain (· ≤ ·) C) :
    ∃ W ⊆ C, (∀ c ∈ C, ∃ w ∈ W, c ≤ w) ∧
      ∀ P : α → Prop, (∃ w ∈ W, P w) → ∃ w ∈ W, P w ∧ ∀ v ∈ W, P v → w ≤ v := by
  have hwf : WellFounded (WellOrderingRel : α → α → Prop) :=
    WellOrderingRel.isWellOrder.wf
  refine ⟨{a | a ∈ C ∧ ∀ b ∈ C, WellOrderingRel b a → b ≤ a}, fun a ha => ha.1, ?_, ?_⟩
  · intro c hc
    obtain ⟨w, ⟨hwC, hcw⟩, hmin⟩ := hwf.has_min {b | b ∈ C ∧ c ≤ b} ⟨c, hc, le_rfl⟩
    refine ⟨w, ⟨hwC, fun b hb hbw => ?_⟩, hcw⟩
    rcases hC.total hb hc with h | h
    · exact h.trans hcw
    · exact absurd hbw (hmin b ⟨hb, h⟩)
  · rintro P ⟨w₀, hw₀, hP₀⟩
    obtain ⟨w, ⟨hw, hPw⟩, hmin⟩ := hwf.has_min
      {a | (a ∈ C ∧ ∀ b ∈ C, WellOrderingRel b a → b ≤ a) ∧ P a} ⟨w₀, hw₀, hP₀⟩
    refine ⟨w, hw, hPw, fun v hv hPv => ?_⟩
    rcases trichotomous_of (WellOrderingRel : α → α → Prop) w v with h | h | h
    · exact hv.2 w hw.1 h
    · exact h.le
    · exact absurd h (hmin v ⟨hv, hPv⟩)

/-- If every increasing function from a lattice into itself has a fixed point, then every set, also
the empty one, has a supremum. -/
theorem davis_exists_isLUB {α : Type*} [Lattice α]
    (h : ∀ f : α → α, Monotone f → ∃ x, f x = x) (A : Set α) : ∃ s, IsLUB A s := by
  by_contra hA
  -- a chain without an upper bound among the lower bounds of the upper bounds of `A`
  have step1 : ∃ C ⊆ lowerBounds (upperBounds A), IsChain (· ≤ ·) C ∧
      ¬ ∃ u ∈ lowerBounds (upperBounds A), ∀ z ∈ C, z ≤ u := by
    by_contra hcon
    obtain ⟨m, hm⟩ := zorn_le₀ (lowerBounds (upperBounds A)) fun C hC hch => by
      by_contra hu
      exact hcon ⟨C, hC, hch, hu⟩
    refine hA ⟨m, fun a ha => ?_, fun u hu => hm.prop hu⟩
    have hma : m ⊔ a ∈ lowerBounds (upperBounds A) := fun u hu => sup_le (hm.prop hu) (hu ha)
    exact le_trans le_sup_right (hm.le_of_ge hma le_sup_left)
  obtain ⟨C, hCP, hC, hCu⟩ := step1
  -- a chain of upper bounds of `C` without a lower bound among the upper bounds of `C`
  obtain ⟨U, hU⟩ : ∃ U : Set α, U = upperBounds C := ⟨_, rfl⟩
  have hUmem : ∀ u, u ∈ U ↔ ∀ c ∈ C, c ≤ u := fun u => by rw [hU]; exact Iff.rfl
  have step2 : ∃ D ⊆ U, IsChain (· ≤ ·) D ∧ ¬ ∃ l ∈ U, ∀ z ∈ D, l ≤ z := by
    by_contra hcon
    obtain ⟨m, hm⟩ := zorn_le₀ (α := αᵒᵈ) U fun D hD hch => by
      by_contra hu
      exact hcon ⟨D, hD, hch.symm, hu⟩
    have hmU : OrderDual.ofDual m ∈ U := hm.prop
    have hleast : ∀ u ∈ U, OrderDual.ofDual m ≤ u := fun u hu => by
      have hmu : OrderDual.ofDual m ⊓ u ∈ U :=
        (hUmem _).2 fun c hc => le_inf ((hUmem _).1 hmU c hc) ((hUmem _).1 hu c hc)
      exact le_trans (hm.le_of_ge (y := OrderDual.toDual (OrderDual.ofDual m ⊓ u)) hmu
        (show OrderDual.ofDual m ⊓ u ≤ OrderDual.ofDual m from inf_le_left)) inf_le_right
    exact hCu ⟨OrderDual.ofDual m, fun v hv => hleast v ((hUmem _).2 fun c hc => hCP hc hv),
      (hUmem _).1 hmU⟩
  obtain ⟨D, hDC, hD, hDl⟩ := step2
  obtain ⟨W, hWC, hWcof, hWmin⟩ := davis_wellOrdered_cofinal hC
  obtain ⟨V, hVD, hVcof, hVmin⟩ : ∃ V : Set α, V ⊆ D ∧ (∀ d ∈ D, ∃ v ∈ V, v ≤ d) ∧
      ∀ P : α → Prop, (∃ v ∈ V, P v) → ∃ v ∈ V, P v ∧ ∀ u ∈ V, P u → u ≤ v :=
    davis_wellOrdered_cofinal (α := αᵒᵈ) (C := D) hD.symm
  have hgap : ∀ x : α, (∀ v ∈ V, x ≤ v) → ∃ w ∈ W, ¬ w ≤ x := by
    intro x hx
    by_contra hcon
    refine hDl ⟨x, (hUmem x).2 fun c hc => ?_, fun d hd => ?_⟩
    · obtain ⟨w, hw, hcw⟩ := hWcof c hc
      by_contra hcx
      exact hcon ⟨w, hw, fun hwx => hcx (hcw.trans hwx)⟩
    · obtain ⟨v, hv, hdv⟩ := hVcof d hd
      exact le_trans (hx v hv) hdv
  have key : ∀ x : α, ∃ y : α,
      ((∀ v ∈ V, x ≤ v) ∧ y ∈ W ∧ ¬ y ≤ x ∧ ∀ w ∈ W, ¬ w ≤ x → y ≤ w) ∨
        ((¬ ∀ v ∈ V, x ≤ v) ∧ y ∈ V ∧ ¬ x ≤ y ∧ ∀ v ∈ V, ¬ x ≤ v → v ≤ y) := by
    intro x
    by_cases hx : ∀ v ∈ V, x ≤ v
    · obtain ⟨w, hw, hwx, hmin⟩ := hWmin (fun w => ¬ w ≤ x) (hgap x hx)
      exact ⟨w, Or.inl ⟨hx, hw, hwx, hmin⟩⟩
    · have hex : ∃ v ∈ V, ¬ x ≤ v := by
        by_contra hcon
        exact hx fun v hv => by_contra fun hxv => hcon ⟨v, hv, hxv⟩
      obtain ⟨v, hv, hvx, hmin⟩ := hVmin (fun v => ¬ x ≤ v) hex
      exact ⟨v, Or.inr ⟨hx, hv, hvx, hmin⟩⟩
  choose f hf using key
  obtain ⟨x, hx⟩ := h f fun x y hxy => by
    rcases hf x with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
      rcases hf y with ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4⟩
    · exact h4 _ k2 fun hle => k3 (hle.trans hxy)
    · exact (hUmem _).1 (hDC (hVD k2)) _ (hWC h2)
    · exact absurd (fun v hv => hxy.trans (k1 v hv)) h1
    · exact k4 _ h2 fun hle => h3 (hxy.trans hle)
  rcases hf x with ⟨-, -, h3, -⟩ | ⟨-, -, h3, -⟩
  · exact h3 hx.le
  · exact h3 hx.ge

/-- **Davis (1955)**, quoted on p. 39 of Topkis (1998): if every increasing function from a lattice
into itself has a fixed point, then the lattice is complete. (The hypothesis also makes the lattice
nonempty.) -/
theorem claim_2_5_davis {α : Type*} [Lattice α]
    (h : ∀ f : α → α, Monotone f → ∃ x, f x = x) : IsSubcomplete (Set.univ : Set α) := by
  refine ⟨isSublattice_univ, fun A _ _ => ?_, fun A _ _ => ?_⟩
  · obtain ⟨s, hs⟩ := davis_exists_isLUB h A
    exact ⟨s, trivial, hs⟩
  · obtain ⟨s, hs⟩ := davis_exists_isLUB h (lowerBounds A)
    exact ⟨s, trivial, isLUB_lowerBounds.1 hs⟩

/-- **Tarski and Davis** (Topkis, p. 39): a nonempty lattice is complete if and only if every
increasing function from the lattice into itself has a fixed point. -/
theorem claim_2_5_davis_iff {α : Type*} [Lattice α] [Nonempty α] :
    IsSubcomplete (Set.univ : Set α) ↔ ∀ f : α → α, Monotone f → ∃ x, f x = x := by
  refine ⟨fun h f hf => ?_, claim_2_5_davis⟩
  obtain ⟨x, -, hx⟩ := (corollary_2_5_1_b_on h Set.univ_nonempty (hf.monotoneOn _)
    (Set.mapsTo_univ f _)).1
  exact ⟨x, hx⟩

end Topkis.Lattices
