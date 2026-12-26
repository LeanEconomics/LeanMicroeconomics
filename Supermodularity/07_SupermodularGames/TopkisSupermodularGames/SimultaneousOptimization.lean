/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisSupermodularGames.AlgorithmChains
import TopkisSupermodularGames.AlgorithmTools

/-!
# Simultaneous optimization: Algorithm 4.3.2 and Theorems 4.3.3 and 4.3.4

Topkis, *Supermodularity and Complementarity*, pp. 190-195.

* `leastIteration S Y`: start at the least element of `S`, then take the least element of `Y x` in
  each step. This is Algorithm 4.3.2 if `Y` is the best joint response correspondence.
* `theorem_4_3_3_a`, ..., `theorem_4_3_3_d` and `theorem_4_3_4` for supermodular games with finitely
  many players; `_feasible` has the condition at feasible points of `FeasibleConditions`.
* `theorem_4_3_3_quasi`, `theorem_4_3_4_quasi`: quasisupermodular games with an arbitrary set of
  players and `S = ×ᵢ Sᵢ` (p. 195). The best joint responses are then the product of the sets of
  best responses.
* Names with `_greatest`: the algorithm that starts at the greatest element of `S` (p. 195).
* `claim_4_3_3_any_optimal`: any best joint responses for which the sequence increases (p. 195).
-/

namespace Topkis.SupermodularGames

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

/-! ### The iteration of a correspondence -/

/-- Start at the least element of `S`, and go from `x` to the least element of `Y x`. The value is
`none` once such an element does not exist. -/
noncomputable def leastIteration {α : Type*} [LE α] (S : Set α) (Y : α → Set α) : ℕ → Option α
  | 0 => leastOf S
  | k + 1 => (leastIteration S Y k).bind fun x => leastOf (Y x)

/-- The steps of `leastIteration`. -/
theorem leastIteration_iff {α : Type*} [PartialOrder α] {S : Set α} {Y : α → Set α} {x : ℕ → α} :
    (∀ k, leastIteration S Y k = some (x k)) ↔
      IsLeast S (x 0) ∧ ∀ k, IsLeast (Y (x k)) (x (k + 1)) := by
  constructor
  · intro h
    refine ⟨leastOf_eq_some.1 (h 0), fun k => leastOf_eq_some.1 ?_⟩
    have h1 := h (k + 1)
    rwa [leastIteration, h k, Option.bind_some] at h1
  · rintro ⟨h0, hs⟩ k
    induction k with
    | zero => exact leastOf_eq_some.2 h0
    | succ k ih => rw [leastIteration, ih, Option.bind_some, leastOf_eq_some.2 (hs k)]

/-- The iteration does not stop if the least elements exist. -/
theorem leastIteration_exists {α : Type*} [PartialOrder α] {S : Set α} {Y : α → Set α}
    (h0 : ∃ a, IsLeast S a) (hY : ∀ x ∈ S, Y x ⊆ S) (hl : ∀ x ∈ S, ∃ a, IsLeast (Y x) a) :
    ∃ x : ℕ → α, ∀ k, leastIteration S Y k = some (x k) := by
  have key : ∀ k, ∃ y ∈ S, leastIteration S Y k = some y := by
    intro k
    induction k with
    | zero =>
      obtain ⟨a, ha⟩ := h0
      exact ⟨a, ha.1, leastOf_eq_some.2 ha⟩
    | succ k ih =>
      obtain ⟨y, hy, h⟩ := ih
      obtain ⟨a, ha⟩ := hl y hy
      exact ⟨a, hY y hy ha.1, by rw [leastIteration, h, Option.bind_some, leastOf_eq_some.2 ha]⟩
  choose x _ hx using key
  exact ⟨x, hx⟩

/-- An increasing sequence with `x (k + 1)` in `Y (x k)` reaches a fixed point of `Y` in at most
`q - 1` steps if the chains in `S` have at most `q` elements. -/
theorem iteration_bound {α : Type*} [PartialOrder α] {S : Set α} {Y : α → Set α} {x : ℕ → α}
    (hS : ∀ k, x k ∈ S) (hY : ∀ k, x (k + 1) ∈ Y (x k)) (hmono : Monotone x) {q : ℕ}
    (hq : ChainBound S q) : ∃ k ≤ q - 1, x k ∈ Y (x k) := by
  by_contra hcon
  push Not at hcon
  have hq1 := hq.pos ⟨_, hS 0⟩
  have hlt : ∀ a b, a < b → b ≤ q → x a < x b := fun a b hab hb => by
    refine lt_of_lt_of_le (lt_of_le_of_ne (hmono (Nat.le_succ a)) fun h => ?_) (hmono hab)
    have h1 := hY a
    rw [← Nat.succ_eq_add_one, ← h] at h1
    exact hcon a (by omega) h1
  have hinj : Set.InjOn x (Finset.range (q + 1) : Set ℕ) := by
    intro a ha b hb hab
    have ha' := Finset.mem_range.1 (Finset.mem_coe.1 ha)
    have hb' := Finset.mem_range.1 (Finset.mem_coe.1 hb)
    rcases lt_trichotomy a b with h | h | h
    · exact absurd hab (hlt a b h (by omega)).ne
    · exact h
    · exact absurd hab (hlt b a h (by omega)).ne'
  have h1 := hq (x '' (Finset.range (q + 1) : Set ℕ)) (by rintro _ ⟨k, _, rfl⟩; exact hS k) (by
    rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩ _
    rcases le_total a b with h | h
    · exact Or.inl (hmono h)
    · exact Or.inr (hmono h))
  rw [hinj.encard_image, Set.encard_coe_eq_coe_finsetCard, Finset.card_range] at h1
  have h2 : q + 1 ≤ q := by exact_mod_cast h1
  omega

/-- The iteration of an increasing correspondence: the sequence is increasing, a point that is
repeated is a fixed point, a fixed point is repeated for ever, a fixed point is reached in at most
`q - 1` steps, and the sequence stays below each fixed point. -/
theorem leastIteration_generated {α : Type*} [Lattice α] {S : Set α} {Y : α → Set α} {x : ℕ → α}
    (hY : ∀ x ∈ S, Y x ⊆ S) (hinc : IncreasingCorrOn Y S)
    (hx : ∀ k, leastIteration S Y k = some (x k)) :
    (∀ k, x k ∈ S) ∧ Monotone x ∧ (∀ k, x (k + 1) = x k → x k ∈ Y (x k)) ∧
    (∀ k l, k ≤ l → x k ∈ Y (x k) → x l = x k) ∧
    (∀ q, ChainBound S q → ∃ k ≤ q - 1, x k ∈ Y (x k)) ∧
    ∀ e ∈ S, e ∈ Y e → ∀ k, x k ≤ e := by
  obtain ⟨h0, hs⟩ := leastIteration_iff.1 hx
  have hS : ∀ k, x k ∈ S := fun k => by
    induction k with
    | zero => exact h0.1
    | succ k ih => exact hY _ ih (hs k).1
  have hmono : Monotone x := monotone_nat_of_le_succ fun k => by
    induction k with
    | zero => exact h0.2 (hS 1)
    | succ k ih => exact extremes_least_le (hinc (hS k) (hS (k + 1)) ih) (hs k) (hs (k + 1))
  have hle : ∀ e ∈ S, e ∈ Y e → ∀ k, x k ≤ e := fun e he he' k => by
    induction k with
    | zero => exact h0.2 he
    | succ k ih => exact ((hs k).2 (hinc (hS k) he ih (hs k).1 he').1).trans inf_le_right
  refine ⟨hS, hmono, fun k h => ?_, fun k l hkl h => ?_, fun q hq =>
    iteration_bound hS (fun k => (hs k).1) hmono hq, hle⟩
  · have := (hs k).1
    rwa [h] at this
  · exact le_antisymm (hle _ (hS k) h l) (hmono hkl)

/-! ### Algorithm 4.3.2 -/

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*}

namespace Game

/-- **Algorithm 4.3.2** (Topkis, pp. 190-191). Step (a): `x⁰` is the least element of `S`. Step (b):
`x^{k+1}` is the least element of the set `Y(x^k)` of best joint responses. The value is `none` once
the algorithm has stopped. -/
noncomputable def simultaneous [Fintype ι] [∀ i, PartialOrder (X i)] (G : Game ι X) :
    ℕ → Option (∀ i, X i) :=
  leastIteration G.S G.bestJointResponse

/-- Algorithm 4.3.2 does not stop and generates the sequence `x`. -/
def GeneratesSimultaneous [Fintype ι] [∀ i, PartialOrder (X i)] (G : Game ι X)
    (x : ℕ → ∀ i, X i) : Prop :=
  ∀ k, G.simultaneous k = some (x k)

/-- The form of Algorithm 4.3.2 for an arbitrary set of players and `S = ×ᵢ Sᵢ`: the best joint
responses are the products of best responses (Topkis, pp. 177, 191 and 195). -/
noncomputable def simultaneousProduct [∀ i, PartialOrder (X i)] (G : Game ι X) :
    ℕ → Option (∀ i, X i) :=
  leastIteration G.S fun x => Set.univ.pi fun i => G.bestResponse i x

/-- The product form of Algorithm 4.3.2 does not stop and generates the sequence `x`. -/
def GeneratesSimultaneousProduct [∀ i, PartialOrder (X i)] (G : Game ι X)
    (x : ℕ → ∀ i, X i) : Prop :=
  ∀ k, G.simultaneousProduct k = some (x k)

end Game

/-- The steps of **Algorithm 4.3.2** (Topkis, p. 191) for a sequence that it generates. -/
theorem algorithm_4_3_2 [Fintype ι] [∀ i, PartialOrder (X i)] {G : Game ι X}
    {x : ℕ → ∀ i, X i} : G.GeneratesSimultaneous x ↔
      IsLeast G.S (x 0) ∧ ∀ k, IsLeast (G.bestJointResponse (x k)) (x (k + 1)) :=
  leastIteration_iff

/-- When **Algorithm 4.3.2** stops (Topkis, p. 191): at step (a) if `S` has no least element, and at
step (b) if there is no least best joint response. -/
theorem algorithm_4_3_2_stops [Fintype ι] [∀ i, PartialOrder (X i)] {G : Game ι X} :
    (G.simultaneous 0 = none ↔ ¬ ∃ a, IsLeast G.S a) ∧
      ∀ k x, G.simultaneous k = some x →
        (G.simultaneous (k + 1) = none ↔ ¬ ∃ a, IsLeast (G.bestJointResponse x) a) := by
  refine ⟨leastOf_eq_none, fun k x hx => ?_⟩
  have h : G.simultaneous (k + 1) =
      (G.simultaneous k).bind fun x => leastOf (G.bestJointResponse x) := rfl
  rw [h, hx, Option.bind_some, leastOf_eq_none]

omit [DecidableEq ι] in
/-- The least element of a product consists of the least elements of the factors. -/
theorem isLeast_univ_pi {Y : ι → Type*} [∀ i, Preorder (Y i)] {A : ∀ i, Set (Y i)}
    {y : ∀ i, Y i} : IsLeast (Set.univ.pi A) y ↔ ∀ i, IsLeast (A i) (y i) := by
  refine ⟨fun h i => ⟨h.1 i trivial, fun b hb => ?_⟩,
    fun h => ⟨fun i _ => (h i).1, fun z hz i => (h i).2 (hz i trivial)⟩⟩
  classical
  have h1 : Function.update y i b ∈ Set.univ.pi A := fun j _ => by
    by_cases hj : j = i
    · subst hj; simpa using hb
    · simpa [hj] using h.1 j trivial
  simpa using h.2 h1 i

/-- The steps of the product form of Algorithm 4.3.2: each player selects a least best response to
the preceding joint strategy. -/
theorem algorithm_4_3_2_product [∀ i, PartialOrder (X i)] {G : Game ι X}
    {x : ℕ → ∀ i, X i} : G.GeneratesSimultaneousProduct x ↔
      IsLeast G.S (x 0) ∧ ∀ k i, IsLeast (G.bestResponse i (x k)) (x (k + 1) i) :=
  leastIteration_iff.trans (and_congr_right fun _ => forall_congr' fun _ => isLeast_univ_pi)

/-- If `S = ×ᵢ Sᵢ`, then in Algorithm 4.3.2 each player individually selects the least best response
to the preceding joint strategy (Topkis, pp. 185 and 191). -/
theorem claim_4_3_simultaneous_product [Fintype ι] [∀ i, PartialOrder (X i)] {G : Game ι X}
    (hP : G.IsProduct) {x : ℕ → ∀ i, X i} :
    G.GeneratesSimultaneous x ↔ G.GeneratesSimultaneousProduct x := by
  rw [algorithm_4_3_2, algorithm_4_3_2_product]
  constructor
  · rintro ⟨h0, hs⟩
    have hS : ∀ k, x k ∈ G.S := fun k => by
      cases k with
      | zero => exact h0.1
      | succ k => exact (hs k).1.1.1
    refine ⟨h0, fun k => isLeast_univ_pi.1 ?_⟩
    rw [← claim_4_1_bestJointResponse_product hP (hS k)]
    exact hs k
  · rintro ⟨h0, hs⟩
    have hS : ∀ k, x k ∈ G.S := fun k => by
      cases k with
      | zero => exact h0.1
      | succ k => rw [hP]; exact fun i _ => Game.feasible_subset G i (x k) (hs k i).1.1
    refine ⟨h0, fun k => ?_⟩
    rw [claim_4_1_bestJointResponse_product hP (hS k)]
    exact isLeast_univ_pi.2 (hs k)

/-- Equilibrium points as fixed points, for a feasible joint strategy. -/
theorem equilibrium_iff_fixed [Fintype ι] {G : Game ι X} {x : ∀ i, X i} (hx : x ∈ G.S) :
    G.IsEquilibrium x ↔ x ∈ G.bestJointResponse x :=
  (Set.ext_iff.1 (lemma_4_2_1 G) x).trans (and_iff_right hx)

/-- Equilibrium points as fixed points of the product of the best responses. -/
theorem equilibrium_iff_fixed_product {G : Game ι X} {x : ∀ i, X i} (hx : x ∈ G.S) :
    G.IsEquilibrium x ↔ x ∈ Set.univ.pi fun i => G.bestResponse i x :=
  (Set.ext_iff.1 (lemma_4_2_1_product G) x).trans (and_iff_right hx)

variable [∀ i, Lattice (X i)]

/-! ### Theorem 4.3.3 for a generated sequence -/

/-- **Theorem 4.3.3**, all parts that need no topology, with the condition at feasible points, for a
sequence generated by Algorithm 4.3.2. The last part is used for Theorem 4.3.4. -/
theorem theorem_4_3_3_generated [Fintype ι] {G : Game ι X} (hG : G.IsCrossSupermodular G)
    {x : ℕ → ∀ i, X i} (hx : G.GeneratesSimultaneous x) :
    (∀ k, x k ∈ G.S) ∧ Monotone x ∧ (∀ k, x (k + 1) = x k → G.IsEquilibrium (x k)) ∧
    (∀ k l, k ≤ l → G.IsEquilibrium (x k) → x l = x k) ∧
    (∀ q, ChainBound G.S q → ∃ k ≤ q - 1, G.IsEquilibrium (x k)) ∧
    ∀ e, G.IsEquilibrium e → ∀ k, x k ≤ e := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := leastIteration_generated (fun _ _ _ hy => hy.1.1)
    (fun _ _ _ _ hxz => lemma_4_2_2_f_feasible hG hxz) hx
  refine ⟨h1, h2, fun k h => (equilibrium_iff_fixed (h1 k)).2 (h3 k h),
    fun k l hkl h => h4 k l hkl ((equilibrium_iff_fixed (h1 k)).1 h), fun q hq => ?_,
    fun e he => h6 e he.1 ((equilibrium_iff_fixed he.1).1 he)⟩
  obtain ⟨k, hk, h⟩ := h5 q hq
  exact ⟨k, hk, (equilibrium_iff_fixed (h1 k)).2 h⟩

/-- The product form of `theorem_4_3_3_generated`: an arbitrary set of players, `S = ×ᵢ Sᵢ`, and the
ordinal condition at feasible points. -/
theorem theorem_4_3_3_generated_product {G : Game ι X} (hG : G.IsCrossQuasisupermodular G)
    (hP : G.IsProduct) {x : ℕ → ∀ i, X i} (hx : G.GeneratesSimultaneousProduct x) :
    (∀ k, x k ∈ G.S) ∧ Monotone x ∧ (∀ k, x (k + 1) = x k → G.IsEquilibrium (x k)) ∧
    (∀ k l, k ≤ l → G.IsEquilibrium (x k) → x l = x k) ∧
    (∀ q, ChainBound G.S q → ∃ k ≤ q - 1, G.IsEquilibrium (x k)) ∧
    ∀ e, G.IsEquilibrium e → ∀ k, x k ≤ e := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := leastIteration_generated
    (fun x _ => productResponse_subset hP x)
    (fun _ _ _ _ hxz => lemma_4_2_2_f_product hG hxz) hx
  refine ⟨h1, h2, fun k h => (equilibrium_iff_fixed_product (h1 k)).2 (h3 k h),
    fun k l hkl h => h4 k l hkl ((equilibrium_iff_fixed_product (h1 k)).1 h), fun q hq => ?_,
    fun e he => h6 e he.1 ((equilibrium_iff_fixed_product he.1).1 he)⟩
  obtain ⟨k, hk, h⟩ := h5 q hq
  exact ⟨k, hk, (equilibrium_iff_fixed_product (h1 k)).2 h⟩

/-- The stopping rule (Topkis, p. 191): `x^k` is an equilibrium point if and only if step (b) leaves
it unchanged, and this happens for some `k ≤ q - 1` if the chains in `S` have at most `q`
elements. (The printed version compares with the preceding joint strategy, see
`claim_4_3_3_stopping_printed_false`.) -/
theorem claim_4_3_3_stopping_rule [Fintype ι] {G : Game ι X} (hG : G.IsCrossSupermodular G)
    {x : ℕ → ∀ i, X i} (hx : G.GeneratesSimultaneous x) :
    (∀ k, G.IsEquilibrium (x k) ↔ x (k + 1) = x k) ∧
      ∀ q, ChainBound G.S q → ∃ k ≤ q - 1, x (k + 1) = x k := by
  obtain ⟨-, -, h1, h2, h3, -⟩ := theorem_4_3_3_generated hG hx
  refine ⟨fun k => ⟨h2 k (k + 1) (Nat.le_succ k), h1 k⟩, fun q hq => ?_⟩
  obtain ⟨k, hk, h⟩ := h3 q hq
  exact ⟨k, hk, h2 k (k + 1) (Nat.le_succ k) h⟩

/-- The step (b) problem can be restricted to joint strategies that are at least `x^k`: the best
joint responses do not change (Topkis, p. 191). -/
theorem claim_4_3_3_restricted [Fintype ι] {G : Game ι X} (hG : G.IsCrossSupermodular G)
    {x : ℕ → ∀ i, X i} (hx : G.GeneratesSimultaneous x) (k : ℕ) :
    argmaxOn (fun y => G.jointPayoff y (x k)) (G.responses (x k) ∩ Set.Ici (x k)) =
      G.bestJointResponse (x k) := by
  have h1 := (algorithm_4_3_2.1 hx).2 k
  have h2 : x k ≤ x (k + 1) := (theorem_4_3_3_generated hG hx).2.1 (Nat.le_succ k)
  ext y
  constructor
  · exact fun hy => ⟨hy.1.1, fun w hw => (h1.1.2 w hw).trans (hy.2 _ ⟨h1.1.1, h2⟩)⟩
  · exact fun hy => ⟨⟨hy.1, h2.trans (h1.2 hy)⟩, fun w hw => hy.2 w hw.1⟩

/-- An equilibrium point generated by Algorithm 4.3.2 is the least equilibrium point. -/
theorem claim_4_3_3_least [Fintype ι] {G : Game ι X} (hG : G.IsCrossSupermodular G)
    {x : ℕ → ∀ i, X i} (hx : G.GeneratesSimultaneous x) {k : ℕ} (he : G.IsEquilibrium (x k)) :
    IsLeast {e | G.IsEquilibrium e} (x k) :=
  ⟨he, fun e he' => (theorem_4_3_3_generated hG hx).2.2.2.2.2 e he' k⟩

/-- If `qᵢ` bounds the number of elements of the chains in `Sᵢ`, then Algorithm 4.3.2 generates an
equilibrium point in at most `∑ᵢ (qᵢ - 1)` iterations of step (b) (Topkis, p. 193). -/
theorem claim_4_3_3_strategy_bound [Fintype ι] {G : Game ι X} (hG : G.IsCrossSupermodular G)
    {x : ℕ → ∀ i, X i} (hx : G.GeneratesSimultaneous x) {q : ι → ℕ}
    (hq : ∀ i, ChainBound (G.strategies i) (q i)) :
    ∃ k ≤ ∑ i, (q i - 1), G.IsEquilibrium (x k) := by
  have h1 : ChainBound G.S (∑ i, (q i - 1) + 1) :=
    (claim_4_3_product_chainBound hq).mono fun x hx i _ => ⟨x, hx, rfl⟩
  exact (theorem_4_3_3_generated hG hx).2.2.2.2.1 _ h1

/-! ### Theorem 4.3.3 -/

/-- **Theorem 4.3.3(b)** (Topkis, p. 192). A joint strategy that appears two successive times in the
sequence generated by Algorithm 4.3.2 is an equilibrium point. -/
theorem theorem_4_3_3_b [Fintype ι] {G : Game ι X} (hG : G.IsSupermodular)
    {x : ℕ → ∀ i, X i} (hx : G.GeneratesSimultaneous x) {k : ℕ} (h : x (k + 1) = x k) :
    G.IsEquilibrium (x k) :=
  (theorem_4_3_3_generated hG.cross hx).2.2.1 k h

/-- **Theorem 4.3.3(c)** (Topkis, p. 192). If Algorithm 4.3.2 generates an equilibrium point, then
it generates the same equilibrium point at each subsequent iteration. -/
theorem theorem_4_3_3_c [Fintype ι] {G : Game ι X} (hG : G.IsSupermodular)
    {x : ℕ → ∀ i, X i} (hx : G.GeneratesSimultaneous x) {k l : ℕ} (hkl : k ≤ l)
    (he : G.IsEquilibrium (x k)) : x l = x k :=
  (theorem_4_3_3_generated hG.cross hx).2.2.2.1 k l hkl he

/-- **Theorem 4.3.3(d)** (Topkis, p. 192). If `q` is an upper bound on the number of elements in any
chain contained in `S`, then Algorithm 4.3.2 generates an equilibrium point in at most `q - 1`
iterations of step (b). The book has a finite set `S`; the bound `q` is enough here. -/
theorem theorem_4_3_3_d [Fintype ι] {G : Game ι X} (hG : G.IsSupermodular)
    {x : ℕ → ∀ i, X i} (hx : G.GeneratesSimultaneous x) {q : ℕ} (hq : ChainBound G.S q) :
    ∃ k ≤ q - 1, G.IsEquilibrium (x k) :=
  (theorem_4_3_3_generated hG.cross hx).2.2.2.2.1 q hq

variable [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)]

/-- Algorithm 4.3.2 does not stop: the condition at feasible points. -/
theorem simultaneous_generates [Fintype ι] {G : Game ι X} (hG : G.IsCrossSupermodular G)
    (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    ∃ x, G.GeneratesSimultaneous x :=
  leastIteration_exists ((topology_isSubcomplete_of_isCompact
    (inducedLE_self_iff.1 hG.inducedLE) hc).exists_isLeast hne) (fun _ _ _ hy => hy.1.1)
    fun x hx => (lemma_4_2_2_d_feasible hG hc hx fun i => husc i x (Game.mem_others hx i)).2

/-- The product form of Algorithm 4.3.2 does not stop. -/
theorem simultaneousProduct_generates {G : Game ι X} (hG : G.IsCrossQuasisupermodular G)
    (hP : G.IsProduct) (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    ∃ x, G.GeneratesSimultaneousProduct x :=
  leastIteration_exists ((topology_isSubcomplete_of_isCompact
    (inducedLE_self_iff.1 hG.inducedLE) hc).exists_isLeast hne)
    (fun x _ => productResponse_subset hP x) fun x hx =>
      let h := lemma_4_2_2_b_product hG hc hx fun i => husc i x (Game.mem_others hx i)
      h.2.2.2.exists_isLeast h.1

/-- **Theorem 4.3.3**, all parts, with the condition at feasible points. -/
theorem theorem_4_3_3_feasible [Fintype ι] {G : Game ι X} (hG : G.IsCrossSupermodular G)
    (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    ∃ x, G.GeneratesSimultaneous x ∧ (∀ k, x k ∈ G.S) ∧ Monotone x ∧
      (∃ x' ∈ G.S, Filter.Tendsto x Filter.atTop (nhds x')) ∧
      (∀ k, x (k + 1) = x k → G.IsEquilibrium (x k)) ∧
      (∀ k l, k ≤ l → G.IsEquilibrium (x k) → x l = x k) ∧
      ∀ q, ChainBound G.S q → ∃ k ≤ q - 1, G.IsEquilibrium (x k) := by
  obtain ⟨x, hx⟩ := simultaneous_generates hG hne hc husc
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := theorem_4_3_3_generated hG hx
  obtain ⟨x', h6, h7, -⟩ := algorithm_monotone_limit hc h2 h1
  exact ⟨x, hx, h1, h2, ⟨x', h6, h7⟩, h3, h4, h5⟩

/-- **Theorem 4.3.3(a)** (Topkis, p. 191). In a supermodular game with `S` nonempty and compact and
each payoff function upper semicontinuous in the own strategy, Algorithm 4.3.2 never stops, the
sequence `x^k` is increasing, and it converges to a point of `S`. -/
theorem theorem_4_3_3_a [Fintype ι] {G : Game ι X} (hG : G.IsSupermodular)
    (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    ∃ x, G.GeneratesSimultaneous x ∧ (∀ k, x k ∈ G.S) ∧ Monotone x ∧
      ∃ x' ∈ G.S, Filter.Tendsto x Filter.atTop (nhds x') :=
  let ⟨x, h1, h2, h3, h4, _⟩ := theorem_4_3_3_feasible hG.cross hne hc husc
  ⟨x, h1, h2, h3, h4⟩

/-- **Theorem 4.3.3** in the book's setting, all parts: finitely many players and strategies in
`ℝ^{mᵢ}` (Topkis, pp. 191-192). -/
theorem theorem_4_3_3_euclidean {ι : Type*} [DecidableEq ι] [Fintype ι] {κ : ι → Type*}
    {G : Game ι fun i => κ i → ℝ} (hG : G.IsSupermodular) (hne : G.S.Nonempty)
    (hc : IsCompact G.S) (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    ∃ x, G.GeneratesSimultaneous x ∧ (∀ k, x k ∈ G.S) ∧ Monotone x ∧
      (∃ x' ∈ G.S, Filter.Tendsto x Filter.atTop (nhds x')) ∧
      (∀ k, x (k + 1) = x k → G.IsEquilibrium (x k)) ∧
      (∀ k l, k ≤ l → G.IsEquilibrium (x k) → x l = x k) ∧
      ∀ q, ChainBound G.S q → ∃ k ≤ q - 1, G.IsEquilibrium (x k) :=
  theorem_4_3_3_feasible hG.cross hne hc husc

/-- **Theorem 4.3.3**, all parts, for an arbitrary set of players and `S = ×ᵢ Sᵢ`, with the ordinal
condition at feasible points. -/
theorem theorem_4_3_3_product_feasible {G : Game ι X} (hG : G.IsCrossQuasisupermodular G)
    (hP : G.IsProduct)
    (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    ∃ x, G.GeneratesSimultaneousProduct x ∧ (∀ k, x k ∈ G.S) ∧ Monotone x ∧
      (∃ x' ∈ G.S, Filter.Tendsto x Filter.atTop (nhds x')) ∧
      (∀ k, x (k + 1) = x k → G.IsEquilibrium (x k)) ∧
      (∀ k l, k ≤ l → G.IsEquilibrium (x k) → x l = x k) ∧
      ∀ q, ChainBound G.S q → ∃ k ≤ q - 1, G.IsEquilibrium (x k) := by
  obtain ⟨x, hx⟩ := simultaneousProduct_generates hG hP hne hc husc
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := theorem_4_3_3_generated_product hG hP hx
  obtain ⟨x', h6, h7, -⟩ := algorithm_monotone_limit hc h2 h1
  exact ⟨x, hx, h1, h2, ⟨x', h6, h7⟩, h3, h4, h5⟩

/-- **Theorem 4.3.3** for quasisupermodular games with an arbitrary set of players and
`S = ×ᵢ Sᵢ`, all parts (Topkis, p. 195). -/
theorem theorem_4_3_3_quasi {G : Game ι X} (hG : G.IsQuasisupermodular) (hP : G.IsProduct)
    (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    ∃ x, G.GeneratesSimultaneousProduct x ∧ (∀ k, x k ∈ G.S) ∧ Monotone x ∧
      (∃ x' ∈ G.S, Filter.Tendsto x Filter.atTop (nhds x')) ∧
      (∀ k, x (k + 1) = x k → G.IsEquilibrium (x k)) ∧
      (∀ k l, k ≤ l → G.IsEquilibrium (x k) → x l = x k) ∧
      ∀ q, ChainBound G.S q → ∃ k ≤ q - 1, G.IsEquilibrium (x k) :=
  theorem_4_3_3_product_feasible hG.cross hP hne hc husc

/-- **Theorem 4.3.3** for a finite set `S`, without topology or semicontinuity: Algorithm 4.3.2 does
not stop, and it generates the least equilibrium point within the bound of part (d). -/
theorem theorem_4_3_3_finite {ι : Type*} [DecidableEq ι] [Fintype ι] {Y : ι → Type*}
    [∀ i, Lattice (Y i)] {G : Game ι Y} (hG : G.IsSupermodular) (hne : G.S.Nonempty)
    (hfin : G.S.Finite) :
    ∃ x, G.GeneratesSimultaneous x ∧
      ∀ q, ChainBound G.S q → ∃ k ≤ q - 1, IsLeast {e | G.IsEquilibrium e} (x k) := by
  let _ : ∀ i, TopologicalSpace (Y i) := fun _ => ⊥
  have _ : ∀ i, DiscreteTopology (Y i) := fun _ => ⟨rfl⟩
  have _ : ∀ i, OrderClosedTopology (Y i) := fun _ => ⟨isClosed_discrete _⟩
  obtain ⟨x, hx⟩ := simultaneous_generates hG.cross hne hfin.isCompact fun i x _ =>
    (continuous_of_discreteTopology.continuousOn).upperSemicontinuousOn
  refine ⟨x, hx, fun q hq => ?_⟩
  obtain ⟨k, h1, h2⟩ := theorem_4_3_3_d hG hx hq
  exact ⟨k, h1, claim_4_3_3_least hG.cross hx h2⟩

/-! ### Theorem 4.3.4 -/

omit [∀ i, Lattice (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- The first part of the proof of **Theorem 4.3.4** (Topkis, p. 194): if `x (k + 1)` is any best
joint response to `x k`, then a limit of the sequence in `S` is an equilibrium point. The game need
not be supermodular. -/
theorem theorem_4_3_4_run [Fintype ι] {G : Game ι X} (hlsc : IsLscCorrOn G.responses G.S)
    (hf : ∀ i, ContinuousOn (G.f i) G.S) {x : ℕ → ∀ i, X i} (hS : ∀ k, x k ∈ G.S)
    (hx : ∀ k, x (k + 1) ∈ G.bestJointResponse (x k)) {z : ∀ i, X i} (hz : z ∈ G.S)
    (hlim : Filter.Tendsto x Filter.atTop (nhds z)) : G.IsEquilibrium z := by
  refine (equilibrium_iff_fixed hz).2 ⟨Game.self_mem_responses hz, fun w hw => ?_⟩
  obtain ⟨v, hv, hvw⟩ := hlsc x hS z hz hlim w hw
  have key : ∀ (u : ℕ → ∀ i, X i) (b : ∀ i, X i), (∀ k, u k ∈ G.responses (x k)) →
      b ∈ G.responses z → Filter.Tendsto u Filter.atTop (nhds b) →
      Filter.Tendsto (fun k => G.jointPayoff (u k) (x k)) Filter.atTop
        (nhds (G.jointPayoff b z)) := by
    intro u b hu hb hub
    refine tendsto_finsetSum _ fun i _ => ?_
    exact (hf i _ (hb.2 i)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hlim.update i (tendsto_pi_nhds.1 hub i),
        Filter.Eventually.of_forall fun k => (hu k).2 i⟩)
  exact le_of_tendsto_of_tendsto' (key v w hv hw hvw)
    (key (fun k => x (k + 1)) z (fun k => (hx k).1) (Game.self_mem_responses hz)
      (hlim.comp (Filter.tendsto_add_atTop_nat 1))) fun k => (hx k).2 _ (hv k)

omit [∀ i, Lattice (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- The product form of `theorem_4_3_4_run`, for an arbitrary set of players (Topkis, p. 195). -/
theorem theorem_4_3_4_run_product {G : Game ι X} (hP : G.IsProduct)
    (hf : ∀ i, ContinuousOn (G.f i) G.S) {x : ℕ → ∀ i, X i} (hS : ∀ k, x k ∈ G.S)
    (hx : ∀ k i, x (k + 1) i ∈ G.bestResponse i (x k)) {z : ∀ i, X i} (hz : z ∈ G.S)
    (hlim : Filter.Tendsto x Filter.atTop (nhds z)) : G.IsEquilibrium z := by
  refine claim_4_1_equilibrium_iff.2 ⟨hz, fun i => ⟨Game.self_mem_feasible hz i, fun w hw => ?_⟩⟩
  have hw' : ∀ k, w ∈ G.feasible i (x k) := fun k => by
    rw [hP.feasible_eq (Game.mem_others (hS k) i)]
    exact Game.feasible_subset G i z hw
  have key : ∀ (u : ℕ → X i) (b : X i), (∀ k, u k ∈ G.feasible i (x k)) → b ∈ G.feasible i z →
      Filter.Tendsto u Filter.atTop (nhds b) →
      Filter.Tendsto (fun k => G.f i (Function.update (x k) i (u k))) Filter.atTop
        (nhds (G.f i (Function.update z i b))) := fun u b hu hb hub =>
    (hf i _ hb).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hlim.update i hub, Filter.Eventually.of_forall hu⟩)
  exact le_of_tendsto_of_tendsto' (key (fun _ => w) w hw' hw tendsto_const_nhds)
    (key (fun k => x (k + 1) i) (z i) (fun k => (hx k i).1) (Game.self_mem_feasible hz i)
      (tendsto_pi_nhds.1 (hlim.comp (Filter.tendsto_add_atTop_nat 1)) i))
    fun k => (hx k i).2 _ (hw' k)

/-- **Theorem 4.3.4** with the condition at feasible points. -/
theorem theorem_4_3_4_feasible [Fintype ι] {G : Game ι X} (hG : G.IsCrossSupermodular G)
    (hne : G.S.Nonempty) (hc : IsCompact G.S) (hlsc : IsLscCorrOn G.responses G.S)
    (hf : ∀ i, ContinuousOn (G.f i) G.S) :
    ∃ x x', G.GeneratesSimultaneous x ∧ Monotone x ∧
      Filter.Tendsto x Filter.atTop (nhds x') ∧ G.IsEquilibrium x' ∧
      IsLeast {e | G.IsEquilibrium e} x' := by
  obtain ⟨x, hx⟩ := simultaneous_generates hG hne hc fun i x _ => claim_4_3_continuous_usc hf i x
  obtain ⟨h1, h2, -, -, -, h3⟩ := theorem_4_3_3_generated hG hx
  obtain ⟨x', h4, h5, -⟩ := algorithm_monotone_limit hc h2 h1
  have he := theorem_4_3_4_run hlsc hf h1 (fun k => ((algorithm_4_3_2.1 hx).2 k).1) h4 h5
  exact ⟨x, x', hx, h2, h5, he, he, fun e he' => le_of_tendsto' h5 (h3 e he')⟩

/-- **Theorem 4.3.4** (Topkis, p. 194). In a supermodular game with `S` nonempty and compact, `S(x)`
a lower semicontinuous correspondence on `S`, and each payoff function continuous on `S`, the limit
of the increasing sequence generated by Algorithm 4.3.2 is an equilibrium point, and it is the least
equilibrium point. -/
theorem theorem_4_3_4 [Fintype ι] {G : Game ι X} (hG : G.IsSupermodular)
    (hne : G.S.Nonempty) (hc : IsCompact G.S) (hlsc : IsLscCorrOn G.responses G.S)
    (hf : ∀ i, ContinuousOn (G.f i) G.S) :
    ∃ x x', G.GeneratesSimultaneous x ∧ Monotone x ∧
      Filter.Tendsto x Filter.atTop (nhds x') ∧ G.IsEquilibrium x' ∧
      IsLeast {e | G.IsEquilibrium e} x' :=
  theorem_4_3_4_feasible hG.cross hne hc hlsc hf

/-- **Theorem 4.3.4** in the book's setting: strategies in `ℝ^{mᵢ}` (Topkis, p. 194). -/
theorem theorem_4_3_4_euclidean {ι : Type*} [DecidableEq ι] [Fintype ι] {κ : ι → Type*}
    {G : Game ι fun i => κ i → ℝ} (hG : G.IsSupermodular) (hne : G.S.Nonempty)
    (hc : IsCompact G.S) (hlsc : IsLscCorrOn G.responses G.S)
    (hf : ∀ i, ContinuousOn (G.f i) G.S) :
    ∃ x x', G.GeneratesSimultaneous x ∧ Monotone x ∧
      Filter.Tendsto x Filter.atTop (nhds x') ∧ G.IsEquilibrium x' ∧
      IsLeast {e | G.IsEquilibrium e} x' :=
  theorem_4_3_4_feasible hG.cross hne hc hlsc hf

/-- **Theorem 4.3.4** for an arbitrary set of players and `S = ×ᵢ Sᵢ`, with the ordinal condition at
feasible points. Lower semicontinuity of `S(x) = S` holds automatically. -/
theorem theorem_4_3_4_product_feasible {G : Game ι X} (hG : G.IsCrossQuasisupermodular G)
    (hP : G.IsProduct)
    (hne : G.S.Nonempty) (hc : IsCompact G.S) (hf : ∀ i, ContinuousOn (G.f i) G.S) :
    ∃ x x', G.GeneratesSimultaneousProduct x ∧ Monotone x ∧
      Filter.Tendsto x Filter.atTop (nhds x') ∧ G.IsEquilibrium x' ∧
      IsLeast {e | G.IsEquilibrium e} x' := by
  obtain ⟨x, hx⟩ := simultaneousProduct_generates hG hP hne hc
    fun i x _ => claim_4_3_continuous_usc hf i x
  obtain ⟨h1, h2, -, -, -, h3⟩ := theorem_4_3_3_generated_product hG hP hx
  obtain ⟨x', h4, h5, -⟩ := algorithm_monotone_limit hc h2 h1
  have he := theorem_4_3_4_run_product hP hf h1
    (fun k i => ((algorithm_4_3_2_product.1 hx).2 k i).1) h4 h5
  exact ⟨x, x', hx, h2, h5, he, he, fun e he' => le_of_tendsto' h5 (h3 e he')⟩

/-- **Theorem 4.3.4** for quasisupermodular games with an arbitrary set of players and
`S = ×ᵢ Sᵢ` (Topkis, p. 195). Lower semicontinuity of `S(x) = S` holds automatically. -/
theorem theorem_4_3_4_quasi {G : Game ι X} (hG : G.IsQuasisupermodular) (hP : G.IsProduct)
    (hne : G.S.Nonempty) (hc : IsCompact G.S) (hf : ∀ i, ContinuousOn (G.f i) G.S) :
    ∃ x x', G.GeneratesSimultaneousProduct x ∧ Monotone x ∧
      Filter.Tendsto x Filter.atTop (nhds x') ∧ G.IsEquilibrium x' ∧
      IsLeast {e | G.IsEquilibrium e} x' :=
  theorem_4_3_4_product_feasible hG.cross hP hne hc hf

/-! ### The algorithm that starts at the greatest element -/

omit [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- **Algorithm 4.3.2** modified as on p. 195 of Topkis: it starts at the greatest element of `S`,
and step (b) chooses the greatest best joint response. -/
def Game.GeneratesSimultaneousGreatest [Fintype ι] (G : Game ι X) (x : ℕ → ∀ i, X i) : Prop :=
  G.reversed.GeneratesSimultaneous x

omit [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- The steps of the modified algorithm in terms of the original order. -/
theorem algorithm_4_3_2_greatest [Fintype ι] {G : Game ι X} {x : ℕ → ∀ i, X i} :
    G.GeneratesSimultaneousGreatest x ↔
      IsGreatest G.S (x 0) ∧ ∀ k, IsGreatest (G.bestJointResponse (x k)) (x (k + 1)) :=
  algorithm_4_3_2 (G := G.reversed)

/-- **Theorem 4.3.3** for the algorithm that starts at the greatest element of `S` and chooses
greatest best joint responses: the sequence decreases (Topkis, p. 195). -/
theorem theorem_4_3_3_greatest [Fintype ι] {G : Game ι X} (hG : G.IsSupermodular)
    (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    ∃ x, G.GeneratesSimultaneousGreatest x ∧ (∀ k, x k ∈ G.S) ∧ Antitone x ∧
      (∃ x' ∈ G.S, Filter.Tendsto x Filter.atTop (nhds x')) ∧
      (∀ k, x (k + 1) = x k → G.IsEquilibrium (x k)) ∧
      (∀ k l, k ≤ l → G.IsEquilibrium (x k) → x l = x k) ∧
      ∀ q, ChainBound G.S q → ∃ k ≤ q - 1, G.IsEquilibrium (x k) := by
  obtain ⟨x, h1, h2, h3, h4, h5, h6, h7⟩ :=
    theorem_4_3_3_feasible (G := G.reversed) hG.cross.reversed hne hc husc
  exact ⟨x, h1, h2, fun k l hkl => h3 hkl, h4, h5, h6,
    fun q hq => h7 q fun C hC hch => hq C hC hch.symm⟩

/-- **Theorem 4.3.4** for the algorithm that starts at the greatest element of `S` and chooses
greatest best joint responses: the sequence decreases to the greatest equilibrium point
(Topkis, p. 195). -/
theorem theorem_4_3_4_greatest [Fintype ι] {G : Game ι X} (hG : G.IsSupermodular)
    (hne : G.S.Nonempty) (hc : IsCompact G.S) (hlsc : IsLscCorrOn G.responses G.S)
    (hf : ∀ i, ContinuousOn (G.f i) G.S) :
    ∃ x x', G.GeneratesSimultaneousGreatest x ∧ Antitone x ∧
      Filter.Tendsto x Filter.atTop (nhds x') ∧ G.IsEquilibrium x' ∧
      IsGreatest {e | G.IsEquilibrium e} x' := by
  obtain ⟨x, x', h1, h2, h3, h4, h5⟩ :=
    theorem_4_3_4_feasible (G := G.reversed) hG.cross.reversed hne hc hlsc hf
  exact ⟨x, x', h1, fun k l hkl => h2 hkl, h3, h4, h5⟩

omit [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- The product form of Algorithm 4.3.2, started at the greatest element of `S` and with greatest
best responses. -/
def Game.GeneratesSimultaneousProductGreatest (G : Game ι X) (x : ℕ → ∀ i, X i) : Prop :=
  G.reversed.GeneratesSimultaneousProduct x

omit [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- The steps of the modified product form in terms of the original order. -/
theorem algorithm_4_3_2_product_greatest {G : Game ι X} {x : ℕ → ∀ i, X i} :
    G.GeneratesSimultaneousProductGreatest x ↔
      IsGreatest G.S (x 0) ∧ ∀ k i, IsGreatest (G.bestResponse i (x k)) (x (k + 1) i) :=
  algorithm_4_3_2_product (G := G.reversed)

/-- Quasisupermodular games with an arbitrary set of players and `S = ×ᵢ Sᵢ`: started at the
greatest element of `S`, the algorithm decreases to the greatest equilibrium point
(Topkis, p. 195). -/
theorem theorem_4_3_4_quasi_greatest {G : Game ι X} (hG : G.IsQuasisupermodular)
    (hP : G.IsProduct) (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (hf : ∀ i, ContinuousOn (G.f i) G.S) :
    ∃ x x', G.GeneratesSimultaneousProductGreatest x ∧ Antitone x ∧
      Filter.Tendsto x Filter.atTop (nhds x') ∧ G.IsEquilibrium x' ∧
      IsGreatest {e | G.IsEquilibrium e} x' := by
  obtain ⟨x, x', h1, h2, h3, h4, h5⟩ :=
    theorem_4_3_4_product_feasible (G := G.reversed) hG.cross.reversed hP hne hc hf
  exact ⟨x, x', h1, fun k l hkl => h2 hkl, h3, h4, h5⟩

/-- **Theorem 4.3.3** for quasisupermodular games with an arbitrary set of players and
`S = ×ᵢ Sᵢ`, for the algorithm that starts at the greatest element of `S` (Topkis, p. 195). -/
theorem theorem_4_3_3_quasi_greatest {G : Game ι X} (hG : G.IsQuasisupermodular)
    (hP : G.IsProduct) (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    ∃ x, G.GeneratesSimultaneousProductGreatest x ∧ (∀ k, x k ∈ G.S) ∧ Antitone x ∧
      (∃ x' ∈ G.S, Filter.Tendsto x Filter.atTop (nhds x')) ∧
      (∀ k, x (k + 1) = x k → G.IsEquilibrium (x k)) ∧
      (∀ k l, k ≤ l → G.IsEquilibrium (x k) → x l = x k) ∧
      ∀ q, ChainBound G.S q → ∃ k ≤ q - 1, G.IsEquilibrium (x k) := by
  obtain ⟨x, h1, h2, h3, h4, h5, h6, h7⟩ :=
    theorem_4_3_3_product_feasible (G := G.reversed) hG.cross.reversed hP hne hc husc
  exact ⟨x, h1, h2, fun k l hkl => h3 hkl, h4, h5, h6,
    fun q hq => h7 q fun C hC hch => hq C hC hch.symm⟩

/-! ### Any best joint responses that keep the sequence increasing -/

omit [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- Suppose that `x 0` is the least element of `S` and that `x (k + 1)` is any best joint response
to `x k` with `x k ≤ x (k + 1)`, for `k < T`. If `x T` has a best joint response, then it has one
that is at least `x T` (Topkis, p. 195). -/
theorem claim_4_3_3_any_optimal_step [Fintype ι] {G : Game ι X} (hG : G.IsSupermodular)
    {x : ℕ → ∀ i, X i} {T : ℕ} (h0 : IsLeast G.S (x 0))
    (hs : ∀ k < T, x (k + 1) ∈ G.bestJointResponse (x k) ∧ x k ≤ x (k + 1))
    (hne : (G.bestJointResponse (x T)).Nonempty) :
    ∃ z ∈ G.bestJointResponse (x T), x T ≤ z := by
  obtain ⟨z, hz⟩ := hne
  cases T with
  | zero => exact ⟨z, hz, h0.2 hz.1.1⟩
  | succ T =>
    obtain ⟨h1, h2⟩ := hs T (Nat.lt_succ_self T)
    exact ⟨_, (lemma_4_2_2_f_feasible hG.cross h2 h1 hz).2, le_sup_left⟩

/-- Algorithm 4.3.2 with any best joint responses for which the sequence increases (Topkis, p. 195):
the sequence converges, parts (b) and (d) of Theorem 4.3.3 hold, and under the hypotheses of
Theorem 4.3.4 the limit is an equilibrium point. The start may be any feasible joint strategy, and
the game need not be supermodular. -/
theorem claim_4_3_3_any_optimal [Fintype ι] {G : Game ι X} (hc : IsCompact G.S)
    {x : ℕ → ∀ i, X i} (h0 : x 0 ∈ G.S) (hx : ∀ k, x (k + 1) ∈ G.bestJointResponse (x k))
    (hmono : Monotone x) :
    (∀ k, x (k + 1) = x k → G.IsEquilibrium (x k)) ∧
    (∀ q, ChainBound G.S q → ∃ k ≤ q - 1, G.IsEquilibrium (x k)) ∧
    ∃ x' ∈ G.S, Filter.Tendsto x Filter.atTop (nhds x') ∧
      (IsLscCorrOn G.responses G.S → (∀ i, ContinuousOn (G.f i) G.S) → G.IsEquilibrium x') := by
  have hS : ∀ k, x k ∈ G.S := fun k => by
    cases k with
    | zero => exact h0
    | succ k => exact (hx k).1.1
  obtain ⟨x', h1, h2, -⟩ := algorithm_monotone_limit hc hmono hS
  refine ⟨fun k h => (equilibrium_iff_fixed (hS k)).2 ?_, fun q hq => ?_, x', h1, h2,
    fun hlsc hf => theorem_4_3_4_run hlsc hf hS hx h1 h2⟩
  · have := hx k
    rwa [h] at this
  · obtain ⟨k, hk, h⟩ := iteration_bound hS hx hmono hq
    exact ⟨k, hk, (equilibrium_iff_fixed (hS k)).2 h⟩

end Topkis.SupermodularGames
