/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Semicontinuity.Basic
import TopkisSupermodularGames.ParametricGames
import TopkisSupermodularGames.AdditionalPlayers

/-!
# Tools for the example games

Topkis, *Supermodularity and Complementarity*, Section 4.4 (pp. 195-206). The eight example games
use the same few steps, which are collected here.

* `Game.HasExtremeEquilibria`, `EquilibriaMonotone` and `Game.EntryMonotone` name the conclusions of
  Theorem 4.2.1, of Theorem 4.2.2 and of Theorem 4.2.3.
* `Game.box T f` is the game with `S = ×ᵢ Tᵢ`, the case of all examples except the pricing game;
  `box_supermodular`, `box_equilibria`, `box_parametric` and `box_entry` apply the theory to it. The
  set `S` does not depend on the parameter, so the printed hypotheses of Theorem 4.2.2 are enough.
* `pairwise_increasingDiff`: increasing differences in `(xᵢ, xⱼ)` for each `j ≠ i` on a product give
  increasing differences in `(xᵢ, x₋ᵢ)`.
* `supermodular_of_joint`: payoffs that are supermodular in the joint strategy.
* `Game.dual` and `entry_dual`: Theorem 4.2.3 for the dual order, with the greatest element of `S`.
* `equilibrium_transform`: strictly increasing transformations of the payoffs.
* `equilibrium_preferred`: comparison of the payoffs at ordered equilibrium points.
-/

namespace Topkis.SupermodularGames

open Topkis.Lattices Topkis.SupermodularFunctions

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*}

/-! ### Names for the conclusions of the theory -/

/-- A greatest and a least equilibrium point exist (the conclusion of Theorem 4.2.1). -/
def Game.HasExtremeEquilibria [∀ i, Preorder (X i)] (G : Game ι X) : Prop :=
  (∃ g, IsGreatest {x | G.IsEquilibrium x} g) ∧ ∃ l, IsLeast {x | G.IsEquilibrium x} l

/-- The conclusion of Theorem 4.2.2: for each `t` a greatest and a least equilibrium point exist,
and both increase with `t`. -/
def EquilibriaMonotone [∀ i, Preorder (X i)] {τ : Type*} [Preorder τ] (G : τ → Game ι X) : Prop :=
  (∀ t, (G t).HasExtremeEquilibria) ∧
  (∀ g : τ → ∀ i, X i, (∀ t, IsGreatest {x | (G t).IsEquilibrium x} (g t)) → Monotone g) ∧
  ∀ l : τ → ∀ i, X i, (∀ t, IsLeast {x | (G t).IsEquilibrium x} (l t)) → Monotone l

/-- The conclusion of Theorem 4.2.3: `S` has a least element `x'`, and for each set `N'` of players
the game in which the players outside `N'` have the strategies of `x'` has a greatest and a least
equilibrium point; for the players in `N'` both increase with `N'`. (That these games are
supermodular is `claim_4_2_3_supermodular`.) -/
def Game.EntryMonotone [∀ i, Lattice (X i)] (G : Game ι X) : Prop :=
  ∃ x', IsLeast G.S x' ∧
  (∀ M : Set ι, (G.subgame M x').HasExtremeEquilibria) ∧
  ∀ (M M' : Set ι) (hM : M ⊆ M') (g : ∀ i : M, X i) (g' : ∀ i : M', X i),
    (IsGreatest {x | (G.subgame M x').IsEquilibrium x} g →
      IsGreatest {x | (G.subgame M' x').IsEquilibrium x} g' →
      ∀ (i : ι) (hi : i ∈ M), g ⟨i, hi⟩ ≤ g' ⟨i, hM hi⟩) ∧
    (IsLeast {x | (G.subgame M x').IsEquilibrium x} g →
      IsLeast {x | (G.subgame M' x').IsEquilibrium x} g' →
      ∀ (i : ι) (hi : i ∈ M), g ⟨i, hi⟩ ≤ g' ⟨i, hM hi⟩)

/-- The conclusion of Theorem 4.2.3 for the dual order: `S` has a greatest element `x'`, and for
each set `N'` of players the game in which the players outside `N'` have the strategies of `x'` has
a greatest and a least equilibrium point; for the players in `N'` both decrease if `N'`
increases. -/
def Game.EntryAntitone [∀ i, Lattice (X i)] (G : Game ι X) : Prop :=
  ∃ x', IsGreatest G.S x' ∧
  (∀ M : Set ι, (G.subgame M x').HasExtremeEquilibria) ∧
  ∀ (M M' : Set ι) (hM : M ⊆ M') (g : ∀ i : M, X i) (g' : ∀ i : M', X i),
    (IsGreatest {x | (G.subgame M x').IsEquilibrium x} g →
      IsGreatest {x | (G.subgame M' x').IsEquilibrium x} g' →
      ∀ (i : ι) (hi : i ∈ M), g' ⟨i, hM hi⟩ ≤ g ⟨i, hi⟩) ∧
    (IsLeast {x | (G.subgame M x').IsEquilibrium x} g →
      IsLeast {x | (G.subgame M' x').IsEquilibrium x} g' →
      ∀ (i : ι) (hi : i ∈ M), g' ⟨i, hM hi⟩ ≤ g ⟨i, hi⟩)

/-! ### Conditions for pairs of players -/

/-- `F(yᵢ, x₋ᵢ)` has increasing differences in `(yᵢ, x₋ᵢ)` on `×ᵢ Tᵢ`. -/
def IncreasingDiffOthers [∀ i, Preorder (X i)] (T : ∀ i, Set (X i)) (F : (∀ i, X i) → ℝ)
    (i : ι) : Prop :=
  ∀ a ∈ T i, ∀ b ∈ T i, a ≤ b → ∀ x ∈ Set.univ.pi T, ∀ z ∈ Set.univ.pi T,
    (∀ j, j ≠ i → x j ≤ z j) →
    F (Function.update x i b) - F (Function.update x i a) ≤
      F (Function.update z i b) - F (Function.update z i a)

/-- `F(x)` has increasing differences in `(xᵢ, xⱼ)` on `×ᵢ Tᵢ` for each `j ≠ i`. -/
def IncreasingDiffPairs [∀ i, Preorder (X i)] (T : ∀ i, Set (X i)) (F : (∀ i, X i) → ℝ)
    (i : ι) : Prop :=
  ∀ j, j ≠ i → ∀ w ∈ Set.univ.pi T, IncreasingDiffOn
    (fun a c => F (Function.update (Function.update w i a) j c)) (T i ×ˢ T j)

/-- `F(x)` is increasing in `xⱼ` on `×ᵢ Tᵢ` for each `j ≠ i`. -/
def IncreasingInOthers [∀ i, Preorder (X i)] (T : ∀ i, Set (X i)) (F : (∀ i, X i) → ℝ)
    (i : ι) : Prop :=
  ∀ j, j ≠ i → ∀ w ∈ Set.univ.pi T, MonotoneOn (fun c => F (Function.update w j c)) (T j)

/-- A function of the strategies of the players except `i` that increases with each of them is
increasing. The path from `x` to `z` changes one component at a time inside the product. -/
theorem box_monotone [Finite ι] [∀ i, Preorder (X i)] {T : ∀ i, Set (X i)}
    {φ : (∀ i, X i) → ℝ} {i : ι}
    (h : ∀ j, j ≠ i → ∀ w ∈ Set.univ.pi T, ∀ c ∈ T j, ∀ d ∈ T j, c ≤ d →
      φ (Function.update w j c) ≤ φ (Function.update w j d))
    (hi : ∀ w c, φ (Function.update w i c) = φ w) {x z : ∀ i, X i} (hx : x ∈ Set.univ.pi T)
    (hz : z ∈ Set.univ.pi T) (hxz : ∀ j, j ≠ i → x j ≤ z j) : φ x ≤ φ z := by
  cases nonempty_fintype ι
  have key : ∀ s : Finset ι, φ x ≤ φ (s.piecewise z x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      refine ih.trans ?_
      rw [Finset.piecewise_insert]
      by_cases hai : a = i
      · subst hai
        rw [hi]
      · have hw : s.piecewise z x ∈ Set.univ.pi T := fun j _ => by
          by_cases hj : j ∈ s
          · simpa [hj] using hz j trivial
          · simpa [hj] using hx j trivial
        have := h a hai _ hw (x a) (hx a trivial) (z a) (hz a trivial) (hxz a hai)
        have e : Function.update (s.piecewise z x) a (x a) = s.piecewise z x := by
          rw [Function.update_eq_self_iff]
          simp [ha]
        rwa [e] at this
  simpa using key Finset.univ

/-- Increasing differences in `(xᵢ, xⱼ)` for each `j ≠ i`, on a product of sets, give increasing
differences in `(xᵢ, x₋ᵢ)`. -/
theorem pairwise_increasingDiff [Finite ι] [∀ i, Preorder (X i)] {T : ∀ i, Set (X i)}
    {F : (∀ i, X i) → ℝ} {i : ι} (h : IncreasingDiffPairs T F i) :
    IncreasingDiffOthers T F i := by
  intro a ha b hb hab x hx z hz hxz
  refine box_monotone (φ := fun w => F (Function.update w i b) - F (Function.update w i a))
    (fun j hj w hw c hc d hd hcd => ?_) (fun w c => by simp) hx hz hxz
  have := h j hj w hw hab hcd ⟨ha, hc⟩ ⟨hb, hc⟩ ⟨ha, hd⟩ ⟨hb, hd⟩
  simp only at this ⊢
  rw [Function.update_comm hj, Function.update_comm hj, Function.update_comm hj,
    Function.update_comm hj]
  linarith

/-- A function that is increasing in `xⱼ` for each `j ≠ i`, on a product of sets, is increasing in
`x₋ᵢ`. -/
theorem increasingInOthers_le [Finite ι] [∀ i, Preorder (X i)] {T : ∀ i, Set (X i)}
    {F : (∀ i, X i) → ℝ} {i : ι} (h : IncreasingInOthers T F i) {a : X i} (ha : a ∈ T i)
    {x z : ∀ i, X i} (hx : x ∈ Set.univ.pi T) (hz : z ∈ Set.univ.pi T)
    (hxz : ∀ j, j ≠ i → x j ≤ z j) : F (Function.update x i a) ≤ F (Function.update z i a) := by
  refine box_monotone (T := T) (φ := fun w => F (Function.update w i a))
    (fun j hj w hw c hc d hd hcd => ?_) (fun w c => by simp) hx hz hxz
  have hw' : Function.update w i a ∈ Set.univ.pi T := fun k _ => by
    by_cases hk : k = i
    · subst hk; simpa using ha
    · simpa [hk] using hw k trivial
  have := h j hj _ hw' hc hd hcd
  simp only at this ⊢
  rwa [Function.update_comm hj, Function.update_comm hj]

/-! ### Games on a product of sets -/

/-- The game with the set of feasible joint strategies `×ᵢ Tᵢ`. -/
abbrev Game.box (T : ∀ i, Set (X i)) (f : ι → (∀ i, X i) → ℝ) : Game ι X := ⟨Set.univ.pi T, f⟩

/-- Replace the irrelevant own component of a point of `S₋ᵢ` by a feasible strategy. -/
theorem others_representative {G : Game ι X} {i : ι} {x : ∀ i, X i} (hx : x ∈ G.others i) :
    ∃ x' ∈ G.S, (∀ j, j ≠ i → x' j = x j) ∧
      ∀ y, Function.update x i y = Function.update x' i y := by
  obtain ⟨w, hw⟩ := hx
  exact ⟨_, hw, fun j hj => by simp [hj], fun y => by simp⟩

omit [DecidableEq ι] in
/-- The strategies of player `i` in a product. -/
theorem box_strategies {T : ∀ i, Set (X i)} {f : ι → (∀ i, X i) → ℝ} (i : ι) :
    (Game.box T f).strategies i ⊆ T i := by
  rintro _ ⟨x, hx, rfl⟩
  exact hx i trivial

omit [DecidableEq ι] in
/-- The game with `S = ×ᵢ Tᵢ` satisfies `S = ×ᵢ Sᵢ`. -/
theorem box_isProduct (T : ∀ i, Set (X i)) (f : ι → (∀ i, X i) → ℝ) : (Game.box T f).IsProduct :=
  Set.Subset.antisymm (fun x hx _ _ => ⟨x, hx, rfl⟩)
    fun _ hx i hi => box_strategies (f := f) i (hx i hi)

/-- The feasible strategies of player `i` in a product. -/
theorem box_feasible {T : ∀ i, Set (X i)} {f : ι → (∀ i, X i) → ℝ} (i : ι) (x : ∀ i, X i) :
    (Game.box T f).feasible i x ⊆ T i := fun _ hy =>
  box_strategies (f := f) i (Game.feasible_subset (Game.box T f) i x hy)

/-- A joint strategy in the product stays there if one strategy is changed. -/
theorem box_update {T : ∀ i, Set (X i)} {x : ∀ i, X i} (hx : x ∈ Set.univ.pi T) {i : ι} {y : X i}
    (hy : y ∈ T i) : Function.update x i y ∈ Set.univ.pi T := fun j _ => by
  by_cases hj : j = i
  · subst hj; simpa using hy
  · simpa [hj] using hx j trivial

/-- The conditions of a supermodular game, for `S = ×ᵢ Tᵢ`. -/
theorem box_supermodular [∀ i, Lattice (X i)] {T : ∀ i, Set (X i)} {f : ι → (∀ i, X i) → ℝ}
    (hT : ∀ i, IsSublattice (T i))
    (hsm : ∀ i, ∀ x ∈ Set.univ.pi T, SupermodularOn (fun y => f i (Function.update x i y)) (T i))
    (hd : ∀ i, IncreasingDiffOthers T (f i) i) : (Game.box T f).IsSupermodular := by
  refine ⟨⟨fun p hp q hq i hi => (hT i).supClosed (hp i hi) (hq i hi),
    fun p hp q hq i hi => (hT i).infClosed (hp i hi) (hq i hi)⟩, fun i x hx => ?_, ?_⟩
  · obtain ⟨x', hx', -, he⟩ := others_representative hx
    simp only [he]
    exact fun a ha b hb => hsm i x' hx' (box_strategies (f := f) i ha)
      (box_strategies (f := f) i hb)
  · intro i a ha b hb hab x hx z hz hxz
    obtain ⟨x', hx', hx1, he⟩ := others_representative hx
    obtain ⟨z', hz', hz1, he'⟩ := others_representative hz
    simp only [he, he']
    exact hd i a (box_strategies (f := f) i ha) b (box_strategies (f := f) i hb) hab x' hx' z' hz'
      fun j hj => by rw [hx1 j hj, hz1 j hj]; exact hxz j hj

/-- An order interval is a sublattice. -/
theorem box_Icc_sublattice {α : Type*} [Lattice α] (a b : α) : IsSublattice (Set.Icc a b) :=
  ⟨fun _ hp _ hq => ⟨le_sup_of_le_left hp.1, sup_le hp.2 hq.2⟩,
    fun _ hp _ hq => ⟨le_inf hp.1 hq.1, inf_le_of_left_le hp.2⟩⟩

/-! ### Payoffs that are supermodular in the joint strategy -/

/-- If each payoff function is supermodular in the joint strategy, then the game is supermodular
(Theorem 2.6.1). -/
theorem supermodular_of_joint [∀ i, Lattice (X i)] {G : Game ι X} (hS : IsSublattice G.S)
    (h : ∀ i, SupermodularOn (G.f i) Set.univ) : G.IsSupermodular := by
  refine ⟨hS, fun i x _ a _ b _ => ?_, fun i a _ b _ hab x _ z _ hxz => ?_⟩
  · have := h i (Set.mem_univ (Function.update x i a)) (Set.mem_univ (Function.update x i b))
    rwa [← Function.update_sup, ← Function.update_inf] at this
  · have hxz' : ∀ j, j ≠ i → Function.update x i b j ≤ Function.update z i a j := fun j hj => by
      simpa [hj] using hxz j hj
    have := h i (Set.mem_univ (Function.update x i b)) (Set.mem_univ (Function.update z i a))
    rw [Game.sup_eq_update hxz', Game.inf_eq_update hxz'] at this
    simp only [Function.update_self, Function.update_idem, sup_eq_left.2 hab,
      inf_eq_right.2 hab] at this
    linarith

/-! ### The dual order -/

/-- The same game with the dual order on each set of strategies. -/
def Game.dual (G : Game ι X) : Game ι fun i => (X i)ᵒᵈ := ⟨G.S, G.f⟩

/-- A supermodular game is supermodular for the dual order. -/
theorem Game.IsSupermodular.dual [∀ i, Lattice (X i)] {G : Game ι X} (h : G.IsSupermodular) :
    G.dual.IsSupermodular := by
  refine ⟨⟨fun p hp q hq => h.sublattice.infClosed hp hq,
    fun p hp q hq => h.sublattice.supClosed hp hq⟩, fun i x hx a ha b hb => ?_, ?_⟩
  · exact (h.supermodular i x hx ha hb).trans_eq (add_comm _ _)
  · intro i a ha b hb hab x hx z hz hxz
    have := h.increasingDiff i b hb a ha hab z hz x hx hxz
    change G.f i (Function.update x i b) - G.f i (Function.update x i a) ≤
      G.f i (Function.update z i b) - G.f i (Function.update z i a)
    linarith

/-- A quasisupermodular function is quasisupermodular for the dual order. -/
theorem quasisupermodular_dual {α : Type*} [Lattice α] {f : α → ℝ} {S : Set α}
    (h : QuasisupermodularOn f S) : QuasisupermodularOn (α := αᵒᵈ) f S := by
  intro a ha b hb
  have h1 := h (x := OrderDual.ofDual b) hb (y := OrderDual.ofDual a) ha
  rw [inf_comm, sup_comm] at h1
  exact ⟨fun k => not_lt.1 fun k' => (h1.2 k').not_ge k,
    fun k => not_le.1 fun k' => (h1.1 k').not_gt k⟩

/-- A quasisupermodular game is quasisupermodular for the dual order. -/
theorem Game.IsQuasisupermodular.dual [∀ i, Lattice (X i)] {G : Game ι X}
    (h : G.IsQuasisupermodular) : G.dual.IsQuasisupermodular := by
  refine ⟨⟨fun p hp q hq => h.sublattice.infClosed hp hq,
    fun p hp q hq => h.sublattice.supClosed hp hq⟩,
    fun i x hx => ?_, ?_⟩
  · have h1 := quasisupermodular_dual (h.quasisupermodular i x hx)
    exact h1
  intro i a ha b hb hab x hx z hz hxz
  have h1 := h.singleCrossing i b hb a ha hab z hz x hx hxz
  exact ⟨fun k => not_lt.1 fun k' => (h1.2 k').not_ge k,
    fun k => not_le.1 fun k' => (h1.1 k').not_gt k⟩

/-! ### Transformations and comparisons -/

/-- The equilibrium points do not change if each payoff function is replaced by a function that
orders the feasible joint strategies in the same way (Topkis, p. 197). -/
theorem equilibrium_transform {G H : Game ι X} (hS : G.S = H.S)
    (h : ∀ i, ∀ p ∈ G.S, ∀ q ∈ G.S, G.f i p ≤ G.f i q ↔ H.f i p ≤ H.f i q) (x : ∀ i, X i) :
    G.IsEquilibrium x ↔ H.IsEquilibrium x := by
  constructor
  · rintro ⟨hx, hm⟩
    refine ⟨hS ▸ hx, fun i y hy => (h i _ ?_ x hx).1 (hm i y ?_)⟩ <;>
    · change _ ∈ G.S
      rw [hS]; exact hy
  · rintro ⟨hx, hm⟩
    rw [← hS] at hx
    refine ⟨hx, fun i y hy => (h i _ hy x hx).2 (hm i y ?_)⟩
    change _ ∈ H.S
    rw [← hS]; exact hy

/-- Two equilibrium points `l ≤ e` of a game with `S = ×ᵢ Tᵢ`. If each payoff decreases with the
strategies of the other players, then each player prefers `l`; if each payoff increases with the
strategies of the other players, then each player prefers `e`. -/
theorem equilibrium_preferred [∀ i, Preorder (X i)] {T : ∀ i, Set (X i)}
    {f : ι → (∀ i, X i) → ℝ} {l e : ∀ i, X i} (hl : (Game.box T f).IsEquilibrium l)
    (he : (Game.box T f).IsEquilibrium e) (hle : l ≤ e) :
    ((∀ i, ∀ x ∈ Set.univ.pi T, ∀ z ∈ Set.univ.pi T, x i = z i → x ≤ z → f i z ≤ f i x) →
      ∀ i, f i e ≤ f i l) ∧
    ((∀ i, ∀ x ∈ Set.univ.pi T, ∀ z ∈ Set.univ.pi T, x i = z i → x ≤ z → f i x ≤ f i z) →
      ∀ i, f i l ≤ f i e) := by
  refine ⟨fun h i => ?_, fun h i => ?_⟩
  · have h1 : Function.update l i (e i) ∈ Set.univ.pi T := box_update hl.1 (he.1 i trivial)
    refine (h i _ h1 e he.1 (by simp) fun j => ?_).trans (hl.2 i (e i) h1)
    by_cases hj : j = i
    · subst hj; simp
    · simpa [hj] using hle j
  · have h1 : Function.update e i (l i) ∈ Set.univ.pi T := box_update he.1 (hl.1 i trivial)
    refine (h i l hl.1 _ h1 (by simp) fun j => ?_).trans (he.2 i (l i) h1)
    by_cases hj : j = i
    · subst hj; simp
    · simpa [hj] using hle j

/-! ### Semicontinuity -/

/-- The negative of a lower semicontinuous function is upper semicontinuous. -/
theorem usc_neg {α : Type*} [TopologicalSpace α] {f : α → ℝ} {s : Set α}
    (h : LowerSemicontinuousOn f s) : UpperSemicontinuousOn (fun x => -f x) s := by
  intro x hx r hr
  filter_upwards [h x hx (-r) (by linarith)] with y hy
  linarith

/-- The product of a nonnegative continuous function and an upper semicontinuous function is upper
semicontinuous. -/
theorem usc_mul {α : Type*} [TopologicalSpace α] {c f : α → ℝ} {s : Set α}
    (hc : ContinuousOn c s) (h0 : ∀ x ∈ s, 0 ≤ c x) (h : UpperSemicontinuousOn f s) :
    UpperSemicontinuousOn (fun x => c x * f x) s := by
  intro x hx r hr
  have h1 : Filter.Tendsto (fun e : ℝ => c x * (f x + e)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (c x * (f x + 0))) :=
    ((continuous_const.mul (continuous_const.add continuous_id)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  rw [add_zero] at h1
  obtain ⟨e, he, he0⟩ := ((h1.eventually (gt_mem_nhds hr)).and self_mem_nhdsWithin).exists
  have he0' : (0 : ℝ) < e := he0
  have h2 : Filter.Tendsto (fun y => c y * (f x + e)) (nhdsWithin x s)
      (nhds (c x * (f x + e))) := (hc x hx).mul_const _
  filter_upwards [h2.eventually (gt_mem_nhds he), h x hx (f x + e) (by linarith),
    self_mem_nhdsWithin] with y h3 h4 hy
  exact (mul_le_mul_of_nonneg_left h4.le (h0 y hy)).trans_lt h3

/-- The logarithm of a positive upper semicontinuous function is upper semicontinuous. -/
theorem usc_log {α : Type*} [TopologicalSpace α] {f : α → ℝ} {s : Set α}
    (h0 : ∀ x ∈ s, 0 < f x) (h : UpperSemicontinuousOn f s) :
    UpperSemicontinuousOn (fun x => Real.log (f x)) s := by
  intro x hx r hr
  filter_upwards [h x hx (Real.exp r) ((Real.log_lt_iff_lt_exp (h0 x hx)).1 hr),
    self_mem_nhdsWithin] with y h3 hy
  exact (Real.log_lt_iff_lt_exp (h0 y hy)).2 h3

/-! ### Application of the theory -/

variable [∀ i, Lattice (X i)]

/-- Theorem 4.2.2 for a finite set `S` that does not depend on `t`, without topology. -/
theorem parametric_finite [Finite ι] {τ : Type*} [Preorder τ] {S : Set (∀ i, X i)}
    {f : τ → ι → (∀ i, X i) → ℝ} (hG : ∀ t, (Game.mk S (f t)).IsSupermodular)
    (hne : S.Nonempty) (hfin : S.Finite)
    (hdt : ∀ i, ∀ x, IncreasingDiffOn (fun y t => f t i (Function.update x i y)) Set.univ) :
    EquilibriaMonotone fun t => Game.mk S (f t) := by
  let _ : ∀ i, TopologicalSpace (X i) := fun _ => ⊥
  have _ : ∀ i, DiscreteTopology (X i) := fun _ => ⟨rfl⟩
  have _ : ∀ i, OrderClosedTopology (X i) := fun _ => ⟨isClosed_discrete _⟩
  exact theorem_4_2_2_common hG hne hfin.isCompact
    (fun t i x _ => (continuous_of_discreteTopology.continuousOn).upperSemicontinuousOn)
    fun t i x _ _ _ _ _ h1 h2 _ _ _ _ => hdt i x h1 h2 trivial trivial trivial trivial

/-- Theorem 4.2.3 for a finite set `S`, without topology. -/
theorem entry_finite [Finite ι] {G : Game ι X} (hG : G.IsSupermodular) (hne : G.S.Nonempty)
    (hfin : G.S.Finite) : G.EntryMonotone := by
  let _ : ∀ i, TopologicalSpace (X i) := fun _ => ⊥
  have _ : ∀ i, DiscreteTopology (X i) := fun _ => ⟨rfl⟩
  have _ : ∀ i, OrderClosedTopology (X i) := fun _ => ⟨isClosed_discrete _⟩
  obtain ⟨x', hx', -, h⟩ := theorem_4_2_3 hG hne hfin.isCompact fun i x _ =>
    (continuous_of_discreteTopology.continuousOn).upperSemicontinuousOn
  exact ⟨x', hx', h⟩

variable [∀ i, TopologicalSpace (X i)] [∀ i, OrderClosedTopology (X i)]

/-- **Theorem 4.2.3 for the dual order** (used on p. 197): the players outside `N'` have the
strategies of the greatest element of `S`, and the greatest and the least equilibrium points
decrease if players are added. -/
theorem entry_dual [Finite ι] {G : Game ι X} (hG : G.IsSupermodular)
    (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    G.EntryAntitone := by
  obtain ⟨x', hx', -, h2, h3⟩ := theorem_4_2_3 (X := fun i => (X i)ᵒᵈ) hG.dual hne hc husc
  exact ⟨x', hx', fun M => ⟨(h2 M).2, (h2 M).1⟩,
    fun M M' hM g g' => ⟨(h3 M M' hM g g').2, (h3 M M' hM g g').1⟩⟩

/-- The form of `entry_dual` for quasisupermodular games with `S = ×ᵢ Sᵢ`. -/
theorem entry_dual_quasi {G : Game ι X} (hG : G.IsQuasisupermodular) (hP : G.IsProduct)
    (hne : G.S.Nonempty) (hc : IsCompact G.S)
    (husc : ∀ i, ∀ x ∈ G.others i,
      UpperSemicontinuousOn (fun y => G.f i (Function.update x i y)) (G.feasible i x)) :
    G.EntryAntitone := by
  obtain ⟨x', hx', -, h2, h3⟩ :=
    theorem_4_2_3_quasi (X := fun i => (X i)ᵒᵈ) hG.dual hP hne hc husc
  exact ⟨x', hx', fun M => ⟨(h2 M).2, (h2 M).1⟩,
    fun M M' hM g g' => ⟨(h3 M M' hM g g').2, (h3 M M' hM g g').1⟩⟩

/-- The set `×ᵢ Tᵢ` is nonempty and compact. -/
theorem box_regular {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    {T : ∀ i, Set (X i)} (hne : ∀ i, (T i).Nonempty) (hc : ∀ i, IsCompact (T i)) :
    (Set.univ.pi T).Nonempty ∧ IsCompact (Set.univ.pi T) :=
  ⟨Set.univ_pi_nonempty_iff.2 hne, isCompact_univ_pi hc⟩

omit [∀ i, Lattice (X i)] [∀ i, OrderClosedTopology (X i)] in
/-- Upper semicontinuity in the own strategy, for `S = ×ᵢ Tᵢ`. -/
theorem box_usc {T : ∀ i, Set (X i)} {f : ι → (∀ i, X i) → ℝ}
    (husc : ∀ i, ∀ x ∈ Set.univ.pi T,
      UpperSemicontinuousOn (fun y => f i (Function.update x i y)) (T i)) :
    ∀ i, ∀ x ∈ (Game.box T f).others i, UpperSemicontinuousOn
      (fun y => f i (Function.update x i y)) ((Game.box T f).feasible i x) := by
  intro i x hx
  obtain ⟨x', hx', -, he⟩ := others_representative hx
  simp only [he]
  exact (husc i x' hx').mono (box_feasible i x)

/-- Theorem 4.2.1 for `S = ×ᵢ Tᵢ`. -/
theorem box_equilibria [Finite ι] {T : ∀ i, Set (X i)} {f : ι → (∀ i, X i) → ℝ}
    (hG : (Game.box T f).IsSupermodular) (hne : ∀ i, (T i).Nonempty) (hc : ∀ i, IsCompact (T i))
    (husc : ∀ i, ∀ x ∈ Set.univ.pi T,
      UpperSemicontinuousOn (fun y => f i (Function.update x i y)) (T i)) :
    (Game.box T f).HasExtremeEquilibria :=
  (theorem_4_2_1 hG (box_regular hne hc).1 (box_regular hne hc).2 (box_usc husc)).2.2

/-- Theorem 4.2.3 for `S = ×ᵢ Tᵢ`. -/
theorem box_entry [Finite ι] {T : ∀ i, Set (X i)} {f : ι → (∀ i, X i) → ℝ}
    (hG : (Game.box T f).IsSupermodular) (hne : ∀ i, (T i).Nonempty) (hc : ∀ i, IsCompact (T i))
    (husc : ∀ i, ∀ x ∈ Set.univ.pi T,
      UpperSemicontinuousOn (fun y => f i (Function.update x i y)) (T i)) :
    (Game.box T f).EntryMonotone := by
  obtain ⟨x', hx', -, h⟩ :=
    theorem_4_2_3 hG (box_regular hne hc).1 (box_regular hne hc).2 (box_usc husc)
  exact ⟨x', hx', h⟩

/-- Theorem 4.2.2 for a set `S = ×ᵢ Tᵢ` that does not depend on `t`. -/
theorem box_parametric [Finite ι] {τ : Type*} [Preorder τ] {T : ∀ i, Set (X i)}
    {f : τ → ι → (∀ i, X i) → ℝ} (hG : ∀ t, (Game.box T (f t)).IsSupermodular)
    (hne : ∀ i, (T i).Nonempty) (hc : ∀ i, IsCompact (T i))
    (husc : ∀ t i, ∀ x ∈ Set.univ.pi T,
      UpperSemicontinuousOn (fun y => f t i (Function.update x i y)) (T i))
    (hdt : ∀ i, ∀ x ∈ Set.univ.pi T, IncreasingDiffOn
      (fun y t => f t i (Function.update x i y)) (T i ×ˢ Set.univ)) :
    EquilibriaMonotone fun t => Game.box T (f t) := by
  refine theorem_4_2_2_common hG (box_regular hne hc).1 (box_regular hne hc).2
    (fun t => box_usc (husc t)) fun t i x hx => ?_
  obtain ⟨x', hx', -, he⟩ := others_representative hx
  simp only [he]
  exact fun a b s u h1 h2 ha hb hc hd => hdt i x' hx' h1 h2
    ⟨box_strategies (f := f t) i ha.1, trivial⟩ ⟨box_strategies (f := f t) i hb.1, trivial⟩
    ⟨box_strategies (f := f t) i hc.1, trivial⟩ ⟨box_strategies (f := f t) i hd.1, trivial⟩

end Topkis.SupermodularGames
