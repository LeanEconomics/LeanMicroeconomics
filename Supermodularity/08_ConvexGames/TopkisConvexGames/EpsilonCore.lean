/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Data.EReal.Operations
import TopkisConvexGames.CoreExtremePoints

/-!
# The `g`-`ε`-core

Topkis, *Supermodularity and Complementarity*, pp. 218-220 with Theorem 5.2.5.

For `g ∅ = g N = 0` the game `epsGame f g ε` has the characteristic function `f S + ε g S`, and its
core is the `g`-`ε`-core of `f`.

* `claim_5_2_epsCore_payoff`: what a vector of the `g`-`ε`-core gives to the coalitions.
* `epsOne`, `epsTwo`: the bounds of the theorem, in the extended real numbers, since the book gives
  the minimum of an empty collection the value `+∞`; `epsOne_attained`, `epsTwo_attained` show that
  otherwise they are minima.
* `theorem_5_2_5`: `epsGame f g ε` is supermodular exactly when `ε ≤ min (epsOne f g) (epsTwo f g)`.
* `claim_5_2_largest_epsilon`: the bound is the largest `ε ≥ 0` for which the game is convex.
* `claim_5_2_epsCore_extremePoints`, `claim_5_2_epsCore_above`: the greedy algorithm for the
  `g`-`ε`-core below and above the bound.
* `claim_5_2_interior_one`, `claim_5_2_interior_card`: the two natural examples of `g`.
* `claim_5_2_negative_epsilon`: the assumption `ε ≥ 0` cannot be dropped.
* `claim_5_2_epsGame_not_cooperative`: `f + ε g` need not be superadditive.
-/

namespace Topkis.ConvexGames

open Topkis.SupermodularFunctions

variable {ι : Type*} [Fintype ι]

/-- The characteristic function `f_{g,ε} = f + ε g` (Topkis, p. 218). -/
def epsGame (f g : Finset ι → ℝ) (ε : ℝ) (S : Finset ι) : ℝ :=
  f S + ε * g S

/-- The **`g`-`ε`-core** of `f` (Topkis, p. 218). -/
def epsCore (f g : Finset ι → ℝ) (ε : ℝ) : Set (ι → ℝ) :=
  core (epsGame f g ε)

variable [DecidableEq ι]

/-- The assumption of Theorem 5.2.5 on `g` (Topkis, p. 218): `g ∅ = g N = 0`, and `g` is
supermodular on every collection of coalitions that is closed under union and intersection and
contains neither `∅` nor `N`. -/
structure IsInteriorSupermodular (g : Finset ι → ℝ) : Prop where
  empty : g ∅ = 0
  univ : g Finset.univ = 0
  supermodular : ∀ 𝒳 : Set (Finset ι), (∀ S ∈ 𝒳, ∀ T ∈ 𝒳, S ∪ T ∈ 𝒳) →
    (∀ S ∈ 𝒳, ∀ T ∈ 𝒳, S ∩ T ∈ 𝒳) → ∅ ∉ 𝒳 → Finset.univ ∉ 𝒳 → SupermodularOn g 𝒳

omit [DecidableEq ι] in
/-- **Topkis, p. 218**: a vector of the `g`-`ε`-core gives to each coalition `S` a payoff that
exceeds `f S` by at least `ε g S`; for `ε ≥ 0` and `g ≥ 0` the `g`-`ε`-core is a subset of the
core, if `g N = 0`. -/
theorem claim_5_2_epsCore_payoff {f g : Finset ι → ℝ} {ε : ℝ} :
    (∀ y ∈ epsCore f g ε, ∀ S, ε * g S ≤ ∑ i ∈ S, y i - f S) ∧
      (0 ≤ ε → (∀ S, 0 ≤ g S) → g Finset.univ = 0 → epsCore f g ε ⊆ core f) := by
  have h1 : ∀ y ∈ epsCore f g ε, ∀ S, ε * g S ≤ ∑ i ∈ S, y i - f S := fun y hy S => by
    have := (mem_core.1 hy).2 S
    simp only [epsGame] at this
    linarith
  refine ⟨h1, fun hε hg hN y hy => mem_core.2 ⟨?_, fun S => ?_⟩⟩
  · rw [(mem_core.1 hy).1, epsGame, hN, mul_zero, add_zero]
  · linarith [h1 y hy S, mul_nonneg hε (hg S)]

/-! ### The bounds -/

omit [Fintype ι] in
/-- The second difference of `f` at the empty coalition: `f {i, j} + f ∅ - f {i} - f {j}`. -/
def bottomDiff (f : Finset ι → ℝ) (i j : ι) : ℝ :=
  f {i, j} + f ∅ - f {i} - f {j}

/-- The second difference of `f` at the full coalition:
`f N + f (N \ {i, j}) - f (N \ {j}) - f (N \ {i})`. -/
def topDiff (f : Finset ι → ℝ) (i j : ι) : ℝ :=
  f Finset.univ + f (Finset.univ \ {i, j}) - f (Finset.univ \ {j}) - f (Finset.univ \ {i})

omit [Fintype ι] in
/-- The bound `ε₁` of Theorem 5.2.5 (Topkis, p. 218), equal to `+∞` if no pair of players
qualifies. -/
noncomputable def epsOne (f g : Finset ι → ℝ) : EReal :=
  ⨅ p : ι × ι, ⨅ _ : p.1 ≠ p.2 ∧ bottomDiff g p.1 p.2 < 0,
    ((-bottomDiff f p.1 p.2 / bottomDiff g p.1 p.2 : ℝ) : EReal)

/-- The bound `ε₂` of Theorem 5.2.5 (Topkis, p. 219), equal to `+∞` if no pair of players
qualifies. -/
noncomputable def epsTwo (f g : Finset ι → ℝ) : EReal :=
  ⨅ p : ι × ι, ⨅ _ : p.1 ≠ p.2 ∧ topDiff g p.1 p.2 < 0,
    ((-topDiff f p.1 p.2 / topDiff g p.1 p.2 : ℝ) : EReal)

omit [Fintype ι] [DecidableEq ι] in
/-- An infimum over the elements with a property in a finite type is a minimum, or there is no such
element and it is `+∞`. -/
theorem finite_iInf_attained {κ : Type*} [Finite κ] (P : κ → Prop) (r : κ → ℝ) :
    ((∀ k, ¬ P k) ∧ (⨅ k, ⨅ _ : P k, (r k : EReal)) = ⊤) ∨
      ∃ k, P k ∧ (⨅ k, ⨅ _ : P k, (r k : EReal)) = r k := by
  by_cases h : ∃ k, P k
  · right
    obtain ⟨k, hk, hmin⟩ := Set.exists_min_image {k | P k} r (Set.toFinite _) h
    exact ⟨k, hk, le_antisymm (iInf₂_le k hk)
      (le_iInf₂ fun l hl => EReal.coe_le_coe_iff.2 (hmin l hl))⟩
  · left
    rw [not_exists] at h
    exact ⟨h, by simp [h]⟩

omit [Fintype ι] in
/-- `ε₁` is a minimum, or `+∞` when no pair of players qualifies. -/
theorem epsOne_attained [Finite ι] (f g : Finset ι → ℝ) :
    ((∀ p : ι × ι, ¬ (p.1 ≠ p.2 ∧ bottomDiff g p.1 p.2 < 0)) ∧ epsOne f g = ⊤) ∨
      ∃ p : ι × ι, (p.1 ≠ p.2 ∧ bottomDiff g p.1 p.2 < 0) ∧
        epsOne f g = ((-bottomDiff f p.1 p.2 / bottomDiff g p.1 p.2 : ℝ) : EReal) :=
  finite_iInf_attained (fun p : ι × ι => p.1 ≠ p.2 ∧ bottomDiff g p.1 p.2 < 0)
    fun p => -bottomDiff f p.1 p.2 / bottomDiff g p.1 p.2

/-- `ε₂` is a minimum, or `+∞` when no pair of players qualifies. -/
theorem epsTwo_attained (f g : Finset ι → ℝ) :
    ((∀ p : ι × ι, ¬ (p.1 ≠ p.2 ∧ topDiff g p.1 p.2 < 0)) ∧ epsTwo f g = ⊤) ∨
      ∃ p : ι × ι, (p.1 ≠ p.2 ∧ topDiff g p.1 p.2 < 0) ∧
        epsTwo f g = ((-topDiff f p.1 p.2 / topDiff g p.1 p.2 : ℝ) : EReal) :=
  finite_iInf_attained (fun p : ι × ι => p.1 ≠ p.2 ∧ topDiff g p.1 p.2 < 0)
    fun p => -topDiff f p.1 p.2 / topDiff g p.1 p.2

omit [Fintype ι] [DecidableEq ι] in
/-- For `ε ≥ 0` and `F ≥ 0`, the inequality `F + ε G ≥ 0` matters only for `G < 0`, where it is an
upper bound for `ε`. -/
theorem eps_bound_iff {F G ε : ℝ} (hF : 0 ≤ F) (hε : 0 ≤ ε) :
    0 ≤ F + ε * G ↔ (G < 0 → ε ≤ -F / G) := by
  rcases lt_or_ge G 0 with hG | hG
  · rw [le_div_iff_of_neg hG]
    exact ⟨fun h _ => by linarith, fun h => by linarith [h hG]⟩
  · exact ⟨fun _ h => absurd h (not_lt.2 hG), fun _ => add_nonneg hF (mul_nonneg hε hG)⟩

/-! ### Theorem 5.2.5 -/

omit [Fintype ι] in
/-- The second difference of a convex game at the empty coalition is not negative. -/
theorem bottomDiff_nonneg {f : Finset ι → ℝ} (h : SupermodularOn f Set.univ) {i j : ι}
    (hij : i ≠ j) : 0 ≤ bottomDiff f i j := by
  have := supermodularOn_finset_iff_pair.1 h ∅ i j hij (Finset.notMem_empty i)
    (Finset.notMem_empty j)
  simp only [insert_empty_eq] at this
  rw [bottomDiff]
  linarith

/-- The sets in the second difference at the full coalition. -/
theorem topDiff_sets {i j : ι} (hij : i ≠ j) :
    insert i (Finset.univ \ {i, j}) = Finset.univ \ {j} ∧
      insert j (Finset.univ \ {i, j}) = Finset.univ \ {i} ∧
        insert i (insert j (Finset.univ \ {i, j})) = Finset.univ := by
  refine ⟨?_, ?_, ?_⟩ <;> ext k <;> by_cases h1 : k = i <;> by_cases h2 : k = j <;>
    simp_all

/-- The second difference of a convex game at the full coalition is not negative. -/
theorem topDiff_nonneg {f : Finset ι → ℝ} (h : SupermodularOn f Set.univ) {i j : ι}
    (hij : i ≠ j) : 0 ≤ topDiff f i j := by
  have := supermodularOn_finset_iff_pair.1 h (Finset.univ \ {i, j}) i j hij (by simp) (by simp)
  obtain ⟨h1, h2, h3⟩ := topDiff_sets hij
  rw [h3, h1, h2] at this
  rw [topDiff]
  linarith

/-- Away from `∅` and `N` the second differences of `g` are not negative. -/
theorem IsInteriorSupermodular.pair {g : Finset ι → ℝ} (hg : IsInteriorSupermodular g)
    {A : Finset ι} {i j : ι} (hij : i ≠ j) (hi : i ∉ A) (hj : j ∉ A) (hA : A ≠ ∅)
    (hN : insert i (insert j A) ≠ Finset.univ) :
    g (insert i A) + g (insert j A) ≤ g (insert i (insert j A)) + g A := by
  have e1 : insert i A ∪ insert j A = insert i (insert j A) := by
    ext k; simp only [Finset.mem_union, Finset.mem_insert]; tauto
  have e2 : insert i A ∩ insert j A = A := by
    ext k
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | h1, rfl | h2⟩
      · exact absurd rfl hij
      · exact h2
      · exact h1
      · exact h1
    · exact fun h => ⟨Or.inr h, Or.inr h⟩
  have h := hg.supermodular {S | A ⊆ S ∧ S ⊆ insert i (insert j A)}
    (fun S hS T hT => ⟨hS.1.trans Finset.subset_union_left, Finset.union_subset hS.2 hT.2⟩)
    (fun S hS T hT => ⟨Finset.subset_inter hS.1 hT.1, Finset.inter_subset_left.trans hS.2⟩)
    (fun h => hA (Finset.subset_empty.1 h.1)) (fun h => hN (Finset.univ_subset_iff.1 h.2))
    (x := insert i A) ⟨Finset.subset_insert i A, Finset.insert_subset_insert i
      (Finset.subset_insert j A)⟩ (y := insert j A) ⟨Finset.subset_insert j A,
      Finset.subset_insert i _⟩
  change _ ≤ g (insert i A ∪ insert j A) + g (insert i A ∩ insert j A) at h
  rwa [e1, e2] at h

/-- **Theorem 5.2.5** (Topkis, pp. 218-219): let `f` be a convex game, let `g` be supermodular on
every collection of coalitions that is closed under union and intersection and contains neither `∅`
nor `N`, with `g ∅ = g N = 0`, and let `ε ≥ 0`. Then `f + ε g` is supermodular if and only if
`ε ≤ min {ε₁, ε₂}`. -/
theorem theorem_5_2_5 {f g : Finset ι → ℝ} (hf : IsConvexGame f) (hg : IsInteriorSupermodular g)
    {ε : ℝ} (hε : 0 ≤ ε) : SupermodularOn (epsGame f g ε) Set.univ ↔
      (ε : EReal) ≤ min (epsOne f g) (epsTwo f g) := by
  have h1 : (ε : EReal) ≤ epsOne f g ↔ ∀ i j : ι, i ≠ j →
      0 ≤ bottomDiff f i j + ε * bottomDiff g i j := by
    simp only [epsOne, le_iInf_iff, EReal.coe_le_coe_iff, Prod.forall, and_imp]
    exact forall₃_congr fun i j hij => (eps_bound_iff (bottomDiff_nonneg hf.supermodular hij)
      hε).symm
  have h2 : (ε : EReal) ≤ epsTwo f g ↔ ∀ i j : ι, i ≠ j →
      0 ≤ topDiff f i j + ε * topDiff g i j := by
    simp only [epsTwo, le_iInf_iff, EReal.coe_le_coe_iff, Prod.forall, and_imp]
    exact forall₃_congr fun i j hij => (eps_bound_iff (topDiff_nonneg hf.supermodular hij)
      hε).symm
  have e1 : ∀ i j, bottomDiff (epsGame f g ε) i j = bottomDiff f i j + ε * bottomDiff g i j :=
    fun i j => by simp only [bottomDiff, epsGame]; ring
  have e2 : ∀ i j, topDiff (epsGame f g ε) i j = topDiff f i j + ε * topDiff g i j :=
    fun i j => by simp only [topDiff, epsGame]; ring
  rw [le_min_iff, h1, h2]
  constructor
  · exact fun h => ⟨fun i j hij => e1 i j ▸ bottomDiff_nonneg h hij,
      fun i j hij => e2 i j ▸ topDiff_nonneg h hij⟩
  · rintro ⟨h3, h4⟩
    rw [supermodularOn_finset_iff_pair]
    intro A i j hij hi hj
    by_cases hA : A = ∅
    · have := h3 i j hij
      rw [← e1, bottomDiff] at this
      subst hA
      simp only [insert_empty_eq]
      linarith
    by_cases hN : insert i (insert j A) = Finset.univ
    · have hA' : A = Finset.univ \ {i, j} := by
        ext k
        have := Finset.ext_iff.1 hN k
        by_cases h5 : k = i
        · simp [h5, hi]
        by_cases h6 : k = j
        · simp [h6, hj]
        simpa [h5, h6] using this
      have := h4 i j hij
      rw [← e2, topDiff] at this
      obtain ⟨h5, h6, h7⟩ := topDiff_sets hij
      rw [hA', h7, h5, h6]
      linarith
    · have h5 := supermodularOn_finset_iff_pair.1 hf.supermodular A i j hij hi hj
      have h6 := mul_le_mul_of_nonneg_left (hg.pair hij hi hj hA hN) hε
      simp only [epsGame]
      linarith

/-- Theorem 5.2.5 for games: under its assumptions `f + ε g` is a convex game exactly when
`ε ≤ min {ε₁, ε₂}`. -/
theorem theorem_5_2_5_convexGame {f g : Finset ι → ℝ} (hf : IsConvexGame f)
    (hg : IsInteriorSupermodular g) {ε : ℝ} (hε : 0 ≤ ε) :
    IsConvexGame (epsGame f g ε) ↔ (ε : EReal) ≤ min (epsOne f g) (epsTwo f g) := by
  rw [← theorem_5_2_5 hf hg hε]
  exact ⟨fun h => h.supermodular, fun h => ⟨by simp [epsGame, hf.empty, hg.empty], h⟩⟩

/-- **Topkis, p. 218**: Theorem 5.2.5 gives the largest `ε` for which `f + ε g` is a convex game. If
the bound is `+∞`, all `ε ≥ 0` qualify; otherwise the bound is a real number `≥ 0`, and it is the
greatest `ε ≥ 0` that qualifies. -/
theorem claim_5_2_largest_epsilon {f g : Finset ι → ℝ} (hf : IsConvexGame f)
    (hg : IsInteriorSupermodular g) :
    (min (epsOne f g) (epsTwo f g) = ⊤ ∧ ∀ ε, 0 ≤ ε → IsConvexGame (epsGame f g ε)) ∨
      ∃ e : ℝ, min (epsOne f g) (epsTwo f g) = e ∧
        IsGreatest {ε | 0 ≤ ε ∧ IsConvexGame (epsGame f g ε)} e := by
  have hreal : ∀ e : ℝ, min (epsOne f g) (epsTwo f g) = e →
      IsGreatest {ε | 0 ≤ ε ∧ IsConvexGame (epsGame f g ε)} e := fun e he => by
    have h0 : (0 : ℝ) ≤ e := by
      have h1 := (theorem_5_2_5 hf hg le_rfl).1 (by
        have : epsGame f g 0 = f := funext fun S => by simp [epsGame]
        rw [this]
        exact hf.supermodular)
      rw [he] at h1
      exact EReal.coe_le_coe_iff.1 h1
    refine ⟨⟨h0, (theorem_5_2_5_convexGame hf hg h0).2 he.ge⟩, fun ε hε => ?_⟩
    have := (theorem_5_2_5_convexGame hf hg hε.1).1 hε.2
    rw [he] at this
    exact EReal.coe_le_coe_iff.1 this
  rcases min_choice (epsOne f g) (epsTwo f g) with h | h
  · rcases epsOne_attained f g with ⟨_, h1⟩ | ⟨p, _, h1⟩
    · left
      rw [h, h1]
      refine ⟨rfl, fun ε hε => (theorem_5_2_5_convexGame hf hg hε).2 ?_⟩
      rw [h, h1]; exact le_top
    · exact Or.inr ⟨_, h.trans h1, hreal _ (h.trans h1)⟩
  · rcases epsTwo_attained f g with ⟨_, h1⟩ | ⟨p, _, h1⟩
    · left
      rw [h, h1]
      refine ⟨rfl, fun ε hε => (theorem_5_2_5_convexGame hf hg hε).2 ?_⟩
      rw [h, h1]; exact le_top
    · exact Or.inr ⟨_, h.trans h1, hreal _ (h.trans h1)⟩

/-- **Topkis, p. 218**: for `0 ≤ ε ≤ min {ε₁, ε₂}` the greedy algorithm for `f + ε g` generates all
extreme points of the `g`-`ε`-core. -/
theorem claim_5_2_epsCore_extremePoints {f g : Finset ι → ℝ} (hf : IsConvexGame f)
    (hg : IsInteriorSupermodular g) {ε : ℝ} (hε : 0 ≤ ε)
    (h : (ε : EReal) ≤ min (epsOne f g) (epsTwo f g)) : (epsCore f g ε).extremePoints ℝ =
      Set.range fun π : Fin (Fintype.card ι) ≃ ι => greedy (epsGame f g ε) π :=
  theorem_5_2_4_a ((theorem_5_2_5_convexGame hf hg hε).2 h)

/-- **Topkis, p. 218**: if `ε` is above the bound of Theorem 5.2.5, then `f + ε g` is not a convex
game, and the `g`-`ε`-core does not contain all vectors generated by the greedy algorithm for
`f + ε g`. -/
theorem claim_5_2_epsCore_above {f g : Finset ι → ℝ} (hf : IsConvexGame f)
    (hg : IsInteriorSupermodular g) {ε : ℝ} (hε : 0 ≤ ε)
    (h : min (epsOne f g) (epsTwo f g) < (ε : EReal)) : ¬ IsConvexGame (epsGame f g ε) ∧
      ∃ π : Fin (Fintype.card ι) ≃ ι, greedy (epsGame f g ε) π ∉ epsCore f g ε := by
  have h1 : ¬ IsConvexGame (epsGame f g ε) := fun h2 =>
    absurd ((theorem_5_2_5_convexGame hf hg hε).1 h2) (not_le.2 h)
  refine ⟨h1, ?_⟩
  by_contra h2
  exact h1 (theorem_5_2_3 fun π => not_not.1 (not_exists.1 h2 π))

/-! ### Examples of `g` -/

/-- The function equal to `φ` on the coalitions other than `∅` and `N`, and `0` on these two. -/
def interiorGame (φ : Finset ι → ℝ) (S : Finset ι) : ℝ :=
  if S = ∅ ∨ S = Finset.univ then 0 else φ S

/-- A function that is supermodular on all coalitions, changed to `0` at `∅` and `N`, satisfies the
assumption of Theorem 5.2.5. -/
theorem interiorGame_isInteriorSupermodular {φ : Finset ι → ℝ}
    (h : SupermodularOn φ Set.univ) : IsInteriorSupermodular (interiorGame φ) where
  empty := by simp [interiorGame]
  univ := by simp [interiorGame]
  supermodular 𝒳 hU hI h0 hN := by
    have e : ∀ S ∈ 𝒳, interiorGame φ S = φ S := fun S hS => by
      have h1 : S ≠ ∅ := fun e => h0 (e ▸ hS)
      have h2 : S ≠ Finset.univ := fun e => hN (e ▸ hS)
      simp [interiorGame, h1, h2]
    intro S hS T hT
    change _ ≤ interiorGame φ (S ∪ T) + interiorGame φ (S ∩ T)
    rw [e S hS, e T hT, e _ (hU S hS T hT), e _ (hI S hS T hT)]
    exact h (Set.mem_univ S) (Set.mem_univ T)

/-- **Topkis, p. 218**: the example `g S = 1` for `1 ≤ |S| ≤ n - 1`. -/
theorem claim_5_2_interior_one :
    IsInteriorSupermodular (interiorGame fun _ : Finset ι => (1 : ℝ)) :=
  interiorGame_isInteriorSupermodular fun _ _ _ _ => le_rfl

/-- **Topkis, p. 218**: the example `g S = |S|` for `1 ≤ |S| ≤ n - 1`. -/
theorem claim_5_2_interior_card :
    IsInteriorSupermodular (interiorGame fun S : Finset ι => (S.card : ℝ)) :=
  interiorGame_isInteriorSupermodular fun S _ T _ => by
    change (S.card : ℝ) + T.card ≤ ((S ∪ T).card : ℝ) + ((S ∩ T).card : ℝ)
    exact_mod_cast (Finset.card_union_add_card_inter S T).ge

/-- The function on the coalitions of three players that is `1` on the pairs and `0` elsewhere. -/
def pairGame (S : Finset (Fin 3)) : ℝ :=
  ((if S.card = 2 then 1 else 0 : ℕ) : ℝ)

/-- The condition `ε ≥ 0` of Theorem 5.2.5 is needed: with `f = 0`, the function `pairGame` as `g`
and `ε = -1`, all other assumptions hold and `ε ≤ min {ε₁, ε₂}`, but `f + ε g` is not
supermodular. So "for `ε` no greater than that number" on p. 218 has to be read for `ε ≥ 0`. -/
theorem claim_5_2_negative_epsilon : IsConvexGame (fun _ : Finset (Fin 3) => (0 : ℝ)) ∧
    IsInteriorSupermodular pairGame ∧
      ((-1 : ℝ) : EReal) ≤ min (epsOne (fun _ => 0) pairGame) (epsTwo (fun _ => 0) pairGame) ∧
        ¬ SupermodularOn (epsGame (fun _ => 0) pairGame (-1)) Set.univ := by
  refine ⟨⟨rfl, fun _ _ _ _ => le_rfl⟩, ⟨by simp [pairGame], by simp [pairGame], ?_⟩, ?_, ?_⟩
  · intro 𝒳 hU hI h0 hN S hS T hT
    have h1 : S ∩ T ≠ ∅ := fun e => h0 (e ▸ hI S hS T hT)
    have h2 : S ∪ T ≠ Finset.univ := fun e => hN (e ▸ hU S hS T hT)
    have key : ∀ S T : Finset (Fin 3), S ∩ T ≠ ∅ → S ∪ T ≠ Finset.univ →
        (if S.card = 2 then 1 else 0 : ℕ) + (if T.card = 2 then 1 else 0 : ℕ) ≤
          (if (S ∪ T).card = 2 then 1 else 0 : ℕ) + (if (S ∩ T).card = 2 then 1 else 0 : ℕ) := by
      decide
    change _ ≤ pairGame (S ∪ T) + pairGame (S ∩ T)
    simp only [pairGame]
    exact_mod_cast key S T h1 h2
  · refine le_min (le_iInf₂ fun p _ => EReal.coe_le_coe_iff.2 ?_)
      (le_iInf₂ fun p _ => EReal.coe_le_coe_iff.2 ?_)
    · simp [bottomDiff]
    · simp [topDiff]
  · intro h
    have := supermodularOn_finset_iff_pair.1 h ∅ 0 1 (by decide) (by simp) (by simp)
    simp [epsGame, pairGame] at this
    linarith

/-- **Topkis, p. 218**, calls `f + ε g` a cooperative game, but it need not be superadditive, not
even for a convex game `f` and a function `g ≥ 0` as in Theorem 5.2.5:
`f = 0`, `g = pairGame`, `ε = 1`.
The definition of the `g`-`ε`-core does not need superadditivity. -/
theorem claim_5_2_epsGame_not_cooperative :
    ¬ IsCooperativeGame (epsGame (fun _ : Finset (Fin 3) => 0) pairGame 1) := by
  intro h
  have h1 := h.superadditive {0, 1} {2} (by decide)
  have h2 : (({0, 1} : Finset (Fin 3)) ∪ {2}).card = 3 := by decide
  simp only [epsGame, pairGame, h2] at h1
  norm_num at h1

end Topkis.ConvexGames
