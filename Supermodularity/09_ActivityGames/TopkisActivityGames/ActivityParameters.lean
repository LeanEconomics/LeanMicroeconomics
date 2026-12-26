/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisActivityGames.ActivityModel

/-!
# Activity optimization games with a parameter

Topkis, *Supermodularity and Complementarity*, Section 5.4 (pp. 246-248). The return `G t x S`
depends on a parameter `t`; the feasible set `L` does not.

* `IsActivityParameter`, `IsSupermodularParameter`: complementary and supermodular parameters.
* `theorem_5_4_3`: optimal activity levels increase with a complementary parameter.
* `theorem_5_4_4`: the parameter is complementary for the games in characteristic function form.
* `corollary_5_4_1`: greedy payoffs, extreme points of the core and the Shapley value increase.
* `theorem_5_4_5`: with a supermodular parameter the characteristic function is supermodular in it.
* `claim_5_4_statics`, `claim_5_4_parameter_statics`: the results of the section in one statement,
  as they are used for the examples of Section 5.5.
-/

namespace Topkis.ActivityGames

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics Topkis.ConvexGames

variable {ι A T : Type*} {o : A → Option ι} {L : Set (A → ℝ)}

/-- `t` is a **complementary parameter** for the activity optimization games with the returns `G t`
(Topkis, p. 246): `G t x S` has increasing differences in `((x, S), t)` for `x ∈ X(S)`. -/
def IsActivityParameter [Preorder T] (o : A → Option ι) (G : T → (A → ℝ) → Finset ι → ℝ)
    (L : Set (A → ℝ)) : Prop :=
  IncreasingDiffOn (fun (p : (A → ℝ) × Finset ι) t => G t p.1 p.2)
    (activityGraph o L ×ˢ Set.univ)

/-- `t` is a **supermodular parameter** (Topkis, p. 248): `G t x S` is supermodular in `t` for each
coalition `S` and each `x ∈ X(S)`. -/
def IsSupermodularParameter [Lattice T] (o : A → Option ι) (G : T → (A → ℝ) → Finset ι → ℝ)
    (L : Set (A → ℝ)) : Prop :=
  ∀ S, ∀ x ∈ coalitionSet o L S, SupermodularOn (fun t => G t x S) Set.univ

variable {G : T → (A → ℝ) → Finset ι → ℝ}

/-- The definition of a complementary parameter without pairs. -/
theorem activityParameter_iff [Preorder T] : IsActivityParameter o G L ↔
    ∀ (S S' : Finset ι) (x y : A → ℝ) (t t' : T), S ⊆ S' → x ≤ y → t ≤ t' →
      x ∈ coalitionSet o L S → y ∈ coalitionSet o L S' →
        G t' x S - G t x S ≤ G t' y S' - G t y S' := by
  constructor
  · intro h S S' x y t t' hS hx ht h1 h2
    exact h (x := (x, S)) (y := (y, S')) ⟨hx, hS⟩ ht ⟨h1, trivial⟩ ⟨h2, trivial⟩ ⟨h1, trivial⟩
      ⟨h2, trivial⟩
  · rintro h ⟨x, S⟩ ⟨y, S'⟩ t t' hxy ht h1 h2 _ _
    exact h S S' x y t t' hxy.2 hxy.1 ht h1.1 h2.1

/-- **Meaning of a complementary parameter** (Topkis, pp. 246-247): the advantage of higher activity
levels and of a larger coalition, in terms of the return, increases with the parameter. -/
theorem claim_5_4_parameter_meaning [Preorder T] : IsActivityParameter o G L ↔
    ∀ (S S' : Finset ι) (x y : A → ℝ), S ⊆ S' → x ≤ y → x ∈ coalitionSet o L S →
      y ∈ coalitionSet o L S' → Monotone fun t => G t y S' - G t x S := by
  rw [activityParameter_iff]
  constructor
  · intro h S S' x y hS hxy h1 h2 t t' ht
    have := h S S' x y t t' hS hxy ht h1 h2
    simp only
    linarith
  · intro h S S' x y t t' hS hxy ht h1 h2
    have := h S S' x y hS hxy h1 h2 ht
    simp only at this
    linarith

/-- The optimal activity levels increase with the coalition and the parameter together. -/
theorem claim_5_4_joint_increasing [Preorder T] [DecidableEq ι]
    (h : ∀ t, IsComplementaryActivityGame o (G t) L) (hG : IsActivityParameter o G L)
    {t t' : T} (ht : t ≤ t') {S S' : Finset ι} (hS : S ⊆ S') :
    InducedLE (optimalLevels o (G t) L S) (optimalLevels o (G t') L S') := by
  intro x hx y hy
  obtain ⟨h1, h2⟩ := claim_5_4_feasible_increasing (h t).sublattice (h t).game.nonneg
    (Set.mem_univ S) (Set.mem_univ S') hS hx.1 hy.1
  have h3 := (h t').supermodular (x := (x, S)) hx.1 (y := (y, S')) hy.1
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 hS, inf_eq_left.2 hS] at h3
  have h4 := activityParameter_iff.1 hG S S (x ⊓ y) x t t' subset_rfl inf_le_left ht h1 hx.1
  have h5 := hx.2 _ h1
  have h6 := hy.2 _ h2
  simp only at h5 h6
  exact ⟨⟨h1, fun z hz => (hx.2 z hz).trans (by simp only; linarith)⟩,
    h2, fun z hz => (hy.2 z hz).trans (by simp only; linarith)⟩

/-- **Theorem 5.4.3**, first statement (Topkis, p. 247): with a complementary parameter the set of
optimal activity levels of a coalition is increasing in the parameter. -/
theorem theorem_5_4_3 [Preorder T] [DecidableEq ι]
    (h : ∀ t, IsComplementaryActivityGame o (G t) L) (hG : IsActivityParameter o G L)
    (S : Finset ι) : IncreasingCorrOn (fun t => optimalLevels o (G t) L S) Set.univ :=
  fun _ _ _ _ ht => claim_5_4_joint_increasing h hG ht subset_rfl

/-- **Theorem 5.4.3**, second statement (Topkis, p. 247): in playable games each coalition has a
greatest and a least vector of optimal activity levels for each parameter, and both are increasing
in the parameter. -/
theorem theorem_5_4_3_playable [Preorder T] [DecidableEq ι]
    (h : ∀ t, IsComplementaryActivityGame o (G t) L) (hG : IsActivityParameter o G L)
    (hp : ∀ t, IsPlayable o (G t) L) (S : Finset ι) :
    IncreasingExtremes (fun t => optimalLevels o (G t) L S) Set.univ := by
  by_cases hT : Nonempty T
  · obtain ⟨t₀⟩ := hT
    have hX := coalitionSet_isSublattice (o := o) (h t₀).sublattice S
    refine (theorem_2_8_3_a_compact (f := fun x t => G t x S) (S := fun _ => coalitionSet o L S)
      (X := coalitionSet o L S) (D := Set.univ) (fun _ _ _ _ _ => inducedLE_self_iff.2 hX)
      (fun _ _ => subset_rfl) (fun t _ => (claim_5_4_complementarity (h t)).1 S) ?_
      (fun t _ => claim_5_4_nonempty (h t).game.zero_mem S)
      (fun t _ => coalitionSet_isCompact (hp t).compact S) fun t _ => (hp t).usc S).2
    intro x y t t' hxy ht h1 h2 _ _
    exact activityParameter_iff.1 hG S S x y t t' subset_rfl hxy ht h1.1 h2.1
  · have hE : ∀ t : T, False := fun t => hT ⟨t⟩
    exact ⟨fun t => (hE t).elim, fun t => (hE t).elim, fun t => (hE t).elim,
      fun t => (hE t).elim, fun _ _ t => (hE t).elim, fun _ _ t => (hE t).elim⟩

/-- **Theorem 5.4.4** (Topkis, p. 247): a complementary parameter of activity optimization games
with complementarity is a complementary parameter of the games in characteristic function form. -/
theorem theorem_5_4_4 [Preorder T] [DecidableEq ι]
    (h : ∀ t, IsComplementaryActivityGame o (G t) L) (hG : IsActivityParameter o G L) :
    IsComplementaryParameter fun t => charFn o (G t) L := by
  rw [claim_5_2_complementary_iff]
  intro S S' hS t t' ht
  have h1 : charFn o (G t) L S' + charFn o (G t') L S ≤
      charFn o (G t') L S' + charFn o (G t) L S := by
    refine charFn_add_le (h t).game.zero_mem fun x hx y hy => ?_
    obtain ⟨h1, h2⟩ := coalitionSet_sup_inf (h t).sublattice (h t).game.nonneg hy hx
    rw [Finset.union_eq_right.2 hS] at h1
    rw [Finset.inter_eq_left.2 hS] at h2
    have h3 := (h t).supermodular (x := (y, S)) hy (y := (x, S')) hx
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 hS, inf_eq_left.2 hS] at h3
    have h4 := activityParameter_iff.1 hG S S' y (y ⊔ x) t t' hS le_sup_left ht hy h1
    have h5 := le_charFn (h t').game h1
    have h6 := le_charFn (h t).game h2
    linarith
  simp only
  linarith

/-- **Corollary 5.4.1** (Topkis, p. 248): with a complementary parameter the greedy payoff vector of
each permutation of the players and the Shapley value are increasing in the parameter. -/
theorem corollary_5_4_1 [Preorder T] [Fintype ι] [DecidableEq ι]
    (h : ∀ t, IsComplementaryActivityGame o (G t) L) (hG : IsActivityParameter o G L) :
    (∀ π : Fin (Fintype.card ι) ≃ ι, Monotone fun t => greedy (charFn o (G t) L) π) ∧
      Monotone fun t => shapley (charFn o (G t) L) :=
  ⟨theorem_5_2_7_a (theorem_5_4_4 h hG), theorem_5_2_7_b (theorem_5_4_4 h hG)⟩

/-- **The extreme points of the core increase with the parameter** (Topkis, p. 250 and the other
examples of Section 5.5, from Corollary 5.4.1 and Theorem 5.2.4(a)): the extreme points of the core
are the greedy payoff vectors, one for each permutation, and each of them increases with `t`. -/
theorem corollary_5_4_1_extremePoints [Preorder T] [Fintype ι] [DecidableEq ι]
    (h : ∀ t, IsComplementaryActivityGame o (G t) L) (hG : IsActivityParameter o G L) :
    ∃ Y : (Fin (Fintype.card ι) ≃ ι) → T → ι → ℝ, (∀ π, Monotone (Y π)) ∧
      ∀ t, (core (charFn o (G t) L)).extremePoints ℝ = Set.range fun π => Y π t :=
  ⟨fun π t => greedy (charFn o (G t) L) π, (corollary_5_4_1 h hG).1,
    fun t => theorem_5_2_4_a (theorem_5_4_1 (h t))⟩

/-- **Theorem 5.4.5** (Topkis, p. 248): with a parameter that is both complementary and
supermodular, the characteristic function is supermodular in the parameter for each coalition. -/
theorem theorem_5_4_5 [Lattice T] [DecidableEq ι]
    (h : ∀ t, IsComplementaryActivityGame o (G t) L) (hG : IsActivityParameter o G L)
    (hs : IsSupermodularParameter o G L) (S : Finset ι) :
    SupermodularOn (fun t => charFn o (G t) L S) Set.univ := by
  by_cases hT : Nonempty T
  · obtain ⟨t₀⟩ := hT
    have hX := coalitionSet_isSublattice (o := o) (h t₀).sublattice S
    refine theorem_2_7_6_prod (f := fun p : (A → ℝ) × T => G p.2 p.1 S) hX isSublattice_univ
      (claim_5_4_nonempty (h t₀).game.zero_mem S) ?_ fun t _ => (h t).game.bddAbove S
    refine theorem_2_6_2_prod (f := fun x t => G t x S) hX isSublattice_univ ?_
      (fun t _ => (claim_5_4_complementarity (h t)).1 S) fun x hx => hs S x hx
    intro x y t t' hxy ht h1 h2 _ _
    exact activityParameter_iff.1 hG S S x y t t' subset_rfl hxy ht h1.1 h2.1
  · exact fun t => (hT ⟨t⟩).elim

/-! ### The results in one statement -/

/-- **The results of Section 5.4 for one game** (Topkis, pp. 245-246): in a playable activity
optimization game with complementarity the characteristic function is an attained maximum and gives
a convex game, the sets of optimal activity levels increase with the coalition, and there are a
greatest and a least optimal vector, which increase with the coalition. -/
theorem claim_5_4_statics [DecidableEq ι] {g : (A → ℝ) → Finset ι → ℝ}
    (h : IsComplementaryActivityGame o g L) (hp : IsPlayable o g L) :
    IsConvexGame (charFn o g L) ∧
      (∀ S, IsGreatest ((fun x => g x S) '' coalitionSet o L S) (charFn o g L S)) ∧
        IncreasingCorrOn (optimalLevels o g L) Set.univ ∧
          IncreasingExtremes (optimalLevels o g L) Set.univ :=
  ⟨theorem_5_4_1 h, claim_5_4_attained hp h.game.zero_mem, theorem_5_4_2 h,
    theorem_5_4_2_playable h hp⟩

/-- **The results of Section 5.4 for a complementary parameter** (Topkis, pp. 247-248): the optimal
activity levels, the greedy payoff vectors, which are the extreme points of the core, and the
Shapley value increase with the parameter. -/
theorem claim_5_4_parameter_statics [Preorder T] [Fintype ι] [DecidableEq ι]
    (h : ∀ t, IsComplementaryActivityGame o (G t) L) (hG : IsActivityParameter o G L) :
    (∀ S, IncreasingCorrOn (fun t => optimalLevels o (G t) L S) Set.univ) ∧
      (∀ π : Fin (Fintype.card ι) ≃ ι, Monotone fun t => greedy (charFn o (G t) L) π) ∧
        (∀ t, (core (charFn o (G t) L)).extremePoints ℝ =
          Set.range fun π : Fin (Fintype.card ι) ≃ ι => greedy (charFn o (G t) L) π) ∧
            Monotone fun t => shapley (charFn o (G t) L) :=
  ⟨theorem_5_4_3 h hG, (corollary_5_4_1 h hG).1,
    fun t => theorem_5_2_4_a (theorem_5_4_1 (h t)), (corollary_5_4_1 h hG).2⟩

end Topkis.ActivityGames
