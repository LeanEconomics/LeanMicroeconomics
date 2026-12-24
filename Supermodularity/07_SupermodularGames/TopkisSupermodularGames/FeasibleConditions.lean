/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import TopkisSupermodularGames.GameNotation

/-!
# Conditions on the payoffs at feasible joint strategies

Topkis, *Supermodularity and Complementarity*, pp. 178-179. A supermodular game has conditions on
`fᵢ` on the set `Sᵢ × S₋ᵢ`, which can contain points outside `S`, where the book does not define
`fᵢ`. This module has conditions that use feasible joint strategies only and that are enough for the
results of Section 4.2.

* `IsCrossSupermodular G H` compares two games: `S^G` is below `S^H` in the induced set order, and
  `f^G(p) + f^H(q) ≤ f^G(p ⊓ q) + f^H(p ⊔ q)` for `p` in `S^G` and `q` in `S^H` with
  `p₋ᵢ ≤ q₋ᵢ`. All points are feasible.
* `IsCrossQuasisupermodular G H` is the ordinal form.

A supermodular game satisfies `IsCrossSupermodular G G`, and this is the hypothesis used later. It
is not enough to restrict the two conditions of the book to the points of `S`
(`claim_4_1_restricted_conditions_false`).
-/

namespace Topkis.SupermodularGames

open Topkis.Lattices Topkis.SupermodularFunctions

namespace Game

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ i, Lattice (X i)]

omit [DecidableEq ι] in
/-- The game `G` is below the game `H`: the feasible sets are ordered by the induced set order, and
the payoffs satisfy the inequality of Lemma 2.8.1 for each player, at feasible points. -/
structure IsCrossSupermodular (G H : Game ι X) : Prop where
  inducedLE : InducedLE G.S H.S
  payoff : ∀ i, ∀ p ∈ G.S, ∀ q ∈ H.S, (∀ j, j ≠ i → p j ≤ q j) →
    G.f i p + H.f i q ≤ G.f i (p ⊓ q) + H.f i (p ⊔ q)

omit [DecidableEq ι] in
/-- The ordinal form of `IsCrossSupermodular`. -/
structure IsCrossQuasisupermodular (G H : Game ι X) : Prop where
  inducedLE : InducedLE G.S H.S
  payoff : ∀ i, ∀ p ∈ G.S, ∀ q ∈ H.S, (∀ j, j ≠ i → p j ≤ q j) →
    (G.f i (p ⊓ q) ≤ G.f i p → H.f i q ≤ H.f i (p ⊔ q)) ∧
    (G.f i (p ⊓ q) < G.f i p → H.f i q < H.f i (p ⊔ q))

/-- The meet of two joint strategies that are ordered except for player `i`. -/
theorem inf_eq_update {i : ι} {p q : ∀ i, X i} (h : ∀ j, j ≠ i → p j ≤ q j) :
    p ⊓ q = Function.update p i (p i ⊓ q i) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj, h j hj]

/-- The join of two joint strategies that are ordered except for player `i`. -/
theorem sup_eq_update {i : ι} {p q : ∀ i, X i} (h : ∀ j, j ≠ i → p j ≤ q j) :
    p ⊔ q = Function.update q i (p i ⊔ q i) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj, h j hj]

omit [DecidableEq ι] in
/-- The cardinal condition implies the ordinal one. -/
theorem IsCrossSupermodular.quasi {G H : Game ι X} (h : G.IsCrossSupermodular H) :
    G.IsCrossQuasisupermodular H :=
  ⟨h.inducedLE, fun i p hp q hq hpq =>
    ⟨fun h1 => by linarith [h.payoff i p hp q hq hpq],
      fun h1 => by linarith [h.payoff i p hp q hq hpq]⟩⟩

/-- Conditions like those of the book that imply `IsCrossSupermodular`: in the game `H` the payoffs
are supermodular in the own strategy on a set `U i` that contains the strategies of player `i` in
both games, and the payoffs have increasing differences in the own strategy and the pair of the
strategies of the others and the game. -/
theorem isCrossSupermodular_of {G H : Game ι X} {U : ∀ i, Set (X i)}
    (hS : InducedLE G.S H.S) (hG : ∀ i, G.strategies i ⊆ U i) (hH : ∀ i, H.strategies i ⊆ U i)
    (hsm : ∀ i, ∀ x ∈ H.others i,
      SupermodularOn (fun y => H.f i (Function.update x i y)) (U i))
    (hd : ∀ i, ∀ a ∈ U i, ∀ b ∈ U i, a ≤ b → ∀ x ∈ G.others i, ∀ z ∈ H.others i,
      (∀ j, j ≠ i → x j ≤ z j) →
      G.f i (Function.update x i b) - G.f i (Function.update x i a) ≤
        H.f i (Function.update z i b) - H.f i (Function.update z i a)) :
    G.IsCrossSupermodular H := by
  refine ⟨hS, fun i p hp q hq hpq => ?_⟩
  have h1 := hsm i q (mem_others hq i) (hG i ⟨p, hp, rfl⟩) (hH i ⟨q, hq, rfl⟩)
  have h2 := hd i (p i ⊓ q i) (hG i ⟨_, (hS hp hq).1, rfl⟩) (p i) (hG i ⟨p, hp, rfl⟩) inf_le_left
    p (mem_others hp i) q (mem_others hq i) hpq
  rw [inf_eq_update hpq, sup_eq_update hpq]
  simp only [Function.update_eq_self] at h1 h2
  linarith

/-- The ordinal form of `isCrossSupermodular_of`, with quasisupermodularity and the single crossing
property. -/
theorem isCrossQuasisupermodular_of {G H : Game ι X} {U : ∀ i, Set (X i)}
    (hS : InducedLE G.S H.S) (hG : ∀ i, G.strategies i ⊆ U i) (hH : ∀ i, H.strategies i ⊆ U i)
    (hsm : ∀ i, ∀ x ∈ H.others i,
      QuasisupermodularOn (fun y => H.f i (Function.update x i y)) (U i))
    (hd : ∀ i, ∀ a ∈ U i, ∀ b ∈ U i, a ≤ b → ∀ x ∈ G.others i, ∀ z ∈ H.others i,
      (∀ j, j ≠ i → x j ≤ z j) →
      (G.f i (Function.update x i a) ≤ G.f i (Function.update x i b) →
        H.f i (Function.update z i a) ≤ H.f i (Function.update z i b)) ∧
      (G.f i (Function.update x i a) < G.f i (Function.update x i b) →
        H.f i (Function.update z i a) < H.f i (Function.update z i b))) :
    G.IsCrossQuasisupermodular H := by
  refine ⟨hS, fun i p hp q hq hpq => ?_⟩
  have h1 := hsm i q (mem_others hq i) (hG i ⟨p, hp, rfl⟩) (hH i ⟨q, hq, rfl⟩)
  have h2 := hd i (p i ⊓ q i) (hG i ⟨_, (hS hp hq).1, rfl⟩) (p i) (hG i ⟨p, hp, rfl⟩) inf_le_left
    p (mem_others hp i) q (mem_others hq i) hpq
  rw [inf_eq_update hpq, sup_eq_update hpq]
  simp only [Function.update_eq_self] at h1 h2
  exact ⟨fun h => h1.1 (h2.1 h), fun h => h1.2 (h2.2 h)⟩

/-- A supermodular game satisfies the condition at feasible points. -/
theorem IsSupermodular.cross {G : Game ι X} (h : G.IsSupermodular) : G.IsCrossSupermodular G :=
  isCrossSupermodular_of (inducedLE_self_iff.2 h.sublattice) (fun _ => subset_rfl)
    (fun _ => subset_rfl) h.supermodular h.increasingDiff

/-- A quasisupermodular game satisfies the ordinal condition at feasible points. -/
theorem IsQuasisupermodular.cross {G : Game ι X} (h : G.IsQuasisupermodular) :
    G.IsCrossQuasisupermodular G :=
  isCrossQuasisupermodular_of (inducedLE_self_iff.2 h.sublattice) (fun _ => subset_rfl)
    (fun _ => subset_rfl) h.quasisupermodular h.singleCrossing

/-- A supermodular game is a quasisupermodular game (Topkis, pp. 178-179, with Lemma 2.6.5). -/
theorem IsSupermodular.isQuasisupermodular {G : Game ι X} (h : G.IsSupermodular) :
    G.IsQuasisupermodular where
  sublattice := h.sublattice
  quasisupermodular i x hx := lemma_2_6_5_b (h.supermodular i x hx)
  singleCrossing i a ha b hb hab x hx z hz hxz :=
    ⟨fun h1 => by linarith [h.increasingDiff i a ha b hb hab x hx z hz hxz],
      fun h1 => by linarith [h.increasingDiff i a ha b hb hab x hx z hz hxz]⟩

end Game

/-- A quasisupermodular game that is not supermodular: `S = {0, 1}²`, `f₁(x) = x₁ (3 - 2 x₂)` and
`f₂ = 0`. The payoff of player 1 increases with `x₁`, but less so if `x₂` is larger. -/
theorem claim_4_1_quasi_not_supermodular : ∃ G : Game (Fin 2) fun _ => ℝ,
    G.IsQuasisupermodular ∧ G.IsProduct ∧ G.S.Finite ∧ G.S.Nonempty ∧ ¬ G.IsSupermodular := by
  let G : Game (Fin 2) fun _ => ℝ :=
    ⟨{x | ∀ i, x i = 0 ∨ x i = 1}, fun i x => if i = 0 then x 0 * (3 - 2 * x 1) else 0⟩
  have hoth : ∀ x ∈ G.others 0, x 1 = 0 ∨ x 1 = 1 := by
    rintro x ⟨y, hy⟩
    simpa using hy 1
  have hmem : ∀ x : Fin 2 → ℝ, x 0 = 0 ∨ x 0 = 1 → x 1 = 0 ∨ x 1 = 1 → x ∈ G.S :=
    fun x h0 h1 => Fin.forall_fin_two.2 ⟨h0, h1⟩
  refine ⟨G, ⟨⟨fun p hp q hq i => ?_, fun p hp q hq i => ?_⟩, fun i x _ => ?_, ?_⟩, ?_, ?_,
    ⟨fun _ => 0, fun _ => Or.inl rfl⟩, fun h => ?_⟩
  · rcases hp i with h | h <;> rcases hq i with k | k <;> simp [h, k]
  · rcases hp i with h | h <;> rcases hq i with k | k <;> simp [h, k]
  · exact lemma_2_6_5_a _ _
  · rw [Fin.forall_fin_two]
    refine ⟨fun a _ b _ hab x hx z hz _ => ?_, fun a _ b _ _ x _ z _ _ => by simp [G]⟩
    have hx0 : 0 < 3 - 2 * x 1 := by rcases hoth x hx with h | h <;> norm_num [h]
    have hz0 : 0 < 3 - 2 * z 1 := by rcases hoth z hz with h | h <;> norm_num [h]
    have h1 : G.f 0 (Function.update x 0 a) < G.f 0 (Function.update x 0 b) →
        a < b := fun h => by
      simp only [G, ↓reduceIte, Function.update_self, ne_eq, one_ne_zero, not_false_eq_true,
        Function.update_of_ne] at h
      exact lt_of_mul_lt_mul_right h hx0.le
    refine ⟨fun _ => ?_, fun h => ?_⟩
    · simpa [G] using mul_le_mul_of_nonneg_right hab hz0.le
    · simpa [G] using mul_lt_mul_of_pos_right (h1 h) hz0
  · refine Set.Subset.antisymm (fun x hx i _ => ⟨x, hx, rfl⟩) fun x hx i => ?_
    obtain ⟨w, hw, hwi⟩ := hx i trivial
    have hwi' : w i = x i := hwi
    rw [← hwi']
    exact hw i
  · have hS : G.S = Set.univ.pi fun _ => {0, 1} := by
      ext x
      simp [G, Set.mem_pi]
    rw [hS]
    exact Set.Finite.pi fun _ => (Set.finite_singleton (1 : ℝ)).insert 0
  · have h0 : (fun _ => 0 : Fin 2 → ℝ) ∈ G.S := fun _ => Or.inl rfl
    have h1 : (fun _ => 1 : Fin 2 → ℝ) ∈ G.S := fun _ => Or.inr rfl
    have := h.increasingDiff 0 0 ⟨_, h0, rfl⟩ 1 ⟨_, h1, rfl⟩ zero_le_one _ (Game.mem_others h0 0)
      _ (Game.mem_others h1 0) fun _ _ => zero_le_one
    norm_num [G] at this

/-- If each strategy space is a chain, then the condition at feasible points follows from
increasing differences at the points of `S` alone: `S` is a sublattice and the difference inequality
holds whenever the four joint strategies are feasible. -/
theorem claim_4_1_feasible_chains {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ i, LinearOrder (X i)] {G : Game ι X} (hS : IsSublattice G.S)
    (hd : ∀ i, ∀ a b : X i, a ≤ b → ∀ x z : ∀ i, X i, (∀ j, j ≠ i → x j ≤ z j) →
      Function.update x i a ∈ G.S → Function.update x i b ∈ G.S →
      Function.update z i a ∈ G.S → Function.update z i b ∈ G.S →
      G.f i (Function.update x i b) - G.f i (Function.update x i a) ≤
        G.f i (Function.update z i b) - G.f i (Function.update z i a)) :
    G.IsCrossSupermodular G := by
  refine ⟨inducedLE_self_iff.2 hS, fun i p hp q hq hpq => ?_⟩
  rcases le_total (p i) (q i) with h | h
  · have hle : p ≤ q := fun j => by
      by_cases hj : j = i
      · subst hj; exact h
      · exact hpq j hj
    rw [inf_eq_left.2 hle, sup_eq_right.2 hle]
  · have hi : p ⊓ q = Function.update p i (q i) := by
      rw [Game.inf_eq_update hpq, inf_eq_right.2 h]
    have hs : p ⊔ q = Function.update q i (p i) := by
      rw [Game.sup_eq_update hpq, sup_eq_left.2 h]
    have h1 := hS.infClosed hp hq
    have h2 := hS.supClosed hp hq
    rw [hi] at h1 ⊢
    rw [hs] at h2 ⊢
    have := hd i (q i) (p i) h p q hpq h1 (by simpa using hp) (by simpa using hq) h2
    simp only [Function.update_eq_self] at this
    linarith

/-- The game used in `claim_4_1_restricted_conditions_false`: `m₁ = m₂ = 2`, the strategies are
`((a, s), (s, 0))` with `a` and `s` in `{0, 1}`, `f₁(x) = a + s - 2as` and `f₂ = 0`. -/
abbrev restrictedGame : Game (Fin 2) fun _ => Fin 2 → ℝ where
  S := {p | (p 0 0 = 0 ∨ p 0 0 = 1) ∧ (p 0 1 = 0 ∨ p 0 1 = 1) ∧ p 1 0 = p 0 1 ∧ p 1 1 = 0}
  f i p := if i = 0 then p 0 0 + p 0 1 - 2 * p 0 0 * p 0 1 else 0

/-- It is not enough to require the two conditions of a supermodular game at the points of `S` only
(Topkis, p. 178). In this game `S` is a finite sublattice, `fᵢ(yᵢ, x₋ᵢ)` is supermodular in `yᵢ` on
`Sᵢ(x₋ᵢ)` for each `x₋ᵢ` in `S₋ᵢ`, and the inequality of increasing differences holds whenever the
four joint strategies are feasible, but there is no greatest and no least equilibrium point. -/
theorem claim_4_1_restricted_conditions_false :
    IsSublattice restrictedGame.S ∧ restrictedGame.S.Nonempty ∧ restrictedGame.S.Finite ∧
    (∀ i, ∀ x ∈ restrictedGame.others i, SupermodularOn
      (fun y => restrictedGame.f i (Function.update x i y)) (restrictedGame.feasible i x)) ∧
    (∀ i, ∀ a b : Fin 2 → ℝ, a ≤ b → ∀ x z : Fin 2 → Fin 2 → ℝ, (∀ j, j ≠ i → x j ≤ z j) →
      Function.update x i a ∈ restrictedGame.S → Function.update x i b ∈ restrictedGame.S →
      Function.update z i a ∈ restrictedGame.S → Function.update z i b ∈ restrictedGame.S →
      restrictedGame.f i (Function.update x i b) - restrictedGame.f i (Function.update x i a) ≤
        restrictedGame.f i (Function.update z i b) -
          restrictedGame.f i (Function.update z i a)) ∧
    {x | restrictedGame.IsEquilibrium x} = {![![1, 0], ![0, 0]], ![![0, 1], ![1, 0]]} ∧
    (¬ ∃ g, IsGreatest {x | restrictedGame.IsEquilibrium x} g) ∧
    ¬ ∃ l, IsLeast {x | restrictedGame.IsEquilibrium x} l := by
  have hE : {x | restrictedGame.IsEquilibrium x} =
      {![![1, 0], ![0, 0]], ![![0, 1], ![1, 0]]} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, Game.IsEquilibrium,
      Game.feasible, Fin.forall_fin_two, Fin.isValue]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4⟩, h5, -⟩
      have ha := h5 ![1 - x 0 0, x 0 1] (by
        refine ⟨?_, ?_, ?_, ?_⟩
        · rcases h1 with h | h <;> simp [h]
        · simpa using h2
        · simpa using h3
        · simpa using h4)
      simp only [↓reduceIte, Function.update_self, Matrix.cons_val_zero, Matrix.cons_val_one] at ha
      rcases h2 with h2 | h2
      · left
        rcases h1 with h1 | h1
        · norm_num [h1, h2] at ha
        · funext i j
          fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, h4]
      · right
        rcases h1 with h1 | h1
        · funext i j
          fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, h4]
        · norm_num [h1, h2] at ha
    · rintro (rfl | rfl)
      · refine ⟨by simp, fun y hy => ?_, fun y _ => by simp⟩
        obtain ⟨h1, h2, h3, h4⟩ := hy
        simp only [Function.update_self, ne_eq, one_ne_zero, not_false_eq_true,
          Function.update_of_ne, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.isValue] at h1 h3
        rcases h1 with h1 | h1 <;> simp [h1, ← h3]
      · refine ⟨by simp, fun y hy => ?_, fun y _ => by simp⟩
        obtain ⟨h1, h2, h3, h4⟩ := hy
        simp only [Function.update_self, ne_eq, one_ne_zero, not_false_eq_true,
          Function.update_of_ne, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.isValue] at h1 h3
        rcases h1 with h1 | h1 <;> norm_num [h1, ← h3]
  have hne1 : ¬ (![![1, 0], ![0, 0]] : Fin 2 → Fin 2 → ℝ) ≤ ![![0, 1], ![1, 0]] := fun h => by
    have := h 0 0
    norm_num at this
  have hne2 : ¬ (![![0, 1], ![1, 0]] : Fin 2 → Fin 2 → ℝ) ≤ ![![1, 0], ![0, 0]] := fun h => by
    have := h 0 1
    norm_num at this
  refine ⟨⟨?_, ?_⟩, ⟨0, by simp⟩, ?_, ?_, ?_, hE, ?_, ?_⟩
  · rintro p ⟨h1, h2, h3, h4⟩ q ⟨k1, k2, k3, k4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases h1 with h | h <;> rcases k1 with k | k <;> simp [h, k]
    · rcases h2 with h | h <;> rcases k2 with k | k <;> simp [h, k]
    · simp [h3, k3]
    · simp [h4, k4]
  · rintro p ⟨h1, h2, h3, h4⟩ q ⟨k1, k2, k3, k4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases h1 with h | h <;> rcases k1 with k | k <;> simp [h, k]
    · rcases h2 with h | h <;> rcases k2 with k | k <;> simp [h, k]
    · simp [h3, k3]
    · simp [h4, k4]
  · refine Set.Finite.subset (Set.toFinite ((fun c : ℝ × ℝ =>
      (![![c.1, c.2], ![c.2, 0]] : Fin 2 → Fin 2 → ℝ)) '' (({0, 1} : Set ℝ) ×ˢ {0, 1}))) ?_
    rintro p ⟨h1, h2, h3, h4⟩
    refine ⟨(p 0 0, p 0 1), ⟨h1, h2⟩, ?_⟩
    funext i j
    fin_cases i <;> fin_cases j <;> simp [h3, h4]
  · rw [Fin.forall_fin_two]
    refine ⟨fun x _ a ha b hb => ?_, fun x _ a _ b _ => by simp⟩
    have h1 : x 1 0 = a 1 := by simpa using ha.2.2.1
    have h2 : x 1 0 = b 1 := by simpa using hb.2.2.1
    have h3 : a 1 = b 1 := h1.symm.trans h2
    simp only [↓reduceIte, Function.update_self, Pi.sup_apply, Pi.inf_apply, h3, sup_idem, inf_idem]
    rcases le_total (a 0) (b 0) with h | h
    · rw [sup_eq_right.2 h, inf_eq_left.2 h]; linarith
    · rw [sup_eq_left.2 h, inf_eq_right.2 h]
  · rw [Fin.forall_fin_two]
    refine ⟨fun a b _ x z _ h1 _ h3 _ => ?_, fun a b _ x z _ _ _ _ _ => by simp⟩
    have k1 : x 1 0 = a 1 := by simpa using h1.2.2.1
    have k3 : z 1 0 = a 1 := by simpa using h3.2.2.1
    simp
  · rw [hE]
    rintro ⟨g, hg, hub⟩
    rcases hg with rfl | rfl
    · exact hne2 (hub (Or.inr rfl))
    · exact hne1 (hub (Or.inl rfl))
  · rw [hE]
    rintro ⟨g, hg, hlb⟩
    rcases hg with rfl | rfl
    · exact hne1 (hlb (Or.inr rfl))
    · exact hne2 (hlb (Or.inl rfl))

end Topkis.SupermodularGames
