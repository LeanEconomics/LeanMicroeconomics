/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORRationalizability.Dominance
import MWGSimultaneousMoveGames.Bimatrix

/-!
# Iterated elimination of strictly dominated actions

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 4, §4.2.2 (pp. 60-62).

* **Definition 60.2.** A stage of the procedure, `IsIESDAStep N X Y` (`Yⱼ ⊆ Xⱼ`, and every
  action of `Xⱼ \ Yⱼ` is strictly dominated in the subgame `⟨N, (Xᵢ), (uᵢ|X)⟩`), the terminal
  condition `IsIESDATerminal N X`, finite chains `IsIESDAChain N T Xs` (`Xⱼ⁰ = Aⱼ`), the
  surviving families `SurvivesIESDAFamily N X` and the surviving sets of outcomes
  `SurvivesIESDA N X` (`X = ×ⱼ Xⱼ`); `definition_60_2` is the book's list of conditions.
  Bridge to MWG Chapter 8: a stage is MWG's `MSDStep`, the terminal condition is `MSDTerminal`,
  and a finite chain is MWG's `Relation.ReflTransGen (MSDStep N) (fullSets A)`
  (`survivesIESDAFamily_iff_msd`, through `reflTransGen_iff_exists_chain`).
* **Existence** (claim 4.2 (h), p. 61, stated but not proved in the book): every finite game has
  a surviving family, obtained by removing all strictly dominated actions at each stage until
  nothing changes (`iesdaIter`, `claim_4_2_h`); with nonempty action sets every set of every
  chain is nonempty (`claim_4_2_h_nonempty`), so every player has a rationalizable action
  (`rationalizableSet_nonempty`).
* **Proposition 61.2** (`proposition_61_2`, `proposition_61_2_family`): in a finite game the
  surviving sets are the sets of rationalizable actions. Hence surviving sets are unique: the
  order and speed of elimination do not matter (`claim_4_2_g`).
* **Example 61.1** (`example_61_1`, game `fig61Game` of Figure 61.1): `{(M, R)}` is the only
  surviving set, and M and R are the only rationalizable actions (`claim_4_2_e`).
* **Two players** (claim 4.1 (o), p. 57, MWG side): with two players O&R's (correlated)
  rationalizability, rationalizability with independent beliefs and MWG's rationalizability with
  probabilistic conjectures `RationalizableConv` coincide (`claim_4_1_o_rationalizableConv`,
  `claim_4_1_o_two_players`), through Proposition 61.2 and MWG's `rationalizableConv_iff_two`.

Departures. Definition 60.2 is stated for finite games; the definitions here make sense for any
game, and finiteness is assumed where the proofs need it. With an empty action set `Aₖ` every
action of every other player is vacuously strictly dominated, so Proposition 61.2 in the book's
form (`X = ×ⱼ Xⱼ` given as a set of outcomes) needs nonempty action sets, which is part of
O&R's definition of a strategic game; the family form needs no such hypothesis.
-/

namespace OR.Rationalizability

open OR.StrategicGames MWG.NoncooperativeGames Function

variable {ι : Type*} {A : ι → Type*}

/-! ### Definition 60.2 (pp. 60-61) -/

/-- One stage of **Definition 60.2** (O&R, p. 61): `Yⱼ ⊆ Xⱼ` for every `j`, and every action of
player `j` in `Xⱼ \ Yⱼ` is strictly dominated in the game `⟨N, (Xᵢ), (uᵢ|X)⟩`. -/
def IsIESDAStep [DecidableEq ι] (N : NormalForm ι A) (X Y : (j : ι) → Set (A j)) : Prop :=
  (∀ j, Y j ⊆ X j) ∧ ∀ j, ∀ x ∈ X j, x ∉ Y j → IsStrictlyDominatedIn N X j x

/-- The last condition of **Definition 60.2** (O&R, p. 61): no action in `Xⱼ` is strictly
dominated in the game `⟨N, (Xᵢ), (uᵢ|X)⟩`. -/
def IsIESDATerminal [DecidableEq ι] (N : NormalForm ι A) (X : (j : ι) → Set (A j)) : Prop :=
  ∀ j, ∀ x ∈ X j, ¬IsStrictlyDominatedIn N X j x

variable [DecidableEq ι] (N : NormalForm ι A) (T : ℕ) (Xs : ℕ → (j : ι) → Set (A j)) in
/-- The collection `((Xⱼᵗ)_{j ∈ N})_{t = 0}^T` of **Definition 60.2** (O&R, pp. 60-61):
`Xⱼ⁰ = Aⱼ`, each stage `t < T` removes only strictly dominated actions, and nothing in the last
family is strictly dominated. -/
structure IsIESDAChain : Prop where
  /-- `Xⱼ⁰ = Aⱼ`. -/
  start : ∀ j, Xs 0 j = Set.univ
  /-- `Xⱼᵗ⁺¹ ⊆ Xⱼᵗ`, and every action in `Xⱼᵗ \ Xⱼᵗ⁺¹` is strictly dominated in stage `t`. -/
  step : ∀ t < T, IsIESDAStep N (Xs t) (Xs (t + 1))
  /-- No action in `Xⱼᵀ` is strictly dominated in the game `⟨N, (Xᵢᵀ), (uᵢᵀ)⟩`. -/
  terminal : IsIESDATerminal N (Xs T)

/-- The family `(Xⱼ)` survives iterated elimination of strictly dominated actions: it is the
last family `(Xⱼᵀ)` of a collection as in Definition 60.2. -/
def SurvivesIESDAFamily [DecidableEq ι] (N : NormalForm ι A) (X : (j : ι) → Set (A j)) :
    Prop :=
  ∃ T Xs, IsIESDAChain N T Xs ∧ Xs T = X

/-- **Definition 60.2** (O&R, pp. 60-61). The set `X ⊆ A` of outcomes *survives iterated
elimination of strictly dominated actions* if `X = ×ⱼ Xⱼ` for a family `(Xⱼ)` that survives. -/
def SurvivesIESDA [DecidableEq ι] (N : NormalForm ι A) (X : Set (Profile A)) : Prop :=
  ∃ Y : (j : ι) → Set (A j), X = Set.univ.pi Y ∧ SurvivesIESDAFamily N Y

/-- **Definition 60.2** (O&R, pp. 60-61), as printed: `X = ×ⱼ Xⱼ` and there are sets `Xⱼᵗ`
(`t = 0, …, T`) such that for each `j`: `Xⱼ⁰ = Aⱼ` and `Xⱼᵀ = Xⱼ`; `Xⱼᵗ⁺¹ ⊆ Xⱼᵗ`; every action in
`Xⱼᵗ \ Xⱼᵗ⁺¹` is strictly dominated in `⟨N, (Xᵢᵗ), (uᵢᵗ)⟩`; and no action in `Xⱼᵀ` is strictly
dominated in `⟨N, (Xᵢᵀ), (uᵢᵀ)⟩`. -/
theorem definition_60_2 [DecidableEq ι] (N : NormalForm ι A) (X : Set (Profile A)) :
    SurvivesIESDA N X ↔ ∃ Y : (j : ι) → Set (A j), X = Set.univ.pi Y ∧
      ∃ (T : ℕ) (Xs : ℕ → (j : ι) → Set (A j)), ∀ j, (Xs 0 j = Set.univ ∧ Xs T j = Y j) ∧
        (∀ t < T, Xs (t + 1) j ⊆ Xs t j) ∧
        (∀ t < T, ∀ x ∈ Xs t j \ Xs (t + 1) j, IsStrictlyDominatedIn N (Xs t) j x) ∧
        ∀ x ∈ Xs T j, ¬IsStrictlyDominatedIn N (Xs T) j x := by
  constructor
  · rintro ⟨Y, rfl, T, Xs, h, rfl⟩
    exact ⟨_, rfl, T, Xs, fun j => ⟨⟨h.start j, rfl⟩, fun t ht => (h.step t ht).1 j,
      fun t ht x hx => (h.step t ht).2 j x hx.1 hx.2, h.terminal j⟩⟩
  · rintro ⟨Y, rfl, T, Xs, h⟩
    exact ⟨Y, rfl, T, Xs, ⟨fun j => (h j).1.1, fun t ht => ⟨fun j => (h j).2.1 t ht,
      fun j x hx hx' => (h j).2.2.1 t ht x ⟨hx, hx'⟩⟩, fun j => (h j).2.2.2⟩,
      funext fun j => (h j).1.2⟩

/-- Along a chain the sets shrink: `Xⱼᵗ ⊆ Xⱼˢ` for `s ≤ t ≤ T`. -/
theorem IsIESDAChain.subset [DecidableEq ι] {N : NormalForm ι A} {T : ℕ}
    {Xs : ℕ → (j : ι) → Set (A j)} (h : IsIESDAChain N T Xs) {s t : ℕ} (hst : s ≤ t)
    (htT : t ≤ T) (j : ι) : Xs t j ⊆ Xs s j := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih => exact ((h.step t (by omega)).1 j).trans (ih (by omega))

/-! ### Proposition 61.2 (pp. 61-62) -/

/-- First half of the proof of **Proposition 61.2** (O&R, p. 61): every family satisfying
Definition 55.1 lies in every set of a chain, since an action that is a best response to a
belief on `Z₋ⱼ ⊆ X₋ⱼᵗ` is not strictly dominated in the stage-`t` game (Lemma 60.1). -/
theorem subset_of_isIESDAChain [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)]
    {N : NormalForm ι A} {T : ℕ} {Xs : ℕ → (j : ι) → Set (A j)} (h : IsIESDAChain N T Xs)
    {Z : (j : ι) → Set (A j)} (hZ : IsRationalizingFamily N Z) :
    ∀ t ≤ T, ∀ j, Z j ⊆ Xs t j := by
  intro t
  induction t with
  | zero =>
    intro _ j
    rw [h.start j]
    exact Set.subset_univ _
  | succ t ih =>
    intro ht j x hx
    by_contra hnot
    have hxt := ih (by omega) j hx
    obtain ⟨μ, hμ, hbr⟩ := hZ j x hx
    exact (lemma_60_1_in N (Xs t) j hxt).mp
      ⟨μ, hμ.trans (othersSet_mono (fun k => ih (by omega) k) j), fun y _ => hbr y⟩
      ((h.step t (by omega)).2 j x hxt hnot)

/-- Second half of the proof of **Proposition 61.2** (O&R, pp. 61-62): the last family of a
chain satisfies Definition 55.1. An action of `Xⱼᵀ` is a best response among `Xⱼᵀ` to a belief
on `X₋ⱼᵀ` (Lemma 60.1); going back through the stages, a best response among `Xⱼᵗ` to that
belief is never eliminated, so the action is a best response among all of `Aⱼ`. -/
theorem isRationalizingFamily_of_isIESDAChain [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)]
    {N : NormalForm ι A} {T : ℕ} {Xs : ℕ → (j : ι) → Set (A j)} (h : IsIESDAChain N T Xs) :
    IsRationalizingFamily N (Xs T) := by
  intro j x hx
  obtain ⟨μ, hμ, hbr⟩ := (lemma_60_1_in N (Xs T) j hx).mpr (h.terminal j x hx)
  refine ⟨μ, hμ, ?_⟩
  have key : ∀ s t, t + s = T → ∀ y ∈ Xs t j, beliefValue N j μ y ≤ beliefValue N j μ x := by
    intro s
    induction s with
    | zero =>
      intro t ht y hy
      obtain rfl : t = T := by omega
      exact hbr y hy
    | succ s ih =>
      intro t ht y hy
      obtain ⟨z, hz, hzmax⟩ := Set.exists_max_image (Xs t j) (fun y => beliefValue N j μ y)
        (Set.toFinite _) ⟨y, hy⟩
      refine (hzmax y hy).trans ?_
      by_cases hz' : z ∈ Xs (t + 1) j
      · exact ih (t + 1) (by omega) z hz'
      · exact absurd ((h.step t (by omega)).2 j z hz hz') ((lemma_60_1_in N (Xs t) j hz).mp
          ⟨μ, hμ.trans (othersSet_mono (fun k => h.subset (by omega) le_rfl k) j),
            fun y hy => hzmax y hy⟩)
  intro y
  exact key T 0 (by omega) y (by rw [h.start j]; trivial)

/-- **Proposition 61.2** (O&R, p. 61), for families: in a finite game, if the family `(Xⱼ)`
survives iterated elimination of strictly dominated actions then `Xⱼ` is the set of player `j`'s
rationalizable actions, for each `j`. -/
theorem proposition_61_2_family [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)]
    {N : NormalForm ι A} {X : (j : ι) → Set (A j)} (h : SurvivesIESDAFamily N X) (j : ι) :
    X j = rationalizableSet N j := by
  obtain ⟨T, Xs, hc, rfl⟩ := h
  exact Set.Subset.antisymm
    (subset_rationalizableSet N (isRationalizingFamily_of_isIESDAChain hc) j)
    fun x ⟨Z, hZ, hx⟩ => subset_of_isIESDAChain hc hZ T le_rfl j hx

/-- **Proposition 61.2** (O&R, p. 61), set form: in a finite game a set of outcomes that survives
iterated elimination of strictly dominated actions is the set `×ⱼ Rⱼ` of profiles of
rationalizable actions. -/
theorem proposition_61_2_set [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)]
    {N : NormalForm ι A} {X : Set (Profile A)} (h : SurvivesIESDA N X) :
    X = Set.univ.pi (rationalizableSet N) := by
  obtain ⟨Y, rfl, hY⟩ := h
  rw [show Y = rationalizableSet N from funext (proposition_61_2_family hY)]

/-! ### Existence and nonemptiness (claim 4.2 (h), p. 61) -/

/-- The stage that removes every action that is strictly dominated in the current game. -/
def iesdaFullStep [DecidableEq ι] (N : NormalForm ι A) (X : (j : ι) → Set (A j)) :
    (j : ι) → Set (A j) :=
  fun j => {x | x ∈ X j ∧ ¬IsStrictlyDominatedIn N X j x}

/-- The maximal procedure: `Xⱼ⁰ = Aⱼ`, and each stage removes all strictly dominated actions. -/
def iesdaIter [DecidableEq ι] (N : NormalForm ι A) : ℕ → (j : ι) → Set (A j)
  | 0 => fun _ => Set.univ
  | t + 1 => iesdaFullStep N (iesdaIter N t)

/-- Removing all strictly dominated actions is a stage of Definition 60.2. -/
theorem isIESDAStep_iesdaFullStep [DecidableEq ι] (N : NormalForm ι A)
    (X : (j : ι) → Set (A j)) : IsIESDAStep N X (iesdaFullStep N X) :=
  ⟨fun _ _ hx => hx.1, fun _ _ hx hn => by_contra fun hd => hn ⟨hx, hd⟩⟩

/-- In a finite game the maximal procedure stops: some stage removes nothing. -/
theorem exists_iesdaIter_succ_eq [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)]
    (N : NormalForm ι A) : ∃ T, iesdaIter N (T + 1) = iesdaIter N T := by
  have hanti : Antitone (iesdaIter N) :=
    antitone_nat_of_succ_le fun t j => (isIESDAStep_iesdaFullStep N (iesdaIter N t)).1 j
  obtain ⟨m, n, hmn, heq⟩ := Finite.exists_ne_map_eq_of_infinite (iesdaIter N)
  rcases Nat.lt_or_gt_of_ne hmn with h | h
  · refine ⟨m, le_antisymm (hanti (Nat.le_succ m)) ?_⟩
    rw [heq]
    exact hanti h
  · refine ⟨n, le_antisymm (hanti (Nat.le_succ n)) ?_⟩
    rw [← heq]
    exact hanti h

/-- **Claim** (O&R, §4.2.2, p. 61). In a finite game a set of outcomes that survives iterated
elimination of strictly dominated actions exists (the book states this before Proposition 61.2
without proof): the maximal procedure `iesdaIter` stops at a surviving family. -/
theorem claim_4_2_h [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)] (N : NormalForm ι A) :
    (∃ X, SurvivesIESDAFamily N X) ∧ ∃ X, SurvivesIESDA N X := by
  obtain ⟨T, hT⟩ := exists_iesdaIter_succ_eq N
  have hc : IsIESDAChain N T (iesdaIter N) :=
    { start := fun _ => rfl
      step := fun t _ => isIESDAStep_iesdaFullStep N (iesdaIter N t)
      terminal := by
        intro j x hx hd
        have hx' : x ∈ iesdaIter N (T + 1) j := by rw [hT]; exact hx
        exact hx'.2 hd }
  exact ⟨⟨_, T, _, hc, rfl⟩, ⟨_, _, rfl, T, _, hc, rfl⟩⟩

/-- **Claim** (O&R, §4.2.2, p. 61). In a finite game with nonempty action sets every set `Xⱼᵗ`
along any chain of Definition 60.2 is nonempty (so the stage games are strategic games): an
action maximizing `uⱼ(a₋ⱼ, ·)` over `Xⱼᵗ` for a fixed `a₋ⱼ ∈ X₋ⱼᵗ` is not strictly dominated in
the stage game. -/
theorem claim_4_2_h_nonempty [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)]
    [∀ j, Nonempty (A j)] {N : NormalForm ι A} {T : ℕ} {Xs : ℕ → (j : ι) → Set (A j)}
    (h : IsIESDAChain N T Xs) : ∀ t ≤ T, ∀ j, (Xs t j).Nonempty := by
  intro t
  induction t with
  | zero =>
    intro _ j
    rw [h.start j]
    exact Set.univ_nonempty
  | succ t ih =>
    intro ht j
    have ih' := ih (by omega)
    let b : OthersProfile A j := fun k => (ih' k.1).some
    obtain ⟨y, hy, hymax⟩ := Set.exists_max_image (Xs t j)
      (fun y => N.payoff j (combine b y)) (Set.toFinite _) (ih' j)
    by_cases hy' : y ∈ Xs (t + 1) j
    · exact ⟨y, hy'⟩
    · refine absurd ((h.step t (by omega)).2 j y hy hy') ((lemma_60_1_in N (Xs t) j hy).mp
        ⟨PMF.pure b, ?_, fun z hz => ?_⟩)
      · intro b' hb' k
        rw [PMF.support_pure, Set.mem_singleton_iff] at hb'
        subst hb'
        exact (ih' k.1).some_mem
      · rw [beliefValue_pure, beliefValue_pure]
        exact hymax z hz

/-- **Claim** (O&R, §4.2.2, p. 61). In a finite game the set of profiles of rationalizable
actions survives iterated elimination of strictly dominated actions. -/
theorem survivesIESDA_rationalizableSet [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)]
    (N : NormalForm ι A) : SurvivesIESDA N (Set.univ.pi (rationalizableSet N)) := by
  obtain ⟨X, hX⟩ := (claim_4_2_h N).1
  refine ⟨X, ?_, hX⟩
  rw [show X = rationalizableSet N from funext (proposition_61_2_family hX)]

/-- In a finite game with nonempty action sets every player has a rationalizable action
(claims 4.2 (h) and Proposition 61.2). -/
theorem rationalizableSet_nonempty [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)]
    [∀ j, Nonempty (A j)] (N : NormalForm ι A) (j : ι) : (rationalizableSet N j).Nonempty := by
  obtain ⟨X, T, Xs, hc, rfl⟩ := (claim_4_2_h N).1
  rw [← proposition_61_2_family ⟨T, Xs, hc, rfl⟩ j]
  exact claim_4_2_h_nonempty hc T le_rfl j

/-- **Proposition 61.2** (O&R, p. 61), as printed: in a finite strategic game (nonempty action
sets), if `X = ×ⱼ Xⱼ` survives iterated elimination of strictly dominated actions then `Xⱼ` is the
set of player `j`'s rationalizable actions for each `j ∈ N`. -/
theorem proposition_61_2 [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)] [∀ j, Nonempty (A j)]
    {N : NormalForm ι A} {X : Set (Profile A)} {Y : (j : ι) → Set (A j)} (h : SurvivesIESDA N X)
    (hXY : X = Set.univ.pi Y) (j : ι) : Y j = rationalizableSet N j := by
  have hR := proposition_61_2_set h
  have hne : (Set.univ.pi (rationalizableSet N)).Nonempty :=
    Set.univ_pi_nonempty_iff.mpr (rationalizableSet_nonempty N)
  rw [← Set.eval_image_univ_pi hne, ← hR, hXY, Set.eval_image_univ_pi (by rwa [← hXY, hR])]

/-- **Claim** (O&R, §4.2.2, p. 62). The procedure of Definition 60.2 need not eliminate all
dominated actions at a stage, but by Proposition 61.2 the order and speed of elimination have no
effect: in a finite game any two surviving families, and any two surviving sets of outcomes, are
equal. -/
theorem claim_4_2_g [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)] {N : NormalForm ι A} :
    (∀ X Y : (j : ι) → Set (A j), SurvivesIESDAFamily N X → SurvivesIESDAFamily N Y → X = Y) ∧
      ∀ X Y : Set (Profile A), SurvivesIESDA N X → SurvivesIESDA N Y → X = Y :=
  ⟨fun _ _ hX hY => funext fun j => (proposition_61_2_family hX j).trans
      (proposition_61_2_family hY j).symm,
    fun _ _ hX hY => (proposition_61_2_set hX).trans (proposition_61_2_set hY).symm⟩

/-! ### Bridge to MWG Chapter 8 (`MSDStep`, `MSDTerminal`) -/

/-- A relation holds reflexive-transitively iff there is a finite chain `f 0 = a, …, f T = b`
with consecutive terms related. -/
theorem reflTransGen_iff_exists_chain {α : Type*} (R : α → α → Prop) (a b : α) :
    Relation.ReflTransGen R a b ↔
      ∃ (T : ℕ) (f : ℕ → α), f 0 = a ∧ f T = b ∧ ∀ t < T, R (f t) (f (t + 1)) := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, fun _ => a, rfl, rfl, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
    | @tail c d _ hcd ih =>
      obtain ⟨T, f, h0, hT, hf⟩ := ih
      refine ⟨T + 1, fun t => if t ≤ T then f t else d, by simp [h0], by simp, fun t ht => ?_⟩
      by_cases htT : t + 1 ≤ T
      · simp only [show t ≤ T by omega, htT, ↓reduceIte]
        exact hf t (by omega)
      · obtain rfl : t = T := by omega
        simp only [le_refl, htT, ↓reduceIte, hT]
        exact hcd
  · rintro ⟨T, f, rfl, rfl, hf⟩
    have : ∀ t ≤ T, Relation.ReflTransGen R (f 0) (f t) := by
      intro t
      induction t with
      | zero => exact fun _ => Relation.ReflTransGen.refl
      | succ t ih => exact fun ht => (ih (by omega)).tail (hf t (by omega))
    exact this T le_rfl

/-- Strict domination in a subgame is MWG's test used in `MSDStep` and `MSDTerminal`: a mixed
strategy over `Xᵢ` does strictly better than `xᵢ` against every profile whose other entries lie
in the `Xⱼ`. -/
theorem isStrictlyDominatedIn_iff_msd [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    [∀ j, DecidableEq (A j)] (N : NormalForm ι A) (X : (j : ι) → Set (A j)) (i : ι)
    (x : A i) :
    IsStrictlyDominatedIn N X i x ↔ ∃ τ' : A i → ℝ, IsMixedStrategy τ' ∧
      (∀ b, 0 < τ' b → b ∈ X i) ∧ ∀ r : Profile A, (∀ j, j ≠ i → r j ∈ X j) →
        N.payoff i (update r i x) <
          N.mixedPayoff (update (MWG.SimultaneousMoveGames.pureProfile r) i τ') i := by
  simp only [MWG.SimultaneousMoveGames.mixedPayoff_pureProfile_update_mixed]
  constructor
  · rintro ⟨α, hαX, hα⟩
    refine ⟨pmfToVec α, isMixedStrategy_pmfToVec α, fun b hb => hαX ?_, fun r hr => ?_⟩
    · refine (PMF.mem_support_iff _ _).mpr fun h0 => ?_
      simp [pmfToVec, h0] at hb
    · have := hα (others r i) fun k => hr k k.2
      simp only [mixedValue_eq_sum, combine_others] at this
      exact this
  · rintro ⟨τ, hτ, hτX, h⟩
    refine ⟨vecToPMF τ hτ, fun b hb => hτX b ?_, fun b hb => ?_⟩
    · rw [PMF.mem_support_iff, vecToPMF, PMF.ofFintype_apply, Ne, ENNReal.ofReal_eq_zero,
        not_le] at hb
      exact hb
    · have := h (combine b x) fun j hj => by
        rw [combine_of_ne _ _ hj]
        exact hb ⟨j, hj⟩
      simp only [update_combine] at this
      simp only [mixedValue_eq_sum, vecToPMF_apply_toReal]
      exact this

/-- **Definition 60.2** (O&R, p. 61), bridge to MWG Chapter 8: a stage of the procedure is MWG's
step `MSDStep` of iterated deletion of pure strategies strictly dominated by mixed strategies. -/
theorem isIESDAStep_iff_msdStep [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    [∀ j, DecidableEq (A j)] (N : NormalForm ι A) (X Y : (j : ι) → Set (A j)) :
    IsIESDAStep N X Y ↔ MWG.SimultaneousMoveGames.MSDStep N X Y := by
  simp only [IsIESDAStep, MWG.SimultaneousMoveGames.MSDStep, isStrictlyDominatedIn_iff_msd]

/-- **Definition 60.2** (O&R, p. 61), bridge to MWG Chapter 8: the terminal condition is
`MSDTerminal`. -/
theorem isIESDATerminal_iff_msdTerminal [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    [∀ j, DecidableEq (A j)] (N : NormalForm ι A) (X : (j : ι) → Set (A j)) :
    IsIESDATerminal N X ↔ MWG.SimultaneousMoveGames.MSDTerminal N X := by
  simp only [IsIESDATerminal, MWG.SimultaneousMoveGames.MSDTerminal, isStrictlyDominatedIn_iff_msd]

/-- **Definition 60.2** (O&R, pp. 60-61), bridge to MWG Chapter 8: in a finite game a family
survives iterated elimination of strictly dominated actions (O&R's finite chains) iff it is
reached from the full game by MWG's deletion steps (`Relation.ReflTransGen (MSDStep N)`) and is
terminal (`MSDTerminal`). -/
theorem survivesIESDAFamily_iff_msd [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    [∀ j, DecidableEq (A j)] (N : NormalForm ι A) (X : (j : ι) → Set (A j)) :
    SurvivesIESDAFamily N X ↔
      Relation.ReflTransGen (MWG.SimultaneousMoveGames.MSDStep N)
          (MWG.SimultaneousMoveGames.fullSets A) X ∧
        MWG.SimultaneousMoveGames.MSDTerminal N X := by
  rw [reflTransGen_iff_exists_chain]
  constructor
  · rintro ⟨T, Xs, h, rfl⟩
    exact ⟨⟨T, Xs, funext h.start, rfl,
      fun t ht => (isIESDAStep_iff_msdStep N _ _).mp (h.step t ht)⟩,
      (isIESDATerminal_iff_msdTerminal N _).mp h.terminal⟩
  · rintro ⟨⟨T, Xs, h0, hT, hf⟩, ht⟩
    refine ⟨T, Xs, ⟨fun j => by rw [h0]; rfl, fun t htT => (isIESDAStep_iff_msdStep N _ _).mpr
      (hf t htT), ?_⟩, hT⟩
    rw [hT]
    exact (isIESDATerminal_iff_msdTerminal N _).mpr ht

/-! ### Two players: O&R rationalizability and MWG's `RationalizableConv` (claim 4.1 (o)) -/

/-- **Claim** (O&R, §4.1, p. 57), MWG side. In a finite two-player game an action is
rationalizable in O&R's sense (Definition 55.1, correlated beliefs) iff it is rationalizable in
MWG's sense with probabilistic conjectures (`RationalizableConv`, MWG Definition 8.C.2 with
footnote 1): both are the actions surviving iterated elimination of strictly dominated actions
(Proposition 61.2 and MWG's `rationalizableConv_iff_two`). -/
theorem claim_4_1_o_rationalizableConv [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    [∀ j, DecidableEq (A j)] (N : NormalForm ι A) {i j : ι} (hij : i ≠ j)
    (htwo : ∀ k, k = i ∨ k = j) (k : ι) (a : A k) :
    MWG.SimultaneousMoveGames.RationalizableConv N k (pureMixed a) ↔ IsRationalizable N k a := by
  obtain ⟨X, hX⟩ := (claim_4_2_h N).1
  obtain ⟨hQ, ht⟩ := (survivesIESDAFamily_iff_msd N X).mp hX
  rw [MWG.SimultaneousMoveGames.rationalizableConv_iff_two N hij htwo hQ ht k a,
    proposition_61_2_family hX k]
  rfl

/-- **Claim** (O&R, §4.1, p. 57). In a finite two-player game the three notions coincide:
rationalizability with independent beliefs (`IsRationalizableIndep`), O&R's rationalizability
with correlated beliefs (Definition 55.1), and MWG's `RationalizableConv`. -/
theorem claim_4_1_o_two_players [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    [∀ j, DecidableEq (A j)] (N : NormalForm ι A) {i j : ι} (hij : i ≠ j)
    (htwo : ∀ k, k = i ∨ k = j) (k : ι) (a : A k) :
    (IsRationalizableIndep N k a ↔ IsRationalizable N k a) ∧
      (IsRationalizable N k a ↔ MWG.SimultaneousMoveGames.RationalizableConv N k (pureMixed a)) :=
  ⟨(claim_4_1_o N hij htwo).2.2 k a, (claim_4_1_o_rationalizableConv N hij htwo k a).symm⟩

/-! ### Example 61.1 (p. 61) -/

/-- A family of singletons `({aⱼ})` is terminal: `aⱼ` is a best response (among `{aⱼ}`) to the
degenerate belief on `a₋ⱼ`. -/
theorem isIESDATerminal_singleton [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)]
    (N : NormalForm ι A) (a : Profile A) : IsIESDATerminal N fun j => {a j} := by
  intro j x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  refine (lemma_60_1_in N (fun j => {a j}) j rfl).mp ⟨PMF.pure (others a j), ?_, ?_⟩
  · intro b hb k
    rw [PMF.support_pure, Set.mem_singleton_iff] at hb
    subst hb
    rfl
  · intro y hy
    rw [Set.mem_singleton_iff.mp hy]

/-- Player 1's payoff in a two-player table, in the `(a₋ᵢ, aᵢ)` notation. -/
theorem bimatrix_payoff_combine_zero {m n : ℕ} (u₁ u₂ : Fin m → Fin n → ℝ)
    (b : OthersProfile (MWG.SimultaneousMoveGames.S2 m n) 0)
    (x : MWG.SimultaneousMoveGames.S2 m n 0) :
    (MWG.SimultaneousMoveGames.bimatrix u₁ u₂).payoff 0 (combine b x) =
      u₁ x (b ⟨1, by decide⟩) := by
  rw [MWG.SimultaneousMoveGames.bimatrix_payoff_zero, combine_self,
    combine_of_ne _ _ (by decide : (1 : Fin 2) ≠ 0)]

/-- Player 2's payoff in a two-player table, in the `(a₋ᵢ, aᵢ)` notation. -/
theorem bimatrix_payoff_combine_one {m n : ℕ} (u₁ u₂ : Fin m → Fin n → ℝ)
    (b : OthersProfile (MWG.SimultaneousMoveGames.S2 m n) 1)
    (y : MWG.SimultaneousMoveGames.S2 m n 1) :
    (MWG.SimultaneousMoveGames.bimatrix u₁ u₂).payoff 1 (combine b y) =
      u₂ (b ⟨0, by decide⟩) y := by
  rw [MWG.SimultaneousMoveGames.bimatrix_payoff_one, combine_self,
    combine_of_ne _ _ (by decide : (0 : Fin 2) ≠ 1)]

/-- Player 1's payoff from a mixed strategy in a two-player table. -/
theorem bimatrix_mixedValue_zero {m n : ℕ} (u₁ u₂ : Fin m → Fin n → ℝ)
    (α : PMF (MWG.SimultaneousMoveGames.S2 m n 0))
    (b : OthersProfile (MWG.SimultaneousMoveGames.S2 m n) 0) :
    mixedValue (MWG.SimultaneousMoveGames.bimatrix u₁ u₂) 0 α b =
      ∑ y : Fin m, (α y).toReal * u₁ y (b ⟨1, by decide⟩) := by
  rw [mixedValue_eq_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [bimatrix_payoff_combine_zero]

/-- In a two-player table, player 1's action `x` is strictly dominated in the subgame `(Xⱼ)` by a
mixed strategy `α` over `X₁` if `α` beats `x` against every column of `X₂`. -/
theorem isStrictlyDominatedIn_bimatrix_zero {m n : ℕ} (u₁ u₂ : Fin m → Fin n → ℝ)
    (X : (j : Fin 2) → Set (MWG.SimultaneousMoveGames.S2 m n j))
    (x : MWG.SimultaneousMoveGames.S2 m n 0) (α : PMF (MWG.SimultaneousMoveGames.S2 m n 0))
    (hα : α.support ⊆ X 0) (w : Fin m → ℝ) (hw : ∀ y : Fin m, (α y).toReal = w y)
    (h : ∀ c : Fin n, c ∈ X 1 → u₁ x c < ∑ y : Fin m, w y * u₁ y c) :
    IsStrictlyDominatedIn (MWG.SimultaneousMoveGames.bimatrix u₁ u₂) X 0 x := by
  refine ⟨α, hα, fun b hb => ?_⟩
  rw [bimatrix_payoff_combine_zero, bimatrix_mixedValue_zero]
  simp only [hw]
  exact h _ (hb ⟨1, by decide⟩)

/-- In a two-player table, player 1's action `x` is strictly dominated in the subgame `(Xⱼ)` by
the action `x' ∈ X₁` if `x'` beats `x` against every column of `X₂`. -/
theorem isStrictlyDominatedIn_bimatrix_zero_pure {m n : ℕ} (u₁ u₂ : Fin m → Fin n → ℝ)
    (X : (j : Fin 2) → Set (MWG.SimultaneousMoveGames.S2 m n j))
    (x x' : MWG.SimultaneousMoveGames.S2 m n 0) (hx' : x' ∈ X 0)
    (h : ∀ c : Fin n, c ∈ X 1 → u₁ x c < u₁ x' c) :
    IsStrictlyDominatedIn (MWG.SimultaneousMoveGames.bimatrix u₁ u₂) X 0 x := by
  refine ⟨PMF.pure x', fun z hz => ?_, fun b hb => ?_⟩
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact hx'
  · rw [mixedValue_pure, bimatrix_payoff_combine_zero, bimatrix_payoff_combine_zero]
    exact h _ (hb ⟨1, by decide⟩)

/-- In a two-player table, player 2's action `y` is strictly dominated in the subgame `(Xⱼ)` by
the action `y' ∈ X₂` if `y'` beats `y` against every row of `X₁`. -/
theorem isStrictlyDominatedIn_bimatrix_one_pure {m n : ℕ} (u₁ u₂ : Fin m → Fin n → ℝ)
    (X : (j : Fin 2) → Set (MWG.SimultaneousMoveGames.S2 m n j))
    (y y' : MWG.SimultaneousMoveGames.S2 m n 1) (hy' : y' ∈ X 1)
    (h : ∀ r : Fin m, r ∈ X 0 → u₂ r y < u₂ r y') :
    IsStrictlyDominatedIn (MWG.SimultaneousMoveGames.bimatrix u₁ u₂) X 1 y := by
  refine ⟨PMF.pure y', fun z hz => ?_, fun b hb => ?_⟩
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact hy'
  · rw [mixedValue_pure, bimatrix_payoff_combine_one, bimatrix_payoff_combine_one]
    exact h _ (hb ⟨0, by decide⟩)

/-- Player 1's payoffs in Figure 61.1 (rows `T, M, B` = `0, 1, 2`; columns `L, R` = `0, 1`). -/
def fig61U₁ : Fin 3 → Fin 2 → ℝ := ![![3, 0], ![0, 3], ![1, 1]]

/-- Player 2's payoffs in Figure 61.1. -/
def fig61U₂ : Fin 3 → Fin 2 → ℝ := ![![0, 1], ![0, 1], ![1, 0]]

/-- **Example 61.1** (O&R, p. 61): the two-player game of Figure 61.1 (player 1 is `0`, with
rows `T, M, B`; player 2 is `1`, with columns `L, R`). -/
def fig61Game : NormalForm (Fin 2) (MWG.SimultaneousMoveGames.S2 3 2) :=
  MWG.SimultaneousMoveGames.bimatrix fig61U₁ fig61U₂

/-- The family `(P, Q)` of action sets of a two-player table. -/
def sets2 {m n : ℕ} (P : Set (Fin m)) (Q : Set (Fin n)) :
    (j : Fin 2) → Set (MWG.SimultaneousMoveGames.S2 m n j) :=
  Fin.cons P (Fin.cons Q finZeroElim)

/-- The chain of Example 61.1: remove `B` (dominated by `½T + ½M`), then `L` (dominated by `R`),
then `T` (dominated by `M`). -/
def fig61Chain : ℕ → (j : Fin 2) → Set (MWG.SimultaneousMoveGames.S2 3 2 j)
  | 0 => sets2 Set.univ Set.univ
  | 1 => sets2 {0, 1} Set.univ
  | 2 => sets2 {0, 1} {1}
  | _ => sets2 {1} {1}

/-- The mixed strategy `½T + ½M` of player 1. -/
noncomputable def fig61Half : PMF (Fin 3) :=
  vecToPMF ![1 / 2, 1 / 2, 0] ⟨fun y => by fin_cases y <;> norm_num,
    by simp only [Fin.sum_univ_three]; norm_num⟩

/-- The last family of the chain of Example 61.1 is `({M}, {R})`. -/
theorem fig61Chain_three :
    fig61Chain 3 = fun j => {MWG.SimultaneousMoveGames.pp (1 : Fin 3) (1 : Fin 2) j} := by
  funext j
  fin_cases j <;> rfl

/-- The chain of Example 61.1 satisfies Definition 60.2. -/
theorem isIESDAChain_fig61Chain : IsIESDAChain fig61Game 3 fig61Chain where
  start := Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  step := by
    intro t ht
    have hT : ∀ x : Fin 3, x ∉ ({0, 1} : Set (Fin 3)) → x = 2 := by
      intro x hx
      fin_cases x <;> simp_all
    have hL : ∀ x : Fin 2, x ∉ ({1} : Set (Fin 2)) → x = 0 := by
      intro x hx
      fin_cases x <;> simp_all
    have hM : ∀ x : Fin 3, x ∈ ({0, 1} : Set (Fin 3)) → x ∉ ({1} : Set (Fin 3)) → x = 0 := by
      intro x hx hx'
      fin_cases x <;> simp_all
    interval_cases t
    · refine ⟨Fin.forall_fin_two.mpr ⟨Set.subset_univ _, le_rfl⟩,
        Fin.forall_fin_two.mpr ⟨fun x _ hx' => ?_, fun x _ hx' => absurd (Set.mem_univ x) hx'⟩⟩
      -- `B` is strictly dominated by `½T + ½M`
      obtain rfl := hT x hx'
      refine isStrictlyDominatedIn_bimatrix_zero _ _ _ _ fig61Half (fun _ _ => trivial)
        ![1 / 2, 1 / 2, 0] (vecToPMF_apply_toReal _ _) fun c _ => ?_
      simp only [Fin.sum_univ_three]
      fin_cases c <;> norm_num [fig61U₁]
    · refine ⟨Fin.forall_fin_two.mpr ⟨le_rfl, Set.subset_univ _⟩,
        Fin.forall_fin_two.mpr ⟨fun x hx hx' => absurd hx hx', fun x _ hx' => ?_⟩⟩
      -- `L` is strictly dominated by `R` once `B` is removed
      obtain rfl := hL x hx'
      refine isStrictlyDominatedIn_bimatrix_one_pure _ _ _ _ (1 : Fin 2) trivial fun r hr => ?_
      rcases hr with rfl | rfl <;> norm_num [fig61U₂]
    · refine ⟨Fin.forall_fin_two.mpr ⟨fun x hx => Or.inr (Set.mem_singleton_iff.mp hx), le_rfl⟩,
        Fin.forall_fin_two.mpr ⟨fun x hx hx' => ?_, fun x hx hx' => absurd hx hx'⟩⟩
      -- `T` is strictly dominated by `M` once `L` is removed
      obtain rfl := hM x hx hx'
      refine isStrictlyDominatedIn_bimatrix_zero_pure _ _ _ _ (1 : Fin 3) (Or.inr rfl)
        fun c hc => ?_
      rw [Set.mem_singleton_iff.mp hc]
      norm_num [fig61U₁]
  terminal := by
    rw [fig61Chain_three]
    exact isIESDATerminal_singleton fig61Game _

/-- **Example 61.1** (O&R, p. 61). In the game of Figure 61.1, `{(M, R)}` survives iterated
elimination of strictly dominated actions (`B`, then `L`, then `T` are eliminated), and it is
the only set of outcomes that survives. -/
theorem example_61_1 :
    SurvivesIESDA fig61Game {MWG.SimultaneousMoveGames.pp (1 : Fin 3) (1 : Fin 2)} ∧
      ∀ X, SurvivesIESDA fig61Game X ↔
        X = {MWG.SimultaneousMoveGames.pp (1 : Fin 3) (1 : Fin 2)} := by
  have hs : SurvivesIESDA fig61Game {MWG.SimultaneousMoveGames.pp (1 : Fin 3) (1 : Fin 2)} :=
    ⟨fig61Chain 3, by rw [fig61Chain_three, Set.univ_pi_singleton], 3, fig61Chain,
      isIESDAChain_fig61Chain, rfl⟩
  exact ⟨hs, fun X => ⟨fun hX => claim_4_2_g.2 X _ hX hs, fun hX => hX ▸ hs⟩⟩

/-- **Claim** (O&R, §4.2.2, p. 61, caption of Figure 61.1). In the game of Figure 61.1 the only
rationalizable action of player 1 is `M` and the only rationalizable action of player 2 is `R`
(Example 61.1 and Proposition 61.2). -/
theorem claim_4_2_e :
    rationalizableSet fig61Game 0 = {(1 : Fin 3)} ∧
      rationalizableSet fig61Game 1 = {(1 : Fin 2)} :=
  have h : SurvivesIESDAFamily fig61Game (fig61Chain 3) :=
    ⟨3, fig61Chain, isIESDAChain_fig61Chain, rfl⟩
  ⟨(proposition_61_2_family h 0).symm, (proposition_61_2_family h 1).symm⟩

end OR.Rationalizability
