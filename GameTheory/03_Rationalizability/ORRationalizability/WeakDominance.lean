/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORRationalizability.IteratedStrict

/-!
# Iterated elimination of weakly dominated actions

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 4, §4.3 (pp. 62-64).

* **The procedure** (claim 4.3 (d), p. 63). As Definition 60.2 with weak domination
  (Definition 62.1, in the current subgame: `IsWeaklyDominatedIn`) in place of strict
  domination: a stage `IsIEWDAStep N X Y`, the terminal condition `IsIEWDATerminal N X`, finite
  chains `IsIEWDAChain N T Xs` (`Xⱼ⁰ = Aⱼ`), surviving families `SurvivesIEWDAFamily` and
  surviving sets of outcomes `SurvivesIEWDA` (`claim_4_3_d` is the book-style list). In a finite
  game a surviving family exists: remove every weakly dominated action at each stage
  (`iewdaIter`) until nothing changes (`exists_survivesIEWDA`).
* **Tools.** An action weakly dominated by an action of the subgame is weakly dominated in it
  (`isWeaklyDominatedIn_of_pure`); an action that is at least as good as every action of the
  subgame against every `a₋ᵢ` of the subgame is not (`not_isWeaklyDominatedIn_of_forall_le`),
  nor is a unique best reply to some `a₋ᵢ` of the subgame
  (`not_isWeaklyDominatedIn_of_unique_best`). If every player has an action that is weakly
  dominant and the unique best reply to the others' dominant actions, the profile of these
  actions is the only outcome that survives (`survivesIEWDAFamily_iff_of_dominant`,
  `survivesIEWDA_iff_of_dominant`; used for Exercise 63.1).
* **Figure 63.1** (claim 4.3 (e)): the surviving set depends on the order of elimination.
  Eliminating `T` then `L` leaves `{M, B} × {R}` with payoffs `(2, 1)`; eliminating `B` then `R`
  leaves `{T, M} × {L}` with payoffs `(1, 1)` (`claim_4_3_e`).
* **Exercise 63.2.** Dominance solvability (`IsDominanceSolvable`: all players are indifferent
  among the outcomes surviving the procedure that removes all weakly dominated actions at each
  stage; it does not depend on the stopping stage, `isDominanceSolvable_iff`). The `2 × 2` game
  `ex632Game` is dominance solvable, but removing only `R` at the first stage leaves
  `{T, B} × {L}`, between whose outcomes player 2 is not indifferent (`exercise_63_2`).
* **Exercise 64.2** (`exercise_64_2`): in a finite game (nonempty action sets) a mixed strategy
  that is not weakly dominated (`IsMixedWeaklyDominated`) is a best response, among all mixed
  strategies, to a belief that gives positive probability to every `a₋ᵢ ∈ A₋ᵢ`. The proof uses
  Stiemke's alternative (MWG's `stiemke_alternative`) for the matrix
  `uᵢ(a₋ᵢ, aᵢ) - Uᵢ(a₋ᵢ, mᵢ)` with rows `aᵢ` and columns `a₋ᵢ` ("player `i` against `A₋ᵢ`"),
  which covers any number of players; the converse holds as well
  (`exercise_64_2_converse`, `exercise_64_2_iff`); for actions: `exercise_64_2_action`.
  Claim 4.3 (g) (p. 64) puts this next to Lemma 60.1 (`claim_4_3_g`).

Departures. Exercise 64.2 needs the other players' action sets to be nonempty (part of O&R's
definition of a strategic game): otherwise no belief exists while nothing is weakly dominated.
The book's hint (Exercise 36.3 on `P(ε)` and `ε → 0`) is replaced by Stiemke's alternative.
-/

namespace OR.Rationalizability

open OR.StrategicGames MWG.NoncooperativeGames Function

variable {ι : Type*} {A : ι → Type*}

/-! ### Claim 4.3 (d): iterated elimination of weakly dominated actions (p. 63) -/

/-- One stage of the procedure of **claim 4.3 (d)** (O&R, p. 63): `Yⱼ ⊆ Xⱼ` for every `j`, and
every action of player `j` in `Xⱼ \ Yⱼ` is weakly dominated in the game `⟨N, (Xᵢ), (uᵢ|X)⟩`. -/
def IsIEWDAStep [DecidableEq ι] (N : NormalForm ι A) (X Y : (j : ι) → Set (A j)) : Prop :=
  (∀ j, Y j ⊆ X j) ∧ ∀ j, ∀ x ∈ X j, x ∉ Y j → IsWeaklyDominatedIn N X j x

/-- The terminal condition of **claim 4.3 (d)** (O&R, p. 63): no action in `Xⱼ` is weakly
dominated in the game `⟨N, (Xᵢ), (uᵢ|X)⟩`. -/
def IsIEWDATerminal [DecidableEq ι] (N : NormalForm ι A) (X : (j : ι) → Set (A j)) : Prop :=
  ∀ j, ∀ x ∈ X j, ¬IsWeaklyDominatedIn N X j x

variable [DecidableEq ι] (N : NormalForm ι A) (T : ℕ) (Xs : ℕ → (j : ι) → Set (A j)) in
/-- **Claim** (O&R, §4.3, p. 63). A collection `((Xⱼᵗ)_{j ∈ N})_{t = 0}^T` as in Definition 60.2
with "weakly dominated" in place of "strictly dominated": `Xⱼ⁰ = Aⱼ`, each stage removes only
weakly dominated actions, and nothing in the last family is weakly dominated. -/
structure IsIEWDAChain : Prop where
  /-- `Xⱼ⁰ = Aⱼ`. -/
  start : ∀ j, Xs 0 j = Set.univ
  /-- `Xⱼᵗ⁺¹ ⊆ Xⱼᵗ`, and every action in `Xⱼᵗ \ Xⱼᵗ⁺¹` is weakly dominated in stage `t`. -/
  step : ∀ t < T, IsIEWDAStep N (Xs t) (Xs (t + 1))
  /-- No action in `Xⱼᵀ` is weakly dominated in the game `⟨N, (Xᵢᵀ), (uᵢᵀ)⟩`. -/
  terminal : IsIEWDATerminal N (Xs T)

/-- The family `(Xⱼ)` survives iterated elimination of weakly dominated actions: it is the last
family of a chain as in claim 4.3 (d). -/
def SurvivesIEWDAFamily [DecidableEq ι] (N : NormalForm ι A) (X : (j : ι) → Set (A j)) :
    Prop :=
  ∃ T Xs, IsIEWDAChain N T Xs ∧ Xs T = X

/-- **Claim** (O&R, §4.3, p. 63). The set `X ⊆ A` of outcomes *survives iterated elimination of
weakly dominated actions* if `X = ×ⱼ Xⱼ` for a family `(Xⱼ)` that survives. -/
def SurvivesIEWDA [DecidableEq ι] (N : NormalForm ι A) (X : Set (Profile A)) : Prop :=
  ∃ Y : (j : ι) → Set (A j), X = Set.univ.pi Y ∧ SurvivesIEWDAFamily N Y

/-- **Claim** (O&R, §4.3, p. 63), as stated: the procedure analogous to Definition 60.2 with
weakly dominated actions. `X` survives iff `X = ×ⱼ Xⱼ` and there are sets `Xⱼᵗ`
(`t = 0, …, T`) with `Xⱼ⁰ = Aⱼ`, `Xⱼᵀ = Xⱼ`, `Xⱼᵗ⁺¹ ⊆ Xⱼᵗ`, every action in `Xⱼᵗ \ Xⱼᵗ⁺¹` weakly
dominated in `⟨N, (Xᵢᵗ), (uᵢᵗ)⟩` (Definition 62.1), and no action in `Xⱼᵀ` weakly dominated in
`⟨N, (Xᵢᵀ), (uᵢᵀ)⟩`. -/
theorem claim_4_3_d [DecidableEq ι] (N : NormalForm ι A) (X : Set (Profile A)) :
    SurvivesIEWDA N X ↔ ∃ Y : (j : ι) → Set (A j), X = Set.univ.pi Y ∧
      ∃ (T : ℕ) (Xs : ℕ → (j : ι) → Set (A j)), ∀ j, (Xs 0 j = Set.univ ∧ Xs T j = Y j) ∧
        (∀ t < T, Xs (t + 1) j ⊆ Xs t j) ∧
        (∀ t < T, ∀ x ∈ Xs t j \ Xs (t + 1) j, IsWeaklyDominatedIn N (Xs t) j x) ∧
        ∀ x ∈ Xs T j, ¬IsWeaklyDominatedIn N (Xs T) j x := by
  constructor
  · rintro ⟨Y, rfl, T, Xs, h, rfl⟩
    exact ⟨_, rfl, T, Xs, fun j => ⟨⟨h.start j, rfl⟩, fun t ht => (h.step t ht).1 j,
      fun t ht x hx => (h.step t ht).2 j x hx.1 hx.2, h.terminal j⟩⟩
  · rintro ⟨Y, rfl, T, Xs, h⟩
    exact ⟨Y, rfl, T, Xs, ⟨fun j => (h j).1.1, fun t ht => ⟨fun j => (h j).2.1 t ht,
      fun j x hx hx' => (h j).2.2.1 t ht x ⟨hx, hx'⟩⟩, fun j => (h j).2.2.2⟩,
      funext fun j => (h j).1.2⟩

/-- Along a chain the sets shrink: `Xⱼᵗ ⊆ Xⱼˢ` for `s ≤ t ≤ T`. -/
theorem IsIEWDAChain.subset [DecidableEq ι] {N : NormalForm ι A} {T : ℕ}
    {Xs : ℕ → (j : ι) → Set (A j)} (h : IsIEWDAChain N T Xs) {s t : ℕ} (hst : s ≤ t)
    (htT : t ≤ T) (j : ι) : Xs t j ⊆ Xs s j := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih => exact ((h.step t (by omega)).1 j).trans (ih (by omega))

/-! ### Removing all weakly dominated actions at each stage -/

/-- The stage that removes every action that is weakly dominated in the current game. -/
def iewdaFullStep [DecidableEq ι] (N : NormalForm ι A) (X : (j : ι) → Set (A j)) :
    (j : ι) → Set (A j) :=
  fun j => {x | x ∈ X j ∧ ¬IsWeaklyDominatedIn N X j x}

/-- The procedure of Exercise 63.2: `Xⱼ⁰ = Aⱼ`, and each stage removes all weakly dominated
actions of every player. -/
def iewdaIter [DecidableEq ι] (N : NormalForm ι A) : ℕ → (j : ι) → Set (A j)
  | 0 => fun _ => Set.univ
  | t + 1 => iewdaFullStep N (iewdaIter N t)

/-- Removing all weakly dominated actions is a stage of the procedure. -/
theorem isIEWDAStep_iewdaFullStep [DecidableEq ι] (N : NormalForm ι A)
    (X : (j : ι) → Set (A j)) : IsIEWDAStep N X (iewdaFullStep N X) :=
  ⟨fun _ _ hx => hx.1, fun _ _ hx hn => by_contra fun hd => hn ⟨hx, hd⟩⟩

/-- A terminal family is not changed by the full stage. -/
theorem iewdaFullStep_eq_self [DecidableEq ι] {N : NormalForm ι A} {X : (j : ι) → Set (A j)}
    (h : IsIEWDATerminal N X) : iewdaFullStep N X = X :=
  funext fun j => Set.ext fun x => ⟨fun hx => hx.1, fun hx => ⟨hx, h j x hx⟩⟩

/-- The family reached by the full procedure is terminal when the next stage changes
nothing. -/
theorem isIEWDATerminal_of_succ_eq [DecidableEq ι] {N : NormalForm ι A} {T : ℕ}
    (hT : iewdaIter N (T + 1) = iewdaIter N T) : IsIEWDATerminal N (iewdaIter N T) := by
  intro j x hx hd
  have hx' : x ∈ iewdaIter N (T + 1) j := by rw [hT]; exact hx
  exact hx'.2 hd

/-- When the full procedure stops at stage `T`, its stages form a chain of claim 4.3 (d). -/
theorem isIEWDAChain_iewdaIter [DecidableEq ι] {N : NormalForm ι A} {T : ℕ}
    (hT : iewdaIter N (T + 1) = iewdaIter N T) : IsIEWDAChain N T (iewdaIter N) where
  start _ := rfl
  step t _ := isIEWDAStep_iewdaFullStep N (iewdaIter N t)
  terminal := isIEWDATerminal_of_succ_eq hT

/-- Once the full procedure stops, it stays put. -/
theorem iewdaIter_add_of_succ_eq [DecidableEq ι] {N : NormalForm ι A} {T : ℕ}
    (hT : iewdaIter N (T + 1) = iewdaIter N T) (s : ℕ) : iewdaIter N (T + s) = iewdaIter N T := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [← Nat.add_assoc, iewdaIter, ih]
    exact iewdaFullStep_eq_self (isIEWDATerminal_of_succ_eq hT)

/-- The stopping family of the full procedure does not depend on the stopping stage. -/
theorem iewdaIter_eq_of_succ_eq [DecidableEq ι] {N : NormalForm ι A} {T T' : ℕ}
    (hT : iewdaIter N (T + 1) = iewdaIter N T) (hT' : iewdaIter N (T' + 1) = iewdaIter N T') :
    iewdaIter N T = iewdaIter N T' := by
  rcases le_total T T' with h | h
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (iewdaIter_add_of_succ_eq hT s).symm
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
    exact iewdaIter_add_of_succ_eq hT' s

/-- In a finite game the full procedure stops: some stage removes nothing. -/
theorem exists_iewdaIter_succ_eq [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)]
    (N : NormalForm ι A) : ∃ T, iewdaIter N (T + 1) = iewdaIter N T := by
  have hanti : Antitone (iewdaIter N) :=
    antitone_nat_of_succ_le fun t j => (isIEWDAStep_iewdaFullStep N (iewdaIter N t)).1 j
  obtain ⟨m, n, hmn, heq⟩ := Finite.exists_ne_map_eq_of_infinite (iewdaIter N)
  rcases Nat.lt_or_gt_of_ne hmn with h | h
  · refine ⟨m, le_antisymm (hanti (Nat.le_succ m)) ?_⟩
    rw [heq]
    exact hanti h
  · refine ⟨n, le_antisymm (hanti (Nat.le_succ n)) ?_⟩
    rw [← heq]
    exact hanti h

/-- **Claim** (O&R, §4.3, p. 63). In a finite game a family, and a set of outcomes, that survive
iterated elimination of weakly dominated actions exist (the full procedure stops at one). -/
theorem exists_survivesIEWDA [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)]
    (N : NormalForm ι A) : (∃ X, SurvivesIEWDAFamily N X) ∧ ∃ X, SurvivesIEWDA N X := by
  obtain ⟨T, hT⟩ := exists_iewdaIter_succ_eq N
  exact ⟨⟨_, T, _, isIEWDAChain_iewdaIter hT, rfl⟩,
    ⟨_, _, rfl, T, _, isIEWDAChain_iewdaIter hT, rfl⟩⟩

/-! ### Tools for weak domination in a subgame -/

/-- An action weakly dominated by an action `yᵢ ∈ Xᵢ` of the subgame (against the others'
actions in `X₋ᵢ`) is weakly dominated in the subgame. -/
theorem isWeaklyDominatedIn_of_pure [DecidableEq ι] (N : NormalForm ι A)
    {X : (j : ι) → Set (A j)} {i : ι} {x y : A i} (hy : y ∈ X i)
    (hle : ∀ b ∈ othersSet X i, N.payoff i (combine b x) ≤ N.payoff i (combine b y))
    (hlt : ∃ b ∈ othersSet X i, N.payoff i (combine b x) < N.payoff i (combine b y)) :
    IsWeaklyDominatedIn N X i x := by
  obtain ⟨b, hb, h⟩ := hlt
  refine ⟨PMF.pure y, fun z hz => ?_, fun b' hb' => ?_, b, hb, ?_⟩
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact hy
  · rw [mixedValue_pure]
    exact hle b' hb'
  · rw [mixedValue_pure]
    exact h

/-- The probabilities of a mixed strategy on a finite set sum to one. -/
theorem sum_toReal_pmf {T : Type*} [Fintype T] (α : PMF T) : ∑ y, (α y).toReal = 1 :=
  (isMixedStrategy_pmfToVec α).2

/-- A mixed strategy supported on `S` against `a₋ᵢ` yields at most a bound `v` on the payoffs of
the actions of `S` against `a₋ᵢ`. -/
theorem mixedValue_le_of_support [DecidableEq ι] (N : NormalForm ι A) {i : ι}
    [Finite (A i)] {α : PMF (A i)} {S : Set (A i)} (hα : α.support ⊆ S)
    (b : OthersProfile A i) {v : ℝ} (h : ∀ y ∈ S, N.payoff i (combine b y) ≤ v) :
    mixedValue N i α b ≤ v := by
  have := Fintype.ofFinite (A i)
  rw [mixedValue_eq_sum]
  calc ∑ y, (α y).toReal * N.payoff i (combine b y) ≤ ∑ y, (α y).toReal * v :=
        Finset.sum_le_sum fun y _ => by
          by_cases hy : α y = 0
          · simp [hy]
          · exact mul_le_mul_of_nonneg_left (h y (hα ((PMF.mem_support_iff _ _).mpr hy)))
              ENNReal.toReal_nonneg
    _ = v := by rw [← Finset.sum_mul, sum_toReal_pmf, one_mul]

/-- An action that is at least as good as every action of the subgame against every `a₋ᵢ` of
the subgame is not weakly dominated in the subgame. -/
theorem not_isWeaklyDominatedIn_of_forall_le [DecidableEq ι] (N : NormalForm ι A)
    {X : (j : ι) → Set (A j)} {i : ι} [Finite (A i)] {x : A i}
    (h : ∀ b ∈ othersSet X i, ∀ y ∈ X i, N.payoff i (combine b y) ≤ N.payoff i (combine b x)) :
    ¬IsWeaklyDominatedIn N X i x := by
  rintro ⟨α, hα, -, b, hb, hlt⟩
  exact absurd hlt (not_lt.mpr (mixedValue_le_of_support N hα b (h b hb)))

/-- An action `xᵢ ∈ Xᵢ` that is the unique best reply, among the actions of `Xᵢ`, to some
`a₋ᵢ ∈ X₋ᵢ` is not weakly dominated in the subgame: a mixed strategy that is at least as good
against `a₋ᵢ` must be the degenerate `xᵢ`. -/
theorem not_isWeaklyDominatedIn_of_unique_best [DecidableEq ι] (N : NormalForm ι A)
    {X : (j : ι) → Set (A j)} {i : ι} [Finite (A i)] {x : A i} {b : OthersProfile A i}
    (hb : b ∈ othersSet X i)
    (h : ∀ y ∈ X i, y ≠ x → N.payoff i (combine b y) < N.payoff i (combine b x)) :
    ¬IsWeaklyDominatedIn N X i x := by
  rintro ⟨α, hα, hle, b', -, hlt⟩
  have := Fintype.ofFinite (A i)
  have hzero : ∀ y, y ≠ x → (α y).toReal = 0 := by
    intro y₀ hy₀x
    by_contra hy₀
    have hy₀S : y₀ ∈ X i := hα ((PMF.mem_support_iff _ _).mpr fun h0 => hy₀ (by simp [h0]))
    have key := hle b hb
    rw [mixedValue_eq_sum] at key
    have hlt' : ∑ y, (α y).toReal * N.payoff i (combine b y) <
        ∑ y, (α y).toReal * N.payoff i (combine b x) := by
      refine Finset.sum_lt_sum (fun y _ => ?_) ⟨y₀, Finset.mem_univ _,
        mul_lt_mul_of_pos_left (h y₀ hy₀S hy₀x)
          (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hy₀))⟩
      by_cases hy : α y = 0
      · simp [hy]
      · by_cases hyx : y = x
        · rw [hyx]
        · exact mul_le_mul_of_nonneg_left
            (h y (hα ((PMF.mem_support_iff _ _).mpr hy)) hyx).le ENNReal.toReal_nonneg
    rw [← Finset.sum_mul, sum_toReal_pmf, one_mul] at hlt'
    linarith
  have hx1 : (α x).toReal = 1 := by
    have hs := sum_toReal_pmf α
    rwa [Finset.sum_eq_single x (fun y _ hy => hzero y hy) (by simp)] at hs
  rw [mixedValue_eq_sum, Finset.sum_eq_single x (fun y _ hy => by rw [hzero y hy, zero_mul])
    (by simp), hx1, one_mul] at hlt
  exact lt_irrefl _ hlt

/-- A family of singletons `({aⱼ})` is terminal for iterated elimination of weakly dominated
actions. -/
theorem isIEWDATerminal_singleton [DecidableEq ι] [∀ j, Finite (A j)] (N : NormalForm ι A)
    (a : Profile A) : IsIEWDATerminal N fun j => {a j} := by
  intro j x hx
  refine not_isWeaklyDominatedIn_of_forall_le N fun b _ y hy => ?_
  rw [Set.mem_singleton_iff.mp hy, Set.mem_singleton_iff.mp hx]

/-- The two-stage chain `A`, then `({aⱼ})`. -/
def dominantChain (a : Profile A) : ℕ → (j : ι) → Set (A j)
  | 0 => fun _ => Set.univ
  | _ => fun j => {a j}

/-- If every player `i` has an action `aᵢ` that is weakly dominant (at least as good as every
action against every `a₋ᵢ`) and the unique best reply to `a₋ᵢ`, then `({aⱼ})` is the only
family that survives iterated elimination of weakly dominated actions, whatever the order of
elimination: `aⱼ` is never weakly dominated, and in the last family every other action is
weakly dominated by `aⱼ`. -/
theorem survivesIEWDAFamily_iff_of_dominant [DecidableEq ι] [∀ j, Finite (A j)]
    (N : NormalForm ι A) (a : Profile A)
    (hdom : ∀ i (b : OthersProfile A i) (y : A i),
      N.payoff i (combine b y) ≤ N.payoff i (combine b (a i)))
    (hstrict : ∀ i (y : A i), y ≠ a i →
      N.payoff i (combine (others a i) y) < N.payoff i (combine (others a i) (a i)))
    (X : (j : ι) → Set (A j)) : SurvivesIEWDAFamily N X ↔ X = fun j => {a j} := by
  constructor
  · rintro ⟨T, Xs, h, rfl⟩
    have hmem : ∀ t ≤ T, ∀ j, a j ∈ Xs t j := by
      intro t
      induction t with
      | zero =>
        intro _ j
        rw [h.start j]
        exact Set.mem_univ _
      | succ t ih =>
        intro ht j
        by_contra hn
        exact not_isWeaklyDominatedIn_of_forall_le N (fun b _ y _ => hdom j b y)
          ((h.step t (by omega)).2 j (a j) (ih (by omega) j) hn)
    funext j
    refine Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · by_contra hxa
      exact h.terminal j x hx (isWeaklyDominatedIn_of_pure N (hmem T le_rfl j)
        (fun b _ => hdom j b x) ⟨others a j, fun k => hmem T le_rfl k, hstrict j x hxa⟩)
    · rw [Set.mem_singleton_iff.mp hx]
      exact hmem T le_rfl j
  · rintro rfl
    refine ⟨1, dominantChain a, ⟨fun _ => rfl, fun t ht => ?_, ?_⟩, rfl⟩
    · obtain rfl : t = 0 := by omega
      refine ⟨fun _ => Set.subset_univ _, fun j x _ hx => ?_⟩
      exact isWeaklyDominatedIn_of_pure N (Set.mem_univ (a j)) (fun b _ => hdom j b x)
        ⟨others a j, fun _ => Set.mem_univ _, hstrict j x hx⟩
    · exact isIEWDATerminal_singleton N a

/-- Set form of `survivesIEWDAFamily_iff_of_dominant`: `{a}` is the only set of outcomes that
survives iterated elimination of weakly dominated actions. -/
theorem survivesIEWDA_iff_of_dominant [DecidableEq ι] [∀ j, Finite (A j)]
    (N : NormalForm ι A) (a : Profile A)
    (hdom : ∀ i (b : OthersProfile A i) (y : A i),
      N.payoff i (combine b y) ≤ N.payoff i (combine b (a i)))
    (hstrict : ∀ i (y : A i), y ≠ a i →
      N.payoff i (combine (others a i) y) < N.payoff i (combine (others a i) (a i)))
    (X : Set (Profile A)) : SurvivesIEWDA N X ↔ X = {a} := by
  constructor
  · rintro ⟨Y, rfl, hY⟩
    rw [(survivesIEWDAFamily_iff_of_dominant N a hdom hstrict Y).mp hY, Set.univ_pi_singleton]
  · rintro rfl
    exact ⟨fun j => {a j}, Set.univ_pi_singleton a |>.symm,
      (survivesIEWDAFamily_iff_of_dominant N a hdom hstrict _).mpr rfl⟩

/-! ### Two-player tables -/

/-- In a two-player table, the others' action vector of player 1 whose column is `c`. -/
theorem others_pp_mem_zero {m n : ℕ}
    (X : (j : Fin 2) → Set (MWG.SimultaneousMoveGames.S2 m n j)) (r : Fin m) (c : Fin n)
    (hc : c ∈ X 1) : others (MWG.SimultaneousMoveGames.pp r c) 0 ∈ othersSet X 0 := by
  rintro ⟨k, hk⟩
  obtain rfl : k = 1 := by fin_cases k <;> simp_all
  exact hc

/-- In a two-player table, the others' action vector of player 2 whose row is `r`. -/
theorem others_pp_mem_one {m n : ℕ}
    (X : (j : Fin 2) → Set (MWG.SimultaneousMoveGames.S2 m n j)) (r : Fin m) (c : Fin n)
    (hr : r ∈ X 0) : others (MWG.SimultaneousMoveGames.pp r c) 1 ∈ othersSet X 1 := by
  rintro ⟨k, hk⟩
  obtain rfl : k = 0 := by fin_cases k <;> simp_all
  exact hr

/-- In a two-player table, player 1's action `x` is weakly dominated in the subgame `(Xⱼ)` by
`x' ∈ X₁` if `x'` is at least as good against every column of `X₂` and better against the
column `c ∈ X₂`. -/
theorem isWeaklyDominatedIn_bimatrix_zero {m n : ℕ} (u₁ u₂ : Fin m → Fin n → ℝ)
    (X : (j : Fin 2) → Set (MWG.SimultaneousMoveGames.S2 m n j))
    (x x' : MWG.SimultaneousMoveGames.S2 m n 0) (hx' : x' ∈ X 0)
    (hle : ∀ c : Fin n, c ∈ X 1 → u₁ x c ≤ u₁ x' c) (r : Fin m) (c : Fin n) (hc : c ∈ X 1)
    (hlt : u₁ x c < u₁ x' c) :
    IsWeaklyDominatedIn (MWG.SimultaneousMoveGames.bimatrix u₁ u₂) X 0 x := by
  refine isWeaklyDominatedIn_of_pure _ hx' (fun b hb => ?_)
    ⟨_, others_pp_mem_zero X r c hc, ?_⟩
  · rw [bimatrix_payoff_combine_zero, bimatrix_payoff_combine_zero]
    exact hle _ (hb ⟨1, by decide⟩)
  · rw [bimatrix_payoff_combine_zero, bimatrix_payoff_combine_zero]
    exact hlt

/-- In a two-player table, player 2's action `y` is weakly dominated in the subgame `(Xⱼ)` by
`y' ∈ X₂` if `y'` is at least as good against every row of `X₁` and better against the row
`r ∈ X₁`. -/
theorem isWeaklyDominatedIn_bimatrix_one {m n : ℕ} (u₁ u₂ : Fin m → Fin n → ℝ)
    (X : (j : Fin 2) → Set (MWG.SimultaneousMoveGames.S2 m n j))
    (y y' : MWG.SimultaneousMoveGames.S2 m n 1) (hy' : y' ∈ X 1)
    (hle : ∀ r : Fin m, r ∈ X 0 → u₂ r y ≤ u₂ r y') (r : Fin m) (c : Fin n) (hr : r ∈ X 0)
    (hlt : u₂ r y < u₂ r y') :
    IsWeaklyDominatedIn (MWG.SimultaneousMoveGames.bimatrix u₁ u₂) X 1 y := by
  refine isWeaklyDominatedIn_of_pure _ hy' (fun b hb => ?_)
    ⟨_, others_pp_mem_one X r c hr, ?_⟩
  · rw [bimatrix_payoff_combine_one, bimatrix_payoff_combine_one]
    exact hle _ (hb ⟨0, by decide⟩)
  · rw [bimatrix_payoff_combine_one, bimatrix_payoff_combine_one]
    exact hlt

/-- In a two-player table, player 1's action `x` is not weakly dominated in the subgame `(Xⱼ)`
if it is at least as good as every row of `X₁` against every column of `X₂`. -/
theorem not_isWeaklyDominatedIn_bimatrix_zero {m n : ℕ} (u₁ u₂ : Fin m → Fin n → ℝ)
    (X : (j : Fin 2) → Set (MWG.SimultaneousMoveGames.S2 m n j))
    (x : MWG.SimultaneousMoveGames.S2 m n 0)
    (h : ∀ c : Fin n, c ∈ X 1 → ∀ y : Fin m, y ∈ X 0 → u₁ y c ≤ u₁ x c) :
    ¬IsWeaklyDominatedIn (MWG.SimultaneousMoveGames.bimatrix u₁ u₂) X 0 x :=
  not_isWeaklyDominatedIn_of_forall_le _ fun b hb y hy => by
    rw [bimatrix_payoff_combine_zero, bimatrix_payoff_combine_zero]
    exact h _ (hb ⟨1, by decide⟩) y hy

/-- In a two-player table, player 2's action `y` is not weakly dominated in the subgame `(Xⱼ)`
if it is at least as good as every column of `X₂` against every row of `X₁`. -/
theorem not_isWeaklyDominatedIn_bimatrix_one {m n : ℕ} (u₁ u₂ : Fin m → Fin n → ℝ)
    (X : (j : Fin 2) → Set (MWG.SimultaneousMoveGames.S2 m n j))
    (y : MWG.SimultaneousMoveGames.S2 m n 1)
    (h : ∀ r : Fin m, r ∈ X 0 → ∀ z : Fin n, z ∈ X 1 → u₂ r z ≤ u₂ r y) :
    ¬IsWeaklyDominatedIn (MWG.SimultaneousMoveGames.bimatrix u₁ u₂) X 1 y :=
  not_isWeaklyDominatedIn_of_forall_le _ fun b hb z hz => by
    rw [bimatrix_payoff_combine_one, bimatrix_payoff_combine_one]
    exact h _ (hb ⟨0, by decide⟩) z hz

/-- In a two-player table, player 1's action `x` is not weakly dominated in the subgame `(Xⱼ)`
if it is the unique best row of `X₁` against the column `c ∈ X₂`. -/
theorem not_isWeaklyDominatedIn_bimatrix_zero_unique {m n : ℕ} (u₁ u₂ : Fin m → Fin n → ℝ)
    (X : (j : Fin 2) → Set (MWG.SimultaneousMoveGames.S2 m n j))
    (x : MWG.SimultaneousMoveGames.S2 m n 0) (r : Fin m) (c : Fin n) (hc : c ∈ X 1)
    (h : ∀ y : Fin m, y ∈ X 0 → y ≠ x → u₁ y c < u₁ x c) :
    ¬IsWeaklyDominatedIn (MWG.SimultaneousMoveGames.bimatrix u₁ u₂) X 0 x :=
  not_isWeaklyDominatedIn_of_unique_best _ (others_pp_mem_zero X r c hc) fun y hy hyx => by
    rw [bimatrix_payoff_combine_zero, bimatrix_payoff_combine_zero]
    exact h y hy hyx

/-- In a two-player table, player 2's action `y` is not weakly dominated in the subgame `(Xⱼ)`
if it is the unique best column of `X₂` against the row `r ∈ X₁`. -/
theorem not_isWeaklyDominatedIn_bimatrix_one_unique {m n : ℕ} (u₁ u₂ : Fin m → Fin n → ℝ)
    (X : (j : Fin 2) → Set (MWG.SimultaneousMoveGames.S2 m n j))
    (y : MWG.SimultaneousMoveGames.S2 m n 1) (r : Fin m) (c : Fin n) (hr : r ∈ X 0)
    (h : ∀ z : Fin n, z ∈ X 1 → z ≠ y → u₂ r z < u₂ r y) :
    ¬IsWeaklyDominatedIn (MWG.SimultaneousMoveGames.bimatrix u₁ u₂) X 1 y :=
  not_isWeaklyDominatedIn_of_unique_best _ (others_pp_mem_one X r c hr) fun z hz hzy => by
    rw [bimatrix_payoff_combine_one, bimatrix_payoff_combine_one]
    exact h z hz hzy

/-- A family `(P, Q)` of singletons of a two-player table is a family of singletons. -/
theorem sets2_singleton {m n : ℕ} (r : Fin m) (c : Fin n) :
    sets2 {r} {c} = fun j => {MWG.SimultaneousMoveGames.pp r c j} := by
  funext j
  fin_cases j <;> rfl

/-! ### Claim 4.3 (e): Figure 63.1 (p. 63) -/

/-- Player 1's payoffs in Figure 63.1 (rows `T, M, B` = `0, 1, 2`; columns `L, R` = `0, 1`). -/
def fig63U₁ : Fin 3 → Fin 2 → ℝ := ![![1, 0], ![1, 2], ![0, 2]]

/-- Player 2's payoffs in Figure 63.1. -/
def fig63U₂ : Fin 3 → Fin 2 → ℝ := ![![1, 0], ![1, 1], ![0, 1]]

/-- **Figure 63.1** (O&R, p. 63): the two-player game in which the outcome of iterated
elimination of weakly dominated actions depends on the order of elimination. -/
def fig63Game : NormalForm (Fin 2) (MWG.SimultaneousMoveGames.S2 3 2) :=
  MWG.SimultaneousMoveGames.bimatrix fig63U₁ fig63U₂

/-- The first order of Figure 63.1: remove `T` (weakly dominated by `M`), then `L` (weakly
dominated by `R`). -/
def fig63ChainTL : ℕ → (j : Fin 2) → Set (MWG.SimultaneousMoveGames.S2 3 2 j)
  | 0 => sets2 Set.univ Set.univ
  | 1 => sets2 {1, 2} Set.univ
  | _ => sets2 {1, 2} {1}

/-- The second order of Figure 63.1: remove `B` (weakly dominated by `M`), then `R` (weakly
dominated by `L`). -/
def fig63ChainBR : ℕ → (j : Fin 2) → Set (MWG.SimultaneousMoveGames.S2 3 2 j)
  | 0 => sets2 Set.univ Set.univ
  | 1 => sets2 {0, 1} Set.univ
  | _ => sets2 {0, 1} {0}

/-- The first order of Figure 63.1 is a chain of claim 4.3 (d). -/
theorem isIEWDAChain_fig63ChainTL : IsIEWDAChain fig63Game 2 fig63ChainTL where
  start := Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  step := by
    have hT : ∀ x : Fin 3, x ∉ ({1, 2} : Set (Fin 3)) → x = 0 := by
      intro x hx
      fin_cases x <;> simp_all
    have hL : ∀ x : Fin 2, x ∉ ({1} : Set (Fin 2)) → x = 0 := by
      intro x hx
      fin_cases x <;> simp_all
    intro t ht
    interval_cases t
    · refine ⟨Fin.forall_fin_two.mpr ⟨Set.subset_univ _, le_rfl⟩,
        Fin.forall_fin_two.mpr ⟨fun x _ hx' => ?_, fun x _ hx' => absurd (Set.mem_univ x) hx'⟩⟩
      -- `T` is weakly dominated by `M`
      obtain rfl := hT x hx'
      refine isWeaklyDominatedIn_bimatrix_zero fig63U₁ fig63U₂ _ _ (1 : Fin 3) trivial
        (fun c _ => ?_) 0 1 trivial (by norm_num [fig63U₁])
      fin_cases c <;> norm_num [fig63U₁]
    · refine ⟨Fin.forall_fin_two.mpr ⟨le_rfl, Set.subset_univ _⟩,
        Fin.forall_fin_two.mpr ⟨fun x hx hx' => absurd hx hx', fun x _ hx' => ?_⟩⟩
      -- `L` is weakly dominated by `R` once `T` is removed
      obtain rfl := hL x hx'
      refine isWeaklyDominatedIn_bimatrix_one fig63U₁ fig63U₂ _ _ (1 : Fin 2) trivial
        (fun r hr => ?_) 2 0 (Or.inr rfl) (by norm_num [fig63U₂])
      rcases hr with rfl | rfl <;> norm_num [fig63U₂]
  terminal := by
    refine Fin.forall_fin_two.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
    · refine not_isWeaklyDominatedIn_bimatrix_zero fig63U₁ fig63U₂ _ _ fun c hc y hy => ?_
      rw [Set.mem_singleton_iff.mp hc]
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num [fig63U₁]
    · refine not_isWeaklyDominatedIn_bimatrix_one fig63U₁ fig63U₂ _ _ fun r _ z hz => ?_
      rw [Set.mem_singleton_iff.mp hz, Set.mem_singleton_iff.mp hx]

/-- The second order of Figure 63.1 is a chain of claim 4.3 (d). -/
theorem isIEWDAChain_fig63ChainBR : IsIEWDAChain fig63Game 2 fig63ChainBR where
  start := Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  step := by
    have hB : ∀ x : Fin 3, x ∉ ({0, 1} : Set (Fin 3)) → x = 2 := by
      intro x hx
      fin_cases x <;> simp_all
    have hR : ∀ x : Fin 2, x ∉ ({0} : Set (Fin 2)) → x = 1 := by
      intro x hx
      fin_cases x <;> simp_all
    intro t ht
    interval_cases t
    · refine ⟨Fin.forall_fin_two.mpr ⟨Set.subset_univ _, le_rfl⟩,
        Fin.forall_fin_two.mpr ⟨fun x _ hx' => ?_, fun x _ hx' => absurd (Set.mem_univ x) hx'⟩⟩
      -- `B` is weakly dominated by `M`
      obtain rfl := hB x hx'
      refine isWeaklyDominatedIn_bimatrix_zero fig63U₁ fig63U₂ _ _ (1 : Fin 3) trivial
        (fun c _ => ?_) 0 0 trivial (by norm_num [fig63U₁])
      fin_cases c <;> norm_num [fig63U₁]
    · refine ⟨Fin.forall_fin_two.mpr ⟨le_rfl, Set.subset_univ _⟩,
        Fin.forall_fin_two.mpr ⟨fun x hx hx' => absurd hx hx', fun x _ hx' => ?_⟩⟩
      -- `R` is weakly dominated by `L` once `B` is removed
      obtain rfl := hR x hx'
      refine isWeaklyDominatedIn_bimatrix_one fig63U₁ fig63U₂ _ _ (0 : Fin 2) trivial
        (fun r hr => ?_) 0 0 (Or.inl rfl) (by norm_num [fig63U₂])
      rcases hr with rfl | rfl <;> norm_num [fig63U₂]
  terminal := by
    refine Fin.forall_fin_two.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
    · refine not_isWeaklyDominatedIn_bimatrix_zero fig63U₁ fig63U₂ _ _ fun c hc y hy => ?_
      rw [Set.mem_singleton_iff.mp hc]
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num [fig63U₁]
    · refine not_isWeaklyDominatedIn_bimatrix_one fig63U₁ fig63U₂ _ _ fun r _ z hz => ?_
      rw [Set.mem_singleton_iff.mp hz, Set.mem_singleton_iff.mp hx]

/-- **Claim** (O&R, §4.3, p. 63, Figure 63.1). In the game of Figure 63.1 the set of outcomes
that survives iterated elimination of weakly dominated actions depends on the order of
elimination: eliminating `T` (weakly dominated by `M`) and then `L` (weakly dominated by `R`)
leaves `{M, B} × {R}`, where player 2 chooses `R` and the payoff profile is `(2, 1)`;
eliminating `B` (weakly dominated by `M`) and then `R` (weakly dominated by `L`) leaves
`{T, M} × {L}`, where player 2 chooses `L` and the payoff profile is `(1, 1)`. -/
theorem claim_4_3_e :
    SurvivesIEWDA fig63Game (Set.univ.pi (sets2 {1, 2} {1})) ∧
      SurvivesIEWDA fig63Game (Set.univ.pi (sets2 {0, 1} {0})) ∧
      (∀ (r : Fin 3) (c : Fin 2),
        MWG.SimultaneousMoveGames.pp r c ∈ Set.univ.pi (sets2 {1, 2} {1}) →
        c = 1 ∧ fig63Game.payoff 0 (MWG.SimultaneousMoveGames.pp r c) = 2 ∧
          fig63Game.payoff 1 (MWG.SimultaneousMoveGames.pp r c) = 1) ∧
      (∀ (r : Fin 3) (c : Fin 2),
        MWG.SimultaneousMoveGames.pp r c ∈ Set.univ.pi (sets2 {0, 1} {0}) →
        c = 0 ∧ fig63Game.payoff 0 (MWG.SimultaneousMoveGames.pp r c) = 1 ∧
          fig63Game.payoff 1 (MWG.SimultaneousMoveGames.pp r c) = 1) := by
  refine ⟨⟨_, rfl, 2, fig63ChainTL, isIEWDAChain_fig63ChainTL, rfl⟩,
    ⟨_, rfl, 2, fig63ChainBR, isIEWDAChain_fig63ChainBR, rfl⟩, fun r c h => ?_,
    fun r c h => ?_⟩
  · have hr : r ∈ ({1, 2} : Set (Fin 3)) := h 0 trivial
    have hc : c = 1 := h 1 trivial
    subst hc
    refine ⟨rfl, ?_⟩
    rcases hr with rfl | rfl <;> norm_num [fig63Game, fig63U₁, fig63U₂]
  · have hr : r ∈ ({0, 1} : Set (Fin 3)) := h 0 trivial
    have hc : c = 0 := h 1 trivial
    subst hc
    refine ⟨rfl, ?_⟩
    rcases hr with rfl | rfl <;> norm_num [fig63Game, fig63U₁, fig63U₂]

/-! ### Exercise 63.2: dominance solvability (p. 63) -/

/-- **Exercise 63.2** (O&R, p. 63), the definition. A game is *dominance solvable* if all
players are indifferent between all outcomes that survive the procedure in which all the weakly
dominated actions of each player are eliminated at each stage (`iewdaIter`, stopped at a stage
`T` after which nothing changes). -/
def IsDominanceSolvable [DecidableEq ι] (N : NormalForm ι A) : Prop :=
  ∃ T, iewdaIter N (T + 1) = iewdaIter N T ∧
    ∀ i, ∀ a ∈ Set.univ.pi (iewdaIter N T), ∀ a' ∈ Set.univ.pi (iewdaIter N T),
      N.payoff i a = N.payoff i a'

/-- Dominance solvability can be checked at any stage at which the full procedure stops. -/
theorem isDominanceSolvable_iff [DecidableEq ι] {N : NormalForm ι A} {T : ℕ}
    (hT : iewdaIter N (T + 1) = iewdaIter N T) :
    IsDominanceSolvable N ↔ ∀ i, ∀ a ∈ Set.univ.pi (iewdaIter N T),
      ∀ a' ∈ Set.univ.pi (iewdaIter N T), N.payoff i a = N.payoff i a' := by
  constructor
  · rintro ⟨T', hT', h⟩
    rw [iewdaIter_eq_of_succ_eq hT hT']
    exact h
  · exact fun h => ⟨T, hT, h⟩

/-- A game in which the full procedure stops at a single outcome is dominance solvable. -/
theorem isDominanceSolvable_of_singleton [DecidableEq ι] {N : NormalForm ι A} {T : ℕ}
    (hT : iewdaIter N (T + 1) = iewdaIter N T) {a : Profile A}
    (ha : iewdaIter N T = fun j => {a j}) : IsDominanceSolvable N := by
  refine ⟨T, hT, fun i a₁ h₁ a₂ h₂ => ?_⟩
  rw [ha, Set.univ_pi_singleton, Set.mem_singleton_iff] at h₁ h₂
  rw [h₁, h₂]

/-- Player 1's payoffs in the example of Exercise 63.2 (rows `T, B` = `0, 1`; columns
`L, R` = `0, 1`): `T = (0, 0), (0, 0)` and `B = (0, 1), (1, 0)`. -/
def ex632U₁ : Fin 2 → Fin 2 → ℝ := ![![0, 0], ![0, 1]]

/-- Player 2's payoffs in the example of Exercise 63.2. -/
def ex632U₂ : Fin 2 → Fin 2 → ℝ := ![![0, 0], ![1, 0]]

/-- **Exercise 63.2** (O&R, p. 63), the example: a `2 × 2` game. -/
def ex632Game : NormalForm (Fin 2) (MWG.SimultaneousMoveGames.S2 2 2) :=
  MWG.SimultaneousMoveGames.bimatrix ex632U₁ ex632U₂

/-- In the example of Exercise 63.2 the first stage of the full procedure removes `T` (weakly
dominated by `B`) and `R` (weakly dominated by `L`) and keeps `B` (the unique best reply to
`R`) and `L` (the unique best reply to `B`). -/
theorem iewdaIter_ex632Game_one : iewdaIter ex632Game 1 = sets2 {1} {0} := by
  have h0 : ∀ x : Fin 2, x ∉ ({1} : Set (Fin 2)) → x = 0 := by
    intro x hx
    fin_cases x <;> simp_all
  have h1 : ∀ x : Fin 2, x ∉ ({0} : Set (Fin 2)) → x = 1 := by
    intro x hx
    fin_cases x <;> simp_all
  refine funext (Fin.forall_fin_two.mpr ⟨Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩,
    Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩)
  · by_contra hx'
    obtain rfl := h0 x hx'
    exact hx.2 (isWeaklyDominatedIn_bimatrix_zero ex632U₁ ex632U₂ _ _ (1 : Fin 2) trivial
      (fun c _ => by fin_cases c <;> norm_num [ex632U₁]) 0 1 trivial (by norm_num [ex632U₁]))
  · have hx1 : x = (1 : Fin 2) := hx
    subst hx1
    refine ⟨trivial, not_isWeaklyDominatedIn_bimatrix_zero_unique ex632U₁ ex632U₂ _ _ 0 1
      trivial fun y _ hy => ?_⟩
    obtain rfl := h0 y hy
    norm_num [ex632U₁]
  · by_contra hx'
    obtain rfl := h1 x hx'
    exact hx.2 (isWeaklyDominatedIn_bimatrix_one ex632U₁ ex632U₂ _ _ (0 : Fin 2) trivial
      (fun r _ => by fin_cases r <;> norm_num [ex632U₂]) 1 0 trivial (by norm_num [ex632U₂]))
  · have hx0 : x = (0 : Fin 2) := hx
    subst hx0
    refine ⟨trivial, not_isWeaklyDominatedIn_bimatrix_one_unique ex632U₁ ex632U₂ _ _ 1 0
      trivial fun z _ hz => ?_⟩
    obtain rfl := h1 z hz
    norm_num [ex632U₂]

/-- In the example of Exercise 63.2 the full procedure stops at `{(B, L)}`. -/
theorem iewdaIter_ex632Game_two : iewdaIter ex632Game (1 + 1) = iewdaIter ex632Game 1 := by
  change iewdaFullStep ex632Game (iewdaIter ex632Game 1) = _
  rw [iewdaIter_ex632Game_one, sets2_singleton]
  exact iewdaFullStep_eq_self (isIEWDATerminal_singleton _ _)

/-- The order of Exercise 63.2 that removes only `R` at the first stage. -/
def ex632ChainR : ℕ → (j : Fin 2) → Set (MWG.SimultaneousMoveGames.S2 2 2 j)
  | 0 => sets2 Set.univ Set.univ
  | _ => sets2 Set.univ {0}

/-- Removing only `R` leaves the terminal family `{T, B} × {L}`. -/
theorem isIEWDAChain_ex632ChainR : IsIEWDAChain ex632Game 1 ex632ChainR where
  start := Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  step := by
    have h1 : ∀ x : Fin 2, x ∉ ({0} : Set (Fin 2)) → x = 1 := by
      intro x hx
      fin_cases x <;> simp_all
    intro t ht
    obtain rfl : t = 0 := by omega
    refine ⟨Fin.forall_fin_two.mpr ⟨le_rfl, Set.subset_univ _⟩,
      Fin.forall_fin_two.mpr ⟨fun x _ hx' => absurd (Set.mem_univ x) hx', fun x _ hx' => ?_⟩⟩
    obtain rfl := h1 x hx'
    exact isWeaklyDominatedIn_bimatrix_one ex632U₁ ex632U₂ _ _ (0 : Fin 2) trivial
      (fun r _ => by fin_cases r <;> norm_num [ex632U₂]) 1 0 trivial (by norm_num [ex632U₂])
  terminal := by
    have hz : ∀ y : Fin 2, ex632U₁ y 0 = 0 := by
      intro y
      fin_cases y <;> rfl
    refine Fin.forall_fin_two.mpr ⟨fun x _ => ?_, fun x hx => ?_⟩
    · refine not_isWeaklyDominatedIn_bimatrix_zero ex632U₁ ex632U₂ _ _ fun c hc y _ => ?_
      rw [Set.mem_singleton_iff.mp hc, hz, hz x]
    · refine not_isWeaklyDominatedIn_bimatrix_one ex632U₁ ex632U₂ _ _ fun r _ z hz' => ?_
      rw [Set.mem_singleton_iff.mp hz', Set.mem_singleton_iff.mp hx]

/-- **Exercise 63.2** (O&R, p. 63). The game `ex632Game` (rows `T = (0, 0), (0, 0)` and
`B = (0, 1), (1, 0)`) is dominance solvable: the full procedure removes `T` and `R` together and
stops at `{(B, L)}`. But removing only `R` at the first stage leaves `{T, B} × {L}`, which
survives iterated elimination of weakly dominated actions, and player 2 is not indifferent
between its outcomes `(T, L)` (payoff `0`) and `(B, L)` (payoff `1`). -/
theorem exercise_63_2 :
    IsDominanceSolvable ex632Game ∧
      Set.univ.pi (iewdaIter ex632Game 1) = {MWG.SimultaneousMoveGames.pp 1 0} ∧
      ∃ X, SurvivesIEWDA ex632Game X ∧ ∃ i, ∃ a ∈ X, ∃ a' ∈ X,
        ex632Game.payoff i a ≠ ex632Game.payoff i a' := by
  have hone : iewdaIter ex632Game 1 = fun j => {MWG.SimultaneousMoveGames.pp 1 0 j} := by
    rw [iewdaIter_ex632Game_one, sets2_singleton]
  refine ⟨isDominanceSolvable_of_singleton iewdaIter_ex632Game_two hone,
    by rw [hone, Set.univ_pi_singleton], Set.univ.pi (sets2 Set.univ {0}),
    ⟨_, rfl, 1, ex632ChainR, isIEWDAChain_ex632ChainR, rfl⟩, 1,
    MWG.SimultaneousMoveGames.pp 0 0, ?_, MWG.SimultaneousMoveGames.pp 1 0, ?_, ?_⟩
  · intro j _
    fin_cases j
    · trivial
    · rfl
  · intro j _
    fin_cases j
    · trivial
    · rfl
  · simp only [ex632Game, MWG.SimultaneousMoveGames.bimatrix_payoff_one,
      MWG.SimultaneousMoveGames.pp_zero, MWG.SimultaneousMoveGames.pp_one]
    norm_num [ex632U₂]

/-! ### Exercise 64.2 (p. 64) -/

/-- **Exercise 64.2** (O&R, p. 64). The mixed strategy `mᵢ` of player `i` is *weakly dominated*
if some mixed strategy `αᵢ` satisfies `Uᵢ(a₋ᵢ, αᵢ) ≥ Uᵢ(a₋ᵢ, mᵢ)` for all `a₋ᵢ ∈ A₋ᵢ` and
`Uᵢ(a₋ᵢ, αᵢ) > Uᵢ(a₋ᵢ, mᵢ)` for some `a₋ᵢ ∈ A₋ᵢ` (Definition 62.1 for mixed strategies). -/
def IsMixedWeaklyDominated [DecidableEq ι] (N : NormalForm ι A) (i : ι) (m : PMF (A i)) :
    Prop :=
  ∃ α : PMF (A i), (∀ b, mixedValue N i m b ≤ mixedValue N i α b) ∧
    ∃ b, mixedValue N i m b < mixedValue N i α b

/-- A degenerate mixed strategy is weakly dominated iff its action is (Definition 62.1). -/
theorem isMixedWeaklyDominated_pure_iff [DecidableEq ι] (N : NormalForm ι A) (i : ι)
    (x : A i) : IsMixedWeaklyDominated N i (PMF.pure x) ↔ IsWeaklyDominated N i x := by
  simp only [IsMixedWeaklyDominated, IsWeaklyDominated, mixedValue_pure]

/-- Player `i`'s expected payoff from the mixed strategy `αᵢ` given the belief `μ`:
`∑ a₋ᵢ, μ(a₋ᵢ) Uᵢ(a₋ᵢ, αᵢ)`. -/
noncomputable def mixedBeliefValue [DecidableEq ι] (N : NormalForm ι A) (i : ι)
    (μ : Belief A i) (α : PMF (A i)) : ℝ :=
  ∑' b, (μ b).toReal * mixedValue N i α b

/-- The expected payoff of a degenerate mixed strategy given a belief is that of its action. -/
theorem mixedBeliefValue_pure [DecidableEq ι] (N : NormalForm ι A) (i : ι) (μ : Belief A i)
    (x : A i) : mixedBeliefValue N i μ (PMF.pure x) = beliefValue N i μ x := by
  simp only [mixedBeliefValue, mixedValue_pure, beliefValue]

/-- **Exercise 64.2** (O&R, p. 64). In a finite strategic game (nonempty action sets) a mixed
strategy `mᵢ` of player `i` that is not weakly dominated is a best response, among all mixed
strategies of player `i`, to a belief that assigns positive probability to every vector
`a₋ᵢ ∈ A₋ᵢ` of actions of the other players.

Proof (Stiemke's alternative, MWG's `stiemke_alternative`, in place of the book's hint): let
`g(aᵢ, a₋ᵢ) = uᵢ(a₋ᵢ, aᵢ) - Uᵢ(a₋ᵢ, mᵢ)`. A nonnegative vector `τ` on `Aᵢ` with
`∑ τ(aᵢ) g(aᵢ, a₋ᵢ) ≥ 0` for all `a₋ᵢ` and `> 0` for some would, normalised, weakly dominate
`mᵢ`; so by Stiemke there is `y ≫ 0` on `A₋ᵢ` with `∑ y(a₋ᵢ) g(aᵢ, a₋ᵢ) ≤ 0` for every `aᵢ`,
and the belief `y / ∑ y` works. -/
theorem exercise_64_2 [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)] [∀ j, Nonempty (A j)]
    (N : NormalForm ι A) (i : ι) (m : PMF (A i)) (hnd : ¬IsMixedWeaklyDominated N i m) :
    ∃ μ : Belief A i, (∀ b, μ b ≠ 0) ∧
      ∀ α : PMF (A i), mixedBeliefValue N i μ α ≤ mixedBeliefValue N i μ m := by
  classical
  have := Fintype.ofFinite ι
  have : ∀ j, Fintype (A j) := fun j => Fintype.ofFinite (A j)
  have hno : ∀ τ : A i → ℝ, (∀ a, 0 ≤ τ a) →
      (∀ b, 0 ≤ ∑ a, τ a * (N.payoff i (combine b a) - mixedValue N i m b)) →
      ∀ b, ∑ a, τ a * (N.payoff i (combine b a) - mixedValue N i m b) = 0 := by
    intro τ hτ0 hge b₀
    by_contra hne
    have hpos : 0 < ∑ a, τ a * (N.payoff i (combine b₀ a) - mixedValue N i m b₀) :=
      (hge b₀).lt_of_ne (Ne.symm hne)
    have htpos : 0 < ∑ a, τ a := by
      rcases (Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => hτ0 a).eq_or_lt with h0 | h0
      · have hz : ∀ a, τ a = 0 := fun a =>
          (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hτ0 a).1 h0.symm a (Finset.mem_univ a)
        simp [hz] at hpos
      · exact h0
    have hτm : IsMixedStrategy fun a => τ a / ∑ a, τ a := by
      refine ⟨fun a => div_nonneg (hτ0 a) htpos.le, ?_⟩
      rw [← Finset.sum_div, div_self htpos.ne']
    have hcmp : ∀ b, mixedValue N i (vecToPMF _ hτm) b - mixedValue N i m b =
        (∑ a, τ a * (N.payoff i (combine b a) - mixedValue N i m b)) / ∑ a, τ a := by
      intro b
      rw [mixedValue_eq_sum]
      simp only [vecToPMF_apply_toReal]
      have e1 : ∑ a, τ a * (N.payoff i (combine b a) - mixedValue N i m b) =
          ∑ a, τ a * N.payoff i (combine b a) - (∑ a, τ a) * mixedValue N i m b := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [e1, sub_div, mul_div_cancel_left₀ _ htpos.ne', Finset.sum_div]
      congr 1
      exact Finset.sum_congr rfl fun a _ => by ring
    refine hnd ⟨vecToPMF _ hτm, fun b => ?_, b₀, ?_⟩
    · have h1 := hcmp b
      have h2 := div_nonneg (hge b) htpos.le
      linarith
    · have h1 := hcmp b₀
      have h2 := div_pos hpos htpos
      linarith
  obtain ⟨y, hypos, hya⟩ := MWG.SimultaneousMoveGames.stiemke_alternative
    (fun a b => N.payoff i (combine b a) - mixedValue N i m b) hno
  have hY : 0 < ∑ b, y b := Finset.sum_pos (fun b _ => hypos b) Finset.univ_nonempty
  have hμ : IsMixedStrategy fun b => y b / ∑ b, y b := by
    refine ⟨fun b => div_nonneg (hypos b).le hY.le, ?_⟩
    rw [← Finset.sum_div, div_self hY.ne']
  have hkey : ∀ a, ∑ b, y b / (∑ b, y b) * N.payoff i (combine b a) ≤
      ∑ b, y b / (∑ b, y b) * mixedValue N i m b := by
    intro a
    have h : ∑ b, y b * (N.payoff i (combine b a) - mixedValue N i m b) ≤ 0 := hya a
    have e : ∑ b, y b / (∑ b, y b) * N.payoff i (combine b a) -
        ∑ b, y b / (∑ b, y b) * mixedValue N i m b =
        (∑ b, y b * (N.payoff i (combine b a) - mixedValue N i m b)) / ∑ b, y b := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun b _ => by ring
    have h2 := div_nonpos_of_nonpos_of_nonneg h hY.le
    linarith
  have hval : ∀ α' : PMF (A i), mixedBeliefValue N i (vecToPMF _ hμ) α' =
      ∑ b, y b / (∑ b, y b) * mixedValue N i α' b := by
    intro α'
    rw [mixedBeliefValue, tsum_fintype]
    simp only [vecToPMF_apply_toReal]
  refine ⟨vecToPMF _ hμ, fun b h0 => ?_, fun α => ?_⟩
  · have h := vecToPMF_apply_toReal _ hμ b
    rw [h0, ENNReal.toReal_zero] at h
    exact (div_pos (hypos b) hY).ne' h.symm
  · rw [hval, hval]
    calc ∑ b, y b / (∑ b, y b) * mixedValue N i α b =
          ∑ a, (α a).toReal * ∑ b, y b / (∑ b, y b) * N.payoff i (combine b a) := by
          simp only [mixedValue_eq_sum, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      _ ≤ ∑ a, (α a).toReal * ∑ b, y b / (∑ b, y b) * mixedValue N i m b :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hkey a) ENNReal.toReal_nonneg
      _ = ∑ b, y b / (∑ b, y b) * mixedValue N i m b := by
          rw [← Finset.sum_mul, sum_toReal_pmf, one_mul]

/-- **Exercise 64.2** (O&R, p. 64), the converse: in a finite game a mixed strategy that is a
best response to a belief assigning positive probability to every `a₋ᵢ` is not weakly
dominated. -/
theorem exercise_64_2_converse [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)]
    (N : NormalForm ι A) (i : ι) (m : PMF (A i)) (μ : Belief A i) (hμ : ∀ b, μ b ≠ 0)
    (hbr : ∀ α : PMF (A i), mixedBeliefValue N i μ α ≤ mixedBeliefValue N i μ m) :
    ¬IsMixedWeaklyDominated N i m := by
  have := Fintype.ofFinite ι
  have : ∀ j, Fintype (A j) := fun j => Fintype.ofFinite (A j)
  rintro ⟨α, hle, b₀, hlt⟩
  have h := hbr α
  rw [mixedBeliefValue, mixedBeliefValue, tsum_fintype, tsum_fintype] at h
  have h2 : ∑ b, (μ b).toReal * mixedValue N i m b < ∑ b, (μ b).toReal * mixedValue N i α b :=
    Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (hle b) ENNReal.toReal_nonneg)
      ⟨b₀, Finset.mem_univ _,
        mul_lt_mul_of_pos_left hlt (ENNReal.toReal_pos (hμ b₀) (μ.apply_ne_top b₀))⟩
  linarith

/-- **Exercise 64.2** (O&R, p. 64), both directions: in a finite strategic game a mixed strategy
is not weakly dominated iff it is a best response to a belief that assigns positive probability
to every vector of actions of the other players. -/
theorem exercise_64_2_iff [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)]
    [∀ j, Nonempty (A j)] (N : NormalForm ι A) (i : ι) (m : PMF (A i)) :
    ¬IsMixedWeaklyDominated N i m ↔ ∃ μ : Belief A i, (∀ b, μ b ≠ 0) ∧
      ∀ α : PMF (A i), mixedBeliefValue N i μ α ≤ mixedBeliefValue N i μ m :=
  ⟨exercise_64_2 N i m, fun ⟨μ, hμ, hbr⟩ => exercise_64_2_converse N i m μ hμ hbr⟩

/-- **Exercise 64.2** (O&R, p. 64), for actions: in a finite strategic game an action that is
not weakly dominated (Definition 62.1) is a best response to a belief that assigns positive
probability to every vector of actions of the other players. -/
theorem exercise_64_2_action [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)]
    [∀ j, Nonempty (A j)] (N : NormalForm ι A) (i : ι) (x : A i)
    (hnd : ¬IsWeaklyDominated N i x) :
    ∃ μ : Belief A i, (∀ b, μ b ≠ 0) ∧ IsBRToBelief N i μ x := by
  obtain ⟨μ, hμ, hbr⟩ :=
    exercise_64_2 N i (PMF.pure x) ((isMixedWeaklyDominated_pure_iff N i x).not.mpr hnd)
  refine ⟨μ, hμ, fun y => ?_⟩
  have h := hbr (PMF.pure y)
  rwa [mixedBeliefValue_pure, mixedBeliefValue_pure] at h

/-- Exercise 64.2 needs the other players' action sets to be nonempty (part of the definition
of a strategic game): with an empty `Aₖ`, `k ≠ i`, no belief of player `i` exists, while no
mixed strategy is weakly dominated. -/
theorem exercise_64_2_needs_nonempty :
    ¬IsMixedWeaklyDominated (zeroPayoffGame (Fin 2) fun k => if k = 0 then Unit else Empty) 0
        (PMF.pure ()) ∧
      IsEmpty (Belief (fun k : Fin 2 => if k = 0 then Unit else Empty) 0) := by
  have hE : IsEmpty (OthersProfile (fun k : Fin 2 => if k = 0 then Unit else Empty) 0) :=
    ⟨fun b => (b ⟨1, by decide⟩ : Empty).elim⟩
  refine ⟨fun ⟨_, _, b, _⟩ => hE.elim b, ⟨fun μ => ?_⟩⟩
  obtain ⟨b, -⟩ := μ.support_nonempty
  exact hE.elim b

/-- **Claim** (O&R, §4.3, p. 64). By Lemma 60.1, in a finite game an action that is not strictly
dominated is a best response to some belief; Exercise 64.2 strengthens this for an action that
is not weakly dominated: it is a best response to a belief that assigns positive probability to
every vector of actions of the other players. -/
theorem claim_4_3_g [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)] [∀ j, Nonempty (A j)]
    (N : NormalForm ι A) (i : ι) (x : A i) :
    (¬IsStrictlyDominated N i x → ∃ μ : Belief A i, IsBRToBelief N i μ x) ∧
      (¬IsWeaklyDominated N i x → ∃ μ : Belief A i, (∀ b, μ b ≠ 0) ∧ IsBRToBelief N i μ x) :=
  ⟨(lemma_60_1_exists_belief N i x).mpr, exercise_64_2_action N i x⟩

end OR.Rationalizability
