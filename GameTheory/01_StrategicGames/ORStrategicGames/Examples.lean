/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORStrategicGames.NashEquilibrium
import MWGSimultaneousMoveGames.Examples8B
import MWGNoncooperativeGames.MatchingPennies

/-!
# The two-player examples of §2.3

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 2, §2.3 (pp. 15-17), with the claims
about these examples on p. 19 (§2.4), pp. 20-21 (Exercise 20.4) and pp. 23-24 (§2.5).

* **Encoding.** Players are `Fin 2` (O&R's player 1 is `0`, player 2 is `1`), and both players
  have the action set `Fin 2`, the row (column) `0` being the first row (column) printed. The
  game is the constant family `fun _ => Fin 2`, so that `A₁ = A₂` holds literally, as symmetric
  games (Exercise 20.4) require. `payoffTable u₁ u₂` is the payoff game with payoff tables
  `u₁, u₂ : α → α → ℝ` (rows are player 1's actions), and the strategic game is
  `StrategicGame.ofPayoff` of it: as the book says, the payoff functions represent the
  preferences. Actions have readable names (`BoS.bach`, `HawkDove.hawk`, ...).
* **The games** (reusable values): `bos` (Example 15.3), `coordination` (Example 16.1),
  `prisonersDilemma` (Example 16.2), `hawkDove` (Example 16.3) and `matchingPenniesGame`
  (Example 17.1; the name avoids MWG's `matchingPennies`). Their payoff games are `bosPayoff`,
  `coordinationPayoff`, `prisonersDilemmaPayoff`, `hawkDovePayoff`, `matchingPenniesPayoff`.
* **Nash equilibria.** The set of Nash equilibria is computed exactly for each game
  (`example_15_3`, `example_16_1`, `example_16_2`, `example_16_3`, `example_17_1`), together with
  the verbal claims: mutual interest in the coordination game (`claim_2_3_b`), strict dominance
  and gains from cooperation in the Prisoner's Dilemma (`example_16_2_dominance`, `claim_2_3_c`),
  the ordering of outcomes in Hawk–Dove (`example_16_3_ordering`), strict competitiveness of
  Matching Pennies (`claim_2_3_a`), the existence of games without Nash equilibrium
  (`claim_2_4_a`), `max min < min max` in Matching Pennies (`claim_2_5_j`), and the failure of
  the guarantee property of equilibrium strategies in BoS (`claim_2_5_m`).
* **Symmetric games** (Exercise 20.4): `StrategicGame.IsSymmetric` and
  `StrategicGame.IsSymmetricEquilibrium` (`claim_2_4_i`); Hawk–Dove is a finite symmetric game
  all of whose Nash equilibria are asymmetric (`exercise_20_4_2`).
* **Bridges.** The Prisoner's Dilemma of MWG Figure 8.B.1 has different payoffs but the same
  preferences (`prisonersDilemma_pref_iff_mwg`, `prisonersDilemma_isNashEquilibrium_iff_mwg`);
  MWG's Matching Pennies (Example 7.B.1) is O&R's with the players' roles exchanged (in MWG
  player 1 pays on a match: `matchingPenniesPayoff_eq_mwg`).
-/

namespace OR.StrategicGames

open Kreps.ChoicePreferenceUtility MWG.NoncooperativeGames Function

/-! ### Two-player payoff tables -/

/-- The two-player payoff game in which both players choose from `α` and the payoffs are given by
the tables `u₁ u₂ : α → α → ℝ`: `uᵢ x y` is player `i`'s payoff when player 1 chooses the row
`x` and player 2 the column `y` (O&R, Figure 13.1 convention, p. 13). -/
def payoffTable {α : Type*} (u₁ u₂ : α → α → ℝ) : NormalForm (Fin 2) fun _ => α where
  payoff i a := if i = 0 then u₁ (a 0) (a 1) else u₂ (a 0) (a 1)

variable {α : Type*}

@[simp] theorem payoffTable_payoff_zero (u₁ u₂ : α → α → ℝ) (x y : α) :
    (payoffTable u₁ u₂).payoff 0 (prof2 x y) = u₁ x y := rfl

@[simp] theorem payoffTable_payoff_one (u₁ u₂ : α → α → ℝ) (x y : α) :
    (payoffTable u₁ u₂).payoff 1 (prof2 x y) = u₂ x y := rfl

/-- Two-player profiles are equal iff both players' actions are. -/
theorem prof2_inj {B : Fin 2 → Type*} {x x' : B 0} {y y' : B 1} :
    prof2 x y = prof2 x' y' ↔ x = x' ∧ y = y' := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => by rw [h.1, h.2]⟩
  · simpa using congrFun h 0
  · simpa using congrFun h 1

/-- In a payoff game `a ≻ᵢ b` iff `uᵢ(a) > uᵢ(b)`. -/
theorem StrategicGame.strict_ofPayoff_iff {ι : Type*} {A : ι → Type*} (N : NormalForm ι A)
    (i : ι) (a b : Profile A) :
    Strict ((StrategicGame.ofPayoff N).pref i) a b ↔ N.payoff i b < N.payoff i a :=
  ⟨fun h => not_le.mp h.2, fun h => ⟨h.le, not_le.mpr h⟩⟩

/-- Player 1's preference in a payoff table: `(x, y) ≿₁ (x', y')` iff `u₁(x, y) ≥ u₁(x', y')`. -/
theorem pref_payoffTable_zero (u₁ u₂ : α → α → ℝ) (x y x' y' : α) :
    (StrategicGame.ofPayoff (payoffTable u₁ u₂)).pref 0 (prof2 x y) (prof2 x' y') ↔
      u₁ x' y' ≤ u₁ x y :=
  Iff.rfl

/-- Player 2's preference in a payoff table: `(x, y) ≿₂ (x', y')` iff `u₂(x, y) ≥ u₂(x', y')`. -/
theorem pref_payoffTable_one (u₁ u₂ : α → α → ℝ) (x y x' y' : α) :
    (StrategicGame.ofPayoff (payoffTable u₁ u₂)).pref 1 (prof2 x y) (prof2 x' y') ↔
      u₂ x' y' ≤ u₂ x y :=
  Iff.rfl

/-- Nash equilibrium in a payoff table: `(x, y)` is a Nash equilibrium iff `x` maximises
`u₁(·, y)` and `y` maximises `u₂(x, ·)`. -/
theorem isNashEquilibrium_payoffTable_iff (u₁ u₂ : α → α → ℝ) (x y : α) :
    (StrategicGame.ofPayoff (payoffTable u₁ u₂)).IsNashEquilibrium (prof2 x y) ↔
      (∀ x', u₁ x' y ≤ u₁ x y) ∧ ∀ y', u₂ x y' ≤ u₂ x y := by
  rw [StrategicGame.isNashEquilibrium_prof2_iff]
  rfl

/-! ### Example 15.3: Bach or Stravinsky? (BoS) -/

/-- The action Bach (row and column `0` of Figure 16.1). -/
abbrev BoS.bach : Fin 2 := 0

/-- The action Stravinsky (row and column `1` of Figure 16.1). -/
abbrev BoS.stravinsky : Fin 2 := 1

/-- Player 1's payoffs in BoS (Figure 16.1): `(B, B) ↦ 2`, `(S, S) ↦ 1`, otherwise `0`. -/
def bosU₁ : Fin 2 → Fin 2 → ℝ := ![![2, 0], ![0, 1]]

/-- Player 2's payoffs in BoS (Figure 16.1): `(B, B) ↦ 1`, `(S, S) ↦ 2`, otherwise `0`. -/
def bosU₂ : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 2]]

/-- BoS as a payoff game (Figure 16.1, O&R, p. 16). -/
def bosPayoff : NormalForm (Fin 2) fun _ => Fin 2 := payoffTable bosU₁ bosU₂

/-- **Example 15.3** (O&R, p. 15). The game BoS: the preferences are those represented by the
payoffs of Figure 16.1. -/
def bos : StrategicGame (Fin 2) fun _ => Fin 2 := StrategicGame.ofPayoff bosPayoff

/-- **Example 15.3** (O&R, p. 15). BoS has exactly two Nash equilibria, `(Bach, Bach)` and
`(Stravinsky, Stravinsky)`. -/
theorem example_15_3 :
    {a | bos.IsNashEquilibrium a} =
      {prof2 BoS.bach BoS.bach, prof2 BoS.stravinsky BoS.stravinsky} := by
  ext a
  obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, a = prof2 x y := ⟨a 0, a 1, eq_prof2 a⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, prof2_inj, bos,
    bosPayoff, isNashEquilibrium_payoffTable_iff, Fin.forall_fin_two]
  fin_cases x <;> fin_cases y <;> norm_num [bosU₁, bosU₂]

/-- **Example 15.3** (O&R, p. 15). The story of BoS: the players' main concern is to go out
together (each strictly prefers either coordinated outcome to either uncoordinated one), but
player 1 prefers Bach and player 2 prefers Stravinsky. -/
theorem example_15_3_preferences :
    (∀ i (x y : Fin 2), x ≠ y → Strict (bos.pref i) (prof2 BoS.bach BoS.bach) (prof2 x y) ∧
      Strict (bos.pref i) (prof2 BoS.stravinsky BoS.stravinsky) (prof2 x y)) ∧
    Strict (bos.pref 0) (prof2 BoS.bach BoS.bach) (prof2 BoS.stravinsky BoS.stravinsky) ∧
    Strict (bos.pref 1) (prof2 BoS.stravinsky BoS.stravinsky) (prof2 BoS.bach BoS.bach) := by
  simp only [bos, bosPayoff, StrategicGame.strict_ofPayoff_iff]
  refine ⟨fun i x y hxy => ?_, by norm_num [bosU₁], by norm_num [bosU₂]⟩
  fin_cases i <;> fin_cases x <;> fin_cases y <;> simp_all [bosU₁, bosU₂]

/-! ### Example 16.1: a coordination game -/

/-- The action Mozart (row and column `0` of Figure 16.2). -/
abbrev Coord.mozart : Fin 2 := 0

/-- The action Mahler (row and column `1` of Figure 16.2). -/
abbrev Coord.mahler : Fin 2 := 1

/-- The (common) payoffs of the coordination game (Figure 16.2): `(Mo, Mo) ↦ 2`,
`(Ma, Ma) ↦ 1`, otherwise `0`. -/
def coordinationU : Fin 2 → Fin 2 → ℝ := ![![2, 0], ![0, 1]]

/-- The coordination game as a payoff game (Figure 16.2, O&R, p. 16): both players get
`coordinationU`. -/
def coordinationPayoff : NormalForm (Fin 2) fun _ => Fin 2 :=
  payoffTable coordinationU coordinationU

/-- **Example 16.1** (O&R, p. 16). The coordination game of Figure 16.2. -/
def coordination : StrategicGame (Fin 2) fun _ => Fin 2 :=
  StrategicGame.ofPayoff coordinationPayoff

/-- **Example 16.1** (O&R, p. 16). Like BoS, the coordination game has exactly two Nash
equilibria, `(Mozart, Mozart)` and `(Mahler, Mahler)`. -/
theorem example_16_1 :
    {a | coordination.IsNashEquilibrium a} =
      {prof2 Coord.mozart Coord.mozart, prof2 Coord.mahler Coord.mahler} := by
  ext a
  obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, a = prof2 x y := ⟨a 0, a 1, eq_prof2 a⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, prof2_inj,
    coordination, coordinationPayoff, isNashEquilibrium_payoffTable_iff, Fin.forall_fin_two]
  fin_cases x <;> fin_cases y <;> norm_num [coordinationU]

/-- **Claim** (O&R, §2.3, p. 16). In the coordination game the players have a mutual interest in
reaching `(Mozart, Mozart)`: it is each player's most preferred outcome, and both players
strictly prefer it to the other equilibrium `(Mahler, Mahler)`, which is nevertheless a Nash
equilibrium. -/
theorem claim_2_3_b :
    (∀ i b, coordination.pref i (prof2 Coord.mozart Coord.mozart) b) ∧
      (∀ i, Strict (coordination.pref i) (prof2 Coord.mozart Coord.mozart)
        (prof2 Coord.mahler Coord.mahler)) ∧
      coordination.IsNashEquilibrium (prof2 Coord.mahler Coord.mahler) := by
  refine ⟨fun i b => ?_, fun i => ?_, ?_⟩
  · obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, b = prof2 x y := ⟨b 0, b 1, eq_prof2 b⟩
    fin_cases i
    · simp only [Fin.zero_eta, coordination, coordinationPayoff, pref_payoffTable_zero]
      fin_cases x <;> fin_cases y <;> norm_num [coordinationU]
    · simp only [Fin.mk_one, coordination, coordinationPayoff, pref_payoffTable_one]
      fin_cases x <;> fin_cases y <;> norm_num [coordinationU]
  · simp only [coordination, StrategicGame.strict_ofPayoff_iff]
    fin_cases i <;> norm_num [coordinationPayoff, coordinationU]
  · have h := example_16_1
    rw [Set.ext_iff] at h
    exact (h _).mpr (Or.inr rfl)

/-! ### Example 16.2: the Prisoner's Dilemma -/

/-- The action Don't Confess (row and column `0` of Figure 17.1). -/
abbrev PD.dontConfess : Fin 2 := 0

/-- The action Confess (row and column `1` of Figure 17.1). -/
abbrev PD.confess : Fin 2 := 1

/-- Player 1's payoffs in the Prisoner's Dilemma (Figure 17.1): `(D, D) ↦ 3`, `(D, C) ↦ 0`,
`(C, D) ↦ 4`, `(C, C) ↦ 1`. -/
def prisonersDilemmaU₁ : Fin 2 → Fin 2 → ℝ := ![![3, 0], ![4, 1]]

/-- Player 2's payoffs in the Prisoner's Dilemma (Figure 17.1): `(D, D) ↦ 3`, `(D, C) ↦ 4`,
`(C, D) ↦ 0`, `(C, C) ↦ 1`. -/
def prisonersDilemmaU₂ : Fin 2 → Fin 2 → ℝ := ![![3, 4], ![0, 1]]

/-- The Prisoner's Dilemma as a payoff game (Figure 17.1, O&R, p. 17). -/
def prisonersDilemmaPayoff : NormalForm (Fin 2) fun _ => Fin 2 :=
  payoffTable prisonersDilemmaU₁ prisonersDilemmaU₂

/-- **Example 16.2** (O&R, p. 16). The Prisoner's Dilemma of Figure 17.1. -/
def prisonersDilemma : StrategicGame (Fin 2) fun _ => Fin 2 :=
  StrategicGame.ofPayoff prisonersDilemmaPayoff

/-- The prison sentences (in years) of the story of Example 16.2: both confess, three years each;
only one confesses, he is freed and the other gets four years; neither confesses, one year
each. Entry `x y` is the sentence of player 1 when player 1 plays `x` and player 2 plays `y`. -/
def prisonersDilemmaYears : Fin 2 → Fin 2 → ℝ := ![![1, 4], ![0, 3]]

/-- **Example 16.2** (O&R, p. 16). The payoffs of Figure 17.1 are "a convenient payoff
representation" of the story: each prisoner prefers fewer years in prison, so the game is the
one in which each player's payoff is minus his sentence. -/
theorem example_16_2_story :
    prisonersDilemma = StrategicGame.ofPayoff (payoffTable (fun x y => -prisonersDilemmaYears x y)
      (fun x y => -prisonersDilemmaYears y x)) := by
  ext i a b
  obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, a = prof2 x y := ⟨a 0, a 1, eq_prof2 a⟩
  obtain ⟨x', y', rfl⟩ : ∃ x y : Fin 2, b = prof2 x y := ⟨b 0, b 1, eq_prof2 b⟩
  fin_cases i
  · simp only [Fin.zero_eta, prisonersDilemma, prisonersDilemmaPayoff, pref_payoffTable_zero]
    fin_cases x <;> fin_cases y <;> fin_cases x' <;> fin_cases y' <;>
      norm_num [prisonersDilemmaU₁, prisonersDilemmaYears]
  · simp only [Fin.mk_one, prisonersDilemma, prisonersDilemmaPayoff, pref_payoffTable_one]
    fin_cases x <;> fin_cases y <;> fin_cases x' <;> fin_cases y' <;>
      norm_num [prisonersDilemmaU₂, prisonersDilemmaYears]

/-- **Example 16.2** (O&R, p. 16). "Whatever one player does, the other prefers Confess to
Don't Confess": Confess strictly dominates Don't Confess for each player. -/
theorem example_16_2_dominance :
    (∀ y, Strict (prisonersDilemma.pref 0) (prof2 PD.confess y) (prof2 PD.dontConfess y)) ∧
      ∀ x, Strict (prisonersDilemma.pref 1) (prof2 x PD.confess) (prof2 x PD.dontConfess) := by
  simp only [prisonersDilemma, StrategicGame.strict_ofPayoff_iff, prisonersDilemmaPayoff,
    payoffTable_payoff_zero, payoffTable_payoff_one]
  refine ⟨fun y => ?_, fun x => ?_⟩
  · fin_cases y <;> norm_num [prisonersDilemmaU₁]
  · fin_cases x <;> norm_num [prisonersDilemmaU₂]

/-- **Example 16.2** (O&R, p. 16). The Prisoner's Dilemma has a unique Nash equilibrium,
`(Confess, Confess)`. -/
theorem example_16_2 :
    {a | prisonersDilemma.IsNashEquilibrium a} = {prof2 PD.confess PD.confess} := by
  ext a
  obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, a = prof2 x y := ⟨a 0, a 1, eq_prof2 a⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, prof2_inj, prisonersDilemma,
    prisonersDilemmaPayoff, isNashEquilibrium_payoffTable_iff, Fin.forall_fin_two]
  fin_cases x <;> fin_cases y <;> norm_num [prisonersDilemmaU₁, prisonersDilemmaU₂]

/-- **Claim** (O&R, §2.3, p. 16). There are gains from cooperation: both players strictly prefer
`(Don't Confess, Don't Confess)` to the equilibrium `(Confess, Confess)`, so the unique Nash
equilibrium is Pareto dominated. -/
theorem claim_2_3_c :
    ∀ i, Strict (prisonersDilemma.pref i) (prof2 PD.dontConfess PD.dontConfess)
      (prof2 PD.confess PD.confess) := by
  intro i
  simp only [prisonersDilemma, StrategicGame.strict_ofPayoff_iff]
  fin_cases i <;> norm_num [prisonersDilemmaPayoff, prisonersDilemmaU₁, prisonersDilemmaU₂]

open MWG.SimultaneousMoveGames in
/-- Bridge to MWG Figure 8.B.1. MWG's Prisoner's Dilemma has different payoffs (`-2, -10, -1, -5`
for player 1) but, with the same labelling (`0` = don't confess, `1` = confess), it represents
the same preferences as O&R's Figure 17.1. -/
theorem prisonersDilemma_pref_iff_mwg (i : Fin 2) (x y x' y' : Fin 2) :
    prisonersDilemma.pref i (prof2 x y) (prof2 x' y') ↔
      (bimatrix pdU₁ pdU₂).payoff i (pp x' y') ≤ (bimatrix pdU₁ pdU₂).payoff i (pp x y) := by
  fin_cases i
  · simp only [Fin.zero_eta, prisonersDilemma, prisonersDilemmaPayoff, pref_payoffTable_zero,
      bimatrix_payoff_zero, pp_zero, pp_one]
    fin_cases x <;> fin_cases y <;> fin_cases x' <;> fin_cases y' <;>
      norm_num [prisonersDilemmaU₁, pdU₁]
  · simp only [Fin.mk_one, prisonersDilemma, prisonersDilemmaPayoff, pref_payoffTable_one,
      bimatrix_payoff_one, pp_zero, pp_one]
    fin_cases x <;> fin_cases y <;> fin_cases x' <;> fin_cases y' <;>
      norm_num [prisonersDilemmaU₂, pdU₂]

open MWG.SimultaneousMoveGames in
/-- Bridge to MWG Figure 8.B.1: O&R's and MWG's Prisoner's Dilemmas have the same Nash
equilibria (MWG Definition 8.D.1); in particular `figure_8_B_1_dilemma` is the MWG counterpart
of `example_16_2`. -/
theorem prisonersDilemma_isNashEquilibrium_iff_mwg (x y : Fin 2) :
    prisonersDilemma.IsNashEquilibrium (prof2 x y) ↔
      IsNashEquilibrium (bimatrix pdU₁ pdU₂) (pp x y) := by
  rw [StrategicGame.isNashEquilibrium_prof2_iff, bimatrix_isNash_iff]
  simp only [prisonersDilemma_pref_iff_mwg, bimatrix_payoff_zero, bimatrix_payoff_one, pp_zero,
    pp_one]

/-! ### Example 16.3: Hawk–Dove -/

/-- The action Dove (row and column `0` of Figure 17.2). -/
abbrev HD.dove : Fin 2 := 0

/-- The action Hawk (row and column `1` of Figure 17.2). -/
abbrev HD.hawk : Fin 2 := 1

/-- Player 1's payoffs in Hawk–Dove (Figure 17.2): `(D, D) ↦ 3`, `(D, H) ↦ 1`, `(H, D) ↦ 4`,
`(H, H) ↦ 0`. -/
def hawkDoveU₁ : Fin 2 → Fin 2 → ℝ := ![![3, 1], ![4, 0]]

/-- Player 2's payoffs in Hawk–Dove (Figure 17.2): `(D, D) ↦ 3`, `(D, H) ↦ 4`, `(H, D) ↦ 1`,
`(H, H) ↦ 0`. -/
def hawkDoveU₂ : Fin 2 → Fin 2 → ℝ := ![![3, 4], ![1, 0]]

/-- Hawk–Dove as a payoff game (Figure 17.2, O&R, p. 17). -/
def hawkDovePayoff : NormalForm (Fin 2) fun _ => Fin 2 := payoffTable hawkDoveU₁ hawkDoveU₂

/-- **Example 16.3** (O&R, p. 16). The game Hawk–Dove of Figure 17.2. -/
def hawkDove : StrategicGame (Fin 2) fun _ => Fin 2 := StrategicGame.ofPayoff hawkDovePayoff

/-- **Example 16.3** (O&R, p. 17). Hawk–Dove has exactly two Nash equilibria,
`(Dove, Hawk)` and `(Hawk, Dove)`. -/
theorem example_16_3 :
    {a | hawkDove.IsNashEquilibrium a} = {prof2 HD.dove HD.hawk, prof2 HD.hawk HD.dove} := by
  ext a
  obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, a = prof2 x y := ⟨a 0, a 1, eq_prof2 a⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, prof2_inj, hawkDove,
    hawkDovePayoff, isNashEquilibrium_payoffTable_iff, Fin.forall_fin_two]
  fin_cases x <;> fin_cases y <;> norm_num [hawkDoveU₁, hawkDoveU₂]

/-- **Example 16.3** (O&R, pp. 16-17). The payoffs of Figure 17.2 capture the verbal
description: each animal's best outcome is that in which it is a hawk and the other a dove, the
worst is that in which both are hawks, and each prefers to be hawkish if its opponent is dovish
and dovish if its opponent is hawkish. -/
theorem example_16_3_ordering :
    (∀ b, b ≠ prof2 HD.hawk HD.dove → Strict (hawkDove.pref 0) (prof2 HD.hawk HD.dove) b) ∧
    (∀ b, b ≠ prof2 HD.dove HD.hawk → Strict (hawkDove.pref 1) (prof2 HD.dove HD.hawk) b) ∧
    (∀ i b, b ≠ prof2 HD.hawk HD.hawk → Strict (hawkDove.pref i) b (prof2 HD.hawk HD.hawk)) ∧
    Strict (hawkDove.pref 0) (prof2 HD.hawk HD.dove) (prof2 HD.dove HD.dove) ∧
    Strict (hawkDove.pref 0) (prof2 HD.dove HD.hawk) (prof2 HD.hawk HD.hawk) ∧
    Strict (hawkDove.pref 1) (prof2 HD.dove HD.hawk) (prof2 HD.dove HD.dove) ∧
    Strict (hawkDove.pref 1) (prof2 HD.hawk HD.dove) (prof2 HD.hawk HD.hawk) := by
  simp only [hawkDove, StrategicGame.strict_ofPayoff_iff, hawkDovePayoff]
  refine ⟨fun b hb => ?_, fun b hb => ?_, Fin.forall_fin_two.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩,
    by norm_num [hawkDoveU₁], by norm_num [hawkDoveU₁], by norm_num [hawkDoveU₂],
    by norm_num [hawkDoveU₂]⟩ <;>
  · obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, b = prof2 x y := ⟨b 0, b 1, eq_prof2 b⟩
    rw [Ne, prof2_inj] at hb
    simp only [payoffTable_payoff_zero, payoffTable_payoff_one]
    revert hb
    fin_cases x <;> fin_cases y <;> norm_num [hawkDoveU₁, hawkDoveU₂]

/-! ### Example 17.1: Matching Pennies -/

/-- The action Head (row and column `0` of Figure 17.3). -/
abbrev MP.head : Fin 2 := 0

/-- The action Tail (row and column `1` of Figure 17.3). -/
abbrev MP.tail : Fin 2 := 1

/-- Player 1's payoffs in Matching Pennies (Figure 17.3): the dollars she receives, `1` if the
choices are the same and `-1` if they differ. -/
def matchingPenniesU₁ : Fin 2 → Fin 2 → ℝ := ![![1, -1], ![-1, 1]]

/-- Player 2's payoffs in Matching Pennies (Figure 17.3): `-1` if the choices are the same and
`1` if they differ. -/
def matchingPenniesU₂ : Fin 2 → Fin 2 → ℝ := ![![-1, 1], ![1, -1]]

/-- Matching Pennies as a payoff game (Figure 17.3, O&R, p. 17). -/
def matchingPenniesPayoff : NormalForm (Fin 2) fun _ => Fin 2 :=
  payoffTable matchingPenniesU₁ matchingPenniesU₂

/-- **Example 17.1** (O&R, p. 17). The game Matching Pennies of Figure 17.3 (named so as not to
clash with MWG's `matchingPennies`). -/
def matchingPenniesGame : StrategicGame (Fin 2) fun _ => Fin 2 :=
  StrategicGame.ofPayoff matchingPenniesPayoff

/-- Player 1's payoff in Matching Pennies is `1` on a match and `-1` otherwise, player 2's is its
negative: each person cares only about the money he receives (O&R, Example 17.1, p. 17). -/
theorem matchingPenniesPayoff_apply (x y : Fin 2) :
    matchingPenniesPayoff.payoff 0 (prof2 x y) = (if x = y then 1 else -1) ∧
      matchingPenniesPayoff.payoff 1 (prof2 x y) = -matchingPenniesPayoff.payoff 0 (prof2 x y) := by
  simp only [matchingPenniesPayoff, payoffTable_payoff_zero, payoffTable_payoff_one]
  fin_cases x <;> fin_cases y <;> norm_num [matchingPenniesU₁, matchingPenniesU₂]

/-- **Example 17.1** (O&R, p. 17). Matching Pennies has no Nash equilibrium. -/
theorem example_17_1 : {a | matchingPenniesGame.IsNashEquilibrium a} = ∅ := by
  ext a
  obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, a = prof2 x y := ⟨a 0, a 1, eq_prof2 a⟩
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, matchingPenniesGame,
    matchingPenniesPayoff, isNashEquilibrium_payoffTable_iff, Fin.forall_fin_two]
  fin_cases x <;> fin_cases y <;> norm_num [matchingPenniesU₁, matchingPenniesU₂]

/-- **Claim** (O&R, §2.3, p. 17). Matching Pennies, in which the interests of the players are
diametrically opposed, is strictly competitive (Definition 21.1): its payoffs sum to zero. -/
theorem claim_2_3_a : matchingPenniesGame.IsStrictlyCompetitive := by
  refine ofPayoff_isStrictlyCompetitive _ fun a => ?_
  obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, a = prof2 x y := ⟨a 0, a 1, eq_prof2 a⟩
  exact (matchingPenniesPayoff_apply x y).2

/-- Bridge to MWG Example 7.B.1. MWG's Matching Pennies (`matchingPennies`, same action labels:
`0` = heads) has the players' roles exchanged: there player 1 pays on a match. O&R's player 1
gets what MWG's player 2 gets, and vice versa. -/
theorem matchingPenniesPayoff_eq_mwg (a : Profile fun _ : Fin 2 => Fin 2) :
    matchingPenniesPayoff.payoff 0 a = matchingPennies.payoff 1 a ∧
      matchingPenniesPayoff.payoff 1 a = matchingPennies.payoff 0 a := by
  obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, a = prof2 x y := ⟨a 0, a 1, eq_prof2 a⟩
  simp only [matchingPenniesPayoff, payoffTable_payoff_zero, payoffTable_payoff_one,
    matchingPennies, mpPay, prof2_zero, prof2_one]
  fin_cases x <;> fin_cases y <;> norm_num [matchingPenniesU₁, matchingPenniesU₂]

/-- **Claim** (O&R, §2.4, p. 19). Not every strategic game has a Nash equilibrium: Matching
Pennies is a finite strategic game (Definition 11.1) with none. -/
theorem claim_2_4_a :
    ∃ G : StrategicGame (Fin 2) fun _ => Fin 2,
      IsStrategicGameData (Fin 2) (fun _ => Fin 2) G.pref ∧ IsFiniteGame (fun _ : Fin 2 => Fin 2) ∧
      ∀ a, ¬G.IsNashEquilibrium a := by
  refine ⟨matchingPenniesGame, (definition_11_1 _).mpr ⟨inferInstance, fun _ => ⟨0⟩, _, rfl⟩,
    fun _ => inferInstance, fun a ha => ?_⟩
  have h : a ∈ {a | matchingPenniesGame.IsNashEquilibrium a} := ha
  rw [example_17_1] at h
  exact h

/-- **Claim** (O&R, §2.5, p. 23). In Matching Pennies `max_x min_y u₁(x, y) = -1` and
`min_y max_x u₁(x, y) = 1`, so `max_x min_y u₁ < min_y max_x u₁`: every `min_y u₁(x, y)` is `-1`
and every `max_x u₁(x, y)` is `1` (both attained), stated also with player 1's security levels
and suprema/infima in `EReal`. -/
theorem claim_2_5_j :
    (∀ x, IsLeast (Set.range fun y => matchingPenniesPayoff.payoff 0 (prof2 x y)) (-1)) ∧
    (∀ y, IsGreatest (Set.range fun x => matchingPenniesPayoff.payoff 0 (prof2 x y)) 1) ∧
    (⨆ x, securityLevel₁ matchingPenniesPayoff x) = ((-1 : ℝ) : EReal) ∧
    (⨅ y, ⨆ x, (matchingPenniesPayoff.payoff 0 (prof2 x y) : EReal)) = ((1 : ℝ) : EReal) ∧
    ((-1 : ℝ) : EReal) < ((1 : ℝ) : EReal) := by
  have hL : ∀ x, IsLeast (Set.range fun y => matchingPenniesPayoff.payoff 0 (prof2 x y)) (-1) := by
    intro x
    simp only [matchingPenniesPayoff, payoffTable_payoff_zero]
    refine ⟨?_, ?_⟩
    · fin_cases x
      · exact ⟨1, by norm_num [matchingPenniesU₁]⟩
      · exact ⟨0, by norm_num [matchingPenniesU₁]⟩
    · rintro _ ⟨y, rfl⟩
      fin_cases x <;> fin_cases y <;> norm_num [matchingPenniesU₁]
  have hG : ∀ y, IsGreatest (Set.range fun x => matchingPenniesPayoff.payoff 0 (prof2 x y)) 1 := by
    intro y
    simp only [matchingPenniesPayoff, payoffTable_payoff_zero]
    refine ⟨⟨y, ?_⟩, ?_⟩
    · fin_cases y <;> norm_num [matchingPenniesU₁]
    · rintro _ ⟨x, rfl⟩
      fin_cases x <;> fin_cases y <;> norm_num [matchingPenniesU₁]
  have hS : ∀ x, securityLevel₁ matchingPenniesPayoff x = ((-1 : ℝ) : EReal) :=
    fun x => eInf_eq_of_isLeast (hL x)
  have hM : ∀ y, (⨆ x, (matchingPenniesPayoff.payoff 0 (prof2 x y) : EReal)) = ((1 : ℝ) : EReal) :=
    by
    intro y
    obtain ⟨⟨x₀, hx₀⟩, hub⟩ := hG y
    refine le_antisymm (iSup_le fun x => EReal.coe_le_coe_iff.mpr (hub ⟨x, rfl⟩)) ?_
    exact le_iSup_of_le x₀ (EReal.coe_le_coe_iff.mpr hx₀.ge)
  refine ⟨hL, hG, ?_, ?_, EReal.coe_lt_coe_iff.mpr (by norm_num)⟩
  · simp only [hS, iSup_const]
  · simp only [hM, iInf_const]

/-- **Claim** (O&R, §2.5, p. 24). In a game that is not strictly competitive an equilibrium
strategy need not guarantee the equilibrium payoff. BoS is not strictly competitive; at each of
its equilibria, each player is strictly worse off if the other player changes action, so neither
player's equilibrium strategy guarantees his equilibrium payoff. In payoffs: player 1's security
level of Bach is `0`, below her payoff `2` at `(Bach, Bach)`. -/
theorem claim_2_5_m :
    ¬bos.IsStrictlyCompetitive ∧
    bos.IsNashEquilibrium (prof2 BoS.bach BoS.bach) ∧
    Strict (bos.pref 0) (prof2 BoS.bach BoS.bach) (prof2 BoS.bach BoS.stravinsky) ∧
    Strict (bos.pref 1) (prof2 BoS.bach BoS.bach) (prof2 BoS.stravinsky BoS.bach) ∧
    bos.IsNashEquilibrium (prof2 BoS.stravinsky BoS.stravinsky) ∧
    Strict (bos.pref 0) (prof2 BoS.stravinsky BoS.stravinsky) (prof2 BoS.stravinsky BoS.bach) ∧
    Strict (bos.pref 1) (prof2 BoS.stravinsky BoS.stravinsky) (prof2 BoS.bach BoS.stravinsky) ∧
    securityLevel₁ bosPayoff BoS.bach = ((0 : ℝ) : EReal) ∧
    bosPayoff.payoff 0 (prof2 BoS.bach BoS.bach) = 2 := by
  have hNE := example_15_3
  rw [Set.ext_iff] at hNE
  have hL : IsLeast (Set.range fun y => bosPayoff.payoff 0 (prof2 BoS.bach y)) 0 := by
    simp only [bosPayoff, payoffTable_payoff_zero]
    refine ⟨⟨1, by norm_num [bosU₁]⟩, ?_⟩
    rintro _ ⟨y, rfl⟩
    fin_cases y <;> norm_num [bosU₁]
  refine ⟨fun h => ?_, (hNE _).mpr (Or.inl rfl), ?_, ?_, (hNE _).mpr (Or.inr rfl), ?_, ?_,
    eInf_eq_of_isLeast hL, by norm_num [bosPayoff, bosU₁]⟩
  · have := (h (prof2 BoS.bach BoS.bach) (prof2 BoS.bach BoS.stravinsky)).mp
      (by norm_num [bos, bosPayoff, pref_payoffTable_zero, bosU₁])
    norm_num [bos, bosPayoff, pref_payoffTable_one, bosU₂] at this
  all_goals
    simp only [bos, StrategicGame.strict_ofPayoff_iff, bosPayoff, payoffTable_payoff_zero,
      payoffTable_payoff_one]
    norm_num [bosU₁, bosU₂]

/-! ### Symmetric games (Exercise 20.4, pp. 20-21) -/

/-- **Claim** (O&R, Exercise 20.4, p. 20). A two-player game is *symmetric* if `A₁ = A₂` (the
game has the constant action family `fun _ => α`) and `(a₁, a₂) ≿₁ (b₁, b₂)` iff
`(a₂, a₁) ≿₂ (b₂, b₁)` for all `a, b ∈ A`. -/
def StrategicGame.IsSymmetric (G : StrategicGame (Fin 2) fun _ => α) : Prop :=
  ∀ a₁ a₂ b₁ b₂ : α, G.pref 0 (prof2 a₁ a₂) (prof2 b₁ b₂) ↔ G.pref 1 (prof2 a₂ a₁) (prof2 b₂ b₁)

/-- **Claim** (O&R, Exercise 20.4, p. 21). A *symmetric equilibrium* of a two-player game with
`A₁ = A₂` is a Nash equilibrium `(a*, a*)` in which both players choose the same action. -/
def StrategicGame.IsSymmetricEquilibrium (G : StrategicGame (Fin 2) fun _ => α)
    (a : Profile fun _ : Fin 2 => α) : Prop :=
  G.IsNashEquilibrium a ∧ a 0 = a 1

/-- **Claim** (O&R, §2.4, Exercise 20.4, pp. 20-21). Symmetric games and symmetric equilibria:
in profile form, `G` is symmetric iff `a ≿₁ b ⟺ (a₂, a₁) ≿₂ (b₂, b₁)` for all profiles, and a
symmetric equilibrium is a Nash equilibrium of the form `(a*, a*)`. -/
theorem claim_2_4_i (G : StrategicGame (Fin 2) fun _ => α) :
    (G.IsSymmetric ↔
      ∀ a b : Profile fun _ : Fin 2 => α,
        G.pref 0 a b ↔ G.pref 1 (prof2 (a 1) (a 0)) (prof2 (b 1) (b 0))) ∧
    ∀ a, G.IsSymmetricEquilibrium a ↔ ∃ x, a = prof2 x x ∧ G.IsNashEquilibrium (prof2 x x) := by
  refine ⟨⟨fun h a b => ?_, fun h a₁ a₂ b₁ b₂ => h (prof2 a₁ a₂) (prof2 b₁ b₂)⟩, fun a => ?_⟩
  · conv_lhs => rw [eq_prof2 a, eq_prof2 b]
    exact h _ _ _ _
  · constructor
    · rintro ⟨hN, h01⟩
      have ha : a = prof2 (a 0) (a 0) := by
        conv_lhs => rw [eq_prof2 a]
        rw [h01]
      exact ⟨a 0, ha, by rw [← ha]; exact hN⟩
    · rintro ⟨x, rfl, hN⟩
      exact ⟨hN, rfl⟩

/-- A payoff table with `u₂(x, y) = u₁(y, x)` defines a symmetric game. -/
theorem isSymmetric_ofPayoff_payoffTable (u : α → α → ℝ) :
    (StrategicGame.ofPayoff (payoffTable u fun x y => u y x)).IsSymmetric :=
  fun _ _ _ _ => Iff.rfl

/-- In a symmetric game, if `(x, y)` is a Nash equilibrium so is `(y, x)`. -/
theorem StrategicGame.IsSymmetric.isNashEquilibrium_swap {G : StrategicGame (Fin 2) fun _ => α}
    (hG : G.IsSymmetric) {x y : α} (h : G.IsNashEquilibrium (prof2 x y)) :
    G.IsNashEquilibrium (prof2 y x) := by
  rw [StrategicGame.isNashEquilibrium_prof2_iff] at h ⊢
  exact ⟨fun x' => (hG y x x' x).mpr (h.2 x'), fun y' => (hG x y y' y).mp (h.1 y')⟩

/-- Player 2's Hawk–Dove payoffs are player 1's with the roles exchanged. -/
theorem hawkDoveU₂_eq : hawkDoveU₂ = fun x y => hawkDoveU₁ y x := by
  funext x y
  fin_cases x <;> fin_cases y <;> rfl

/-- Hawk–Dove is a symmetric game. -/
theorem hawkDove_isSymmetric : hawkDove.IsSymmetric := by
  rw [hawkDove, hawkDovePayoff, hawkDoveU₂_eq]
  exact isSymmetric_ofPayoff_payoffTable _

/-- Matching Pennies is not symmetric (a discriminating instance for
`StrategicGame.IsSymmetric`). -/
theorem matchingPenniesGame_not_isSymmetric : ¬matchingPenniesGame.IsSymmetric := by
  intro h
  have := (h MP.head MP.head MP.head MP.tail).mp
    (by norm_num [matchingPenniesGame, matchingPenniesPayoff, pref_payoffTable_zero,
      matchingPenniesU₁])
  norm_num [matchingPenniesGame, matchingPenniesPayoff, pref_payoffTable_one,
    matchingPenniesU₂] at this

/-- **Exercise 20.4** (O&R, p. 21), second part, for Hawk–Dove: it is a finite symmetric game
that has Nash equilibria, all of them asymmetric. -/
theorem exercise_20_4_2_hawkDove :
    IsFiniteGame (fun _ : Fin 2 => Fin 2) ∧ hawkDove.IsSymmetric ∧
      (∃ a, hawkDove.IsNashEquilibrium a) ∧ ∀ a, ¬hawkDove.IsSymmetricEquilibrium a := by
  have hNE := example_16_3
  rw [Set.ext_iff] at hNE
  refine ⟨fun _ => inferInstance, hawkDove_isSymmetric, ⟨_, (hNE _).mpr (Or.inl rfl)⟩, ?_⟩
  rintro a ⟨ha, h01⟩
  rcases (hNE a).mp ha with rfl | rfl <;> simp at h01

/-- **Exercise 20.4** (O&R, p. 21), second part: there is a finite symmetric game that has a
Nash equilibrium but only asymmetric ones (Hawk–Dove, Example 16.3). -/
theorem exercise_20_4_2 :
    ∃ G : StrategicGame (Fin 2) fun _ => Fin 2,
      IsStrategicGameData (Fin 2) (fun _ => Fin 2) G.pref ∧ IsFiniteGame (fun _ : Fin 2 => Fin 2) ∧
      G.IsSymmetric ∧ (∃ a, G.IsNashEquilibrium a) ∧
      ∀ a, G.IsNashEquilibrium a → ¬G.IsSymmetricEquilibrium a := by
  obtain ⟨hfin, hsym, hex, hasym⟩ := exercise_20_4_2_hawkDove
  exact ⟨hawkDove, (definition_11_1 _).mpr ⟨inferInstance, fun _ => ⟨0⟩, _, rfl⟩, hfin, hsym,
    hex, fun a _ => hasym a⟩

end OR.StrategicGames
