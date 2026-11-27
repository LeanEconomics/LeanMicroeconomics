import MWGSimultaneousMoveGames.Examples8B
import MWGSimultaneousMoveGames.Existence
import MWGNoncooperativeGames.MatchingPennies
import MWGDynamicGames.Entry
import MWGDynamicGames.DominanceBI
import MWGDynamicGames.Rubinstein
import MWGDynamicGames.Repeated
import MWGMarketPower.FolkTheorem
import MWGSimultaneousMoveGames.Bayesian
import MWGSimultaneousMoveGames.FirstPriceUniform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Probability.Kernel.Basic
import MWGDynamicGames.EntryTwo
import MWGDynamicGames.Beliefs
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MWGDynamicGames.Sequential
import MWGAdverseSelection.Refinements
import MWGAdverseSelection.SignalingEq
import Mathlib.Basic.NNReal.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue
import MWGMechanismDesign.DifferentiableCase
import MWGMechanismDesign.ExpectedExternality
import Mathlib.Probability.ProbabilityMassFunction.Constructions
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Games, strategies and Nash equilibrium

Tirole, Chapter 11 introduction, §11.1 and §11.2 (pp. 423-428), footnotes 1-9, Figures
11.1-11.6, Exercises 11.1, 11.2 and 11.4 with their Answers (pp. 453-454). Exercises 11.3, 11.5,
11.6 and footnote 39 are in `NashEquilibriumTwo`.

* **Games 1-3** (Figures 11.1, 11.2, 11.4) are built as MWG extensive forms (`game1Tree`,
  `game2Tree`, `game3Tree`; Games 1 and 2 reuse the trees of MWG's Matching Pennies B and C with
  Tirole's payoffs), with reusable payoff functions `g1Out`, `g3Out` on finite action types and
  reaction tables `g1React`, `g3React`. Their normal forms (Figure 11.3, Exercise 11.1 (ii)) are
  MWG bimatrix games `game1`, `game2`, `game3`, bridged to MWG's `toNormalForm` of the trees
  (`claim_11_1_b_game1`, `claim_11_1_b_game2`, `exercise_11_1_ii_bridge`); footnote 3's reversed
  tree has the same normal form (`footnote_11_3`). Information sets, perfect information and
  perfect recall (`claim_11_1_information_sets`, `exercise_11_1_i`), strategy counts, mixed
  strategies (`claim_11_1_mixed`) and Kuhn's theorem (`footnote_11_6`, MWG's `kuhn_theorem`).
* **Tirole's definitions** of pure and mixed Nash equilibrium and dominance, bridged to MWG
  Definitions 8.D.1, 8.D.2 and 8.B.2 (`isTNash_iff`, `isTMixedNash_iff`, `isTDominated_iff`);
  existence of mixed equilibria in finite games is MWG's Proposition 8.D.2 (`claim_11_2_g`).
* **Dominance and equilibria of the examples**: Game 1 weak dominance and iterated elimination
  (`claim_11_2_a`-`claim_11_2_c`, MWG's `WDStep2`), the prisoner's dilemma (`claim_11_2_d`), Game
  2 (`claim_11_2_e`), all pure equilibria of Games 1, 2, 3 (`claim_11_2_m_game1`,
  `claim_11_2_m_game2`, `exercise_11_4`), matching pennies (`claim_11_2_f`, unique mixed
  equilibrium `claim_11_2_f_unique`), battle of the sexes (`claim_11_2_h`, all three equilibria
  `claim_11_2_h_all`).
* **First-order conditions** (`claim_11_2_i`: with own-concave differentiable payoffs, Nash
  equilibrium ⇔ all FOCs) and the differentiated Bertrand duopoly (`claim_11_2_j`-`claim_11_2_l`).
* **Exercise 11.2**, the second-bid auction, for any tie-breaking rule: truthful bidding is
  weakly dominant (`exercise_11_2_i`, `exercise_11_2_i_weaklyDominant`), the winner's surplus
  is `v_n − v_{n−1}` (`exercise_11_2_ii`), and truthful bidding is optimal under any beliefs
  (`exercise_11_2_iii`).

Departures (see the corrections file): the printed FOC + local SOC sufficiency claim is false
(`claim_11_2_i_counterexample`); the Bertrand equilibrium needs `b > 0`
(`claim_11_2_l_b_zero`); the auction's tie-breaking rule is left arbitrary and bidder `n` wins
only if `v_{n−1} < v_n`.
-/

namespace TIO.GameTheoryManual

open MWG.SimultaneousMoveGames MWG.NoncooperativeGames Function

/-! ### Games 1 and 2 (Figures 11.1-11.3)

Encoding: player 1 is `0`, player 2 is `1`. Actions `Fin 2`: player 1's `0 = L`, `1 = R`;
player 2's `0 = ℓ`, `1 = r`. -/

/-- **Figures 11.1-11.2** (Tirole, p. 424). The payoff of player `i` in Games 1 and 2 when
player 1 takes action `a` and player 2 takes action `b`:
`(L, ℓ) ↦ (2, 0)`, `(L, r) ↦ (2, −1)`, `(R, ℓ) ↦ (1, 0)`, `(R, r) ↦ (3, 1)`. -/
def g1Out (i a b : Fin 2) : ℝ :=
  if i = 0 then ![![2, 2], ![1, 3]] a b else ![![0, -1], ![0, 1]] a b

/-- Player 2's four pure strategies in Game 1, in Tirole's order (p. 425): `a₂¹ = (ℓ, ℓ)`,
`a₂² = (r, r)`, `a₂³ = (ℓ, r)`, `a₂⁴ = (r, ℓ)`, where `(x, y)` means "`x` after `L`, `y` after
`R`". `g1React k a` is player 2's action after player 1's action `a` under strategy `k`. -/
def g1React (k : Fin 4) (a : Fin 2) : Fin 2 :=
  ![![0, 0], ![1, 1], ![0, 1], ![1, 0]] k a

/-- Player 1's payoffs in the normal form of Game 1 (Figure 11.3). -/
def g1U₁ (a : Fin 2) (k : Fin 4) : ℝ := g1Out 0 a (g1React k a)

/-- Player 2's payoffs in the normal form of Game 1 (Figure 11.3). -/
def g1U₂ (a : Fin 2) (k : Fin 4) : ℝ := g1Out 1 a (g1React k a)

/-- **Figure 11.3, Game 1** (Tirole, p. 425). The normal form of Game 1, as printed:
`L : (2,0) (2,−1) (2,0) (2,−1)`, `R : (1,0) (3,1) (3,1) (1,0)`. -/
theorem figure_11_3_game1 :
    g1U₁ = ![![2, 2, 2, 2], ![1, 3, 3, 1]] ∧ g1U₂ = ![![0, -1, 0, -1], ![0, 1, 1, 0]] := by
  refine ⟨funext fun a => funext fun k => ?_, funext fun a => funext fun k => ?_⟩ <;>
    fin_cases a <;> fin_cases k <;> rfl

/-- The normal form of Game 1 (Figure 11.3), an MWG normal-form game. -/
abbrev game1 : NormalForm (Fin 2) (S2 2 4) := bimatrix g1U₁ g1U₂

/-- Player 1's payoffs in Game 2 (Figure 11.3). -/
def g2U₁ (a b : Fin 2) : ℝ := g1Out 0 a b

/-- Player 2's payoffs in Game 2 (Figure 11.3). -/
def g2U₂ (a b : Fin 2) : ℝ := g1Out 1 a b

/-- **Figure 11.3, Game 2** (Tirole, p. 425). The normal form of Game 2:
`L : (2,0) (2,−1)`, `R : (1,0) (3,1)`. -/
theorem figure_11_3_game2 :
    g2U₁ = ![![2, 2], ![1, 3]] ∧ g2U₂ = ![![0, -1], ![0, 1]] := by
  refine ⟨funext fun a => funext fun b => ?_, funext fun a => funext fun b => ?_⟩ <;>
    fin_cases a <;> fin_cases b <;> rfl

/-- The normal form of Game 2 (Figure 11.3), an MWG normal-form game. -/
abbrev game2 : NormalForm (Fin 2) (S2 2 2) := bimatrix g2U₁ g2U₂

/-- **Claim** (Tirole, §11.1, p. 425). In Game 1, `Π¹(a₁¹, a₂³) = 2`. -/
theorem claim_11_1_a : game1.payoff 0 (pp 0 2) = 2 := by
  simp [g1U₁, g1Out, g1React]

/-- **Claim** (Tirole, §11.1, p. 425). Player 2's strategies `a₂¹ = (ℓ, ℓ)` and `a₂² = (r, r)`
of Game 1 correspond to the strategies `ℓ` and `r` of Game 2: the payoffs agree. -/
theorem claim_11_1_game2_strategies (i a : Fin 2) (b : Fin 2) :
    game1.payoff i (pp a (![0, 1] b)) = game2.payoff i (pp a b) := by
  fin_cases i <;> fin_cases a <;> fin_cases b <;> rfl

/-! ### The extensive forms of Games 1 and 2 as MWG game trees -/

/-- The payoff of player `i` at a terminal node `b :: a :: _` of Games 1 and 2 (player 1 chose
`a`, then player 2 chose `b`). -/
def g1TermPay (i : Fin 2) (z : List (Fin 2)) : ℝ :=
  match z with
  | b :: a :: _ => g1Out i a b
  | _ => 0

/-- **Figure 11.1, Game 1** (Tirole, p. 424). Game 1 as an MWG extensive form: player 1 moves
first; player 2 observes the move (each of his nodes is a separate information set). It is MWG's
tree `matchingPenniesB` (Figure 7.C.1) with Tirole's payoffs. -/
def game1Tree : ExtensiveForm (Fin 2) (Fin 2) (Fin 3) :=
  { matchingPenniesB with payoff := g1TermPay }

/-- **Figure 11.2, Game 2** (Tirole, p. 424). Game 2 as an MWG extensive form: player 2's two
nodes form one information set (the oval). It is MWG's tree `matchingPenniesC` (Figure 7.C.3)
with Tirole's payoffs. -/
def game2Tree : ExtensiveForm (Fin 2) (Fin 2) (Fin 2) :=
  { matchingPenniesC with payoff := g1TermPay }

/-- **Footnote 3** (Tirole, p. 424). Game 2 drawn with player 2 moving first and player 1's
information set containing two nodes (MWG's `matchingPenniesReversed` with Tirole's payoffs;
the terminal node `a :: b :: _` now records player 2's action `b` first). -/
def game2TreeReversed : ExtensiveForm (Fin 2) (Fin 2) (Fin 2) :=
  { matchingPenniesReversed with payoff := fun i z => g1TermPay i z.reverse }

/-- **Information sets** (Tirole, §11.1, p. 424). In Game 1 every information set is a single
node (perfect information); in Game 2 player 2's two nodes lie in one information set, so Game 2
does not have perfect information. Both games have perfect recall. -/
theorem claim_11_1_information_sets :
    game1Tree.PerfectInformation ∧ ¬ game2Tree.PerfectInformation ∧
      game1Tree.PerfectRecall ∧ game2Tree.PerfectRecall ∧
      game2Tree.info [0] = game2Tree.info [1] ∧ game1Tree.info [0] ≠ game1Tree.info [1] := by
  have h1 : game1Tree.PerfectInformation := by
    unfold ExtensiveForm.PerfectInformation; decide
  refine ⟨h1, by unfold ExtensiveForm.PerfectInformation; decide,
    ExtensiveForm.perfectRecall_of_perfectInformation _ h1, ⟨?_, fun i => ?_⟩, by decide, by decide⟩
  · unfold ExtensiveForm.NoAbsentMindedness; decide
  · unfold ExtensiveForm.RecallFor; fin_cases i <;> decide

/-- **Claim** (Tirole, §11.1, p. 424). In an information set a player has the same actions at
every node ("otherwise he would be able to distinguish the two nodes"): in MWG's extensive form
this is built in (`avail_spec`), and in Game 2 both of player 2's nodes offer `{ℓ, r}`. -/
theorem claim_11_1_same_actions {I A H : Type*} (G : ExtensiveForm I A H) {x x' : List A}
    (hx : G.IsDecision x) (hx' : G.IsDecision x') (h : G.info x = G.info x') (a : A) :
    a :: x ∈ G.nodes ↔ a :: x' ∈ G.nodes := by
  rw [G.avail_spec x hx.1 hx.2, G.avail_spec x' hx'.1 hx'.2, h]

/-- **Claim** (Tirole, §11.1, pp. 424-425). In Games 1 and 2 player 1 has two pure strategies;
player 2 has four in Game 1 and two in Game 2. -/
theorem claim_11_1_strategy_counts :
    Fintype.card (game1Tree.PureStrategy 0) = 2 ∧ Fintype.card (game1Tree.PureStrategy 1) = 4 ∧
      Fintype.card (game2Tree.PureStrategy 0) = 2 ∧
      Fintype.card (game2Tree.PureStrategy 1) = 2 := by
  rw [ExtensiveForm.card_pureStrategy, ExtensiveForm.card_pureStrategy,
    ExtensiveForm.card_pureStrategy, ExtensiveForm.card_pureStrategy]
  decide


theorem game1Tree_no_nature : ∀ k, game1Tree.player k ≠ none := by decide

theorem game1Tree_root_player : game1Tree.player (game1Tree.info []) = some 0 := by decide

theorem game1Tree_second_player (a : Fin 2) :
    game1Tree.player (game1Tree.info [a]) = some 1 := by
  revert a; decide

theorem game1Tree_terminals : game1Tree.terminals = {[0, 0], [1, 0], [0, 1], [1, 1]} := by
  decide

/-- The normal form of the tree of Game 1 in closed form: if player 1 plays `a` and player 2
answers `b` at the information set reached, payoffs are `g1Out i a b`. -/
theorem game1Tree_payoff (s : (i : Fin 2) → game1Tree.PureStrategy i) (i : Fin 2) :
    game1Tree.toNormalForm.payoff i s =
      g1Out i (s 0 ⟨_, game1Tree_root_player⟩).1
        (s 1 ⟨game1Tree.info [(s 0 ⟨_, game1Tree_root_player⟩).1],
          game1Tree_second_player _⟩).1 := by
  refine (game1Tree.toNormalForm_payoff_of_reach game1Tree_no_nature s
    (z := [(s 1 ⟨game1Tree.info [(s 0 ⟨_, game1Tree_root_player⟩).1],
      game1Tree_second_player _⟩).1, (s 0 ⟨_, game1Tree_root_player⟩).1]) ?_ ?_ i).trans ?_
  · rw [game1Tree_terminals]
    generalize (s 0 ⟨_, game1Tree_root_player⟩).1 = a
    generalize (s 1 _).1 = b
    revert a b; decide
  · rw [ExtensiveForm.reach_cons, ExtensiveForm.reach_cons, ExtensiveForm.reach_nil,
      ExtensiveForm.pureProfile_apply _ s game1Tree_root_player,
      ExtensiveForm.pureProfile_apply _ s (game1Tree_second_player _)]
    simp
  · rfl

/-- The pure strategy profile of the tree of Game 1 in which player 1 plays `a` and player 2
plays Tirole's strategy `a₂^{k+1}`. Information set `1` follows `L`, `2` follows `R`. -/
def g1Profile (a : Fin 2) (k : Fin 4) : (i : Fin 2) → game1Tree.PureStrategy i :=
  fun i => game1Tree.pureOfFun i
    (fun h => if i = 0 then a else if h = 1 then g1React k 0 else g1React k 1)
    (fun _ _ => Finset.mem_univ _)

/-- **Claim** (Tirole, §11.1, pp. 424-425; Figure 11.3). The normal form of Game 1 is the
normal form of its tree in MWG's sense (Section 7.D): at the profile `(a, a₂^{k+1})` the tree's
payoffs are the entries of Figure 11.3, and every pure profile of the tree has the payoffs of
some cell of Figure 11.3. -/
theorem claim_11_1_b_game1 :
    (∀ a k i, game1Tree.toNormalForm.payoff i (g1Profile a k) = game1.payoff i (pp a k)) ∧
      ∀ s : (i : Fin 2) → game1Tree.PureStrategy i, ∃ a k, ∀ i,
        game1Tree.toNormalForm.payoff i s = game1.payoff i (pp a k) := by
  refine ⟨fun a k i => ?_, fun s => ?_⟩
  · rw [game1Tree_payoff]
    fin_cases a <;> fin_cases k <;> fin_cases i <;> rfl
  · set a := (s 0 ⟨_, game1Tree_root_player⟩).1
    set bL := (s 1 ⟨game1Tree.info [0], game1Tree_second_player 0⟩).1
    set bR := (s 1 ⟨game1Tree.info [1], game1Tree_second_player 1⟩).1
    have key : ∃ k : Fin 4, g1React k 0 = bL ∧ g1React k 1 = bR := by
      clear_value bL bR
      fin_cases bL <;> fin_cases bR
      exacts [⟨0, rfl, rfl⟩, ⟨2, rfl, rfl⟩, ⟨3, rfl, rfl⟩, ⟨1, rfl, rfl⟩]
    obtain ⟨k, hkL, hkR⟩ := key
    refine ⟨a, k, fun i => ?_⟩
    rw [game1Tree_payoff]
    have hb : (s 1 ⟨game1Tree.info [a], game1Tree_second_player a⟩).1 = g1React k a := by
      clear_value a
      fin_cases a
      · exact hkL.symm
      · exact hkR.symm
    rw [hb]
    fin_cases i <;> rfl

theorem game2Tree_terminals : game2Tree.terminals = {[0, 0], [1, 0], [0, 1], [1, 1]} := by
  decide

/-- **Claim** (Tirole, §11.1, p. 425; Figure 11.3). The normal form of the tree of Game 2 is the
table Game 2 of Figure 11.3, each player's strategy being his action at his single information
set. -/
theorem claim_11_1_b_game2 (s : (i : Fin 2) → game2Tree.PureStrategy i) (i : Fin 2) :
    game2Tree.toNormalForm.payoff i s =
      game2.payoff i (pp (s 0 ⟨0, rfl⟩).1 (s 1 ⟨1, rfl⟩).1) := by
  have hz : [(s 1 ⟨1, rfl⟩).1, (s 0 ⟨0, rfl⟩).1] ∈ game2Tree.terminals := by
    rw [game2Tree_terminals]
    generalize (s 1 ⟨1, rfl⟩).1 = b
    generalize (s 0 ⟨0, rfl⟩).1 = a
    revert a b; decide
  rw [game2Tree.toNormalForm_payoff_of_reach (by decide) s hz]
  · fin_cases i <;> rfl
  · rw [ExtensiveForm.reach_cons, ExtensiveForm.reach_cons, ExtensiveForm.reach_nil,
      show game2Tree.info [] = 0 from rfl,
      show game2Tree.info [(s 0 ⟨0, rfl⟩).1] = 1 from rfl,
      ExtensiveForm.pureProfile_apply _ s (k := 0) (j := 0) rfl,
      ExtensiveForm.pureProfile_apply _ s (k := 1) (j := 1) rfl]
    simp

theorem game2TreeReversed_terminals :
    game2TreeReversed.terminals = {[0, 0], [1, 0], [0, 1], [1, 1]} := by
  decide

/-- **Footnote 3** (Tirole, p. 424). Game 2 can be represented equally well by the tree in which
player 2 moves first and player 1's information set contains two nodes: its normal form is again
the table Game 2 of Figure 11.3. -/
theorem footnote_11_3 (s : (i : Fin 2) → game2TreeReversed.PureStrategy i) (i : Fin 2) :
    game2TreeReversed.toNormalForm.payoff i s =
      game2.payoff i (pp (s 0 ⟨1, rfl⟩).1 (s 1 ⟨0, rfl⟩).1) := by
  have hz : [(s 0 ⟨1, rfl⟩).1, (s 1 ⟨0, rfl⟩).1] ∈ game2TreeReversed.terminals := by
    rw [game2TreeReversed_terminals]
    generalize (s 0 ⟨1, rfl⟩).1 = b
    generalize (s 1 ⟨0, rfl⟩).1 = a
    revert a b; decide
  rw [game2TreeReversed.toNormalForm_payoff_of_reach (by decide) s hz]
  · fin_cases i <;> rfl
  · rw [ExtensiveForm.reach_cons, ExtensiveForm.reach_cons, ExtensiveForm.reach_nil,
      show game2TreeReversed.info [] = 0 from rfl,
      show game2TreeReversed.info [(s 1 ⟨0, rfl⟩).1] = 1 from rfl,
      ExtensiveForm.pureProfile_apply _ s (k := 0) (j := 1) rfl,
      ExtensiveForm.pureProfile_apply _ s (k := 1) (j := 0) rfl]
    simp

/-! ### Game 3 (Figure 11.4, Exercises 11.1 and 11.4)

Encoding: actions `Fin 3`; player 1's `0 = L`, `1 = M`, `2 = R`; player 2's `0 = ℓ`,
`1 = r`. -/

/-- **Figure 11.4, Game 3** (Tirole, p. 425). The payoff of player `i` when player 1 takes `a`
and player 2 takes `b`: after `L`, `ℓ ↦ (3, 2)`, `r ↦ (2, 1)`; after `M`, `ℓ ↦ (1, 2)`,
`r ↦ (1, 4)`; after `R`, `ℓ ↦ (2, 1)`, `r ↦ (2, 4)`. -/
def g3Out (i : Fin 2) (a : Fin 3) (b : Fin 2) : ℝ :=
  if i = 0 then ![![3, 2], ![1, 1], ![2, 2]] a b else ![![2, 1], ![2, 4], ![1, 4]] a b

/-- Player 2's four pure strategies in Game 3, `(x, y)` = "`x` after `L`, `y` after `M` or
`R`": `0 = (ℓ, ℓ)`, `1 = (ℓ, r)`, `2 = (r, ℓ)`, `3 = (r, r)`. -/
def g3React (k : Fin 4) (a : Fin 3) : Fin 2 :=
  ![![0, 0], ![0, 1], ![1, 0], ![1, 1]] k (if a = 0 then 0 else 1)

/-- Player 1's payoffs in the normal form of Game 3. -/
def g3U₁ (a : Fin 3) (k : Fin 4) : ℝ := g3Out 0 a (g3React k a)

/-- Player 2's payoffs in the normal form of Game 3. -/
def g3U₂ (a : Fin 3) (k : Fin 4) : ℝ := g3Out 1 a (g3React k a)

/-- The normal form of Game 3, an MWG normal-form game. -/
abbrev game3 : NormalForm (Fin 2) (S2 3 4) := bimatrix g3U₁ g3U₂

/-- The nodes of Game 3 (histories, most recent action first). -/
def g3Nodes : Finset (List (Fin 3)) :=
  {[], [0], [1], [2], [0, 0], [1, 0], [0, 1], [1, 1], [0, 2], [1, 2]}

/-- The information sets of Game 3: the root (`0`), player 2's node after `L` (`1`), and player
2's information set `{after M, after R}` (`2`). -/
def g3Info (x : List (Fin 3)) : Fin 3 := if x = [] then 0 else if x = [0] then 1 else 2

/-- The payoff at a terminal node `b :: a :: _` of Game 3. -/
def g3TermPay (i : Fin 2) (z : List (Fin 3)) : ℝ :=
  match z with
  | b :: a :: _ => g3Out i a (if b = 0 then 0 else 1)
  | _ => 0

/-- **Figure 11.4, Game 3** (Tirole, p. 425). Game 3 as an MWG extensive form. -/
def game3Tree : ExtensiveForm (Fin 2) (Fin 3) (Fin 3) where
  nodes := g3Nodes
  nil_mem := by decide
  tail_mem := by decide
  info := g3Info
  avail := fun k => if k = 0 then Finset.univ else {0, 1}
  avail_spec := by decide
  info_surj := by decide
  player := fun k => if k = 0 then some 0 else some 1
  natureProb := fun _ _ => 0
  nature_nonneg := fun k hk => absurd hk (by fin_cases k <;> decide)
  nature_zero := fun k hk => absurd hk (by fin_cases k <;> decide)
  nature_sum := fun k hk => absurd hk (by fin_cases k <;> decide)
  payoff := g3TermPay

/-- **Exercise 11.1 (i)** (Tirole, p. 425). Player 2 has two information sets, the node after
`L` and the set `{after M, after R}`; player 1 has one, the root. Precisely: two decision nodes
lie in the same information set iff they are equal or both follow `M` or `R`; the information set
of the root is player 1's, the others are player 2's; player 1 has one information set and
player 2 has two (three in all, as in Answer 11.1). -/
theorem exercise_11_1_i :
    (∀ x ∈ game3Tree.nodes, ∀ y ∈ game3Tree.nodes, game3Tree.IsDecision x →
      game3Tree.IsDecision y →
        (game3Tree.info x = game3Tree.info y ↔ x = y ∨ (x ∈ [[1], [2]] ∧ y ∈ [[1], [2]]))) ∧
      game3Tree.player (game3Tree.info []) = some 0 ∧
      (∀ a : Fin 3, game3Tree.player (game3Tree.info [a]) = some 1) ∧
      Fintype.card (game3Tree.InfoSetOf 0) = 1 ∧ Fintype.card (game3Tree.InfoSetOf 1) = 2 ∧
      Fintype.card (Fin 3) = 3 := by
  refine ⟨?_, by decide, by decide, by decide, by decide, rfl⟩
  unfold ExtensiveForm.IsDecision
  decide

theorem game3Tree_terminals :
    game3Tree.terminals = {[0, 0], [1, 0], [0, 1], [1, 1], [0, 2], [1, 2]} := by
  decide

theorem game3Tree_root_player : game3Tree.player (game3Tree.info []) = some 0 := by decide

theorem game3Tree_second_player (a : Fin 3) :
    game3Tree.player (game3Tree.info [a]) = some 1 := by
  revert a; decide

/-- The normal form of the tree of Game 3 in closed form. -/
theorem game3Tree_payoff (s : (i : Fin 2) → game3Tree.PureStrategy i) (i : Fin 2) :
    game3Tree.toNormalForm.payoff i s =
      g3TermPay i [(s 1 ⟨game3Tree.info [(s 0 ⟨_, game3Tree_root_player⟩).1],
          game3Tree_second_player _⟩).1, (s 0 ⟨_, game3Tree_root_player⟩).1] := by
  refine game3Tree.toNormalForm_payoff_of_reach (by decide) s
    (z := [(s 1 ⟨game3Tree.info [(s 0 ⟨_, game3Tree_root_player⟩).1],
      game3Tree_second_player _⟩).1, (s 0 ⟨_, game3Tree_root_player⟩).1]) ?_ ?_ i
  · rw [game3Tree_terminals]
    obtain ⟨a, ha⟩ := s 0 ⟨_, game3Tree_root_player⟩
    obtain ⟨b, hb⟩ := s 1 ⟨game3Tree.info [a], game3Tree_second_player _⟩
    revert hb ha
    revert a b
    decide
  · rw [ExtensiveForm.reach_cons, ExtensiveForm.reach_cons, ExtensiveForm.reach_nil,
      ExtensiveForm.pureProfile_apply _ s game3Tree_root_player,
      ExtensiveForm.pureProfile_apply _ s (game3Tree_second_player _)]
    simp

/-- **Exercise 11.1 (ii)** (Tirole, p. 425). The normal form of Game 3 (rows `L, M, R`; columns
`(ℓ,ℓ), (ℓ,r), (r,ℓ), (r,r)`):
`L : (3,2) (3,2) (2,1) (2,1)`, `M : (1,2) (1,4) (1,2) (1,4)`, `R : (2,1) (2,4) (2,1) (2,4)`. -/
theorem exercise_11_1_ii :
    g3U₁ = ![![3, 3, 2, 2], ![1, 1, 1, 1], ![2, 2, 2, 2]] ∧
      g3U₂ = ![![2, 2, 1, 1], ![2, 4, 2, 4], ![1, 4, 1, 4]] := by
  refine ⟨funext fun a => funext fun k => ?_, funext fun a => funext fun k => ?_⟩ <;>
    fin_cases a <;> fin_cases k <;> rfl

/-- The pure strategy profile of the tree of Game 3 in which player 1 plays `a` and player 2
plays the strategy `k` (information set `1` follows `L`, `2` follows `M` or `R`). -/
def g3Profile (a : Fin 3) (k : Fin 4) : (i : Fin 2) → game3Tree.PureStrategy i :=
  fun i => game3Tree.pureOfFun i
    (fun h => if i = 0 then a else
      if h = 1 then (g3React k 0).castSucc else (g3React k 1).castSucc)
    (fun h hh => by
      by_cases hi : i = 0
      · simp [hi, game3Tree] at hh ⊢
        subst hi; simp_all
      · simp only [hi, ↓reduceIte, game3Tree]
        have : h ≠ 0 := by rintro rfl; fin_cases i <;> simp_all [game3Tree]
        simp only [this, ↓reduceIte]
        split_ifs <;> generalize g3React k _ = b <;> fin_cases b <;> decide)

/-- The terminal payoff after `a` and player 2's strategy `k` is the table entry. -/
theorem g3TermPay_cell (a : Fin 3) (k : Fin 4) (i : Fin 2) :
    g3TermPay i [(g3React k a).castSucc, a] = game3.payoff i (pp a k) := by
  fin_cases a <;> fin_cases k <;> fin_cases i <;> rfl

/-- **Exercise 11.1 (ii)** (Tirole, p. 425). The table of `exercise_11_1_ii` is the normal form
of the tree of Game 3 in MWG's sense: at each profile `(a, k)` the tree's payoffs are the
table's, and every pure profile of the tree has the payoffs of some cell. -/
theorem exercise_11_1_ii_bridge :
    (∀ a k i, game3Tree.toNormalForm.payoff i (g3Profile a k) = game3.payoff i (pp a k)) ∧
      ∀ s : (i : Fin 2) → game3Tree.PureStrategy i, ∃ a k, ∀ i,
        game3Tree.toNormalForm.payoff i s = game3.payoff i (pp a k) := by
  refine ⟨fun a k i => ?_, fun s => ?_⟩
  · rw [game3Tree_payoff]
    fin_cases a <;> fin_cases k <;> fin_cases i <;> rfl
  · set a := (s 0 ⟨_, game3Tree_root_player⟩).1
    set bL := (s 1 ⟨game3Tree.info [0], game3Tree_second_player 0⟩).1 with hbL
    set bMR := (s 1 ⟨game3Tree.info [1], game3Tree_second_player 1⟩).1 with hbMR
    have hL : bL ∈ ({0, 1} : Finset (Fin 3)) := (s 1 ⟨_, game3Tree_second_player 0⟩).2
    have hMR : bMR ∈ ({0, 1} : Finset (Fin 3)) := (s 1 ⟨_, game3Tree_second_player 1⟩).2
    have h2 : (s 1 ⟨game3Tree.info [2], game3Tree_second_player 2⟩).1 = bMR := rfl
    have key : ∃ k : Fin 4, (g3React k 0).castSucc = bL ∧ (g3React k 1).castSucc = bMR := by
      clear_value bL bMR
      simp only [Finset.mem_insert, Finset.mem_singleton] at hL hMR
      rcases hL with rfl | rfl <;> rcases hMR with rfl | rfl
      exacts [⟨0, rfl, rfl⟩, ⟨1, rfl, rfl⟩, ⟨2, rfl, rfl⟩, ⟨3, rfl, rfl⟩]
    obtain ⟨k, hkL, hkR⟩ := key
    refine ⟨a, k, fun i => ?_⟩
    rw [game3Tree_payoff]
    have hb : (s 1 ⟨game3Tree.info [a], game3Tree_second_player a⟩).1 =
        (g3React k a).castSucc := by
      have ha := (s 0 ⟨_, game3Tree_root_player⟩).2
      clear_value a
      fin_cases a
      · exact hkL.symm
      · exact hkR.symm
      · exact h2.trans hkR.symm
    rw [hb]
    exact g3TermPay_cell _ _ _

/-! ### Mixed and behavioural strategies (p. 424, footnote 6) -/

/-- **Definition** (Tirole, §11.1, p. 424). A mixed strategy for player 1 in Games 1 and 2
plays `L` with probability `x` and `R` with probability `1 − x`, `x ∈ [0, 1]`: the vector
`(x, 1 − x)` is a mixed strategy in MWG's sense (Definition 7.E.1) iff `x ∈ [0, 1]`; it is the
pure strategy `L` iff `x = 1` and `R` iff `x = 0`. -/
theorem claim_11_1_mixed (x : ℝ) :
    (IsMixedStrategy (![x, 1 - x] : Fin 2 → ℝ) ↔ x ∈ Set.Icc 0 1) ∧
      ((![x, 1 - x] : Fin 2 → ℝ) = pureMixed 0 ↔ x = 1) ∧
      ((![x, 1 - x] : Fin 2 → ℝ) = pureMixed 1 ↔ x = 0) := by
  refine ⟨⟨fun ⟨h, _⟩ => ?_, fun ⟨h0, h1⟩ => ⟨fun a => ?_, by simp [Fin.sum_univ_two]⟩⟩,
    ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h0 : 0 ≤ x := by simpa using h 0
    have h1 : 0 ≤ 1 - x := by simpa using h 1
    exact ⟨h0, by linarith⟩
  · fin_cases a <;> simp <;> linarith
  · simpa [pureMixed] using congrFun h 0
  · subst h; funext a; fin_cases a <;> simp [pureMixed]
  · simpa [pureMixed] using congrFun h 0
  · subst h; funext a; fin_cases a <;> simp [pureMixed]

/-- **Footnote 6** (Tirole, p. 424; Kuhn 1953). In a game in which every player recalls what he
knew before (perfect recall), behavioural and mixed strategies are equivalent: every behavioural
strategy has a realization-equivalent mixed strategy and conversely. This is MWG's
`kuhn_theorem` (Section 7.E). -/
theorem footnote_11_6 {I A H : Type*} [DecidableEq I] [DecidableEq A] [Fintype A] [Fintype H]
    [DecidableEq H] [Finite I] (G : ExtensiveForm I A H) (hPR : G.PerfectRecall) (i : I) :
    (∀ β : H → A → ℝ, G.IsBehaviorStrategy i β →
      ∃ σ : G.PureStrategy i → ℝ, IsMixedStrategy σ ∧ G.RealizationEquivalent i σ β) ∧
    (∀ σ : G.PureStrategy i → ℝ, IsMixedStrategy σ →
      ∃ β : H → A → ℝ, G.IsBehaviorStrategy i β ∧ G.RealizationEquivalent i σ β) :=
  G.kuhn_theorem hPR i

/-- Game 3 has perfect recall (it does not have perfect information). -/
theorem game3Tree_perfectRecall :
    game3Tree.PerfectRecall ∧ ¬ game3Tree.PerfectInformation := by
  refine ⟨⟨?_, fun i => ?_⟩, by unfold ExtensiveForm.PerfectInformation; decide⟩
  · unfold ExtensiveForm.NoAbsentMindedness; decide
  · unfold ExtensiveForm.RecallFor; fin_cases i <;> decide

/-- **Footnote 6** (Tirole, p. 424) for Games 1, 2 and 3: all three have perfect recall, so
behavioural and mixed strategies can be identified in each. -/
theorem footnote_11_6_games :
    game1Tree.PerfectRecall ∧ game2Tree.PerfectRecall ∧ game3Tree.PerfectRecall :=
  ⟨claim_11_1_information_sets.2.2.1, claim_11_1_information_sets.2.2.2.1,
    game3Tree_perfectRecall.1⟩

/-! ### Normal-form games, dominance and Nash equilibrium: Tirole's definitions -/

/-- **Definition** (Tirole, §11.2, p. 427). A pure-strategy Nash equilibrium of the normal-form
game with action sets `A i` and payoffs `Π i`: `Π^i(a_i*, a_{−i}*) ≥ Π^i(a_i, a_{−i}*)` for every
player `i` and every `a_i ∈ A_i`. -/
def IsTNash {I : Type*} [DecidableEq I] {A : I → Type*} (payoff : I → ((i : I) → A i) → ℝ)
    (a : (i : I) → A i) : Prop :=
  ∀ i (ai : A i), payoff i (update a i ai) ≤ payoff i a

/-- **Bridge** (Tirole, p. 427 = MWG Definition 8.D.1). Tirole's pure-strategy Nash equilibrium
is MWG's `IsNashEquilibrium` of the normal form `[I, {A_i}, {Π^i}]`. -/
theorem isTNash_iff {I : Type*} [DecidableEq I] {A : I → Type*}
    (payoff : I → ((i : I) → A i) → ℝ) (a : (i : I) → A i) :
    IsTNash payoff a ↔ IsNashEquilibrium (⟨payoff⟩ : NormalForm I A) a :=
  Iff.rfl

/-- **Definition** (Tirole, §11.2, p. 427). A mixed-strategy Nash equilibrium: each player's
strategy set is `Ã_i`, the probability distributions over `A_i`, and `Π^i` is the expected
payoff; no player gains by switching to another distribution. -/
def IsTMixedNash {I : Type*} [Fintype I] [DecidableEq I] {A : I → Type*} [∀ i, Fintype (A i)]
    (payoff : I → ((i : I) → A i) → ℝ) (σ : (i : I) → A i → ℝ) : Prop :=
  (∀ i, IsMixedStrategy (σ i)) ∧ ∀ i (τ : A i → ℝ), IsMixedStrategy τ →
    (⟨payoff⟩ : NormalForm I A).mixedPayoff (update σ i τ) i ≤
      (⟨payoff⟩ : NormalForm I A).mixedPayoff σ i

/-- **Bridge** (Tirole, p. 427 = MWG Definition 8.D.2). Tirole's mixed-strategy Nash
equilibrium is MWG's `IsMixedNash`. -/
theorem isTMixedNash_iff {I : Type*} [Fintype I] [DecidableEq I] {A : I → Type*}
    [∀ i, Fintype (A i)] (payoff : I → ((i : I) → A i) → ℝ) (σ : (i : I) → A i → ℝ) :
    IsTMixedNash payoff σ ↔ IsMixedNash (⟨payoff⟩ : NormalForm I A) σ :=
  Iff.rfl

/-- **Claim** (Tirole, §11.2, p. 427). "Mixed-strategy equilibria always do [exist]" — for games
with finitely many players and finite nonempty action sets (the setting of the
supplementary section): MWG's Proposition 8.D.2 (`proposition_8_D_2`). -/
theorem claim_11_2_g {I : Type*} [Fintype I] [DecidableEq I] {A : I → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (payoff : I → ((i : I) → A i) → ℝ) :
    ∃ σ, IsTMixedNash payoff σ :=
  proposition_8_D_2 ⟨payoff⟩

/-- **Definition** (Tirole, §11.2, p. 425). An action `a` of player `i` is dominated if another
action `a'` gives a higher payoff whatever the other players do. This is MWG's strict dominance
(Definition 8.B.2). -/
def IsTDominated {I : Type*} [DecidableEq I] {A : I → Type*}
    (payoff : I → ((i : I) → A i) → ℝ) (i : I) (a : A i) : Prop :=
  ∃ a' : A i, ∀ r : (j : I) → A j, payoff i (update r i a) < payoff i (update r i a')

/-- **Bridge** (Tirole, p. 425 = MWG Definition 8.B.2). -/
theorem isTDominated_iff {I : Type*} [DecidableEq I] {A : I → Type*}
    (payoff : I → ((i : I) → A i) → ℝ) (i : I) (a : A i) :
    IsTDominated payoff i a ↔ StrictlyDominated (⟨payoff⟩ : NormalForm I A) i a :=
  Iff.rfl

/-! ### Dominance in Game 1 (pp. 425-426) -/

/-- **Claim** (Tirole, §11.2, p. 425). In the normal form of Game 1, player 2's strategies
`a₂¹`, `a₂²` and `a₂⁴` are weakly dominated by `a₂³` (`a₂⁴` even strictly; `a₂¹` and `a₂²` only
weakly). -/
theorem claim_11_2_a :
    WeaklyDominates game1 1 (2 : Fin 4) (0 : Fin 4) ∧
      WeaklyDominates game1 1 (2 : Fin 4) (1 : Fin 4) ∧
      StrictlyDominates game1 1 (2 : Fin 4) (3 : Fin 4) ∧
      ¬ StrictlyDominates game1 1 (2 : Fin 4) (0 : Fin 4) ∧
      ¬ StrictlyDominates game1 1 (2 : Fin 4) (1 : Fin 4) := by
  simp only [game1, bimatrix_weaklyDominates_one_iff, bimatrix_strictlyDominates_one_iff,
    figure_11_3_game1.2, Fin.forall_fin_two, Fin.exists_fin_two]
  norm_num

/-- **Claim** (Tirole, §11.2, pp. 425-426). Successive elimination of (weakly) dominated
strategies in Game 1: deleting `a₂¹, a₂², a₂⁴` (weakly dominated by `a₂³`) and then `L`
(dominated by `R` against `a₂³`) leaves the single outcome `{a₁², a₂³} = (R, a₂³)`, from which
nothing more can be deleted. MWG's iterated weak-dominance step `WDStep2` (Section 8.B). -/
theorem claim_11_2_b :
    Relation.ReflTransGen (WDStep2 g1U₁ g1U₂) (Set.univ, Set.univ) ({1}, {2}) ∧
      WDTerminal2 g1U₁ g1U₂ ({1}, {2}) := by
  refine ⟨?_, wdTerminal2_singleton _ _ _ _⟩
  refine Relation.ReflTransGen.head (b := (Set.univ, {2})) ?_ ?_
  · refine ⟨le_rfl, Set.subset_univ _, fun a _ ha => absurd (Set.mem_univ a) ha,
      fun b _ hb => ⟨2, Set.mem_univ _, fun a _ => ?_, ?_⟩⟩
    · rw [figure_11_3_game1.2]
      have : b ≠ 2 := hb
      fin_cases b <;> fin_cases a <;> simp_all
    · rw [figure_11_3_game1.2]
      have : b ≠ 2 := hb
      fin_cases b
      · exact ⟨1, Set.mem_univ _, by norm_num⟩
      · exact ⟨0, Set.mem_univ _, by norm_num⟩
      · exact absurd rfl this
      · exact ⟨0, Set.mem_univ _, by norm_num⟩
  refine Relation.ReflTransGen.single ⟨by simp, le_rfl, fun a _ ha => ?_,
    fun b hb hb' => absurd hb hb'⟩
  have : a = 0 := by
    simp only [Set.mem_singleton_iff] at ha
    fin_cases a <;> simp_all
  subst this
  refine ⟨1, Set.mem_univ _, fun b hb => ?_, 2, rfl, ?_⟩
  · rw [Set.mem_singleton_iff] at hb
    subst hb
    rw [figure_11_3_game1.1]
    norm_num
  · rw [figure_11_3_game1.1]
    norm_num

/-- **Claim** (Tirole, §11.2, p. 426). Left is not a priori dominated for player 1 (not even
weakly: it is strictly better than Right against `a₂¹` and `a₂⁴`), but it becomes (strictly)
dominated by Right once player 2's dominated strategies are eliminated (only `a₂³` remains). -/
theorem claim_11_2_c :
    ¬ WeaklyDominated game1 0 (0 : Fin 2) ∧ RowWeaklyDominatedIn g1U₁ Set.univ {2} 0 ∧
      g1U₁ 0 2 < g1U₁ 1 2 := by
  refine ⟨?_, ⟨1, Set.mem_univ _, fun b hb => ?_, 2, rfl, ?_⟩, ?_⟩
  · rintro ⟨a', h⟩
    have h' := (bimatrix_weaklyDominates_zero_iff g1U₁ g1U₂ a' 0).1 h
    rw [figure_11_3_game1.1] at h'
    have h0 := h'.1 0
    fin_cases a'
    · obtain ⟨b, hb⟩ := h'.2
      exact lt_irrefl _ hb
    · have h0' : (2 : ℝ) ≤ 1 := h0
      norm_num at h0'
  · rw [Set.mem_singleton_iff] at hb
    subst hb
    rw [figure_11_3_game1.1]
    norm_num
  · rw [figure_11_3_game1.1]; norm_num
  · rw [figure_11_3_game1.1]; norm_num

/-! ### The prisoner's dilemma (Figure 11.5) -/

/-- **Figure 11.5** (Tirole, p. 426). The prisoner's dilemma, player 1's payoffs (`0 = F`,
fink; `1 = C`, cooperate): `(F,F) ↦ −2`, `(F,C) ↦ 3`, `(C,F) ↦ −3`, `(C,C) ↦ 2`. -/
def tpdU₁ : Fin 2 → Fin 2 → ℝ := ![![-2, 3], ![-3, 2]]

/-- **Figure 11.5** (Tirole, p. 426). The prisoner's dilemma, player 2's payoffs. -/
def tpdU₂ : Fin 2 → Fin 2 → ℝ := ![![-2, -3], ![3, 2]]

/-- **Claim** (Tirole, §11.2, p. 426). In the prisoner's dilemma `F` is a (strictly) dominant
strategy for both players, so `{F, F}` is the only (pure-strategy Nash) outcome; it is
Pareto-inefficient: cooperating, each would obtain `2` instead of `−2`. -/
theorem claim_11_2_d :
    StrictlyDominant (bimatrix tpdU₁ tpdU₂) 0 (0 : Fin 2) ∧
      StrictlyDominant (bimatrix tpdU₁ tpdU₂) 1 (0 : Fin 2) ∧
      (∀ a b : Fin 2, IsNashEquilibrium (bimatrix tpdU₁ tpdU₂) (pp a b) ↔ a = 0 ∧ b = 0) ∧
      tpdU₁ 0 0 < tpdU₁ 1 1 ∧ tpdU₂ 0 0 < tpdU₂ 1 1 := by
  refine ⟨(bimatrix_strictlyDominant_zero_iff _ _ _).2 fun a' ha' b => ?_,
    (bimatrix_strictlyDominant_one_iff _ _ _).2 fun b' hb' a => ?_, fun a b => ?_, ?_, ?_⟩
  · fin_cases a' <;> fin_cases b <;> revert ha' <;> norm_num [tpdU₁]
  · fin_cases b' <;> fin_cases a <;> revert hb' <;> norm_num [tpdU₂]
  · rw [bimatrix_isNash_iff]
    fin_cases a <;> fin_cases b <;> norm_num [Fin.forall_fin_two, tpdU₁, tpdU₂]
  · norm_num [tpdU₁]
  · norm_num [tpdU₂]

/-! ### Games 2 and 1: undominated strategies and pure Nash equilibria -/

/-- **Claim** (Tirole, §11.2, p. 427). In Game 2 none of the four strategies is dominated, not
even weakly. -/
theorem claim_11_2_e :
    (∀ a a' : Fin 2, ¬ WeaklyDominates game2 0 a' a) ∧
      ∀ b b' : Fin 2, ¬ WeaklyDominates game2 1 b' b := by
  refine ⟨fun a a' h => ?_, fun b b' h => ?_⟩
  · obtain ⟨h1, b, hb⟩ := (bimatrix_weaklyDominates_zero_iff g2U₁ g2U₂ a' a).1 h
    have e0 := h1 0
    have e1 := h1 1
    rw [figure_11_3_game2.1] at e0 e1 hb
    fin_cases a <;> fin_cases a' <;> fin_cases b <;> revert e0 e1 hb <;> norm_num
  · obtain ⟨h1, a, ha⟩ := (bimatrix_weaklyDominates_one_iff g2U₁ g2U₂ b' b).1 h
    have e0 := h1 0
    have e1 := h1 1
    rw [figure_11_3_game2.2] at e0 e1 ha
    fin_cases b <;> fin_cases b' <;> fin_cases a <;> revert e0 e1 ha <;> norm_num

/-- **Claim** (Tirole, §11.2, p. 428). The simultaneous-move Game 2 has exactly two pure-strategy
Nash equilibria, `{a₁¹, a₂¹} = (L, ℓ)` and `{a₁², a₂²} = (R, r)`. -/
theorem claim_11_2_m_game2 (a b : Fin 2) : IsNashEquilibrium game2 (pp a b) ↔ a = b := by
  rw [bimatrix_isNash_iff, figure_11_3_game2.1, figure_11_3_game2.2]
  fin_cases a <;> fin_cases b <;> norm_num [Fin.forall_fin_two]

/-- **Claim** (Tirole, §11.2, p. 428). The sequential-move Game 1 has exactly three pure-strategy
Nash equilibria: `{a₁¹, a₂¹}`, `{a₁², a₂²}` and `{a₁², a₂³}`; the last two give the same actions
`(R, r)` and so the same payoffs `(3, 1)`. -/
theorem claim_11_2_m_game1 (a : Fin 2) (k : Fin 4) :
    (IsNashEquilibrium game1 (pp a k) ↔
      (a = 0 ∧ k = 0) ∨ (a = 1 ∧ k = 1) ∨ (a = 1 ∧ k = 2)) ∧
      g1React 1 1 = g1React 2 1 ∧ g1U₁ 1 1 = g1U₁ 1 2 ∧ g1U₂ 1 1 = g1U₂ 1 2 := by
  refine ⟨?_, rfl, rfl, rfl⟩
  rw [bimatrix_isNash_iff, figure_11_3_game1.1, figure_11_3_game1.2]
  fin_cases a <;> fin_cases k <;> simp [Fin.forall_fin_succ] <;> norm_num

/-- **Footnote 9** (Tirole, p. 428). In Game 2 the payoffs `(3, 1)` of the second equilibrium
`(R, r)` exceed, for both players, the payoffs `(2, 0)` of the first `(L, ℓ)`. -/
theorem footnote_11_9 : g2U₁ 0 0 < g2U₁ 1 1 ∧ g2U₂ 0 0 < g2U₂ 1 1 := by
  rw [figure_11_3_game2.1, figure_11_3_game2.2]
  norm_num

/-- **Exercise 11.4** (Tirole, p. 428; Answer, p. 454). The pure-strategy Nash equilibria of
Game 3 (Exercise 11.1) are `(L, (ℓ, ℓ))`, `(L, (ℓ, r))` and `(R, (r, r))`: in Tirole's words,
`{a₁* = L, a₂*(L) = ℓ, a₂*(M, R) = ℓ or r}` and `{a₁* = R, a₂*(L) = r, a₂*(M, R) = r}`. -/
theorem exercise_11_4 (a : Fin 3) (k : Fin 4) :
    IsNashEquilibrium game3 (pp a k) ↔ (a = 0 ∧ k = 0) ∨ (a = 0 ∧ k = 1) ∨ (a = 2 ∧ k = 3) := by
  rw [bimatrix_isNash_iff, exercise_11_1_ii.1, exercise_11_1_ii.2]
  fin_cases a <;> fin_cases k <;> simp [Fin.forall_fin_succ] <;> norm_num

/-! ### Matching pennies and the battle of the sexes (Figure 11.6) -/

/-- **Figure 11.6** (Tirole, p. 427). Matching pennies, player 1's payoffs (`0 = H`, `1 = T`):
player 1 receives `1` from player 2 if the choices match and pays `1` otherwise. -/
def tmpU₁ : Fin 2 → Fin 2 → ℝ := ![![1, -1], ![-1, 1]]

/-- **Figure 11.6** (Tirole, p. 427). Matching pennies, player 2's payoffs. -/
def tmpU₂ : Fin 2 → Fin 2 → ℝ := ![![-1, 1], ![1, -1]]

/-- The mixed strategy playing each action with probability `1/2`. -/
noncomputable def halfHalf : Fin 2 → ℝ := ![1 / 2, 1 / 2]

theorem isMixedStrategy_halfHalf : IsMixedStrategy halfHalf :=
  ⟨fun a => by fin_cases a <;> norm_num [halfHalf], by norm_num [halfHalf, Fin.sum_univ_two]⟩

/-- **Claim** (Tirole, §11.2, p. 427). Matching pennies has no pure-strategy Nash equilibrium. -/
theorem claim_11_2_f_no_pure (a b : Fin 2) :
    ¬ IsNashEquilibrium (bimatrix tmpU₁ tmpU₂) (pp a b) := by
  rw [bimatrix_isNash_iff]
  fin_cases a <;> fin_cases b <;> norm_num [Fin.forall_fin_two, tmpU₁, tmpU₂]

/-- **Claim** (Tirole, §11.2, p. 427). In matching pennies, against the opponent's `½`-`½` mix,
`H` yields `½(1) + ½(−1) = 0` and `T` yields `½(−1) + ½(1) = 0`; each player playing `H` and `T`
with equal probabilities is a mixed-strategy Nash equilibrium. -/
theorem claim_11_2_f :
    (∑ b, halfHalf b * tmpU₁ 0 b = 0 ∧ ∑ b, halfHalf b * tmpU₁ 1 b = 0) ∧
      IsMixedNash (bimatrix tmpU₁ tmpU₂) (mp halfHalf halfHalf) := by
  refine ⟨⟨by norm_num [Fin.sum_univ_two, halfHalf, tmpU₁],
    by norm_num [Fin.sum_univ_two, halfHalf, tmpU₁]⟩, ?_⟩
  rw [bimatrix_isMixedNash_iff _ _ isMixedStrategy_halfHalf isMixedStrategy_halfHalf]
  refine ⟨fun a' => ?_, fun b' => ?_⟩
  · fin_cases a' <;> norm_num [Fin.sum_univ_two, halfHalf, tmpU₁]
  · fin_cases b' <;> norm_num [Fin.sum_univ_two, halfHalf, tmpU₂]

/-- **Claim** (Tirole, §11.2, p. 427; uniqueness is not stated). The `½`-`½` equilibrium is the
only mixed-strategy Nash equilibrium of matching pennies. -/
theorem claim_11_2_f_unique {x y : Fin 2 → ℝ} (hx : IsMixedStrategy x) (hy : IsMixedStrategy y)
    (h : IsMixedNash (bimatrix tmpU₁ tmpU₂) (mp x y)) : x = halfHalf ∧ y = halfHalf := by
  rw [bimatrix_isMixedNash_iff _ _ hx hy] at h
  obtain ⟨h1, h2⟩ := h
  have a0 := h1 0
  have a1 := h1 1
  have b0 := h2 0
  have b1 := h2 1
  have sx := hx.2
  have sy := hy.2
  simp only [Fin.sum_univ_two, tmpU₁, tmpU₂] at a0 a1 b0 b1 sx sy
  norm_num at a0 a1 b0 b1
  have hxy : (x 0 - x 1) * (y 0 - y 1) = 0 := by nlinarith
  have hy' : y 0 - y 1 = 0 := by nlinarith
  have hx' : x 0 - x 1 = 0 := by nlinarith
  refine ⟨funext fun a => ?_, funext fun b => ?_⟩
  · fin_cases a <;> simp [halfHalf] <;> linarith
  · fin_cases b <;> simp [halfHalf] <;> linarith

/-- **Figure 11.6** (Tirole, p. 427). Battle of the sexes, player 1's payoffs (`0 = M`, movie;
`1 = P`, play): `(M,M) ↦ 3`, `(M,P) ↦ 1`, `(P,M) ↦ 1`, `(P,P) ↦ 2`. -/
def bosU₁ : Fin 2 → Fin 2 → ℝ := ![![3, 1], ![1, 2]]

/-- **Figure 11.6** (Tirole, p. 427). Battle of the sexes, player 2's payoffs:
`(M,M) ↦ 2`, `(M,P) ↦ 1`, `(P,M) ↦ 1`, `(P,P) ↦ 3`. -/
def bosU₂ : Fin 2 → Fin 2 → ℝ := ![![2, 1], ![1, 3]]

/-- Player 1's mixed strategy in the mixed equilibrium of the battle of the sexes: `M` with
probability `2/3`. -/
noncomputable def bosX : Fin 2 → ℝ := ![2 / 3, 1 / 3]

/-- Player 2's mixed strategy in the mixed equilibrium: `P` with probability `2/3`. -/
noncomputable def bosY : Fin 2 → ℝ := ![1 / 3, 2 / 3]

/-- **Claim** (Tirole, §11.2, p. 427). In the battle of the sexes `{M, M}` and `{P, P}` are the
two pure-strategy equilibria, and player 1 playing `M` with probability `2/3` and player 2
playing `P` with probability `2/3` is a mixed-strategy equilibrium, in which each player's
expected payoff is `5/3`. -/
theorem claim_11_2_h :
    (∀ a b : Fin 2, IsNashEquilibrium (bimatrix bosU₁ bosU₂) (pp a b) ↔ a = b) ∧
      IsMixedNash (bimatrix bosU₁ bosU₂) (mp bosX bosY) ∧
      ∑ a, ∑ b, bosX a * bosY b * bosU₁ a b = 5 / 3 ∧
      ∑ a, ∑ b, bosX a * bosY b * bosU₂ a b = 5 / 3 := by
  have hx : IsMixedStrategy bosX :=
    ⟨fun a => by fin_cases a <;> norm_num [bosX], by norm_num [bosX, Fin.sum_univ_two]⟩
  have hy : IsMixedStrategy bosY :=
    ⟨fun a => by fin_cases a <;> norm_num [bosY], by norm_num [bosY, Fin.sum_univ_two]⟩
  refine ⟨fun a b => ?_, ?_, ?_, ?_⟩
  · rw [bimatrix_isNash_iff]
    fin_cases a <;> fin_cases b <;> norm_num [Fin.forall_fin_two, bosU₁, bosU₂]
  · rw [bimatrix_isMixedNash_iff _ _ hx hy]
    refine ⟨fun a' => ?_, fun b' => ?_⟩
    · fin_cases a' <;> norm_num [Fin.sum_univ_two, bosX, bosY, bosU₁]
    · fin_cases b' <;> norm_num [Fin.sum_univ_two, bosX, bosY, bosU₂]
  · norm_num [Fin.sum_univ_two, bosX, bosY, bosU₁]
  · norm_num [Fin.sum_univ_two, bosX, bosY, bosU₂]


/-- The real-number core of `claim_11_2_h_all`: with `p = P(M)` for player 1 and `q = P(M)` for
player 2, the four no-profitable-deviation inequalities hold only at `(1, 1)`, `(0, 0)` and
`(2/3, 1/3)`. -/
theorem bos_cases {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (k1 : 0 ≤ p * (3 * q - 1)) (k2 : 0 ≤ (1 - p) * (1 - 3 * q)) (k3 : 0 ≤ q * (3 * p - 2))
    (k4 : 0 ≤ (1 - q) * (2 - 3 * p)) :
    (p = 1 ∧ q = 1) ∨ (p = 0 ∧ q = 0) ∨ (p = 2 / 3 ∧ q = 1 / 3) := by
  rcases eq_or_lt_of_le hp0 with h | h
  · subst h
    right; left
    exact ⟨rfl, by nlinarith⟩
  rcases eq_or_lt_of_le hp1 with h' | h'
  · subst h'
    left
    exact ⟨rfl, by nlinarith⟩
  right; right
  have hqa : 1 / 3 ≤ q := by
    by_contra hc
    have := mul_neg_of_pos_of_neg h (show 3 * q - 1 < 0 by linarith [not_le.mp hc])
    linarith
  have hqb : q ≤ 1 / 3 := by
    by_contra hc
    have := mul_neg_of_pos_of_neg (show 0 < 1 - p by linarith)
      (show 1 - 3 * q < 0 by linarith [not_le.mp hc])
    linarith
  have hq : q = 1 / 3 := le_antisymm hqb hqa
  subst hq
  exact ⟨by nlinarith, rfl⟩

/-- A two-point distribution `(r, 1 − r)` equals `(c, 1 − c)` iff `r = c`. -/
theorem ne_vec_two_eq_iff (r c : ℝ) : (![r, 1 - r] : Fin 2 → ℝ) = ![c, 1 - c] ↔ r = c := by
  constructor
  · intro h; simpa using congrFun h 0
  · rintro rfl; rfl

/-- **Claim** (Tirole, §11.2, p. 427; the list is not stated). The battle of the sexes has
exactly three mixed-strategy Nash equilibria: the two pure ones `{M, M}`, `{P, P}` and the mixed
one of `claim_11_2_h`. -/
theorem claim_11_2_h_all {x y : Fin 2 → ℝ} (hx : IsMixedStrategy x) (hy : IsMixedStrategy y) :
    IsMixedNash (bimatrix bosU₁ bosU₂) (mp x y) ↔
      (x = pureMixed 0 ∧ y = pureMixed 0) ∨ (x = pureMixed 1 ∧ y = pureMixed 1) ∨
        (x = bosX ∧ y = bosY) := by
  have hx1 : x 1 = 1 - x 0 := by have := hx.2; simp only [Fin.sum_univ_two] at this; linarith
  have hy1 : y 1 = 1 - y 0 := by have := hy.2; simp only [Fin.sum_univ_two] at this; linarith
  have ex : x = ![x 0, 1 - x 0] := by
    funext a; fin_cases a
    · rfl
    · simpa using hx1
  have ey : y = ![y 0, 1 - y 0] := by
    funext a; fin_cases a
    · rfl
    · simpa using hy1
  have hp0 := hx.1 0
  have hp1 : x 0 ≤ 1 := by linarith [hx.1 1]
  have hq0 := hy.1 0
  have hq1 : y 0 ≤ 1 := by linarith [hy.1 1]
  have E : IsMixedNash (bimatrix bosU₁ bosU₂) (mp x y) ↔
      (0 ≤ x 0 * (3 * y 0 - 1) ∧ 0 ≤ (1 - x 0) * (1 - 3 * y 0)) ∧
        0 ≤ y 0 * (3 * x 0 - 2) ∧ 0 ≤ (1 - y 0) * (2 - 3 * x 0) := by
    rw [bimatrix_isMixedNash_iff _ _ hx hy]
    simp only [Fin.forall_fin_two, Fin.sum_univ_two, hx1, hy1]
    norm_num [bosU₁, bosU₂]
    constructor
    · rintro ⟨⟨a0, a1⟩, b0, b1⟩
      exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩
    · rintro ⟨⟨k1, k2⟩, k3, k4⟩
      exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩
  have hX : bosX = ![2 / 3, 1 - 2 / 3] := by funext a; fin_cases a <;> norm_num [bosX]
  have hY : bosY = ![1 / 3, 1 - 1 / 3] := by funext a; fin_cases a <;> norm_num [bosY]
  rw [E, ex, ey, hX, hY, ne_vec_two_eq_iff, ne_vec_two_eq_iff, (claim_11_1_mixed _).2.1,
    (claim_11_1_mixed _).2.1, (claim_11_1_mixed _).2.2, (claim_11_1_mixed _).2.2]
  simp only [Matrix.cons_val_zero]
  constructor
  · rintro ⟨⟨k1, k2⟩, k3, k4⟩
    exact bos_cases hp0 hp1 hq0 hq1 k1 k2 k3 k4
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rw [h1, h2] <;> norm_num

/-- **Claim** (Tirole, §11.2, p. 427). "No equilibrium is superior to the others for both
players": among the equilibrium payoff pairs `(3, 2)` at `{M, M}`, `(2, 3)` at `{P, P}` and
`(5/3, 5/3)` at the mixed equilibrium, none gives both players at least as much as every other
(player 1 ranks `{M, M}` first, player 2 ranks `{P, P}` first); the mixed equilibrium is even
Pareto-dominated by both pure ones. -/
theorem claim_11_2_h_no_superior :
    bosU₁ 1 1 < bosU₁ 0 0 ∧ bosU₂ 0 0 < bosU₂ 1 1 ∧
      (5 / 3 < bosU₁ 0 0 ∧ 5 / 3 < bosU₂ 0 0) ∧ (5 / 3 < bosU₁ 1 1 ∧ 5 / 3 < bosU₂ 1 1) := by
  norm_num [bosU₁, bosU₂]

/-! ### Continuous actions: first-order conditions (p. 428) -/

/-- A concave function differentiable at `a` attains its global maximum at `a` iff its
derivative vanishes there. -/
theorem ne_concave_isMax_iff_deriv_eq_zero {f : ℝ → ℝ} (hf : ConcaveOn ℝ Set.univ f) {a : ℝ}
    (hd : DifferentiableAt ℝ f a) : (∀ t, f t ≤ f a) ↔ deriv f a = 0 := by
  constructor
  · intro h
    exact IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall h)
  · intro h0 t
    rcases lt_trichotomy t a with hta | rfl | hta
    · have hs := hf.deriv_le_slope (Set.mem_univ t) (Set.mem_univ a) hta hd
      rw [h0, slope_def_field] at hs
      have hpos : 0 < a - t := by linarith
      have := (le_div_iff₀ hpos).1 hs
      linarith
    · exact le_rfl
    · have hs := hf.slope_le_deriv (Set.mem_univ a) (Set.mem_univ t) hta hd
      rw [h0, slope_def_field] at hs
      have hpos : 0 < t - a := by linarith
      have := (div_le_iff₀ hpos).1 hs
      linarith

/-- **Claim** (Tirole, §11.2, p. 428), precise version. With real action sets and payoffs that
are concave and differentiable in the player's own action, a profile is a pure-strategy Nash
equilibrium iff it solves the `n` first-order conditions `Π^i_i(a_i*, a_{−i}*) = 0`. (As printed —
first-order conditions plus the local second-order condition `Π^i_ii ≤ 0` — the sufficiency
claim is false: see `claim_11_2_i_counterexample`.) -/
theorem claim_11_2_i {I : Type*} [DecidableEq I] (payoff : I → (I → ℝ) → ℝ) (a : I → ℝ)
    (hconc : ∀ i, ConcaveOn ℝ Set.univ (fun t => payoff i (update a i t)))
    (hd : ∀ i, DifferentiableAt ℝ (fun t => payoff i (update a i t)) (a i)) :
    IsNashEquilibrium (⟨payoff⟩ : NormalForm I (fun _ => ℝ)) a ↔
      ∀ i, deriv (fun t => payoff i (update a i t)) (a i) = 0 := by
  refine forall_congr' fun i => ?_
  rw [← ne_concave_isMax_iff_deriv_eq_zero (hconc i) (hd i), update_eq_self]

/-- **Claim** (Tirole, §11.2, p. 428), the printed sufficiency claim is false. In the two-player
game with `Π^i(a) = a_i³ − a_i²`, the profile `a* = (0, 0)` satisfies every first-order condition
(`Π^i_i = 3a_i² − 2a_i = 0`) and the local second-order condition (`Π^i_ii = 6a_i − 2 = −2 ≤ 0`),
but it is not a Nash equilibrium (`a_i = 2` gives `4 > 0`). -/
theorem claim_11_2_i_counterexample :
    (∀ t : ℝ, HasDerivAt (fun x : ℝ => x ^ 3 - x ^ 2) (3 * t ^ 2 - 2 * t) t) ∧
      HasDerivAt (fun x : ℝ => 3 * x ^ 2 - 2 * x) (-2) 0 ∧
      3 * (0 : ℝ) ^ 2 - 2 * 0 = 0 ∧ (-2 : ℝ) ≤ 0 ∧
      ¬ IsNashEquilibrium
        (⟨fun i a => a i ^ 3 - a i ^ 2⟩ : NormalForm (Fin 2) (fun _ => ℝ)) (fun _ => 0) := by
  refine ⟨fun t => ?_, ?_, by norm_num, by norm_num, fun h => ?_⟩
  · have := ((hasDerivAt_pow 3 t).sub (hasDerivAt_pow 2 t))
    convert this using 1
    push_cast
    ring
  · have := ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 3).sub ((hasDerivAt_id (0 : ℝ)).const_mul 2)
    convert this using 1
    · funext x; simp
    · norm_num
  · have := h 0 2
    simp at this
    norm_num at this

/-! ### Differentiated Bertrand duopoly (p. 428) -/

/-- **Model** (Tirole, §11.2, p. 428). Firm `i`'s profit in the differentiated Bertrand duopoly
with demand `q_i = 1 − b p_i + d p_j` and unit cost `c`: `Π^i = (p_i − c)(1 − b p_i + d p_j)`
(demand as printed, not truncated at zero). -/
def dbProfit (b d c pi pj : ℝ) : ℝ := (pi - c) * (1 - b * pi + d * pj)

/-- The differentiated Bertrand duopoly as an MWG normal-form game (actions: prices). -/
def dbGame (b d c : ℝ) : NormalForm (Fin 2) (fun _ => ℝ) where
  payoff i p := if i = 0 then dbProfit b d c (p 0) (p 1) else dbProfit b d c (p 1) (p 0)

/-- **Claim** (Tirole, §11.2, p. 428). `Π^i` is concave in `p_i` (for `b ≥ 0`); its second
derivative is `−2b`. -/
theorem claim_11_2_j {b : ℝ} (hb : 0 ≤ b) (d c pj : ℝ) :
    ConcaveOn ℝ Set.univ (fun x => dbProfit b d c x pj) ∧
      ∀ x, HasDerivAt (fun y => 1 + d * pj + b * c - 2 * b * y) (-2 * b) x := by
  refine ⟨⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩, fun x => ?_⟩
  · simp only [smul_eq_mul, dbProfit]
    have key : (s * x + t * y - c) * (1 - b * (s * x + t * y) + d * pj) -
        (s * ((x - c) * (1 - b * x + d * pj)) + t * ((y - c) * (1 - b * y + d * pj))) =
          b * (s * t) * (x - y) ^ 2 := by
      rw [show t = 1 - s by linarith]; ring
    have : 0 ≤ b * (s * t) * (x - y) ^ 2 :=
      mul_nonneg (mul_nonneg hb (mul_nonneg hs ht)) (sq_nonneg _)
    linarith
  · have h := ((hasDerivAt_id x).const_mul (2 * b)).const_sub (1 + d * pj + b * c)
    simp only [id, mul_one] at h
    convert h using 1
    ring

/-- **Claim** (Tirole, §11.2, p. 428). The first-order condition of firm `i`:
`∂Π^i/∂p_i = 1 + d p_j + b c − 2 b p_i`. -/
theorem claim_11_2_k (b d c pi pj : ℝ) :
    HasDerivAt (fun x => dbProfit b d c x pj) (1 + d * pj + b * c - 2 * b * pi) pi := by
  have h1 : HasDerivAt (fun x => x - c) 1 pi := (hasDerivAt_id pi).sub_const c
  have h2 : HasDerivAt (fun x => 1 - b * x + d * pj) (-b) pi := by
    have h := (((hasDerivAt_id pi).const_mul b).const_sub 1).add_const (d * pj)
    simp only [id, mul_one] at h
    exact h
  have h := h1.mul h2
  convert h using 1
  · funext x; simp [dbProfit]
  · ring

/-- **Claim** (Tirole, §11.2, p. 428). For `b > 0` and `0 ≤ d ≤ b` the pure-strategy Nash
equilibrium of the differentiated Bertrand duopoly is unique and symmetric:
`p₁* = p₂* = (1 + bc)/(2b − d)`. (Tirole states only `0 ≤ d ≤ b`; `b > 0` is implicit, see
`claim_11_2_l_b_zero`.) -/
theorem claim_11_2_l {b d : ℝ} (hb : 0 < b) (hd0 : 0 ≤ d) (hdb : d ≤ b) (c : ℝ)
    (p : Fin 2 → ℝ) :
    IsNashEquilibrium (dbGame b d c) p ↔
      p 0 = (1 + b * c) / (2 * b - d) ∧ p 1 = (1 + b * c) / (2 * b - d) := by
  have f0 : (fun t => (dbGame b d c).payoff 0 (update p 0 t)) =
      fun t => dbProfit b d c t (p 1) := by
    funext t; simp [dbGame]
  have f1 : (fun t => (dbGame b d c).payoff 1 (update p 1 t)) =
      fun t => dbProfit b d c t (p 0) := by
    funext t; simp [dbGame]
  have hfun : ∀ i, (fun t => (dbGame b d c).payoff i (update p i t)) =
      fun t => dbProfit b d c t (p (1 - i)) := by
    intro i; fin_cases i
    · exact f0
    · exact f1
  have hN : IsNashEquilibrium (dbGame b d c) p ↔
      ∀ i, deriv (fun t => (dbGame b d c).payoff i (update p i t)) (p i) = 0 :=
    claim_11_2_i (dbGame b d c).payoff p
      (fun i => by rw [hfun]; exact (claim_11_2_j hb.le d c _).1)
      (fun i => by rw [hfun]; exact (claim_11_2_k b d c _ _).differentiableAt)
  rw [hN, Fin.forall_fin_two, f0, f1, (claim_11_2_k b d c _ _).deriv,
    (claim_11_2_k b d c _ _).deriv]
  have hden : 0 < 2 * b - d := by linarith
  constructor
  · rintro ⟨h0, h1⟩
    have heq : p 0 = p 1 := by
      have : (2 * b + d) * (p 1 - p 0) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
    refine ⟨?_, ?_⟩
    · rw [eq_div_iff hden.ne']
      rw [← heq] at h1
      linarith
    · rw [eq_div_iff hden.ne']
      rw [heq] at h0
      linarith
  · rintro ⟨h0, h1⟩
    rw [h0, h1]
    have hP : (1 + b * c) / (2 * b - d) * (2 * b - d) = 1 + b * c :=
      div_mul_cancel₀ _ hden.ne'
    constructor <;> linear_combination -hP

/-- **Departure** (Tirole, §11.2, p. 428). The hypothesis `b > 0` is needed: with
`b = d = 0` profit `p_i − c` is unbounded and there is no pure-strategy Nash equilibrium. -/
theorem claim_11_2_l_b_zero (c : ℝ) (p : Fin 2 → ℝ) : ¬ IsNashEquilibrium (dbGame 0 0 c) p := by
  intro h
  have := h 0 (p 0 + 1)
  simp [dbGame, dbProfit] at this
  norm_num at this

/-! ### Exercise 11.2: the second-bid auction

Bidders `Fin N`. The book does not specify what happens when several bidders tie for the
highest bid; we allow ANY tie-breaking rule `W` that awards the object to a highest bidder. -/

/-- The highest bid among the bidders other than `i`: `max_{j ≠ i} b_j`. -/
noncomputable def maxOther {N : ℕ} (b : Fin N → ℝ) (i : Fin N) : ℝ :=
  ⨆ j : {j : Fin N // j ≠ i}, b j

/-- A tie-breaking rule awards the object to a highest bidder. -/
def IsHighestBidderRule {N : ℕ} (W : (Fin N → ℝ) → Fin N) : Prop :=
  ∀ (b : Fin N → ℝ) (j : Fin N), b j ≤ b (W b)

/-- Tie-breaking rules exist (e.g. any selection of a maximiser). -/
theorem exists_highestBidderRule (N : ℕ) [NeZero N] :
    ∃ W : (Fin N → ℝ) → Fin N, IsHighestBidderRule W := by
  refine ⟨fun b => (Finset.exists_max_image Finset.univ b Finset.univ_nonempty).choose,
    fun b j => ?_⟩
  exact (Finset.exists_max_image Finset.univ b Finset.univ_nonempty).choose_spec.2 j
    (Finset.mem_univ j)

/-- **Exercise 11.2** (Tirole, p. 426). Bidder `i`'s payoff in the second-bid auction with
valuations `v`, bids `b` and tie-breaking rule `W`: `v_i − max_{j≠i} b_j` if he wins, `0`
otherwise. -/
noncomputable def spaPayoff {N : ℕ} (W : (Fin N → ℝ) → Fin N) (v : Fin N → ℝ) (i : Fin N)
    (b : Fin N → ℝ) : ℝ :=
  if W b = i then v i - maxOther b i else 0

/-- The second-bid auction as an MWG normal-form game (bids are real numbers). -/
noncomputable def spaGame {N : ℕ} (W : (Fin N → ℝ) → Fin N) (v : Fin N → ℝ) :
    NormalForm (Fin N) (fun _ => ℝ) :=
  ⟨spaPayoff W v⟩

theorem spa_nonempty_ne {N : ℕ} (hN : 2 ≤ N) (i : Fin N) : Nonempty {j : Fin N // j ≠ i} := by
  by_cases h : i.val = 0
  · exact ⟨⟨⟨1, by omega⟩, fun h' => by simp [Fin.ext_iff] at h'; omega⟩⟩
  · exact ⟨⟨⟨0, by omega⟩, fun h' => by simp [Fin.ext_iff] at h'; omega⟩⟩

theorem le_maxOther {N : ℕ} (b : Fin N → ℝ) {i j : Fin N} (h : j ≠ i) : b j ≤ maxOther b i :=
  le_ciSup (Finite.bddAbove_range (fun k : {k : Fin N // k ≠ i} => b k)) ⟨j, h⟩

theorem exists_eq_maxOther {N : ℕ} (hN : 2 ≤ N) (b : Fin N → ℝ) (i : Fin N) :
    ∃ j, j ≠ i ∧ b j = maxOther b i := by
  have := spa_nonempty_ne hN i
  obtain ⟨⟨j, hj⟩, h⟩ := exists_eq_ciSup_of_finite (f := fun k : {k : Fin N // k ≠ i} => b k)
  exact ⟨j, hj, h⟩

theorem maxOther_update {N : ℕ} (b : Fin N → ℝ) (i : Fin N) (x : ℝ) :
    maxOther (update b i x) i = maxOther b i := by
  unfold maxOther
  congr 1
  funext j
  exact update_of_ne j.2 x b

theorem maxOther_const {N : ℕ} (hN : 2 ≤ N) (i : Fin N) (B : ℝ) :
    maxOther (fun _ => B) i = B := by
  have := spa_nonempty_ne hN i
  exact ciSup_const

/-- Any bid earns bidder `i` at most `max(v_i − max_{j≠i} b_j, 0)`. -/
theorem spaPayoff_le {N : ℕ} (W : (Fin N → ℝ) → Fin N) (v b : Fin N → ℝ) (i : Fin N) :
    spaPayoff W v i b ≤ max (v i - maxOther b i) 0 := by
  unfold spaPayoff
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Bidding one's valuation earns exactly `max(v_i − max_{j≠i} b_j, 0)`. -/
theorem spaPayoff_truthful {N : ℕ} (hN : 2 ≤ N) {W : (Fin N → ℝ) → Fin N}
    (hW : IsHighestBidderRule W) (v b : Fin N → ℝ) (i : Fin N) :
    spaPayoff W v i (update b i (v i)) = max (v i - maxOther b i) 0 := by
  unfold spaPayoff
  rw [maxOther_update]
  set M := maxOther b i
  rcases lt_trichotomy (v i) M with h | h | h
  · obtain ⟨j, hji, hj⟩ := exists_eq_maxOther hN b i
    have hW' : W (update b i (v i)) ≠ i := by
      intro hw
      have := hW (update b i (v i)) j
      rw [hw, update_self, update_of_ne hji] at this
      linarith
    rw [max_eq_right (by linarith)]
    simp only [hW', ↓reduceIte]
  · split_ifs <;> simp [h]
  · have hw : W (update b i (v i)) = i := by
      by_contra hw
      have h1 := hW (update b i (v i)) i
      rw [update_self, update_of_ne hw] at h1
      have h2 := le_maxOther b hw
      linarith
    rw [max_eq_left (by linarith)]
    simp only [hw, ↓reduceIte]

/-- **Exercise 11.2 (i)** (Tirole, p. 426; Answer, p. 453). Bidding one's valuation `b_i = v_i`
is a dominant strategy: whatever the other bids, no bid does better (for every tie-breaking
rule). -/
theorem exercise_11_2_i {N : ℕ} (hN : 2 ≤ N) {W : (Fin N → ℝ) → Fin N}
    (hW : IsHighestBidderRule W) (v b : Fin N → ℝ) (i : Fin N) (x : ℝ) :
    spaPayoff W v i (update b i x) ≤ spaPayoff W v i (update b i (v i)) := by
  rw [spaPayoff_truthful hN hW, ← maxOther_update b i x]
  exact spaPayoff_le W v _ i

/-- **Exercise 11.2 (i)** (Tirole, p. 426), in MWG's terms: `b_i = v_i` is a weakly dominant
strategy (Definition 8.B.3): it is at least as good as any other bid against every profile of
rival bids and strictly better against some. -/
theorem exercise_11_2_i_weaklyDominant {N : ℕ} (hN : 2 ≤ N) {W : (Fin N → ℝ) → Fin N}
    (hW : IsHighestBidderRule W) (v : Fin N → ℝ) (i : Fin N) :
    WeaklyDominant (spaGame W v) i (v i) := by
  intro x hx
  refine ⟨fun r => exercise_11_2_i hN hW v r i x, ?_⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (x + v i) / 2 := ⟨_, rfl⟩
  refine ⟨fun _ => B, ?_⟩
  change spaPayoff W v i (update (fun _ => B) i x) < spaPayoff W v i (update (fun _ => B) i (v i))
  have hM : ∀ y, maxOther (update (fun _ : Fin N => B) i y) i = B := fun y => by
    rw [maxOther_update, maxOther_const hN]
  rcases lt_or_gt_of_ne hx with h | h
  · -- `x < v i`: truthful wins at price `B`, the bid `x < B` loses
    rw [spaPayoff_truthful hN hW, maxOther_const hN, max_eq_left (by linarith)]
    have hw : W (update (fun _ => B) i x) ≠ i := by
      intro hw
      obtain ⟨j, hji⟩ := spa_nonempty_ne hN i
      have := hW (update (fun _ => B) i x) j
      rw [hw, update_self, update_of_ne hji] at this
      linarith
    simp only [spaPayoff, hw, ↓reduceIte]
    linarith
  · -- `x > v i`: truthful loses, the bid `x > B` wins and pays `B > v i`
    rw [spaPayoff_truthful hN hW, maxOther_const hN, max_eq_right (by linarith)]
    have hw : W (update (fun _ => B) i x) = i := by
      by_contra hw
      have h1 := hW (update (fun _ => B) i x) i
      rw [update_self, update_of_ne hw] at h1
      linarith
    simp only [spaPayoff, hw, ↓reduceIte, hM]
    linarith

/-- **Exercise 11.2 (ii)** (Tirole, p. 426). With valuations `v₁ ≤ ⋯ ≤ v_n` (bidders
`0, …, m + 1`, `n = m + 2`) and truthful bids, the winner's surplus is `v_n − v_{n−1}`; if
`v_{n−1} < v_n` the winner is bidder `n`. (With `v_{n−1} = v_n` a tie-breaking rule may award the
object to another bidder valued at `v_n`; the surplus is then `0 = v_n − v_{n−1}`.) -/
theorem exercise_11_2_ii {m : ℕ} {W : (Fin (m + 2) → ℝ) → Fin (m + 2)}
    (hW : IsHighestBidderRule W) {v : Fin (m + 2) → ℝ} (hv : Monotone v) :
    v (W v) - maxOther v (W v) = v (Fin.last (m + 1)) - v (Fin.last m).castSucc ∧
      (v (Fin.last m).castSucc < v (Fin.last (m + 1)) → W v = Fin.last (m + 1)) := by
  have hN : 2 ≤ m + 2 := by omega
  have hlast : ∀ j : Fin (m + 2), j ≠ Fin.last (m + 1) → j ≤ (Fin.last m).castSucc := by
    intro j hj
    rw [Fin.le_iff_val_le_val]
    have := j.isLt
    have : j.val ≠ m + 1 := fun h => hj (Fin.ext h)
    simp only [Fin.val_castSucc, Fin.val_last]
    omega
  have hsl : (Fin.last m).castSucc ≠ Fin.last (m + 1) := by
    simp [Fin.ext_iff]
  have hwv : v (W v) = v (Fin.last (m + 1)) :=
    le_antisymm (hv (Fin.le_last _)) (hW v _)
  have hwin : v (Fin.last m).castSucc < v (Fin.last (m + 1)) → W v = Fin.last (m + 1) := by
    intro hlt
    by_contra hne
    have := hv (hlast _ hne)
    linarith
  refine ⟨?_, hwin⟩
  by_cases hw : W v = Fin.last (m + 1)
  · rw [hw]
    have : maxOther v (Fin.last (m + 1)) = v (Fin.last m).castSucc := by
      obtain ⟨j, hj, hjv⟩ := exists_eq_maxOther hN v (Fin.last (m + 1))
      exact le_antisymm (hjv ▸ hv (hlast j hj)) (le_maxOther v hsl)
    rw [this]
  · have h1 : maxOther v (W v) = v (Fin.last (m + 1)) := by
      obtain ⟨j, hj, hjv⟩ := exists_eq_maxOther hN v (W v)
      exact le_antisymm (hjv ▸ hv (Fin.le_last _)) (le_maxOther v (Ne.symm hw))
    have h2 : v (Fin.last m).castSucc = v (Fin.last (m + 1)) :=
      le_antisymm (hv (Fin.le_last _)) (hwv ▸ hv (hlast _ hw))
    rw [h1, h2, hwv]

/-- **Exercise 11.2 (iii)** (Tirole, p. 426; Answer, p. 453). If each bidder knows only his own
valuation, the results are unaffected: the argument of (i) is independent of the others' bids, so
truthful bidding maximises bidder `i`'s expected payoff whatever his beliefs — for any finite
family of rival bid profiles `b k` with probabilities `μ k`. -/
theorem exercise_11_2_iii {N : ℕ} (hN : 2 ≤ N) {W : (Fin N → ℝ) → Fin N}
    (hW : IsHighestBidderRule W) (v : Fin N → ℝ) (i : Fin N) {K : Type*} [Fintype K]
    (μ : K → ℝ) (hμ : ∀ k, 0 ≤ μ k) (b : K → Fin N → ℝ) (x : ℝ) :
    ∑ k, μ k * spaPayoff W v i (update (b k) i x) ≤
      ∑ k, μ k * spaPayoff W v i (update (b k) i (v i)) :=
  Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (exercise_11_2_i hN hW v (b k) i x) (hμ k)
end TIO.GameTheoryManual

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Exercises 11.3, 11.5 and 11.6

Tirole, §11.2, Exercises 11.3, 11.5, 11.6 (pp. 426-428), their Answers and footnote 39
(pp. 453-454). MWG Chapter 23 (mechanism design) is not a dependency, so the Groves mechanism is
proved directly.

* **Exercise 11.3** (Groves mechanism): the Samuelson rule under the budget constraint
  (`exercise_11_3_i`); truth-telling is a dominant strategy and implements the first-best
  decision (`exercise_11_3_ii`, `exercise_11_3_ii_firstBest`); the budget is not balanced in
  general (`exercise_11_3_budget_not_balanced`).
* **Exercise 11.5** (location without prices): market areas of the nearest-firm rule
  (`hotShare_area`); with two firms the unique pure equilibrium is `(1/2, 1/2)`
  (`exercise_11_5_i`); with three firms there is none (`exercise_11_5_ii`).
* **Exercise 11.6** (voluntary provision of a public good): best replies
  `max(X* − P_{−i}, 0)` (`PGHyp.bestReply_iff`), equilibria are exactly the nonnegative profiles
  with total `X*`, `g'(X*) = 1` (`exercise_11_6`, `exercise_11_6_multiplicity`), and expenditure
  is too low (`exercise_11_6_too_little`, `answer_11_6_optimum`); the optimum `P*` of the Answer
  need not exist (`answer_11_6_no_optimum`).
* **Footnote 39**: with convex contribution costs equilibria are characterised by the supply
  fixed point `p_i = φ_i(g'(P))` (`footnote_11_39_i`) and are unique
  (`footnote_11_39_i_unique`), and an equilibrium exists (`footnote_11_39_i_exists`, a potential
  maximiser on a large box; instance `footnote_11_39_i_exists_instance`); with different `g_i`
  the total is `max_i X_i` and only the consumers with the largest `X_i` contribute
  (`footnote_11_39_ii`, `footnote_11_39_ii_total`).

Departures: nonnegative contributions throughout Exercise 11.6 (Tirole's FOC ignores the corner);
existence in footnote 39 (i) is proved without `C_i' > 0` and `C_i'(0) ≤ 1`.
-/

namespace TIO.GameTheoryManual

open MWG.SimultaneousMoveGames MWG.NoncooperativeGames Function

/-! ### Exercise 11.3: the Groves (Clarke-Groves) mechanism

Consumers `I` (finite), public decisions `D`, utility parameters `Θ`. Consumer `i`'s utility is
`Π^i = t_i + g_i(a, θ_i)`; decision `a` costs `C(a)`. -/

variable {I D Θ : Type*} [Fintype I] [DecidableEq I]

/-- The net social surplus of decision `a` at parameters `θ`: `∑_i g_i(a, θ_i) − C(a)`. -/
def grovesSurplus (g : I → D → Θ → ℝ) (C : D → ℝ) (θ : I → Θ) (a : D) : ℝ :=
  ∑ i, g i a (θ i) - C a

omit [DecidableEq I] in
/-- **Exercise 11.3 (i)** (Tirole, p. 426; Answer, p. 453). With the government's budget
constraint `∑_i t_i = T − C(a)` (`T` a constant), social welfare `∑_i Π^i` equals
`T + ∑_i g_i(a, θ_i) − C(a)`; hence a decision is socially optimal (maximises welfare over all
budget-feasible allocations) iff it maximises `∑_i g_i(a, θ_i) − C(a)` (the Samuelson rule). -/
theorem exercise_11_3_i [Nonempty I] (g : I → D → Θ → ℝ) (C : D → ℝ) (θ : I → Θ) (T : ℝ)
    (aStar : D) :
    (∀ (a : D) (t : I → ℝ), ∑ i, t i = T - C a →
        ∑ i, (t i + g i a (θ i)) = T + grovesSurplus g C θ a) ∧
      ((∀ a, grovesSurplus g C θ a ≤ grovesSurplus g C θ aStar) ↔
        ∀ (a : D) (t tStar : I → ℝ), ∑ i, t i = T - C a → ∑ i, tStar i = T - C aStar →
          ∑ i, (t i + g i a (θ i)) ≤ ∑ i, (tStar i + g i aStar (θ i))) := by
  have hw : ∀ (a : D) (t : I → ℝ), ∑ i, t i = T - C a →
      ∑ i, (t i + g i a (θ i)) = T + grovesSurplus g C θ a := by
    intro a t ht
    rw [Finset.sum_add_distrib, ht, grovesSurplus]
    ring
  have hcard : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hbud : ∀ a : D, ∑ _i : I, (T - C a) / Fintype.card I = T - C a := fun a => by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  refine ⟨hw, ⟨fun h a t tStar ht htS => ?_, fun h a => ?_⟩⟩
  · rw [hw a t ht, hw aStar tStar htS]
    linarith [h a]
  · have := h a _ _ (hbud a) (hbud aStar)
    rw [hw a _ (hbud a), hw aStar _ (hbud aStar)] at this
    linarith

/-- An optimal decision rule: `a*(θ)` maximises `∑_i g_i(a, θ_i) − C(a)` for every `θ`. -/
def IsOptimalRule (g : I → D → Θ → ℝ) (C : D → ℝ) (aStar : (I → Θ) → D) : Prop :=
  ∀ (θ : I → Θ) (a : D), grovesSurplus g C θ a ≤ grovesSurplus g C θ (aStar θ)

omit [DecidableEq I] in
/-- With finitely many (and some) decisions an optimal decision rule exists. -/
theorem exists_isOptimalRule [Finite D] [Nonempty D] (g : I → D → Θ → ℝ) (C : D → ℝ) :
    ∃ aStar : (I → Θ) → D, IsOptimalRule g C aStar :=
  have := Fintype.ofFinite D
  ⟨fun θ => (Finset.exists_max_image Finset.univ (grovesSurplus g C θ)
      Finset.univ_nonempty).choose,
    fun θ a => (Finset.exists_max_image Finset.univ (grovesSurplus g C θ)
      Finset.univ_nonempty).choose_spec.2 a (Finset.mem_univ a)⟩

/-- **Exercise 11.3 (ii)** (Tirole, p. 427). The Groves transfer
`t_i(θ̃) = K_i + ∑_{j≠i} g_j(a*(θ̃), θ̃_j) − C(a*(θ̃))`. -/
def grovesTransfer (g : I → D → Θ → ℝ) (C : D → ℝ) (aStar : (I → Θ) → D) (K : I → ℝ)
    (i : I) (θt : I → Θ) : ℝ :=
  K i + ∑ j ∈ Finset.univ.erase i, g j (aStar θt) (θt j) - C (aStar θt)

/-- Consumer `i`'s utility in the Groves mechanism when his true parameter is `θi` and the
announcements are `θt`: `t_i(θ̃) + g_i(a*(θ̃), θ_i)`. -/
def grovesUtility (g : I → D → Θ → ℝ) (C : D → ℝ) (aStar : (I → Θ) → D) (K : I → ℝ)
    (i : I) (θi : Θ) (θt : I → Θ) : ℝ :=
  grovesTransfer g C aStar K i θt + g i (aStar θt) θi

/-- Consumer `i`'s Groves utility equals `K_i` plus the net surplus of the implemented decision
evaluated at the announcements of the others and at `i`'s TRUE parameter. -/
theorem grovesUtility_eq (g : I → D → Θ → ℝ) (C : D → ℝ) (aStar : (I → Θ) → D) (K : I → ℝ)
    (i : I) (θi : Θ) (θt : I → Θ) (x : Θ) :
    grovesUtility g C aStar K i θi (update θt i x) =
      K i + grovesSurplus g C (update θt i θi) (aStar (update θt i x)) := by
  unfold grovesUtility grovesTransfer grovesSurplus
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), update_self]
  have : ∀ j ∈ Finset.univ.erase i, g j (aStar (update θt i x)) (update θt i x j) =
      g j (aStar (update θt i x)) (update θt i θi j) := fun j hj => by
    rw [update_of_ne (Finset.ne_of_mem_erase hj), update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [Finset.sum_congr rfl this]
  ring

/-- **Exercise 11.3 (ii)** (Tirole, p. 427; Answer, pp. 453-454). Telling the truth is a
dominant strategy for consumer `i`: whatever the others announce, announcing `θ̃_i = θ_i` gives
him at least as much utility as any other announcement `x`. -/
theorem exercise_11_3_ii (g : I → D → Θ → ℝ) (C : D → ℝ) {aStar : (I → Θ) → D}
    (hopt : IsOptimalRule g C aStar) (K : I → ℝ) (i : I) (θi : Θ) (θt : I → Θ) (x : Θ) :
    grovesUtility g C aStar K i θi (update θt i x) ≤
      grovesUtility g C aStar K i θi (update θt i θi) := by
  rw [grovesUtility_eq, grovesUtility_eq]
  linarith [hopt (update θt i θi) (aStar (update θt i x))]

/-- **Exercise 11.3 (ii)** (Tirole, p. 427), conclusion. Truth-telling is a Nash equilibrium
(indeed in dominant strategies) of the announcement game, and it implements the first-best
decision `a*(θ)`, which maximises `∑_i g_i(a, θ_i) − C(a)` (budget balance is not claimed:
`exercise_11_3_budget_not_balanced`). -/
theorem exercise_11_3_ii_firstBest (g : I → D → Θ → ℝ) (C : D → ℝ) {aStar : (I → Θ) → D}
    (hopt : IsOptimalRule g C aStar) (K : I → ℝ) (θ : I → Θ) :
    IsNashEquilibrium (⟨fun i θt => grovesUtility g C aStar K i (θ i) θt⟩ :
      NormalForm I (fun _ => Θ)) θ ∧
      ∀ a, grovesSurplus g C θ a ≤ grovesSurplus g C θ (aStar θ) := by
  refine ⟨fun i x => ?_, hopt θ⟩
  have := exercise_11_3_ii g C hopt K i (θ i) θ x
  rwa [update_eq_self] at this

/-- **Answer 11.3** (Tirole, p. 454). The government's budget `∑_i t_i − C(a)` under the Groves
mechanism is not balanced in general: with two consumers, decisions `{0, 1}`, no cost and
`g_i(a, θ_i) = a θ_i`, the optimal rule `a*(θ) = 1` iff `θ₁ + θ₂ ≥ 0`, truthful announcements
`(1, 1)` and `(−1, −1)` give budgets differing by `2`, whatever the constants `K_i`. (Green and
Laffont's general impossibility theorem: `answer_11_3_green_laffont`, bridged to MWG Ch 23.) -/
theorem exercise_11_3_budget_not_balanced (K : Fin 2 → ℝ) :
    let g : Fin 2 → Fin 2 → ℝ → ℝ := fun _ a th => (a : ℝ) * th
    let aStar : (Fin 2 → ℝ) → Fin 2 := fun th => if 0 ≤ th 0 + th 1 then 1 else 0
    IsOptimalRule g (fun _ => 0) aStar ∧
      (∑ i, grovesTransfer g (fun _ => 0) aStar K i (fun _ => 1) - 0) -
        (∑ i, grovesTransfer g (fun _ => 0) aStar K i (fun _ => -1) - 0) = 2 := by
  intro g aStar
  refine ⟨fun th a => ?_, ?_⟩
  · simp only [grovesSurplus, Fin.sum_univ_two, g, aStar]
    split_ifs with h <;> fin_cases a <;> simp <;> linarith
  · simp only [grovesTransfer, Fin.sum_univ_two, g, aStar]
    norm_num [Finset.sum_erase_eq_sub, Fin.sum_univ_two]
    ring

/-! ### One-variable calculus lemmas for Exercise 11.6 and footnote 39 -/

/-- If `g' = dg` is strictly decreasing, then for `A < B` the chord lies above the tangent at
`B`: `g(B) − g(A) > g'(B)(B − A)`. -/
theorem ne_chord_gt_of_strictAnti {g dg : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (dg x) x)
    (hdg : StrictAnti dg) {A B : ℝ} (hAB : A < B) : dg B * (B - A) < g B - g A := by
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope g dg hAB
    (fun x _ => (hg x).continuousAt.continuousWithinAt) (fun x _ => hg x)
  have hpos : 0 < B - A := by linarith
  rw [eq_div_iff hpos.ne'] at hcd
  have := hdg hc.2
  nlinarith

/-- If `g' = dg` is strictly decreasing, then for `A < B`: `g(B) − g(A) < g'(A)(B − A)`. -/
theorem ne_chord_lt_of_strictAnti {g dg : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (dg x) x)
    (hdg : StrictAnti dg) {A B : ℝ} (hAB : A < B) : g B - g A < dg A * (B - A) := by
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope g dg hAB
    (fun x _ => (hg x).continuousAt.continuousWithinAt) (fun x _ => hg x)
  have hpos : 0 < B - A := by linarith
  rw [eq_div_iff hpos.ne'] at hcd
  have := hdg hc.1
  nlinarith

/-- The hypotheses of Exercise 11.6 on `g` (Tirole, p. 428): `g(0) = 0`, `g' > 0`, `g'' < 0`,
`g'(0) > 1`, `lim_{x→∞} g'(x) < 1`, with `g'` and `g''` given as functions. -/
structure PGHyp (g dg ddg : ℝ → ℝ) : Prop where
  zero : g 0 = 0
  deriv : ∀ x, HasDerivAt g (dg x) x
  deriv2 : ∀ x, HasDerivAt dg (ddg x) x
  dg_pos : ∀ x, 0 < dg x
  ddg_neg : ∀ x, ddg x < 0
  dg_zero : 1 < dg 0
  limit : ∃ L < 1, Filter.Tendsto dg Filter.atTop (nhds L)

variable {g dg ddg : ℝ → ℝ}

theorem PGHyp.strictAnti (h : PGHyp g dg ddg) : StrictAnti dg :=
  strictAnti_of_deriv_neg fun x => by rw [(h.deriv2 x).deriv]; exact h.ddg_neg x

theorem PGHyp.continuous (h : PGHyp g dg ddg) : Continuous dg :=
  continuous_iff_continuousAt.2 fun x => (h.deriv2 x).continuousAt

/-- Under the hypotheses of Exercise 11.6 there is `x` with `g'(x) < m` for every `m` above the
limit; in particular for `m = 1`. -/
theorem PGHyp.exists_lt (h : PGHyp g dg ddg) : ∃ x, 0 < x ∧ dg x < 1 := by
  obtain ⟨L, hL, hT⟩ := h.limit
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hT.eventually_lt_const hL)
  exact ⟨max N 1, by positivity, hN _ (le_max_left _ _)⟩

/-- The equilibrium total `X*`: the unique solution of `g'(X) = 1`; it is positive. -/
theorem PGHyp.existsUnique_root (h : PGHyp g dg ddg) : ∃! X, 0 < X ∧ dg X = 1 := by
  obtain ⟨x1, hx1, hlt⟩ := h.exists_lt
  obtain ⟨X, hX, hXv⟩ := intermediate_value_Icc' hx1.le h.continuous.continuousOn
    ⟨hlt.le, h.dg_zero.le⟩
  refine ⟨X, ⟨?_, hXv⟩, fun Y hY => h.strictAnti.injective (hY.2.trans hXv.symm)⟩
  rcases eq_or_lt_of_le hX.1 with h0 | h0
  · subst h0; linarith [h.dg_zero]
  · exact h0

/-- `X ↦ g(X) − X` is uniquely maximised at the root of `g'(X) = 1`. -/
theorem PGHyp.sub_id_lt (h : PGHyp g dg ddg) {Xs : ℝ} (hXs : dg Xs = 1) {X : ℝ} (hX : X ≠ Xs) :
    g X - X < g Xs - Xs := by
  rcases lt_or_gt_of_ne hX with hlt | hlt
  · have := ne_chord_gt_of_strictAnti h.deriv h.strictAnti hlt
    rw [hXs] at this
    linarith
  · have := ne_chord_lt_of_strictAnti h.deriv h.strictAnti hlt
    rw [hXs] at this
    linarith

/-- **Answer 11.6** (Tirole, p. 454), with the nonnegativity constraint. Facing contributions
`P_{−i} = R ≥ 0` of the others, consumer `i`'s unique best reply is
`p_i = max(X* − R, 0)` (the first-order condition `g'(P_{−i} + p_i) = 1` holds only when
`R < X*`). -/
theorem PGHyp.bestReply_iff (h : PGHyp g dg ddg) {Xs : ℝ} (hXs : dg Xs = 1) {R x : ℝ}
    (hx : 0 ≤ x) :
    (∀ y, 0 ≤ y → g (R + y) - y ≤ g (R + x) - x) ↔ x = max (Xs - R) 0 := by
  -- the unique maximiser
  have hmax : ∀ y, 0 ≤ y → y ≠ max (Xs - R) 0 →
      g (R + y) - y < g (R + max (Xs - R) 0) - max (Xs - R) 0 := by
    intro y hy hne
    rcases le_or_gt R Xs with hR | hR
    · rw [max_eq_left (by linarith)] at hne ⊢
      have := h.sub_id_lt hXs (X := R + y) (fun e => hne (by linarith))
      rw [show R + (Xs - R) = Xs by ring]
      linarith
    · rw [max_eq_right (by linarith)] at hne ⊢
      have hy0 : 0 < y := lt_of_le_of_ne hy (Ne.symm hne)
      have := ne_chord_lt_of_strictAnti h.deriv h.strictAnti (show R < R + y by linarith)
      have hdR : dg R < 1 := hXs ▸ h.strictAnti hR
      rw [add_zero]
      nlinarith
  constructor
  · intro hbr
    by_contra hne
    have := hmax x hx hne
    linarith [hbr (max (Xs - R) 0) (le_max_right _ _)]
  · rintro rfl y hy
    by_cases hye : y = max (Xs - R) 0
    · rw [hye]
    · exact (hmax y hy hye).le

/-! ### Exercise 11.6: voluntary provision of a public good -/

/-- The contribution game of Exercise 11.6: consumer `i` chooses `p_i ≥ 0` and gets
`U_i = g(∑_j p_j) − p_i`. -/
def pgGame (n : ℕ) (g : ℝ → ℝ) : NormalForm (Fin n) (fun _ => {x : ℝ // 0 ≤ x}) where
  payoff i p := g (∑ j, (p j : ℝ)) - p i

theorem pg_sum_update_coe {n : ℕ} (p : Fin n → {x : ℝ // 0 ≤ x}) (i : Fin n)
    (x : {x : ℝ // 0 ≤ x}) :
    ∑ j, ((update p i x j : {x : ℝ // 0 ≤ x}) : ℝ) = (∑ j, (p j : ℝ)) - p i + x := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), update_self]
  have : ∀ j ∈ Finset.univ.erase i, ((update p i x j : {x : ℝ // 0 ≤ x}) : ℝ) = p j :=
    fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [Finset.sum_congr rfl this]
  ring

/-- **Exercise 11.6** (Tirole, p. 428; Answer, p. 454). The Nash equilibria of the contribution
game are exactly the profiles of nonnegative contributions whose total is `X*`, the solution of
`g'(X*) = 1`: the total is determinate, the individual contributions are not. -/
theorem exercise_11_6 {n : ℕ} (hn : 1 ≤ n) (h : PGHyp g dg ddg) {Xs : ℝ} (hXs : dg Xs = 1)
    (p : Fin n → {x : ℝ // 0 ≤ x}) :
    IsNashEquilibrium (pgGame n g) p ↔ ∑ j, (p j : ℝ) = Xs := by
  set P := ∑ j, (p j : ℝ) with hP
  have hbr : ∀ i, (∀ y : {x : ℝ // 0 ≤ x}, (pgGame n g).payoff i (update p i y) ≤
      (pgGame n g).payoff i p) ↔ (p i : ℝ) = max (Xs - (P - p i)) 0 := by
    intro i
    rw [← h.bestReply_iff hXs (R := P - p i) (p i).2]
    simp only [pgGame, pg_sum_update_coe, update_self]
    rw [← hP]
    constructor
    · intro H y hy
      have := H ⟨y, hy⟩
      rw [sub_add_cancel]
      exact this
    · intro H y
      have := H y y.2
      rw [sub_add_cancel] at this
      exact this
  unfold IsNashEquilibrium
  simp only [hbr]
  have hXs0 : 0 < Xs := by
    by_contra hc
    have := h.strictAnti.antitone (not_lt.1 hc)
    linarith [h.dg_zero]
  constructor
  · intro H
    by_cases hall : ∀ i, (p i : ℝ) = 0
    · exfalso
      have hP0 : P = 0 := by rw [hP]; exact Finset.sum_eq_zero fun i _ => hall i
      have := H ⟨0, by omega⟩
      rw [hall, hP0] at this
      have : (0 : ℝ) < max (Xs - (0 - 0)) 0 := lt_max_of_lt_left (by linarith)
      linarith
    · obtain ⟨i, hi⟩ := not_forall.1 hall
      have hpi := H i
      have hpos : 0 < (p i : ℝ) := lt_of_le_of_ne (p i).2 (Ne.symm hi)
      rcases le_or_gt (Xs - (P - p i)) 0 with hle | hgt
      · rw [max_eq_right hle] at hpi; exact absurd hpi hi
      · rw [max_eq_left hgt.le] at hpi; linarith
  · intro hPX i
    have hle : 0 ≤ Xs - (P - p i) := by rw [hPX]; linarith [(p i).2]
    rw [max_eq_left hle, hPX]
    ring

/-- **Exercise 11.6** (Tirole, p. 428), "discuss the multiplicity". With at least two consumers
there are many equilibria: each consumer contributing `X*` alone is an equilibrium, and these
are distinct profiles. -/
theorem exercise_11_6_multiplicity {n : ℕ} (h : PGHyp g dg ddg) {Xs : ℝ} (hXs : dg Xs = 1)
    (hXs0 : 0 ≤ Xs) (i : Fin n) :
    IsNashEquilibrium (pgGame n g) (fun j => if j = i then ⟨Xs, hXs0⟩ else ⟨0, le_rfl⟩) ∧
      ∀ k : Fin n, k ≠ i → 0 < Xs →
        (fun j : Fin n => if j = i then (⟨Xs, hXs0⟩ : {x : ℝ // 0 ≤ x}) else ⟨0, le_rfl⟩) ≠
          (fun j => if j = k then ⟨Xs, hXs0⟩ else ⟨0, le_rfl⟩) := by
  refine ⟨(exercise_11_6 (Nat.one_le_iff_ne_zero.2 (Fin.pos i).ne') h hXs _).2 ?_,
    fun k hk hpos he => ?_⟩
  · rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · have := congrArg Subtype.val (congrFun he i)
    simp [Ne.symm hk] at this
    linarith

/-- Total welfare `∑_i U_i = n g(P) − P` as a function of the total contribution. -/
def pgWelfare (n : ℕ) (g : ℝ → ℝ) (P : ℝ) : ℝ := n * g P - P

/-- If `g'(X) > 1/n` at `X`, total welfare strictly increases a little to the right of `X`. -/
theorem PGHyp.welfare_increases (h : PGHyp g dg ddg) {n : ℕ} (hn : 1 ≤ n) {X : ℝ}
    (hX : 1 / (n : ℝ) < dg X) : ∃ B, X < B ∧ pgWelfare n g X < pgWelfare n g B := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((h.continuous.tendsto X).eventually_const_lt hX)
  refine ⟨X + ε / 2, by linarith, ?_⟩
  have hB : 1 / (n : ℝ) < dg (X + ε / 2) := hball (by
    rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
  have hc := ne_chord_gt_of_strictAnti h.deriv h.strictAnti (show X < X + ε / 2 by linarith)
  unfold pgWelfare
  have h1 : 1 < n * dg (X + ε / 2) := by
    rw [div_lt_iff₀ hnpos] at hB; linarith
  nlinarith

/-- **Exercise 11.6** (Tirole, p. 428; Answer, p. 454), "too little public expenditure". With
`n ≥ 2` consumers, total welfare `n g(P) − P` can be raised by spending more than the equilibrium
total `X*`, and every welfare-maximising total exceeds `X*`. -/
theorem exercise_11_6_too_little (h : PGHyp g dg ddg) {Xs : ℝ} (hXs : dg Xs = 1) {n : ℕ}
    (hn : 2 ≤ n) :
    (∃ B, Xs < B ∧ pgWelfare n g Xs < pgWelfare n g B) ∧
      ∀ Xo, (∀ X, 0 ≤ X → pgWelfare n g X ≤ pgWelfare n g Xo) → 0 ≤ Xo → Xs < Xo := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlt : 1 / (n : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  refine ⟨h.welfare_increases (by omega) (hXs ▸ hlt), fun Xo hmax hXo => ?_⟩
  by_contra hle
  have hd : 1 / (n : ℝ) < dg Xo := by
    rcases eq_or_lt_of_le (not_lt.1 hle) with he | he
    · rw [he, hXs]; exact hlt
    · exact hlt.trans (hXs ▸ h.strictAnti he)
  obtain ⟨B, hB, hW⟩ := h.welfare_increases (by omega) hd
  linarith [hmax B (by linarith)]

/-- **Answer 11.6** (Tirole, p. 454). When some `x` has `g'(x) < 1/n`, the optimal public
expenditure `P*` (the root of `g'(P*) = 1/n`) maximises total welfare, and `P* > X*` for
`n ≥ 2`. -/
theorem answer_11_6_optimum (h : PGHyp g dg ddg) {Xs : ℝ} (hXs : dg Xs = 1) {n : ℕ}
    (hn : 2 ≤ n) {Po : ℝ} (hPo : dg Po = 1 / n) :
    (∀ X, pgWelfare n g X ≤ pgWelfare n g Po) ∧ Xs < Po := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hlt : 1 / (n : ℝ) < 1 := by rw [div_lt_one hnpos]; linarith
  refine ⟨fun X => ?_, h.strictAnti.lt_iff_gt.1 (by rw [hXs, hPo]; exact hlt)⟩
  unfold pgWelfare
  have hk : (n : ℝ) * dg Po = 1 := by rw [hPo]; field_simp
  rcases lt_trichotomy X Po with hX | rfl | hX
  · have := ne_chord_gt_of_strictAnti h.deriv h.strictAnti hX
    nlinarith
  · exact le_rfl
  · have := ne_chord_lt_of_strictAnti h.deriv h.strictAnti hX
    nlinarith

/-- **Answer 11.6** (Tirole, p. 454), departure: the optimum `P*` need not exist under the
stated hypotheses. For `g(x) = x/2 + 1 − e^{−x}` (so `g(0) = 0`, `g' = 1/2 + e^{−x} > 0`,
`g'' < 0`, `g'(0) = 3/2 > 1`, `g'(∞) = 1/2 < 1`) and `n = 2`, total welfare
`2g(P) − P = 2(1 − e^{−P})` is strictly increasing, so no total maximises it. -/
theorem answer_11_6_no_optimum :
    PGHyp (fun x => x / 2 + 1 - Real.exp (-x)) (fun x => 1 / 2 + Real.exp (-x))
        (fun x => -Real.exp (-x)) ∧
      ∀ Xo, ∃ B, pgWelfare 2 (fun x => x / 2 + 1 - Real.exp (-x)) Xo <
        pgWelfare 2 (fun x => x / 2 + 1 - Real.exp (-x)) B := by
  have hexp : ∀ x, HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-x)) x := fun x => by
    have := (hasDerivAt_neg x).exp
    simpa using this
  refine ⟨⟨by simp, fun x => ?_, fun x => ?_, fun x => by positivity,
    fun x => by simp [Real.exp_pos], by norm_num, ⟨1 / 2, by norm_num, ?_⟩⟩, fun Xo => ?_⟩
  · have := (((hasDerivAt_id x).div_const 2).add_const 1).sub (hexp x)
    convert this using 1
    · funext y; simp
    · ring
  · have := (hexp x).const_add (1 / 2)
    simpa using this
  · have : Filter.Tendsto (fun x => Real.exp (-x)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    have h2 := this.const_add (1 / 2)
    rwa [add_zero] at h2
  · refine ⟨Xo + 1, ?_⟩
    unfold pgWelfare
    have : Real.exp (-(Xo + 1)) < Real.exp (-Xo) := Real.exp_lt_exp.2 (by linarith)
    push_cast
    linarith

/-! ### Footnote 39: convex contribution costs and heterogeneous valuations -/

/-- First-order (Kuhn-Tucker) conditions on the half-line: if `h` has a continuous, strictly
decreasing derivative `dh`, then `x ≥ 0` maximises `h` on `[0, ∞)` iff `dh(x) ≤ 0`, with equality
when `x > 0`. -/
theorem ne_kkt_halfLine {h dh : ℝ → ℝ} (hd : ∀ x, HasDerivAt h (dh x) x) (hc : Continuous dh)
    (ha : StrictAnti dh) {x : ℝ} (hx : 0 ≤ x) :
    (∀ y, 0 ≤ y → h y ≤ h x) ↔ dh x ≤ 0 ∧ (0 < x → dh x = 0) := by
  constructor
  · intro hmax
    have hle : dh x ≤ 0 := by
      by_contra hpos
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
        ((hc.tendsto x).eventually_const_lt (not_le.1 hpos))
      have hB : 0 < dh (x + ε / 2) := hball (by
        rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
      have := ne_chord_gt_of_strictAnti hd ha (show x < x + ε / 2 by linarith)
      have := hmax (x + ε / 2) (by linarith)
      nlinarith
    refine ⟨hle, fun hx0 => le_antisymm hle ?_⟩
    by_contra hneg
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
      ((hc.tendsto x).eventually_lt_const (not_le.1 hneg))
    set A := x - min ε x / 2
    have hmin : 0 < min ε x := lt_min hε hx0
    have hmin' : min ε x ≤ x := min_le_right _ _
    have hmin'' : min ε x ≤ ε := min_le_left _ _
    have hA : dh A < 0 := hball (by
      rw [Real.dist_eq, abs_of_neg (by simp only [A]; linarith)]; simp only [A]; linarith)
    have := ne_chord_lt_of_strictAnti hd ha (show A < x by simp only [A]; linarith)
    have := hmax A (by simp only [A]; linarith)
    have hxA : 0 < x - A := by simp only [A]; linarith
    have := mul_neg_of_neg_of_pos hA hxA
    linarith
  · rintro ⟨hle, heq⟩ y hy
    rcases lt_trichotomy y x with hyx | rfl | hyx
    · have := ne_chord_gt_of_strictAnti hd ha hyx
      rw [heq (by linarith)] at this
      linarith
    · exact le_rfl
    · have := ne_chord_lt_of_strictAnti hd ha hyx
      nlinarith

/-- **Footnote 39** (Tirole, p. 454). The contribution game with convex contribution costs:
consumer `i` chooses `p_i ≥ 0` and gets `g(∑_j p_j) − C_i(p_i)`. -/
def fcGame (n : ℕ) (g : ℝ → ℝ) (C : Fin n → ℝ → ℝ) :
    NormalForm (Fin n) (fun _ => {x : ℝ // 0 ≤ x}) where
  payoff i p := g (∑ j, (p j : ℝ)) - C i (p i)

/-- Consumer `i`'s contribution `p` is his supply at marginal value `y`: `p ≥ 0`, `y ≤ C_i'(p)`,
with equality if `p > 0` (that is, `p = (C_i')^{-1}(y)` or the corner `p = 0`). -/
def IsSupply (dC : ℝ → ℝ) (y p : ℝ) : Prop := 0 ≤ p ∧ y ≤ dC p ∧ (0 < p → dC p = y)

/-- Each consumer's supply at a given marginal value is unique (`C_i'` strictly increasing). -/
theorem isSupply_unique {dC : ℝ → ℝ} (hC : StrictMono dC) {y p q : ℝ} (hp : IsSupply dC y p)
    (hq : IsSupply dC y q) : p = q := by
  rcases eq_or_lt_of_le hp.1 with h0 | h0 <;> rcases eq_or_lt_of_le hq.1 with h1 | h1
  · rw [← h0, ← h1]
  · have := hq.2.2 h1; have := hp.2.1; rw [← h0] at this
    have := hC h1; linarith
  · have := hp.2.2 h0; have := hq.2.1; rw [← h1] at this
    have := hC h0; linarith
  · exact hC.injective ((hp.2.2 h0).trans (hq.2.2 h1).symm)

/-- **Footnote 39 (i)** (Tirole, p. 454). With convex contribution costs (`C_i'` continuous and
strictly increasing) and `g'` continuous and strictly decreasing, a profile is a Nash equilibrium
iff every contribution is the consumer's supply at the marginal value `g'(P)` of the total
`P = ∑_j p_j`: `P` is a fixed point of `P ↦ ∑_i φ_i(g'(P))`, `φ_i` the supply of consumer `i`. -/
theorem footnote_11_39_i {n : ℕ} {g dg : ℝ → ℝ} {C dC : Fin n → ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (dg x) x) (hgc : Continuous dg) (hga : StrictAnti dg)
    (hC : ∀ i x, HasDerivAt (C i) (dC i x) x) (hCc : ∀ i, Continuous (dC i))
    (hCm : ∀ i, StrictMono (dC i)) (p : Fin n → {x : ℝ // 0 ≤ x}) :
    IsNashEquilibrium (fcGame n g C) p ↔
      ∀ i, IsSupply (dC i) (dg (∑ j, (p j : ℝ))) (p i) := by
  refine forall_congr' fun i => ?_
  set P := ∑ j, (p j : ℝ) with hP
  have hd : ∀ x, HasDerivAt (fun x => g (P - p i + x) - C i x) (dg (P - p i + x) - dC i x) x :=
    fun x => by
      have h1 := (hg (P - p i + x)).comp x ((hasDerivAt_id x).const_add (P - p i))
      simp only [mul_one] at h1
      exact h1.sub (hC i x)
  have hcont : Continuous fun x => dg (P - p i + x) - dC i x :=
    (hgc.comp (continuous_const.add continuous_id)).sub (hCc i)
  have hanti : StrictAnti fun x => dg (P - p i + x) - dC i x := fun a b hab => by
    have h1 := hga.antitone (show P - p i + a ≤ P - p i + b by linarith)
    have h2 := hCm i hab
    simp only
    linarith
  have key := ne_kkt_halfLine hd hcont hanti (p i).2
  simp only [sub_add_cancel] at key
  have hNi : (∀ y : {x : ℝ // 0 ≤ x}, (fcGame n g C).payoff i (update p i y) ≤
      (fcGame n g C).payoff i p) ↔ ∀ y, 0 ≤ y → g (P - p i + y) - C i y ≤ g P - C i (p i) := by
    simp only [fcGame, pg_sum_update_coe, update_self, ← hP]
    exact ⟨fun H y hy => H ⟨y, hy⟩, fun H y => H y y.2⟩
  rw [hNi, key]
  unfold IsSupply
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(p i).2, by linarith, fun hp => by linarith [h2 hp]⟩
  · rintro ⟨-, h1, h2⟩
    exact ⟨by linarith, fun hp => by linarith [h2 hp]⟩

/-- **Footnote 39 (i)** (Tirole, p. 454). The fixed point is unique: there is at most one Nash
equilibrium, so both the total `P` and the individual contributions are determinate (in contrast
with the linear-cost case of Exercise 11.6). -/
theorem footnote_11_39_i_unique {n : ℕ} {g dg : ℝ → ℝ} {C dC : Fin n → ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (dg x) x) (hgc : Continuous dg) (hga : StrictAnti dg)
    (hC : ∀ i x, HasDerivAt (C i) (dC i x) x) (hCc : ∀ i, Continuous (dC i))
    (hCm : ∀ i, StrictMono (dC i)) {p q : Fin n → {x : ℝ // 0 ≤ x}}
    (hp : IsNashEquilibrium (fcGame n g C) p) (hq : IsNashEquilibrium (fcGame n g C) q) :
    p = q := by
  rw [footnote_11_39_i hg hgc hga hC hCc hCm] at hp hq
  set P := ∑ j, (p j : ℝ)
  set Q := ∑ j, (q j : ℝ)
  -- if `P < Q` every contribution under `q` is at most that under `p`
  have mono : ∀ {p q : Fin n → {x : ℝ // 0 ≤ x}},
      (∀ i, IsSupply (dC i) (dg (∑ j, (p j : ℝ))) (p i)) →
      (∀ i, IsSupply (dC i) (dg (∑ j, (q j : ℝ))) (q i)) →
      ∑ j, (p j : ℝ) < ∑ j, (q j : ℝ) → False := by
    intro p q hp hq hlt
    have hdg := hga hlt
    have hle : ∀ i, (q i : ℝ) ≤ p i := by
      intro i
      rcases eq_or_lt_of_le (q i).2 with h0 | h0
      · rw [← h0]; exact (p i).2
      · have e := (hq i).2.2 h0
        have f := (hp i).2.1
        by_contra hc
        have := (hCm i) (not_le.1 hc)
        linarith
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hle i
    linarith
  have hPQ : P = Q := by
    rcases lt_trichotomy P Q with h | h | h
    · exact (mono hp hq h).elim
    · exact h
    · exact (mono hq hp h).elim
  funext i
  apply Subtype.ext
  have hq' := hq i
  rw [← show P = Q from hPQ] at hq'
  exact isSupply_unique (hCm i) (hp i) hq'

/-- Changing one coordinate `i` of `q` to `x` changes `∑_j F_j(q_j)` by `F_i(x) − F_i(q_i)`. -/
theorem fc_sum_update {n : ℕ} (F : Fin n → ℝ → ℝ) (q : Fin n → ℝ) (i : Fin n) (x : ℝ) :
    ∑ j, F j (update q i x j) = (∑ j, F j (q j)) - F i (q i) + F i x := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), update_self]
  have : ∀ j ∈ Finset.univ.erase i, F j (update q i x j) = F j (q j) :=
    fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [Finset.sum_congr rfl this]
  ring

/-- **Footnote 39 (i)** (Tirole, p. 454), existence ("show how `P` can be computed as a fixed
point"). With `g'` continuous and strictly decreasing and eventually below `1`
(`g'(+∞) < 1`), and convex costs (`C_i'` continuous, strictly increasing, `C_i'(+∞) ≥ 1`, i.e.
`C_i'` eventually exceeds every `m < 1`), the contribution game has a Nash equilibrium. The
equilibrium maximises the potential `g(∑_j p_j) − ∑_j C_j(p_j)` over a large box `[0, R]^n`;
`C_i' > 0` and `C_i'(0) ≤ 1` are not needed. -/
theorem footnote_11_39_i_exists {n : ℕ} {g dg : ℝ → ℝ} {C dC : Fin n → ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (dg x) x) (hga : StrictAnti dg) (hg1 : ∃ x, dg x < 1)
    (hC : ∀ i x, HasDerivAt (C i) (dC i x) x) (hCm : ∀ i, StrictMono (dC i))
    (hCinf : ∀ i m, m < 1 → ∃ x, m < dC i x) :
    ∃ p : Fin n → {x : ℝ // 0 ≤ x}, IsNashEquilibrium (fcGame n g C) p := by
  obtain ⟨x0, hx0⟩ := hg1
  choose xi hxi using fun i => hCinf i (dg x0) hx0
  set R := |x0| + ∑ i, |xi i| with hRdef
  have hR0 : 0 ≤ R := by positivity
  have hRx0 : x0 ≤ R := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (xi i)
    linarith [le_abs_self x0]
  have hRxi : ∀ i, xi i ≤ R := fun i => by
    have := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => abs_nonneg (xi j))
      (Finset.mem_univ i)
    linarith [le_abs_self (xi i), abs_nonneg x0]
  have hR : ∀ i, dg R < dC i R := fun i =>
    lt_of_le_of_lt (hga.antitone hRx0) ((hxi i).trans_le ((hCm i).monotone (hRxi i)))
  have hgcont : Continuous g := continuous_iff_continuousAt.2 fun x => (hg x).continuousAt
  have hCcont : ∀ i, Continuous (C i) :=
    fun i => continuous_iff_continuousAt.2 fun x => (hC i x).continuousAt
  set Φ : (Fin n → ℝ) → ℝ := fun q => g (∑ j, q j) - ∑ j, C j (q j) with hΦ
  have hΦc : Continuous Φ :=
    (hgcont.comp (continuous_finsetSum _ fun j _ => continuous_apply j)).sub
      (continuous_finsetSum _ fun j _ => (hCcont j).comp (continuous_apply j))
  obtain ⟨q, hqK, hqmax⟩ := (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := fun _ => R)).exists_isMaxOn
    ⟨0, le_rfl, fun _ => hR0⟩ hΦc.continuousOn
  have hq0 : ∀ i, 0 ≤ q i := fun i => hqK.1 i
  have hqR : ∀ i, q i ≤ R := fun i => hqK.2 i
  refine ⟨fun i => ⟨q i, hq0 i⟩, fun i y => ?_⟩
  simp only [fcGame, pg_sum_update_coe, update_self]
  set P := ∑ j, q j with hP
  set h : ℝ → ℝ := fun x => g (P - q i + x) - C i x with hh
  set dh : ℝ → ℝ := fun x => dg (P - q i + x) - dC i x with hdh
  have hd : ∀ x, HasDerivAt h (dh x) x := fun x => by
    have h1 := (hg (P - q i + x)).comp x ((hasDerivAt_id x).const_add (P - q i))
    simp only [mul_one] at h1
    exact h1.sub (hC i x)
  have hanti : StrictAnti dh := fun a b hab => by
    have h1 := hga.antitone (show P - q i + a ≤ P - q i + b by linarith)
    have h2 := hCm i hab
    simp only [hdh]
    linarith
  -- on the box, `q_i` maximises `h`
  have hbox : ∀ x, 0 ≤ x → x ≤ R → h x ≤ h (q i) := by
    intro x hx0 hxR
    have hmem : update q i x ∈ Set.Icc (0 : Fin n → ℝ) (fun _ => R) := by
      refine ⟨fun j => ?_, fun j => ?_⟩ <;> rcases eq_or_ne j i with rfl | hj
      · simpa using hx0
      · simpa [update_of_ne hj] using hq0 j
      · simpa using hxR
      · simpa [update_of_ne hj] using hqR j
    have : Φ (update q i x) ≤ Φ q := hqmax hmem
    simp only [hΦ] at this
    rw [fc_sum_update C q i x, fc_sum_update (fun _ t => t) q i x] at this
    simp only [hh, sub_add_cancel]
    linarith
  -- `h` is decreasing beyond `R`
  have hdR : dh R < 0 := by
    rcases eq_or_lt_of_le (hqR i) with heq | hlt
    · have hPq : q i ≤ P := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => hq0 j)
        (Finset.mem_univ i)
      have := hga.antitone (show R ≤ P by linarith)
      simp only [hdh]
      rw [show P - q i + R = P by rw [heq]; ring]
      linarith [hR i]
    · have h1 := ne_chord_gt_of_strictAnti hd hanti hlt
      have h2 := hbox R hR0 le_rfl
      by_contra hc
      have : 0 ≤ dh R * (R - q i) := mul_nonneg (not_lt.1 hc) (by linarith)
      linarith
  suffices key : h y ≤ h (q i) by simpa [hh] using key
  rcases le_or_gt (y : ℝ) R with hyR | hyR
  · exact hbox y y.2 hyR
  · have := ne_chord_lt_of_strictAnti hd hanti hyR
    have := mul_neg_of_neg_of_pos hdR (show 0 < (y : ℝ) - R by linarith)
    linarith [hbox R hR0 le_rfl]

/-- **Footnote 39 (i)** (Tirole, p. 454), a concrete instance of the existence hypotheses:
`g(P) = 2P − P²/2` (`g'(P) = 2 − P`, `g'(0) = 2 > 1`, `g'(+∞) < 1`) and costs
`C_i(p) = p²/2 + p/2` (`C_i' = p + 1/2 > 0`, `C_i'' > 0`, `C_i'(0) ≤ 1`, `C_i'(+∞) ≥ 1`) for two
consumers: the contribution game has a Nash equilibrium. -/
theorem footnote_11_39_i_exists_instance : ∃ p : Fin 2 → {x : ℝ // 0 ≤ x},
    IsNashEquilibrium (fcGame 2 (fun x => 2 * x - x ^ 2 / 2) (fun _ x => x ^ 2 / 2 + x / 2)) p := by
  refine footnote_11_39_i_exists (dg := fun x => 2 - x) (dC := fun _ x => x + 1 / 2)
    (fun x => ?_) (fun a b hab => by linarith) ⟨2, by norm_num⟩ (fun _ x => ?_)
    (fun _ a b hab => by linarith) (fun _ m _ => ⟨m, by linarith⟩)
  · have := ((hasDerivAt_id x).const_mul 2).sub ((hasDerivAt_pow 2 x).div_const 2)
    convert this using 1
    · funext y
      simp [id]
    · norm_num
  · have := ((hasDerivAt_pow 2 x).div_const 2).add ((hasDerivAt_id x).div_const 2)
    convert this using 1
    · funext y
      simp [id]
    · norm_num

/-- **Footnote 39 (ii)** (Tirole, p. 454). Different valuations `g_i` and linear costs: consumer
`i` gets `g_i(∑_j p_j) − p_i`. -/
def hvGame (n : ℕ) (g : Fin n → ℝ → ℝ) : NormalForm (Fin n) (fun _ => {x : ℝ // 0 ≤ x}) where
  payoff i p := g i (∑ j, (p j : ℝ)) - p i

/-- **Footnote 39 (ii)** (Tirole, p. 454). With different `g_i` (each satisfying the hypotheses
of Exercise 11.6, `X_i` the root of `g_i'(X_i) = 1`), a profile is a Nash equilibrium iff the
total `P` satisfies `P ≥ X_i` for all `i`, with `P = X_i` for every contributor. Hence in
equilibrium `P = max_i X_i`, only consumers with the largest `X_i` contribute, and
`i` contributing `X_i` alone is an equilibrium when `X_i` is largest. -/
theorem footnote_11_39_ii {n : ℕ} {g dg ddg : Fin n → ℝ → ℝ}
    (h : ∀ i, PGHyp (g i) (dg i) (ddg i)) {X : Fin n → ℝ} (hX : ∀ i, dg i (X i) = 1)
    (p : Fin n → {x : ℝ // 0 ≤ x}) :
    IsNashEquilibrium (hvGame n g) p ↔
      ∀ i, X i ≤ ∑ j, (p j : ℝ) ∧ (0 < (p i : ℝ) → ∑ j, (p j : ℝ) = X i) := by
  refine forall_congr' fun i => ?_
  set P := ∑ j, (p j : ℝ) with hP
  have hd : ∀ x, HasDerivAt (fun x => g i (P - p i + x) - x) (dg i (P - p i + x) - 1) x :=
    fun x => by
      have h1 := ((h i).deriv (P - p i + x)).comp x ((hasDerivAt_id x).const_add (P - p i))
      simp only [mul_one] at h1
      exact h1.sub (hasDerivAt_id x)
  have hcont : Continuous fun x => dg i (P - p i + x) - 1 :=
    ((h i).continuous.comp (continuous_const.add continuous_id)).sub continuous_const
  have hanti : StrictAnti fun x => dg i (P - p i + x) - 1 := fun a b hab => by
    have := (h i).strictAnti (show P - p i + a < P - p i + b by linarith)
    simp only
    linarith
  have key := ne_kkt_halfLine hd hcont hanti (p i).2
  simp only [sub_add_cancel] at key
  have hNi : (∀ y : {x : ℝ // 0 ≤ x}, (hvGame n g).payoff i (update p i y) ≤
      (hvGame n g).payoff i p) ↔ ∀ y, 0 ≤ y → g i (P - p i + y) - y ≤ g i P - p i := by
    simp only [hvGame, pg_sum_update_coe, update_self, ← hP]
    exact ⟨fun H y hy => H ⟨y, hy⟩, fun H y => H y y.2⟩
  rw [hNi, key]
  have e1 : dg i P - 1 ≤ 0 ↔ X i ≤ P := by
    rw [sub_nonpos, ← hX i]
    exact (h i).strictAnti.le_iff_ge
  have e2 : dg i P - 1 = 0 ↔ P = X i := by
    rw [sub_eq_zero, ← hX i]
    exact (h i).strictAnti.injective.eq_iff
  rw [e1, e2]

/-- **Footnote 39 (ii)** (Tirole, p. 454), consequences: in every equilibrium the total is
`max_i X_i` (when someone contributes) and only consumers with `X_i = P` contribute; the
consumer with the largest `X_i` contributing `X_i` alone is an equilibrium. -/
theorem footnote_11_39_ii_total {n : ℕ} {g dg ddg : Fin n → ℝ → ℝ}
    (h : ∀ i, PGHyp (g i) (dg i) (ddg i)) {X : Fin n → ℝ} (hX : ∀ i, dg i (X i) = 1)
    (hXpos : ∀ i, 0 < X i) (k : Fin n) (hk : ∀ i, X i ≤ X k) :
    IsNashEquilibrium (hvGame n g)
      (fun j => if j = k then ⟨X k, (hXpos k).le⟩ else ⟨0, le_rfl⟩) ∧
      ∀ p : Fin n → {x : ℝ // 0 ≤ x}, IsNashEquilibrium (hvGame n g) p →
        ∑ j, (p j : ℝ) = X k := by
  have hsum : ∑ j, ((if j = k then (⟨X k, (hXpos k).le⟩ : {x : ℝ // 0 ≤ x}) else ⟨0, le_rfl⟩ :
      {x : ℝ // 0 ≤ x}) : ℝ) = X k := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  refine ⟨(footnote_11_39_ii h hX _).2 fun i => ⟨by rw [hsum]; exact hk i, fun hpos => ?_⟩,
    fun p hp => ?_⟩
  · rw [hsum]
    by_cases hik : i = k
    · rw [hik]
    · simp [hik] at hpos
  · rw [footnote_11_39_ii h hX] at hp
    refine le_antisymm ?_ (hp k).1
    by_cases hall : ∀ i, (p i : ℝ) = 0
    · have : ∑ j, (p j : ℝ) = 0 := Finset.sum_eq_zero fun i _ => hall i
      rw [this]; exact (hXpos k).le
    · obtain ⟨i, hi⟩ := not_forall.1 hall
      rw [(hp i).2 (lt_of_le_of_ne (p i).2 (Ne.symm hi))]
      exact hk i

/-! ### Exercise 11.5: location on a linear city without prices

Firms at locations `y_i ∈ [0, 1]`; consumers uniform on `[0, 1]` buy from the nearest firm.
Firm `i`'s market area is the interval of consumers for whom it is nearest,
`[(y_i + ℓ_i)/2, (y_i + r_i)/2]`, where `ℓ_i` is the nearest location strictly to its left (or
`−y_i`, giving the left end `0`, if there is none) and `r_i` the nearest location strictly to its
right (or `2 − y_i`, giving the right end `1`); firms at the same location share it equally. -/

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The nearest location strictly left of firm `i` (`−y_i` if there is none). -/
noncomputable def leftNb (y : ι → ℝ) (i : ι) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j => if y j < y i then y j else -y i

/-- The nearest location strictly right of firm `i` (`2 − y_i` if there is none). -/
noncomputable def rightNb (y : ι → ℝ) (i : ι) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun j => if y i < y j then y j else 2 - y i

/-- The number of firms at firm `i`'s location (including `i`). -/
noncomputable def coLocated (y : ι → ℝ) (i : ι) : ℕ :=
  (Finset.univ.filter fun j => y j = y i).card

/-- **Exercise 11.5** (Tirole, p. 428). Firm `i`'s market share (number of customers): the length
of its market area divided equally among the firms at its location. -/
noncomputable def hotShare (y : ι → ℝ) (i : ι) : ℝ :=
  ((y i + rightNb y i) / 2 - (y i + leftNb y i) / 2) / coLocated y i

/-- For `y_j < y_i`, a consumer at `z` is (weakly) nearer `y_i` than `y_j` iff `z` lies right of
the midpoint. -/
theorem nearer_iff_of_lt {a b z : ℝ} (h : b < a) : |z - a| ≤ |z - b| ↔ (a + b) / 2 ≤ z := by
  rw [← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]
  constructor <;> intro hz <;> nlinarith

/-- **Exercise 11.5** (Tirole, p. 428), the market area. For locations in `[0, 1]`, a consumer
`z ∈ [0, 1]` is (weakly) nearer firm `i` than every other firm iff
`(y_i + ℓ_i)/2 ≤ z ≤ (y_i + r_i)/2` (for any locations): `hotShare` is the length of the set
of consumers for whom firm `i` is nearest, shared among the firms at its location. -/
theorem hotShare_area (y : ι → ℝ) (i : ι) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    (∀ j, |z - y i| ≤ |z - y j|) ↔
      (y i + leftNb y i) / 2 ≤ z ∧ z ≤ (y i + rightNb y i) / 2 := by
  have hl : (y i + leftNb y i) / 2 ≤ z ↔ ∀ j, y j < y i → (y i + y j) / 2 ≤ z := by
    rw [show (y i + leftNb y i) / 2 ≤ z ↔ leftNb y i ≤ 2 * z - y i by
      constructor <;> intro h <;> linarith, leftNb, Finset.sup'_le_iff]
    refine ⟨fun H j hj => ?_, fun H j _ => ?_⟩
    · have := H j (Finset.mem_univ j); simp only [hj, ↓reduceIte] at this; linarith
    · split_ifs with hj
      · linarith [H j hj]
      · linarith [hz.1]
  have hr : z ≤ (y i + rightNb y i) / 2 ↔ ∀ j, y i < y j → z ≤ (y i + y j) / 2 := by
    rw [show z ≤ (y i + rightNb y i) / 2 ↔ 2 * z - y i ≤ rightNb y i by
      constructor <;> intro h <;> linarith, rightNb, Finset.le_inf'_iff]
    refine ⟨fun H j hj => ?_, fun H j _ => ?_⟩
    · have := H j (Finset.mem_univ j); simp only [hj, ↓reduceIte] at this; linarith
    · split_ifs with hj
      · linarith [H j hj]
      · linarith [hz.2]
  rw [hl, hr]
  constructor
  · intro H
    refine ⟨fun j hj => (nearer_iff_of_lt hj).1 (H j), fun j hj => ?_⟩
    have := (nearer_iff_of_lt (z := -z) (show -y j < -y i by linarith)).1
    rw [show |-z - -y i| = |z - y i| by rw [← abs_neg]; ring_nf,
      show |-z - -y j| = |z - y j| by rw [← abs_neg]; ring_nf] at this
    linarith [this (H j)]
  · rintro ⟨H1, H2⟩ j
    rcases lt_trichotomy (y j) (y i) with hj | hj | hj
    · exact (nearer_iff_of_lt hj).2 (H1 j hj)
    · rw [hj]
    · have := (nearer_iff_of_lt (z := -z) (show -y j < -y i by linarith)).2
        (by linarith [H2 j hj])
      rwa [show |-z - -y i| = |z - y i| by rw [← abs_neg]; ring_nf,
        show |-z - -y j| = |z - y j| by rw [← abs_neg]; ring_nf] at this

theorem hot_sup'_univ_eq {f : ι → ℝ} {a : ℝ} (h1 : ∀ j, f j ≤ a) (h2 : ∃ j, f j = a) :
    Finset.univ.sup' Finset.univ_nonempty f = a := by
  obtain ⟨j, hj⟩ := h2
  exact le_antisymm (Finset.sup'_le _ _ fun k _ => h1 k)
    (hj ▸ Finset.le_sup' f (Finset.mem_univ j))

theorem hot_inf'_univ_eq {f : ι → ℝ} {a : ℝ} (h1 : ∀ j, a ≤ f j) (h2 : ∃ j, f j = a) :
    Finset.univ.inf' Finset.univ_nonempty f = a := by
  obtain ⟨j, hj⟩ := h2
  exact le_antisymm (hj ▸ Finset.inf'_le f (Finset.mem_univ j))
    (Finset.le_inf' _ _ fun k _ => h1 k)

variable [DecidableEq ι]

omit [DecidableEq ι] in
/-- A firm alone strictly left of all others, whose nearest neighbour is at `y_k`, has market
share `(y_i + y_k)/2`. -/
theorem hotShare_leftmost (y : ι → ℝ) (hy : ∀ j, y j ≤ 1) (i k : ι) (hki : k ≠ i)
    (hleft : ∀ j, j ≠ i → y i < y j) (hk : ∀ j, j ≠ i → y k ≤ y j) :
    hotShare y i = (y i + y k) / 2 := by
  have hl : leftNb y i = -y i := hot_sup'_univ_eq (fun j => by
      by_cases hj : j = i
      · subst hj; simp
      · simp [not_lt.2 (hleft j hj).le]) ⟨i, by simp⟩
  have hr : rightNb y i = y k := hot_inf'_univ_eq (fun j => by
      by_cases hj : j = i
      · subst hj; simp only [lt_self_iff_false, ↓reduceIte]; linarith [hy k, hleft k hki]
      · simp only [hleft j hj, ↓reduceIte]; exact hk j hj) ⟨k, by simp [hleft k hki]⟩
  have hc : coLocated y i = 1 := by
    rw [coLocated, Finset.card_eq_one]
    refine ⟨i, Finset.ext fun j => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => by_contra fun hj => (hleft j hj).ne' h, fun h => h ▸ rfl⟩
  rw [hotShare, hl, hr, hc]
  push_cast
  ring

omit [DecidableEq ι] in
/-- A firm alone strictly right of all others, whose nearest neighbour is at `y_k`, has market
share `1 − (y_i + y_k)/2`. -/
theorem hotShare_rightmost (y : ι → ℝ) (hy : ∀ j, 0 ≤ y j) (i k : ι) (hki : k ≠ i)
    (hright : ∀ j, j ≠ i → y j < y i) (hk : ∀ j, j ≠ i → y j ≤ y k) :
    hotShare y i = 1 - (y i + y k) / 2 := by
  have hl : leftNb y i = y k := hot_sup'_univ_eq (fun j => by
      by_cases hj : j = i
      · subst hj; simp only [lt_self_iff_false, ↓reduceIte]; linarith [hy k, hright k hki]
      · simp only [hright j hj, ↓reduceIte]; exact hk j hj) ⟨k, by simp [hright k hki]⟩
  have hr : rightNb y i = 2 - y i := hot_inf'_univ_eq (fun j => by
      by_cases hj : j = i
      · subst hj; simp
      · simp [not_lt.2 (hright j hj).le]) ⟨i, by simp⟩
  have hc : coLocated y i = 1 := by
    rw [coLocated, Finset.card_eq_one]
    refine ⟨i, Finset.ext fun j => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => by_contra fun hj => (hright j hj).ne h, fun h => h ▸ rfl⟩
  rw [hotShare, hl, hr, hc]
  push_cast
  ring

omit [DecidableEq ι] in
/-- When all firms are at the same location, each gets `1/n` of the market. -/
theorem hotShare_cluster (c : ℝ) (i : ι) :
    hotShare (fun _ => c) i = 1 / Fintype.card ι := by
  have hl : leftNb (fun _ : ι => c) i = -c := hot_sup'_univ_eq (fun j => by simp) ⟨i, by simp⟩
  have hr : rightNb (fun _ : ι => c) i = 2 - c := hot_inf'_univ_eq (fun j => by simp) ⟨i, by simp⟩
  have hc : coLocated (fun _ : ι => c) i = Fintype.card ι := by
    simp [coLocated, Finset.card_univ]
  rw [hotShare, hl, hr, hc]
  ring

/-- The location game of Exercise 11.5: `n` firms choose locations in `[0, 1]`; payoffs are
market shares. -/
noncomputable def hotGame (n : ℕ) [NeZero n] :
    NormalForm (Fin n) (fun _ => Set.Icc (0 : ℝ) 1) where
  payoff i x := hotShare (fun j => (x j : ℝ)) i

theorem hot_coe_update_icc {n : ℕ} (x : Fin n → Set.Icc (0 : ℝ) 1) (i : Fin n)
    (t : Set.Icc (0 : ℝ) 1) :
    (fun j => ((update x i t j : Set.Icc (0 : ℝ) 1) : ℝ)) = update (fun j => (x j : ℝ)) i t := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [update_of_ne hj]

/-- A firm alone strictly left of all others gains by moving halfway towards its nearest
neighbour ("moving toward one's rival increases one's market share", Answer 11.5). -/
theorem hot_leftmost_deviation (y : ι → ℝ) (hy : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1) (i : ι)
    (hne : ∃ j, j ≠ i) (hleft : ∀ j, j ≠ i → y i < y j) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, hotShare y i < hotShare (update y i t) i := by
  obtain ⟨k, hk, hkmin⟩ := Finset.exists_min_image (Finset.univ.erase i) y
    (by obtain ⟨j, hj⟩ := hne; exact ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩⟩)
  have hki : k ≠ i := Finset.ne_of_mem_erase hk
  have hkm : ∀ j, j ≠ i → y k ≤ y j := fun j hj =>
    hkmin j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
  have hik := hleft k hki
  refine ⟨(y i + y k) / 2, ⟨by linarith [(hy i).1, (hy k).1], by linarith [(hy i).2, (hy k).2]⟩,
    ?_⟩
  rw [hotShare_leftmost y (fun j => (hy j).2) i k hki hleft hkm,
    hotShare_leftmost (update y i ((y i + y k) / 2)) (fun j => ?_) i k hki (fun j hj => ?_)
      (fun j hj => ?_)]
  · rw [update_self, update_of_ne hki]; linarith
  · by_cases hj : j = i
    · subst hj; rw [update_self]; linarith [(hy k).2]
    · rw [update_of_ne hj]; exact (hy j).2
  · rw [update_self, update_of_ne hj]; linarith [hkm j hj]
  · rw [update_of_ne hj, update_of_ne hki]; exact hkm j hj

/-- A firm alone strictly right of all others gains by moving halfway towards its nearest
neighbour. -/
theorem hot_rightmost_deviation (y : ι → ℝ) (hy : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1) (i : ι)
    (hne : ∃ j, j ≠ i) (hright : ∀ j, j ≠ i → y j < y i) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, hotShare y i < hotShare (update y i t) i := by
  obtain ⟨k, hk, hkmax⟩ := Finset.exists_max_image (Finset.univ.erase i) y
    (by obtain ⟨j, hj⟩ := hne; exact ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩⟩)
  have hki : k ≠ i := Finset.ne_of_mem_erase hk
  have hkm : ∀ j, j ≠ i → y j ≤ y k := fun j hj =>
    hkmax j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
  have hik := hright k hki
  refine ⟨(y i + y k) / 2, ⟨by linarith [(hy i).1, (hy k).1], by linarith [(hy i).2, (hy k).2]⟩,
    ?_⟩
  rw [hotShare_rightmost y (fun j => (hy j).1) i k hki hright hkm,
    hotShare_rightmost (update y i ((y i + y k) / 2)) (fun j => ?_) i k hki (fun j hj => ?_)
      (fun j hj => ?_)]
  · rw [update_self, update_of_ne hki]; linarith
  · by_cases hj : j = i
    · subst hj; rw [update_self]; linarith [(hy k).1]
    · rw [update_of_ne hj]; exact (hy j).1
  · rw [update_self, update_of_ne hj]; linarith [hkm j hj]
  · rw [update_of_ne hj, update_of_ne hki]; exact hkm j hj

/-- A firm leaving a common location `c` for `t > c` gets `1 − (t + c)/2`; for `t < c` it gets
`(t + c)/2`. -/
theorem hot_leave_cluster (c t : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (i : ι) (hne : ∃ j, j ≠ i) :
    (c < t → hotShare (update (fun _ => c) i t) i = 1 - (t + c) / 2) ∧
      (t < c → hotShare (update (fun _ => c) i t) i = (t + c) / 2) := by
  obtain ⟨k, hk⟩ := hne
  refine ⟨fun hct => ?_, fun htc => ?_⟩
  · rw [hotShare_rightmost _ (fun j => ?_) i k hk (fun j hj => ?_) (fun j hj => ?_)]
    · rw [update_self, update_of_ne hk]
    · by_cases hj : j = i
      · subst hj; rw [update_self]; exact ht.1
      · rw [update_of_ne hj]; exact hc.1
    · rw [update_self, update_of_ne hj]; exact hct
    · rw [update_of_ne hj, update_of_ne hk]
  · rw [hotShare_leftmost _ (fun j => ?_) i k hk (fun j hj => ?_) (fun j hj => ?_)]
    · rw [update_self, update_of_ne hk]
    · by_cases hj : j = i
      · subst hj; rw [update_self]; exact ht.2
      · rw [update_of_ne hj]; exact hc.2
    · rw [update_self, update_of_ne hj]; exact htc
    · rw [update_of_ne hj, update_of_ne hk]

/-- The market share of firm `i` in a two-firm configuration (other firm `o`), in closed form:
`(y_i + y_o)/2` left of the rival, `1 − (y_i + y_o)/2` right of it, `1/2` at the same place. -/
theorem hot_two_share (y : Fin 2 → ℝ) (hy : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1) (i o : Fin 2)
    (hoi : o ≠ i) :
    hotShare y i = if y i < y o then (y i + y o) / 2 else if y o < y i then
      1 - (y i + y o) / 2 else 1 / 2 := by
  have hother : ∀ j, j ≠ i → j = o := by
    intro j hj; fin_cases i <;> fin_cases o <;> fin_cases j <;> simp_all
  split_ifs with h1 h2
  · exact hotShare_leftmost y (fun j => (hy j).2) i o hoi
      (fun j hj => hother j hj ▸ h1) (fun j hj => (hother j hj).symm ▸ le_rfl)
  · exact hotShare_rightmost y (fun j => (hy j).1) i o hoi
      (fun j hj => hother j hj ▸ h2) (fun j hj => (hother j hj) ▸ le_rfl)
  · have heq : y = fun _ => y i := by
      funext j
      by_cases hj : j = i
      · rw [hj]
      · rw [hother j hj]; linarith [not_lt.1 h1, not_lt.1 h2]
    rw [heq, hotShare_cluster]
    norm_num

/-- **Exercise 11.5 (i)** (Tirole, p. 428; Answer, p. 454). With two firms there is a unique
pure-strategy Nash equilibrium: both firms locate in the middle of the segment. -/
theorem exercise_11_5_i (x : Fin 2 → Set.Icc (0 : ℝ) 1) :
    IsNashEquilibrium (hotGame 2) x ↔ (x 0 : ℝ) = 1 / 2 ∧ (x 1 : ℝ) = 1 / 2 := by
  have hy : ∀ (z : Fin 2 → Set.Icc (0 : ℝ) 1) j, (fun j => (z j : ℝ)) j ∈ Set.Icc (0 : ℝ) 1 :=
    fun z j => (z j).2
  -- payoff of firm `i` when it moves to `t`, the other firm `o` staying at `x o`
  have hdev : ∀ (i o : Fin 2), o ≠ i → ∀ t : Set.Icc (0 : ℝ) 1,
      (hotGame 2).payoff i (update x i t) =
        if (t : ℝ) < x o then ((t : ℝ) + x o) / 2 else if (x o : ℝ) < t then
          1 - ((t : ℝ) + x o) / 2 else 1 / 2 := by
    intro i o hoi t
    change hotShare (fun j => ((update x i t j : Set.Icc (0 : ℝ) 1) : ℝ)) i = _
    rw [hot_two_share _ (hy _) i o hoi, update_self, update_of_ne hoi]
  have hpay : ∀ (i o : Fin 2), o ≠ i → (hotGame 2).payoff i x =
      if (x i : ℝ) < x o then ((x i : ℝ) + x o) / 2 else if (x o : ℝ) < x i then
        1 - ((x i : ℝ) + x o) / 2 else 1 / 2 := by
    intro i o hoi
    have := hdev i o hoi (x i)
    rwa [update_eq_self] at this
  constructor
  · intro h
    -- the firms are not at different places
    have hsame : (x 0 : ℝ) = x 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := h 0 ⟨((x 0 : ℝ) + x 1) / 2, by constructor <;> linarith [(x 0).2.1, (x 1).2.2,
          (x 0).2.2, (x 1).2.1]⟩
        rw [hdev 0 1 (by decide), hpay 0 1 (by decide)] at this
        simp only [show ((x 0 : ℝ) + x 1) / 2 < x 1 by linarith, hlt, ↓reduceIte] at this
        linarith
      · have := h 1 ⟨((x 0 : ℝ) + x 1) / 2, by constructor <;> linarith [(x 0).2.1, (x 1).2.2,
          (x 0).2.2, (x 1).2.1]⟩
        rw [hdev 1 0 (by decide), hpay 1 0 (by decide)] at this
        simp only [show ((x 0 : ℝ) + x 1) / 2 < x 0 by linarith, hlt, ↓reduceIte] at this
        linarith
    have hhalf : (x 0 : ℝ) = 1 / 2 := by
      have hp := hpay 0 1 (by decide)
      simp only [hsame, lt_self_iff_false, ↓reduceIte] at hp
      have := h 0 ⟨1 / 2, by norm_num, by norm_num⟩
      rw [hdev 0 1 (by decide), hp] at this
      rcases lt_trichotomy (x 1 : ℝ) (1 / 2) with hl | hl | hl
      · simp only [show ¬ ((1 / 2 : ℝ) < x 1) by linarith, hl, ↓reduceIte] at this
        linarith
      · rw [hsame, hl]
      · simp only [hl, ↓reduceIte] at this
        linarith
    exact ⟨hhalf, hsame ▸ hhalf⟩
  · rintro ⟨h0, h1⟩ i t
    have hoi : (1 - i) ≠ i := by fin_cases i <;> decide
    rw [hdev i (1 - i) hoi, hpay i (1 - i) hoi]
    have hxi : (x i : ℝ) = 1 / 2 := by fin_cases i; exacts [h0, h1]
    have hxo : (x (1 - i) : ℝ) = 1 / 2 := by fin_cases i; exacts [h1, h0]
    rw [hxi, hxo]
    simp only [lt_self_iff_false, ↓reduceIte]
    split_ifs with ha hb <;> linarith

/-- Among three firms, any two distinct ones leave a third. -/
theorem hot_fin3_third :
    ∀ a b : Fin 3, a ≠ b → ∃ l, l ≠ a ∧ l ≠ b ∧ ∀ m, m = a ∨ m = b ∨ m = l := by
  decide

/-- **Exercise 11.5 (ii)** (Tirole, p. 428; Answer, p. 454). With three firms there is no
pure-strategy Nash equilibrium. -/
theorem exercise_11_5_ii (x : Fin 3 → Set.Icc (0 : ℝ) 1) : ¬ IsNashEquilibrium (hotGame 3) x := by
  intro h
  set y : Fin 3 → ℝ := fun j => (x j : ℝ) with hydef
  have hy : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1 := fun j => (x j).2
  -- a profitable deviation of firm `i` contradicts equilibrium
  have hno : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, hotShare y i < hotShare (update y i t) i → False := by
    intro i t ht hlt
    have := h i ⟨t, ht⟩
    change hotShare (fun j => ((update x i ⟨t, ht⟩ j : Set.Icc (0 : ℝ) 1) : ℝ)) i ≤
      hotShare y i at this
    rw [hot_coe_update_icc] at this
    exact absurd hlt (not_lt.2 this)
  have hne : ∀ i : Fin 3, ∃ j, j ≠ i := fun i => ⟨i + 1, by fin_cases i <;> decide⟩
  by_cases hall : ∀ j, y j = y 0
  · -- all firms together at `c`: each has `1/3`; moving away yields at least `3/8`
    set c := y 0
    have hyc : y = fun _ => c := funext hall
    have hc := hy 0
    have h13 : hotShare y 0 = 1 / 3 := by rw [hyc, hotShare_cluster]; norm_num
    rcases le_or_gt c (1 / 2) with hc2 | hc2
    · have ht : (c + 1) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hc.1], by linarith [hc.2]⟩
      refine hno 0 _ ht ?_
      rw [h13, hyc, (hot_leave_cluster c _ hc ht 0 (hne 0)).1 (by linarith [hc.2])]
      linarith
    · have ht : c / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hc.2]⟩
      refine hno 0 _ ht ?_
      rw [h13, hyc, (hot_leave_cluster c _ hc ht 0 (hne 0)).2 (by linarith)]
      linarith
  · obtain ⟨i0, -, hmin⟩ := Finset.exists_min_image Finset.univ y Finset.univ_nonempty
    have hmin' : ∀ j, y i0 ≤ y j := fun j => hmin j (Finset.mem_univ j)
    by_cases halone : ∀ j, j ≠ i0 → y i0 < y j
    · obtain ⟨t, ht, hlt⟩ := hot_leftmost_deviation y hy i0 (hne i0) halone
      exact hno i0 t ht hlt
    · obtain ⟨j, hj, hjv⟩ : ∃ j, j ≠ i0 ∧ y j = y i0 := by
        obtain ⟨j, hj⟩ := not_forall.1 halone
        obtain ⟨hji, hle⟩ := not_imp.1 hj
        exact ⟨j, hji, le_antisymm (not_lt.1 hle) (hmin' j)⟩
      obtain ⟨l, hl0, hlj, hcover⟩ := hot_fin3_third i0 j (Ne.symm hj)
      have hlgt : y i0 < y l := by
        by_contra hc
        have hl : y l = y i0 := le_antisymm (not_lt.1 hc) (hmin' l)
        have hallv : ∀ m, y m = y i0 := by
          intro m
          rcases hcover m with rfl | rfl | rfl
          · rfl
          · exact hjv
          · exact hl
        exact hall fun m => (hallv m).trans (hallv 0).symm
      have hright : ∀ m, m ≠ l → y m < y l := by
        intro m hm
        rcases hcover m with rfl | rfl | rfl
        · exact hlgt
        · rw [hjv]; exact hlgt
        · exact absurd rfl hm
      obtain ⟨t, ht, hlt⟩ := hot_rightmost_deviation y hy l (hne l) hright
      exact hno l t ht hlt

end TIO.GameTheoryManual

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Perfect equilibrium: subgames, backward induction, Stackelberg prices, bargaining

Tirole, §11.3 and §11.3.1 (pp. 428-431), Exercises 11.7-11.9 with their Answers (pp. 454-455,
equations (11.24)-(11.29)) and footnote 10. The repeated games of §11.3.2 are in
`PerfectEquilibriumTwo`.

* **Subgames and perfect equilibrium** are MWG's Definitions 9.B.1 and 9.B.2 (`IsSubgameRoot`,
  `IsSPNE`; `definition_subgame`, `definition_perfect_equilibrium`); a perfect equilibrium is a
  Nash equilibrium (`claim_11_3_c`, MWG `isNashB_of_isSPNE`); perfect information is MWG's
  `PerfectInformation`; Kuhn's algorithm is MWG's Propositions 9.B.1-9.B.2 (`kuhn_algorithm`).
* **Game 1** on MWG's tree (`peTree`, the shape of Figure 11.1): the unique perfect equilibrium
  in behaviour strategies is `(R, (ℓ, r))` (`claim_11_3_a`, `game1_pureMoves_isSPNE_iff`); the
  Nash equilibrium `(L, (ℓ, ℓ))` rests on a noncredible threat (`claim_11_3_a_threat`); folded
  valuations (`figure_11_7`); its three subgames and Game 2's one (`claim_11_3_b`); the
  second-period subgames are single-decision problems (`claim_11_3_c_game1`).
* **Weak dominance and perfection**: MWG Exercise 9.D.1 (`claim_11_3_d`), Game 1
  (`claim_11_3_d_game1`), the modified Game 1 (`claim_11_3_e`); the agent-normal-form claim is
  false (`claim_11_3_f`).
* **Example 1** (Stackelberg prices in the differentiated Bertrand model): firm 2's reaction
  (`claim_11_3_g`), the leader's price (`claim_11_3_h`), the unique perfect equilibrium
  (`example_11_3_1`), sequential prices are higher iff `d > 0` and `(b − d)c < 1`
  (`claim_11_3_i`).
* **Example 2** (Rubinstein bargaining) as an instance of MWG's `BargainingGame` (`tirBargain`):
  finite horizon (`claim_11_3_j`, `exercise_11_7`), stationary valuations and strategies
  (`claim_11_3_k`, `claim_11_3_l`, `claim_11_3_m`), limit and uniqueness (`claim_11_3_n`,
  `exercise_11_8`, MWG Examples 9.AA.1-9.AA.2), the Shaked-Sutton bounds of the Answer
  (`eq_11_24`-`eq_11_29`, `answer_11_8`).
* **Exercise 11.9** (inspection game): the unique perfect equilibrium when predation is observed
  (`exercise_11_9_i`); without observation the tree has no proper subgame
  (`exercise_11_9_ii_tree`), no pure equilibrium, and the unique mixed equilibrium is
  `x = c/s`, `y = g/p` (`exercise_11_9_ii`); a higher penalty lowers `y` only
  (`exercise_11_9_ii_penalty`).

Departures (see the corrections file): the weak-dominance/perfection link is proved in MWG's
precise form (generic payoffs, backward-induction order) plus Game 1; the agent normal form of
Game 1 is built directly (not bridged to MWG's `agentNF`) and refutes the printed claim;
"prices are higher" needs `d > 0` and a positive Bertrand margin; Tirole's date-`t` discount
`δ^t` differs from MWG's `δ^(t−1)` by the factor `δ`; the Stackelberg perfect equilibrium is
stated directly (continuum of prices), not on an MWG tree.
-/

namespace TIO.GameTheoryManual

open MWG.SimultaneousMoveGames MWG.NoncooperativeGames MWG.NoncooperativeGames.ExtensiveForm
  MWG.DynamicGames Function

/-! ### Two-stage trees of perfect information (Figures 11.1 and 11.7) -/

/-- A two-stage tree with the shape of Figures 11.1 and 11.7: player 1 (`0`) chooses `L = 0` or
`R = 1`, then player 2 (`1`), who has observed the choice, chooses `0` or `1`; the terminal node
`[b, a]` (player 2's action first) has payoffs `P i [b, a]`. It is MWG's tree `matchingPenniesB`
(Figure 7.C.1) with payoffs `P`; information set `0` is the root, `1` follows `L`, `2` follows
`R`. -/
def peTree (P : Fin 2 → List (Fin 2) → ℝ) : ExtensiveForm (Fin 2) (Fin 2) (Fin 3) :=
  { matchingPenniesB with payoff := P }

/-- Game 1 is the tree `peTree` with Tirole's payoffs. -/
theorem game1Tree_eq_peTree : game1Tree = peTree g1TermPay := rfl

/-- Every `peTree` is a game of perfect information. -/
theorem peTree_perfectInformation (P : Fin 2 → List (Fin 2) → ℝ) :
    (peTree P).PerfectInformation :=
  example_7_C_1.1

theorem peTree_decisionNodes (P : Fin 2 → List (Fin 2) → ℝ) :
    (peTree P).decisionNodes = {[], [0], [1]} :=
  (by decide : matchingPenniesB.decisionNodes = {[], [0], [1]})

theorem peTree_player (P : Fin 2 → List (Fin 2) → ℝ) (k : Fin 3) :
    (peTree P).player k = if k = 0 then some 0 else some 1 := rfl

/-- Continuation payoffs in `peTree` (MWG's `cont`) at player 2's nodes and at the root. -/
theorem peTree_cont (P : Fin 2 → List (Fin 2) → ℝ) (f : Fin 3 → Fin 2 → ℝ) (i : Fin 2) :
    cont (peTree P) f [0] i = f 1 0 * P i [0, 0] + f 1 1 * P i [1, 0] ∧
    cont (peTree P) f [1] i = f 2 0 * P i [0, 1] + f 2 1 * P i [1, 1] ∧
    cont (peTree P) f [] i = f 0 0 * (f 1 0 * P i [0, 0] + f 1 1 * P i [1, 0]) +
      f 0 1 * (f 2 0 * P i [0, 1] + f 2 1 * P i [1, 1]) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  simp [cont_unfold, peTree, matchingPenniesB, mpNodes, mpBInfo, Fin.sum_univ_two]

theorem peTree_assemble (P : Fin 2 → List (Fin 2) → ℝ) (F : Fin 2 → Fin 3 → Fin 2 → ℝ) :
    (peTree P).assemble F 0 = F 0 0 ∧ (peTree P).assemble F 1 = F 1 1 ∧
      (peTree P).assemble F 2 = F 1 2 := ⟨rfl, rfl, rfl⟩

theorem peTree_cont_terminal (P : Fin 2 → List (Fin 2) → ℝ) (f : Fin 3 → Fin 2 → ℝ)
    (i a b : Fin 2) :
    cont (peTree P) f [a, b] i = P i [a, b] := by
  fin_cases a <;> fin_cases b <;>
  simp [cont_unfold, peTree, matchingPenniesB, mpNodes]

/-- A mover with two actions whose continuation payoffs are `c₀` and `c₁` and who plays them
with probabilities `p` and `q` cannot gain by a one-shot deviation iff she puts no weight on a
strictly worse action. -/
theorem pe_binary_opt {p q c0 c1 : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p + q = 1) :
    (∀ a : Fin 2, ![c0, c1] a ≤ p * c0 + q * c1) ↔
      ((c0 < c1 → p = 0) ∧ (c1 < c0 → q = 0)) := by
  rw [Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨h0, h1⟩
    have hq' : q = 1 - p := by linarith
    subst hq'
    refine ⟨fun hlt => ?_, fun hlt => ?_⟩
    · have : p * (c1 - c0) ≤ 0 := by linarith
      by_contra hne
      nlinarith [mul_pos (lt_of_le_of_ne hp (Ne.symm hne)) (sub_pos.2 hlt)]
    · have : (1 - p) * (c0 - c1) ≤ 0 := by linarith
      by_contra hne
      nlinarith [mul_pos (lt_of_le_of_ne hq (Ne.symm hne)) (sub_pos.2 hlt)]
  · rintro ⟨h0, h1⟩
    rcases lt_trichotomy c0 c1 with h | h | h
    · have := h0 h
      have hq1 : q = 1 := by linarith
      subst this; subst hq1
      constructor <;> linarith
    · subst h
      have : p * c0 + q * c0 = c0 := by rw [← add_mul, hs, one_mul]
      constructor <;> linarith
    · have := h1 h
      have hp1 : p = 1 := by linarith
      subst this; subst hp1
      constructor <;> linarith

/-- **Backward induction in `peTree`** (MWG `isSPNE_iff_oneShotOptimal`). A behaviour profile
is subgame perfect iff player 2's moves after `L` and after `R` and player 1's move at the root
are one-shot optimal. -/
theorem peTree_isSPNE_iff (P : Fin 2 → List (Fin 2) → ℝ) {F : Fin 2 → Fin 3 → Fin 2 → ℝ}
    (hF : IsBehaviorProfile (peTree P) F) :
    IsSPNE (peTree P) F ↔
      (∀ a : Fin 2, ![P 1 [0, 0], P 1 [1, 0]] a ≤ F 1 1 0 * P 1 [0, 0] + F 1 1 1 * P 1 [1, 0]) ∧
      (∀ a : Fin 2, ![P 1 [0, 1], P 1 [1, 1]] a ≤ F 1 2 0 * P 1 [0, 1] + F 1 2 1 * P 1 [1, 1]) ∧
      ∀ a : Fin 2, ![F 1 1 0 * P 0 [0, 0] + F 1 1 1 * P 0 [1, 0],
          F 1 2 0 * P 0 [0, 1] + F 1 2 1 * P 0 [1, 1]] a ≤
        F 0 0 0 * (F 1 1 0 * P 0 [0, 0] + F 1 1 1 * P 0 [1, 0]) +
          F 0 0 1 * (F 1 2 0 * P 0 [0, 1] + F 1 2 1 * P 0 [1, 1]) := by
  classical
  rw [isSPNE_iff_oneShotOptimal _ (peTree_perfectInformation P) hF]
  have hD : ∀ x, (peTree P).IsDecision x ↔ x = [] ∨ x = [0] ∨ x = [1] := by
    intro x
    rw [← mem_decisionNodes, peTree_decisionNodes]
    simp
  obtain ⟨e0, e1, e2⟩ := peTree_assemble P F
  have i0 : (peTree P).info [] = 0 := rfl
  have i1 : (peTree P).info [0] = 1 := rfl
  have i2 : (peTree P).info [1] = 2 := rfl
  have c0 := peTree_cont P ((peTree P).assemble F)
  have cT := peTree_cont_terminal P ((peTree P).assemble F)
  constructor
  · intro h
    refine ⟨fun a => ?_, fun a => ?_, fun a => ?_⟩
    · have := h [0] ((hD _).2 (by simp)) 1 rfl a (Finset.mem_univ _)
      rw [cT, (c0 1).1, e1] at this
      fin_cases a <;> simpa using this
    · have := h [1] ((hD _).2 (by simp)) 1 rfl a (Finset.mem_univ _)
      rw [cT, (c0 1).2.1, e2] at this
      fin_cases a <;> simpa using this
    · have := h [] ((hD _).2 (by simp)) 0 rfl a (Finset.mem_univ _)
      rw [(c0 0).2.2, e0, e1, e2] at this
      fin_cases a
      · simpa [(c0 0).1, e1] using this
      · simpa [(c0 0).2.1, e2] using this
  · rintro ⟨h1, h2, h0⟩ x hx j hj a _
    rcases (hD x).1 hx with rfl | rfl | rfl
    · obtain rfl : j = 0 := by simpa [peTree_player, i0, i1, i2] using hj.symm
      rw [(c0 0).2.2, e0, e1, e2]
      fin_cases a
      · simpa [(c0 0).1, e1] using h0 0
      · simpa [(c0 0).2.1, e2] using h0 1
    · obtain rfl : j = 1 := by simpa [peTree_player, i0, i1, i2] using hj.symm
      rw [cT, (c0 1).1, e1]
      fin_cases a
      · simpa using h1 0
      · simpa using h1 1
    · obtain rfl : j = 1 := by simpa [peTree_player, i0, i1, i2] using hj.symm
      rw [cT, (c0 1).2.1, e2]
      fin_cases a
      · simpa using h2 0
      · simpa using h2 1

/-- The behaviour strategies of a `peTree` profile are probability vectors at the three
information sets. -/
theorem peTree_beh (P : Fin 2 → List (Fin 2) → ℝ) {F : Fin 2 → Fin 3 → Fin 2 → ℝ}
    (hF : IsBehaviorProfile (peTree P) F) :
    (∀ a, 0 ≤ F 0 0 a) ∧ F 0 0 0 + F 0 0 1 = 1 ∧ (∀ a, 0 ≤ F 1 1 a) ∧
      F 1 1 0 + F 1 1 1 = 1 ∧ (∀ a, 0 ≤ F 1 2 a) ∧ F 1 2 0 + F 1 2 1 = 1 := by
  have h0 := hF 0 0 rfl
  have h1 := hF 1 1 rfl
  have h2 := hF 1 2 rfl
  have e : ∀ k, (peTree P).avail k = Finset.univ := fun _ => rfl
  rw [e, Fin.sum_univ_two] at h0 h1 h2
  exact ⟨h0.1, h0.2.2, h1.1, h1.2.2, h2.1, h2.2.2⟩

/-! ### Game 1: the noncredible threat and the perfect equilibrium (pp. 428-429) -/

/-- **Claim** (Tirole, §11.3, p. 429; Figure 11.7). Game 1 has a unique (subgame) perfect
equilibrium, in behaviour strategies: player 2 plays `ℓ` after `L` (`0 > −1`) and `r` after `R`
(`1 > 0`), and player 1, anticipating this, plays `R` (`3 > 2`). In Tirole's notation this is
`{a₁², a₂³}`. -/
theorem claim_11_3_a {F : Fin 2 → Fin 3 → Fin 2 → ℝ} (hF : IsBehaviorProfile game1Tree F) :
    IsSPNE game1Tree F ↔ (F 1 1 0 = 1 ∧ F 1 1 1 = 0) ∧ (F 1 2 0 = 0 ∧ F 1 2 1 = 1) ∧
      (F 0 0 0 = 0 ∧ F 0 0 1 = 1) := by
  rw [game1Tree_eq_peTree] at hF ⊢
  obtain ⟨n0, s0, n1, s1, n2, s2⟩ := peTree_beh _ hF
  rw [peTree_isSPNE_iff _ hF]
  simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, g1TermPay, g1Out]
  norm_num
  constructor
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c1, c2⟩
    have h11 : F 1 1 1 = 0 := le_antisymm (by linarith) (n1 1)
    have h20 : F 1 2 0 = 0 := le_antisymm (by linarith) (n2 0)
    have h11' : F 1 1 0 = 1 := by linarith
    have h21 : F 1 2 1 = 1 := by linarith
    rw [h11, h20, h11', h21] at c1 c2
    have h00 : F 0 0 0 = 0 := le_antisymm (by linarith) (n0 0)
    exact ⟨⟨h11', h11⟩, ⟨h20, h21⟩, h00, by linarith⟩
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c1, c2⟩
    rw [a1, a2, b1, b2, c1, c2]
    norm_num

/-- The pure behaviour profile of Game 1 in which player 1 plays `c 0` and player 2 plays `c 1`
after `L` and `c 2` after `R`. -/
theorem game1_pureMoves_isSPNE_iff (c : Fin 3 → Fin 2) :
    IsSPNE game1Tree (pureMoves c) ↔ c = ![1, 0, 1] := by
  rw [claim_11_3_a (isBehaviorProfile_pureMoves fun _ => Finset.mem_univ _)]
  constructor
  · rintro ⟨⟨a1, -⟩, ⟨-, b2⟩, -, c2⟩
    have hd : ∀ a b : Fin 2, dirac a b = 1 → a = b := by
      intro a b h
      unfold dirac at h
      split_ifs at h with h'
      · exact h'.symm
      · norm_num at h
    funext k
    fin_cases k
    · simpa using hd _ _ c2
    · simpa using hd _ _ a1
    · simpa using hd _ _ b2
  · rintro rfl
    simp [pureMoves, dirac]

/-- **Claim** (Tirole, §11.3, p. 429). The Nash equilibrium `{a₁¹, a₂¹} = (L, (ℓ, ℓ))` of Game 1
rests on a noncredible threat: it is a Nash equilibrium of the extensive form (in behaviour
strategies), but not a perfect equilibrium; after `R` player 2 obtains `1` from `r` and only
`0` from the threatened `ℓ`. -/
theorem claim_11_3_a_threat :
    IsNashB game1Tree (pureMoves ![0, 0, 0]) ∧ ¬ IsSPNE game1Tree (pureMoves ![0, 0, 0]) ∧
      g1Out 1 1 0 < g1Out 1 1 1 := by
  have hB : IsBehaviorProfile game1Tree (pureMoves (I := Fin 2) ![(0 : Fin 2), 0, 0]) :=
    isBehaviorProfile_pureMoves fun _ => Finset.mem_univ _
  refine ⟨⟨hB, fun i g hg => ?_⟩, fun h => ?_, by norm_num [g1Out]⟩
  · rw [game1Tree_eq_peTree] at hg ⊢
    have c := fun F => (peTree_cont g1TermPay ((peTree g1TermPay).assemble F) i).2.2
    rw [c, c]
    obtain ⟨e0, e1, e2⟩ := peTree_assemble g1TermPay (update (pureMoves ![0, 0, 0]) i g)
    obtain ⟨f0, f1, f2⟩ := peTree_assemble g1TermPay (pureMoves (I := Fin 2) ![(0 : Fin 2), 0, 0])
    rw [e0, e1, e2, f0, f1, f2]
    fin_cases i
    · have hg0 := hg 0 rfl
      have e : (peTree g1TermPay).avail 0 = Finset.univ := rfl
      rw [e, Fin.sum_univ_two] at hg0
      simp [pureMoves, dirac, g1TermPay, g1Out]
      linarith [hg0.1 0, hg0.1 1]
    · have hg1 := hg 1 rfl
      simpa [pureMoves, dirac, g1TermPay, g1Out] using hg1.1 1
  · have := ((claim_11_3_a hB).1 h).2.1.2
    simp [pureMoves, dirac] at this

/-- **Figure 11.7** (Tirole, p. 429). Folding back the tree: with player 2's optimal reactions
(`ℓ` after `L`, `r` after `R`) substituted, the valuations after `L` are `(2, 0)` and after `R`
are `(3, 1)`; player 1 then faces a single-decision problem and chooses `R`, and the perfect
equilibrium payoffs are `(3, 1)`. -/
theorem figure_11_7 :
    (cont game1Tree (game1Tree.assemble (pureMoves ![1, 0, 1])) [0] 0 = 2 ∧
      cont game1Tree (game1Tree.assemble (pureMoves ![1, 0, 1])) [0] 1 = 0) ∧
    (cont game1Tree (game1Tree.assemble (pureMoves ![1, 0, 1])) [1] 0 = 3 ∧
      cont game1Tree (game1Tree.assemble (pureMoves ![1, 0, 1])) [1] 1 = 1) ∧
    (cont game1Tree (game1Tree.assemble (pureMoves ![1, 0, 1])) [] 0 = 3 ∧
      cont game1Tree (game1Tree.assemble (pureMoves ![1, 0, 1])) [] 1 = 1) := by
  rw [game1Tree_eq_peTree]
  obtain ⟨e0, e1, e2⟩ := peTree_assemble g1TermPay (pureMoves (I := Fin 2) ![(1 : Fin 2), 0, 1])
  simp only [(peTree_cont _ _ _).1, (peTree_cont _ _ _).2.1, (peTree_cont _ _ _).2.2, e0, e1, e2]
  norm_num [pureMoves, dirac, g1TermPay, g1Out]

/-- **Kuhn's algorithm** (Tirole, p. 429; Kuhn 1953): backward induction. In a finite game of
perfect information there is a pure-strategy profile derived by backward induction; every such
profile is a perfect equilibrium; with no moves of nature and no ties at terminal nodes it is
unique. MWG's Zermelo theorem (Proposition 9.B.1) and Proposition 9.B.2. -/
theorem kuhn_algorithm {I A H : Type*} [DecidableEq A] [Fintype A] [DecidableEq I]
    (G : ExtensiveForm I A H) (hPI : G.PerfectInformation) :
    (∃ s : (i : I) → G.PureStrategy i, IsBackwardInduction G s) ∧
    (∀ s, IsBackwardInduction G s → IsSPNE G (pureB G s)) ∧
    ((∀ k, G.player k ≠ none) →
      (∀ i, ∀ z ∈ G.terminals, ∀ z' ∈ G.terminals, G.payoff i z = G.payoff i z' → z = z') →
      ∀ F F', IsSPNE G F → IsSPNE G F' → ∀ k, G.assemble F k = G.assemble F' k) := by
  classical
  exact ⟨(proposition_9_B_1 G hPI).1, fun s hs => isSPNE_of_oneShotOptimal G
    (isBehaviorProfile_pureB G s) hs, (proposition_9_B_2 G hPI).2⟩

/-- **Definition** (Tirole, §11.3, p. 429): a (proper) subgame begins at a node whose
information set contains only that node, is closed under succession, and breaks no
information set. This is MWG's Definition 9.B.1 (`IsSubgameRoot`, a subgame being identified
with its initial node). In particular, without absent-mindedness, the game itself is one of its
subgames. -/
theorem definition_subgame {I A H : Type*} (G : ExtensiveForm I A H)
    (hNA : G.NoAbsentMindedness) (h : G.IsDecision []) :
    (∀ x, IsSubgameRoot G x ↔ G.IsDecision x ∧
      (∀ y, G.IsDecision y → G.info y = G.info x → y = x) ∧
      ∀ y, G.IsDecision y → x <:+ y → ∀ y', G.IsDecision y' → G.info y' = G.info y →
        x <:+ y') ∧ IsSubgameRoot G [] :=
  ⟨fun _ => Iff.rfl, isSubgameRoot_nil G hNA h⟩

/-- **Claim** (Tirole, §11.3, p. 429). Game 1 has three subgames: itself and the two subgames
starting after player 1 has moved. Game 2 has only one subgame, itself, because player 2's two
nodes lie in one information set (requirement 1). -/
theorem claim_11_3_b :
    (∀ x, IsSubgameRoot game1Tree x ↔ x = [] ∨ x = [0] ∨ x = [1]) ∧
      ∀ x, IsSubgameRoot game2Tree x ↔ x = [] := by
  have hd1 : ∀ x, game1Tree.IsDecision x ↔ x = [] ∨ x = [0] ∨ x = [1] := by
    intro x
    rw [← mem_decisionNodes, game1Tree_eq_peTree, peTree_decisionNodes]
    simp
  have hdn : game2Tree.decisionNodes = {[], [0], [1]} := by decide
  have hd2 : ∀ x, game2Tree.IsDecision x ↔ x = [] ∨ x = [0] ∨ x = [1] := by
    intro x
    rw [← mem_decisionNodes, hdn]
    simp
  obtain ⟨h1, -, -, hR2, h20, -⟩ := claim_11_1_information_sets
  refine ⟨fun x => ⟨fun h => (hd1 x).1 h.1, fun h =>
    isSubgameRoot_of_perfectInformation _ h1 ((hd1 x).2 h)⟩, fun x => ⟨fun h => ?_, ?_⟩⟩
  · rcases (hd2 x).1 h.1 with rfl | rfl | rfl
    · rfl
    · exact absurd (h.2.1 [1] ((hd2 _).2 (by simp)) h20.symm) (by decide)
    · exact absurd (h.2.1 [0] ((hd2 _).2 (by simp)) h20) (by decide)
  · rintro rfl
    exact isSubgameRoot_nil _ hR2.1 ((hd2 _).2 (by simp))

/-- **Definition** (Tirole, §11.3, p. 429; Selten 1965). A (subgame) perfect equilibrium:
strategies whose restrictions to every subgame form a Nash equilibrium of the subgame. This is
MWG's Definition 9.B.2 (`IsSPNE`, `InducesNashAt`). -/
theorem definition_perfect_equilibrium {I A H : Type*} [DecidableEq A] [Fintype A]
    [DecidableEq I] (G : ExtensiveForm I A H) (F : I → H → A → ℝ) :
    IsSPNE G F ↔ IsBehaviorProfile G F ∧ ∀ x, IsSubgameRoot G x → InducesNashAt G F x :=
  Iff.rfl

/-- **Claim** (Tirole, §11.3, p. 429). A perfect equilibrium is a Nash equilibrium (take the
subgame constituted by the game itself): MWG's `isNashB_of_isSPNE`; for a pure profile it is a
Nash equilibrium of the normal form. -/
theorem claim_11_3_c {I A H : Type*} [DecidableEq A] [Fintype A] [DecidableEq I]
    (G : ExtensiveForm I A H) (hNA : G.NoAbsentMindedness) {F : I → H → A → ℝ}
    (h : IsSPNE G F) : IsNashB G F ∧
      ∀ s : (i : I) → G.PureStrategy i, F = pureB G s → IsNashEquilibrium G.toNormalForm s := by
  refine ⟨isNashB_of_isSPNE G hNA h, fun s hs => ?_⟩
  subst hs
  exact (isNashB_of_isSPNE G hNA h).isNashEquilibrium_pure

/-- **Claim** (Tirole, §11.3, p. 429). In Game 1 the two second-period subgames are
single-decision-maker problems: a Nash equilibrium there means that player 2 chooses his best
action. For a behaviour profile, inducing a Nash equilibrium in the subgame after `L` (resp.
`R`) means putting probability one on `ℓ` (resp. `r`). -/
theorem claim_11_3_c_game1 {F : Fin 2 → Fin 3 → Fin 2 → ℝ} (hF : IsBehaviorProfile game1Tree F) :
    (InducesNashAt game1Tree F [0] ↔ F 1 1 0 = 1) ∧
      (InducesNashAt game1Tree F [1] ↔ F 1 2 1 = 1) := by
  rw [game1Tree_eq_peTree] at hF ⊢
  obtain ⟨-, -, n1, s1, n2, s2⟩ := peTree_beh _ hF
  have hc : ∀ (F' : Fin 2 → Fin 3 → Fin 2 → ℝ) i,
      cont (peTree g1TermPay) ((peTree g1TermPay).assemble F') [0] i =
        F' 1 1 0 * g1TermPay i [0, 0] + F' 1 1 1 * g1TermPay i [1, 0] ∧
      cont (peTree g1TermPay) ((peTree g1TermPay).assemble F') [1] i =
        F' 1 2 0 * g1TermPay i [0, 1] + F' 1 2 1 * g1TermPay i [1, 1] := fun F' i =>
    ⟨(peTree_cont _ _ i).1, (peTree_cont _ _ i).2.1⟩
  have hB : ∀ a : Fin 2, (peTree g1TermPay).IsBehaviorStrategy 1 (fun _ => dirac a) :=
    fun a => (isBehaviorProfile_pureMoves (G := peTree g1TermPay) (I := Fin 2)
      (c := fun _ => a) fun _ => Finset.mem_univ _) 1
  constructor
  · constructor
    · intro h
      have := h 1 _ (hB 0)
      rw [(hc _ _).1, (hc _ _).1] at this
      simp [dirac, g1TermPay, g1Out] at this
      linarith [n1 1]
    · intro h i g hg
      rw [(hc _ _).1, (hc _ _).1]
      have h11 : F 1 1 1 = 0 := by linarith
      fin_cases i
      · simp
      · have hg1 := (hg 1 rfl).1
        simpa [h, h11, g1TermPay, g1Out] using hg1 1
  · constructor
    · intro h
      have := h 1 _ (hB 1)
      rw [(hc _ _).2, (hc _ _).2] at this
      simp [dirac, g1TermPay, g1Out] at this
      linarith [n2 0]
    · intro h i g hg
      rw [(hc _ _).2, (hc _ _).2]
      have h20 : F 1 2 0 = 0 := by linarith
      fin_cases i
      · simp
      · have hg2 := hg 2 rfl
        have e : (peTree g1TermPay).avail 2 = Finset.univ := rfl
        rw [e, Fin.sum_univ_two] at hg2
        simp [h, h20, g1TermPay, g1Out]
        linarith [hg2.1 0]

/-! ### Games of perfect information (§11.3.1, pp. 429-430) -/

/-- **Definition** (Tirole, §11.3.1, p. 429). A game of perfect information: all information
sets have one node. This is MWG's `PerfectInformation` (Definition 7.C.1); Game 1 is an
example, Game 2 is not. -/
theorem definition_perfect_information {I A H : Type*} (G : ExtensiveForm I A H) :
    (G.PerfectInformation ↔ ∀ x ∈ G.nodes, ∀ x' ∈ G.nodes, (∃ b, b :: x ∈ G.nodes) →
      (∃ b, b :: x' ∈ G.nodes) → G.info x = G.info x' → x = x') ∧
    game1Tree.PerfectInformation ∧ ¬ game2Tree.PerfectInformation :=
  ⟨Iff.rfl, claim_11_1_information_sets.1, claim_11_1_information_sets.2.1⟩

/-- **Claim** (Tirole, §11.3.1, p. 430; Kuhn 1953), in its precise form (MWG, Exercise 9.D.1).
In a finite game of perfect information without moves of nature in which no player has the same
payoff at two terminal nodes, iterated elimination of weakly dominated strategies in the
backward-induction order (last movers first) leaves a perfect equilibrium `s`, and every
surviving profile has the outcome and the payoffs of `s`. -/
theorem claim_11_3_d {I A H : Type*} [DecidableEq A] [Fintype A] [DecidableEq I]
    (G : ExtensiveForm I A H) (hPI : G.PerfectInformation) (hN : ∀ k, G.player k ≠ none)
    (hinj : ∀ i, ∀ z ∈ G.terminals, ∀ z' ∈ G.terminals, G.payoff i z = G.payoff i z' → z = z') :
    ∃ s : (i : I) → G.PureStrategy i, IsSPNE G (pureB G s) ∧
      ∃ T : (i : I) → Set (G.PureStrategy i),
        Relation.ReflTransGen (WDDeletionStep G.toNormalForm) (fullSets G.PureStrategy) T ∧
        (∀ i, s i ∈ T i) ∧ ∀ t : (i : I) → G.PureStrategy i, (∀ i, t i ∈ T i) →
          (∀ w ∈ G.nodes, OnPath G (G.pureProfile t) [] w ↔ OnPath G (G.pureProfile s) [] w) ∧
          ∀ i, G.toNormalForm.payoff i t = G.toNormalForm.payoff i s :=
  exercise_9_D_1 G hPI hN hinj

/-- **Claim** (Tirole, §11.3, p. 429, and §11.3.1, p. 430), for Game 1. Perfection gives the same
answer as the iterated elimination of dominated strategies: the elimination of Section 11.2
(`claim_11_2_b`) ends at `{a₁², a₂³}`, and `a₂³ = (ℓ after L, r after R)` together with `R` is
the perfect equilibrium of the tree. (Game 1 has a tie for player 2, so `claim_11_3_d` does not
apply directly.) -/
theorem claim_11_3_d_game1 :
    Relation.ReflTransGen (WDStep2 g1U₁ g1U₂) (Set.univ, Set.univ) ({1}, {2}) ∧
      IsSPNE game1Tree (pureMoves ![1, g1React 2 0, g1React 2 1]) ∧
      g1React 2 0 = 0 ∧ g1React 2 1 = 1 :=
  ⟨claim_11_2_b.1, (game1_pureMoves_isSPNE_iff _).2 (by funext k; fin_cases k <;> rfl), rfl, rfl⟩

/-- **Claim** (Tirole, §11.3.1, p. 430). Game 1 with the payoff `3` replaced by `2`: payoffs
`(L, ℓ) ↦ (2, 0)`, `(L, r) ↦ (2, −1)`, `(R, ℓ) ↦ (1, 0)`, `(R, r) ↦ (2, 1)`. -/
def g1ModOut (i a b : Fin 2) : ℝ :=
  if i = 0 then ![![2, 2], ![1, 2]] a b else g1Out 1 a b

/-- Terminal payoffs of the modified Game 1. -/
def g1ModTermPay (i : Fin 2) (z : List (Fin 2)) : ℝ :=
  match z with
  | b :: a :: _ => g1ModOut i a b
  | _ => 0

/-- Player 1's normal-form payoffs in the modified Game 1 (strategies as in Figure 11.3). -/
def g1mU₁ (a : Fin 2) (k : Fin 4) : ℝ := g1ModOut 0 a (g1React k a)

/-- Player 2's normal-form payoffs in the modified Game 1. -/
def g1mU₂ (a : Fin 2) (k : Fin 4) : ℝ := g1ModOut 1 a (g1React k a)

/-- The normal form of the modified Game 1: `L : (2,0) (2,−1) (2,0) (2,−1)`,
`R : (1,0) (2,1) (2,1) (1,0)`. -/
theorem g1mU_table :
    g1mU₁ = ![![2, 2, 2, 2], ![1, 2, 2, 1]] ∧ g1mU₂ = ![![0, -1, 0, -1], ![0, 1, 1, 0]] := by
  refine ⟨funext fun a => funext fun k => ?_, funext fun a => funext fun k => ?_⟩ <;>
    fin_cases a <;> fin_cases k <;> rfl

/-- **Claim** (Tirole, §11.3.1, p. 430). In Game 1 with the payoff `3` replaced by `2`, `{R, r}`
is a perfect equilibrium outcome: the pure perfect equilibria are exactly the profiles in which
player 2 plays `ℓ` after `L` and `r` after `R` (player 1 is indifferent, `2 = 2`), so both
`(R, a₂³)` and `(L, a₂³)` are perfect. But `{R, r}` is ruled out by the elimination of weakly
dominated strategies: `R` is weakly dominated by `L` in the normal form (`L` always gives `2`,
`R` gives `1, 2, 2, 1`), and the simultaneous elimination of all weakly dominated strategies
goes from the full normal form to `{L} × {a₂³}` in one round and stops there. -/
theorem claim_11_3_e :
    (∀ c : Fin 3 → Fin 2, IsSPNE (peTree g1ModTermPay) (pureMoves c) ↔ c 1 = 0 ∧ c 2 = 1) ∧
      WeaklyDominates (bimatrix g1mU₁ g1mU₂) 0 (0 : Fin 2) (1 : Fin 2) ∧
      WDStep2 g1mU₁ g1mU₂ (Set.univ, Set.univ) ({0}, {2}) ∧
      WDTerminal2 g1mU₁ g1mU₂ ({0}, {2}) := by
  refine ⟨fun c => ?_, ?_, ?_, wdTerminal2_singleton _ _ _ _⟩
  · rw [peTree_isSPNE_iff _ (isBehaviorProfile_pureMoves fun _ => Finset.mem_univ _)]
    have h2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a => by fin_cases a <;> simp
    rcases h2 (c 0) with e0 | e0 <;> rcases h2 (c 1) with e1 | e1 <;>
      rcases h2 (c 2) with e2 | e2 <;>
      simp [pureMoves, dirac, e0, e1, e2, g1ModTermPay, g1ModOut, g1Out, Fin.forall_fin_two]
  · rw [bimatrix_weaklyDominates_zero_iff, g1mU_table.1]
    refine ⟨fun b => ?_, 0, by norm_num⟩
    fin_cases b <;> norm_num
  · refine ⟨Set.subset_univ _, Set.subset_univ _, fun a _ ha => ⟨0, Set.mem_univ _, ?_⟩,
      fun b _ hb => ⟨2, Set.mem_univ _, ?_⟩⟩
    · have : a = 1 := by
        simp only [Set.mem_singleton_iff] at ha
        fin_cases a <;> simp_all
      subst this
      rw [g1mU_table.1]
      refine ⟨fun b _ => ?_, 0, Set.mem_univ _, by norm_num⟩
      fin_cases b <;> norm_num
    · have : b ≠ 2 := hb
      rw [g1mU_table.2]
      refine ⟨fun a _ => ?_, ?_⟩
      · fin_cases b <;> fin_cases a <;> simp_all
      · fin_cases b
        · exact ⟨1, Set.mem_univ _, by norm_num⟩
        · exact ⟨0, Set.mem_univ _, by norm_num⟩
        · exact absurd rfl this
        · exact ⟨0, Set.mem_univ _, by norm_num⟩

/-- **Agent normal form of Game 1** (Tirole, §11.6.1, p. 445, used on p. 430). Each information
set is a separate player ("agent") with the payoff of the player who moves there: agent `0` is
player 1 at the root, agents `1` and `2` are player 2 after `L` and after `R`. -/
def g1AgentPay (k : Fin 3) (x : Fin 3 → Fin 2) : ℝ :=
  g1Out (if k = 0 then 0 else 1) (x 0) (if x 0 = 0 then x 1 else x 2)

/-- The agent normal form of Game 1 as an MWG normal-form game. -/
def g1AgentNF : NormalForm (Fin 3) (fun _ => Fin 2) := ⟨g1AgentPay⟩

/-- **Correction** (Tirole, §11.3.1, p. 430). "The iterated elimination of strongly dominated
strategies on the agent normal form yields exactly the set of perfect equilibria" is false: in
the agent normal form of Game 1 no strategy of any agent is strictly dominated (an agent whose
information set is not reached gets the same payoff from both actions), so the elimination
removes nothing and every profile survives, including `(L, ℓ, ℓ)`, which is not a perfect
equilibrium; the unique pure perfect equilibrium is `(R, ℓ, r)`. -/
theorem claim_11_3_f :
    (∀ (k : Fin 3) (a : Fin 2), ¬ StrictlyDominated g1AgentNF k a) ∧
      ¬ IsSPNE game1Tree (pureMoves ![0, 0, 0]) ∧
      ∀ c : Fin 3 → Fin 2, IsSPNE game1Tree (pureMoves c) ↔ c = ![1, 0, 1] := by
  refine ⟨fun k a ⟨a', h⟩ => ?_, claim_11_3_a_threat.2.1, game1_pureMoves_isSPNE_iff⟩
  have h1 := h ![0, 0, 0]
  have h2 := h ![0, 0, 1]
  have h3 := h ![1, 0, 0]
  fin_cases k <;> fin_cases a <;> fin_cases a' <;>
    simp [g1AgentNF, g1AgentPay, g1Out] at h1 h2 h3
  norm_num at h2

/-! ### Example 1: Stackelberg price leadership (pp. 430-431) -/

/-- Firm 2's reaction in the price-leadership game: `R₂(p₁) = (1 + d p₁ + b c)/(2b)`. -/
noncomputable def stR2 (b d c p1 : ℝ) : ℝ := (1 + d * p1 + b * c) / (2 * b)

/-- Firm 1's profit when firm 2 reacts optimally: `(p₁ − c)[1 − b p₁ + d R₂(p₁)]`. -/
noncomputable def stProfit1 (b d c p1 : ℝ) : ℝ := dbProfit b d c p1 (stR2 b d c p1)

/-- The leader's price `p₁* = [(2b + d)(1 + bc) − d²c]/(4b² − 2d²)`. -/
noncomputable def stP1 (b d c : ℝ) : ℝ :=
  ((2 * b + d) * (1 + b * c) - d ^ 2 * c) / (4 * b ^ 2 - 2 * d ^ 2)

/-- `R₂(p₁)` maximises firm 2's profit; the loss from any other price is `b (p₂ − R₂(p₁))²`. -/
theorem stR2_gap {b : ℝ} (hb : 0 < b) (d c p1 p2 : ℝ) :
    dbProfit b d c (stR2 b d c p1) p1 - dbProfit b d c p2 p1 = b * (p2 - stR2 b d c p1) ^ 2 := by
  unfold dbProfit stR2
  field_simp
  ring

/-- **Claim** (Tirole, §11.3.1, Example 1, p. 430). Knowing `p₁`, firm 2 maximises
`(p₂ − c)(1 − b p₂ + d p₁)`; its unique optimal reaction is `p₂ = R₂(p₁) = (1 + d p₁ + bc)/2b`
(for `b > 0`). -/
theorem claim_11_3_g {b : ℝ} (hb : 0 < b) (d c p1 : ℝ) :
    (∀ p2, dbProfit b d c p2 p1 ≤ dbProfit b d c (stR2 b d c p1) p1) ∧
      ∀ p2, dbProfit b d c (stR2 b d c p1) p1 ≤ dbProfit b d c p2 p1 → p2 = stR2 b d c p1 := by
  refine ⟨fun p2 => ?_, fun p2 h => ?_⟩
  · have := stR2_gap hb d c p1 p2
    nlinarith [sq_nonneg (p2 - stR2 b d c p1)]
  · have h1 := stR2_gap hb d c p1 p2
    have h2 : b * (p2 - stR2 b d c p1) ^ 2 = 0 := le_antisymm (by linarith) (by positivity)
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 hb.ne'
    · exact sub_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h3)

/-- `2b² − d² > 0` when `0 ≤ d ≤ b` and `b > 0`. -/
theorem st_den_pos {b d : ℝ} (hb : 0 < b) (hd0 : 0 ≤ d) (hdb : d ≤ b) : 0 < 2 * b ^ 2 - d ^ 2 := by
  nlinarith

/-- The defining equation of the leader's price: `(4b² − 2d²) p₁* = (2b + d)(1 + bc) − d²c`. -/
theorem stP1_mul {b d : ℝ} (hb : 0 < b) (hd0 : 0 ≤ d) (hdb : d ≤ b) (c : ℝ) :
    (4 * b ^ 2 - 2 * d ^ 2) * stP1 b d c = (2 * b + d) * (1 + b * c) - d ^ 2 * c := by
  have hM := st_den_pos hb hd0 hdb
  unfold stP1
  exact mul_div_cancel₀ _ (by nlinarith)

/-- Firm 1's reduced profit is the quadratic `(p₁ − c)(A − M p₁)/2b` with
`A = 2b + d + dbc`, `M = 2b² − d²`; the loss relative to any price `P` is
`(M/2b)(p₁ − P)²` plus a term vanishing when `2MP = A + Mc`. -/
theorem stProfit1_gap_any {b : ℝ} (hb : 0 < b) (d c P p1 : ℝ) :
    stProfit1 b d c P - stProfit1 b d c p1 =
      (2 * b ^ 2 - d ^ 2) / (2 * b) * (p1 - P) ^ 2 + (P - p1) *
        ((2 * b + d) * (1 + b * c) - d ^ 2 * c - (4 * b ^ 2 - 2 * d ^ 2) * P) / (2 * b) := by
  unfold stProfit1 stR2 dbProfit
  field_simp
  ring

/-- Firm 1's reduced profit is the concave quadratic with maximum at `p₁*`: the loss from any
other price is `((2b² − d²)/2b)(p₁ − p₁*)²`. -/
theorem stP1_gap {b d : ℝ} (hb : 0 < b) (hd0 : 0 ≤ d) (hdb : d ≤ b) (c p1 : ℝ) :
    stProfit1 b d c (stP1 b d c) - stProfit1 b d c p1 =
      (2 * b ^ 2 - d ^ 2) / (2 * b) * (p1 - stP1 b d c) ^ 2 := by
  rw [stProfit1_gap_any hb, stP1_mul hb hd0 hdb]
  ring

/-- **Claim** (Tirole, §11.3.1, Example 1, p. 430). Firm 1 maximises
`(p₁ − c)[1 − b p₁ + d R₂(p₁)]`, taking into account the effect of `p₁` on `p₂`; for `b > 0`,
`0 ≤ d ≤ b` the unique solution is `p₁* = [(2b + d)(1 + bc) − d²c]/(4b² − 2d²)`. -/
theorem claim_11_3_h {b d : ℝ} (hb : 0 < b) (hd0 : 0 ≤ d) (hdb : d ≤ b) (c : ℝ) :
    (∀ p1, stProfit1 b d c p1 ≤ stProfit1 b d c (stP1 b d c)) ∧
      ∀ p1, stProfit1 b d c (stP1 b d c) ≤ stProfit1 b d c p1 → p1 = stP1 b d c := by
  have hM := st_den_pos hb hd0 hdb
  have hk : 0 < (2 * b ^ 2 - d ^ 2) / (2 * b) := by positivity
  refine ⟨fun p1 => ?_, fun p1 h => ?_⟩
  · have := stP1_gap hb hd0 hdb c p1
    nlinarith [mul_nonneg hk.le (sq_nonneg (p1 - stP1 b d c))]
  · have h1 := stP1_gap hb hd0 hdb c p1
    have h2 : (2 * b ^ 2 - d ^ 2) / (2 * b) * (p1 - stP1 b d c) ^ 2 = 0 :=
      le_antisymm (by linarith) (by positivity)
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 hk.ne'
    · exact sub_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h3)

/-- A perfect equilibrium of the price-leadership game: firm 2's strategy `s₂` (a price for
every observed `p₁`) is optimal in every subgame, and firm 1's price is optimal given `s₂`. -/
def IsStackelbergPE (b d c p1 : ℝ) (s2 : ℝ → ℝ) : Prop :=
  (∀ q p2, dbProfit b d c p2 q ≤ dbProfit b d c (s2 q) q) ∧
    ∀ q, dbProfit b d c q (s2 q) ≤ dbProfit b d c p1 (s2 p1)

/-- **Example 1** (Tirole, §11.3.1, pp. 430-431). For `b > 0`, `0 ≤ d ≤ b`, the price-leadership
game has a unique perfect equilibrium: firm 2 reacts by `R₂` to every `p₁`, firm 1 charges `p₁*`,
and firm 2 then charges `p₂* = R₂(p₁*)`. -/
theorem example_11_3_1 {b d : ℝ} (hb : 0 < b) (hd0 : 0 ≤ d) (hdb : d ≤ b) (c p1 : ℝ)
    (s2 : ℝ → ℝ) :
    IsStackelbergPE b d c p1 s2 ↔ s2 = stR2 b d c ∧ p1 = stP1 b d c := by
  constructor
  · rintro ⟨h2, h1⟩
    have hs : s2 = stR2 b d c := funext fun q =>
      (claim_11_3_g hb d c q).2 _ (h2 q _)
    subst hs
    exact ⟨rfl, (claim_11_3_h hb hd0 hdb c).2 p1 (h1 _)⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨fun q p2 => (claim_11_3_g hb d c q).1 p2,
      fun q => (claim_11_3_h hb hd0 hdb c).1 q⟩

/-- The simultaneous-move Bertrand price `pᴺ = (1 + bc)/(2b − d)` (`claim_11_2_l`). -/
noncomputable def stPN (b d c : ℝ) : ℝ := (1 + b * c) / (2 * b - d)

/-- The price differences between the sequential and the simultaneous game:
`p₁* − pᴺ = d²[1 − (b − d)c] / [2(2b² − d²)(2b − d)]` and `p₂* − pᴺ = (d/2b)(p₁* − pᴺ)`. -/
theorem st_price_gaps {b d : ℝ} (hb : 0 < b) (hd0 : 0 ≤ d) (hdb : d ≤ b) (c : ℝ) :
    stP1 b d c - stPN b d c =
        d ^ 2 * (1 - (b - d) * c) / (2 * (2 * b ^ 2 - d ^ 2) * (2 * b - d)) ∧
      stR2 b d c (stP1 b d c) - stPN b d c = d / (2 * b) * (stP1 b d c - stPN b d c) := by
  have hM := st_den_pos hb hd0 hdb
  have h5 : 2 * b - d ≠ 0 := by nlinarith
  have hP := stP1_mul hb hd0 hdb c
  have hN : (2 * b - d) * stPN b d c = 1 + b * c := by
    unfold stPN
    exact mul_div_cancel₀ _ h5
  constructor
  · rw [eq_div_iff (by positivity)]
    linear_combination (2 * b - d) * hP - (2 * (2 * b ^ 2 - d ^ 2)) * hN
  · have e : stR2 b d c (stP1 b d c) - stPN b d c - d / (2 * b) * (stP1 b d c - stPN b d c) =
        (1 + b * c - (2 * b - d) * stPN b d c) / (2 * b) := by
      unfold stR2
      field_simp
      ring
    rw [hN, sub_self, zero_div] at e
    linarith

/-- **Claim** (Tirole, §11.3.1, p. 431), precise form. Prices are higher in the sequential game
than in the simultaneous game when `d > 0` and the simultaneous margin is positive
(`(b − d)c < 1`, i.e. `pᴺ > c`): then `p₁* > pᴺ` and `p₂* > pᴺ`. As printed (`0 ≤ d`) the claim
fails at `d = 0`, where the prices coincide, and for `(b − d)c > 1` both sequential prices are
lower. -/
theorem claim_11_3_i {b d : ℝ} (hb : 0 < b) (hd0 : 0 ≤ d) (hdb : d ≤ b) (c : ℝ) :
    ((0 < d → (b - d) * c < 1) →
      0 < d → stPN b d c < stP1 b d c ∧ stPN b d c < stR2 b d c (stP1 b d c)) ∧
    (d = 0 → stP1 b d c = stPN b d c ∧ stR2 b d c (stP1 b d c) = stPN b d c) ∧
    (0 < d → 1 < (b - d) * c → stP1 b d c < stPN b d c ∧ stR2 b d c (stP1 b d c) < stPN b d c) := by
  obtain ⟨g1, g2⟩ := st_price_gaps hb hd0 hdb c
  have hM := st_den_pos hb hd0 hdb
  have h5 : 0 < 2 * b - d := by linarith
  have hden : 0 < 2 * (2 * b ^ 2 - d ^ 2) * (2 * b - d) := by positivity
  refine ⟨fun hc hd => ?_, fun hd => ?_, fun hd hc => ?_⟩
  · have hpos : 0 < stP1 b d c - stPN b d c := by
      rw [g1]; exact div_pos (mul_pos (by positivity) (by linarith [hc hd])) hden
    refine ⟨by linarith, ?_⟩
    have : 0 < stR2 b d c (stP1 b d c) - stPN b d c := by
      rw [g2]; exact mul_pos (by positivity) hpos
    linarith
  · subst hd
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div,
      sub_zero] at g1 g2
    exact ⟨by linarith, by linarith⟩
  · have hneg : stP1 b d c - stPN b d c < 0 := by
      rw [g1]; exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by linarith))
        hden
    refine ⟨by linarith, ?_⟩
    have : stR2 b d c (stP1 b d c) - stPN b d c < 0 := by
      rw [g2]; exact mul_neg_of_pos_of_neg (by positivity) hneg
    linarith

/-! ### Example 2: Rubinstein's bargaining game (pp. 430-431) -/

/-- **Example 2** (Tirole, §11.3.1, p. 430). Rubinstein's alternating-offer game with a pie of
size `1`, common discount factor `δ ∈ (0, 1)` and horizon `T` (`⊤` for the infinite horizon),
as an instance of MWG's `BargainingGame`. MWG's player `0` is Tirole's player 1, who proposes at
the first date; an MWG offer `y` is the responder's share, so Tirole's `x_t` (player 1's share)
is `share 0 t y`. Tirole discounts an agreement at date `t ≥ 1` by `δ^t`, MWG by `δ^(t−1)`:
payoffs differ by the positive factor `δ`, which changes no equilibrium. -/
noncomputable def tirBargain (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (T : ℕ∞) : BargainingGame :=
  ⟨1, fun _ => δ, T, one_pos, fun _ => hδ0, fun _ => hδ1⟩

/-- Player 1's share `x_t` when the offer made at date `t + 1` (period `t` in MWG's count) is
`y`: `1 − y` if player 1 proposes, `y` if player 2 proposes. -/
theorem tirBargain_share {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (T : ℕ∞) (t : ℕ) (y : ℝ) :
    (tirBargain δ hδ0 hδ1 T).share 0 t y =
      if t % 2 = 0 then 1 - y else y := by
  unfold BargainingGame.share BargainingGame.proposer
  split_ifs <;> simp_all [tirBargain]

/-- **Claim** (Tirole, §11.3.1, p. 430). With `T` periods the perfect equilibrium is found by
backward induction. At date `T` the proposer demands the whole pie: in every perfect equilibrium
the last offer leaves the responder `0`, so `x_T = 1` if `T` is odd and `x_T = 0` if `T` is even.
At date `T − 1` the proposer gives the other player exactly `δ`, the share that makes him
indifferent between this share at `T − 1` and the whole pie at `T`. -/
theorem claim_11_3_j {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (N : ℕ) {σ : BargainingProfile}
    (hσ : (tirBargain δ hδ0 hδ1 N).IsSPNE σ) {h : List ℝ}
    (hv : (tirBargain δ hδ0 hδ1 N).ValidHist h) :
    (h.length + 1 = N → σ.prop h = 0 ∧
      (tirBargain δ hδ0 hδ1 N).share 0 h.length (σ.prop h) = if N % 2 = 1 then 1 else 0) ∧
    (h.length + 2 = N → σ.prop h = δ) := by
  set B := tirBargain δ hδ0 hδ1 N
  have hU := ((B.example_9_AA_1 N rfl rfl).2 σ hσ h hv)
  refine ⟨fun hl => ?_, fun hl => ?_⟩
  · have hp : σ.prop h = 0 := by
      rw [(hU (by omega)).2.1, show N - h.length - 1 = 0 by omega]
      simp [BargainingGame.finP]
    refine ⟨hp, ?_⟩
    rw [tirBargain_share, hp]
    rcases Nat.mod_two_eq_zero_or_one N with hN | hN
    · have : h.length % 2 = 1 := by omega
      simp [this, hN]
    · have : h.length % 2 = 0 := by omega
      simp [this, hN]
  · rw [(hU (by omega)).2.1, show N - h.length - 1 = 1 by omega]
    simp [BargainingGame.finP, B, tirBargain]

/-- Player 1's first-period share `x₁ = 1 − y₁` in the `T`-period game:
`x₁(T) = (1 − (−δ)^T)/(1 + δ)`. -/
theorem finP_one_eq {δ : ℝ} (hδ0 : 0 < δ) (N : ℕ) :
    BargainingGame.finP 1 δ N = (1 - (-δ) ^ N) / (1 + δ) := by
  rw [BargainingGame.finP_eq hδ0, one_mul]

/-- **Exercise 11.7** (Tirole, p. 430; Answer, pp. 454-455). The `T`-period bargaining game has a
perfect equilibrium, and in every perfect equilibrium player 1 offers at date 1 the share
`x₁ = (1 − (−δ)^T)/(1 + δ)` for himself (which player 2 accepts): `x₁ = 1 − δ` for `T = 2`,
`1 − δ + δ²` for `T = 3`, `1 − δ + δ² − δ³` for `T = 4`; and `x₁ → 1/(1 + δ)` as `T → ∞`. -/
theorem exercise_11_7 {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (∀ N : ℕ, ∃ σ, (tirBargain δ hδ0 hδ1 N).IsSPNE σ) ∧
    (∀ N : ℕ, 1 ≤ N → ∀ σ, (tirBargain δ hδ0 hδ1 N).IsSPNE σ →
      (tirBargain δ hδ0 hδ1 N).share 0 0 (σ.prop []) = (1 - (-δ) ^ N) / (1 + δ) ∧
      σ.resp [] (σ.prop []) = true) ∧
    BargainingGame.finP 1 δ 2 = 1 - δ ∧ BargainingGame.finP 1 δ 3 = 1 - δ + δ ^ 2 ∧
    BargainingGame.finP 1 δ 4 = 1 - δ + δ ^ 2 - δ ^ 3 ∧
    Filter.Tendsto (fun N => (1 - (-δ) ^ N) / (1 + δ)) Filter.atTop (nhds (1 / (1 + δ))) := by
  refine ⟨fun N => ⟨_, ((tirBargain δ hδ0 hδ1 N).example_9_AA_1 N rfl rfl).1⟩,
    fun N hN σ hσ => ?_, by simp [BargainingGame.finP],
    by simp [BargainingGame.finP]; ring, by simp [BargainingGame.finP]; ring, ?_⟩
  · set B := tirBargain δ hδ0 hδ1 N
    have hv : B.ValidHist [] := B.validHist_nil
    obtain ⟨-, hp, hr⟩ := (B.example_9_AA_1 N rfl rfl).2 σ hσ [] hv (by simp; omega)
    have hp' : σ.prop [] = δ * BargainingGame.finP 1 δ (N - 1) := by simpa [B, tirBargain] using hp
    refine ⟨?_, ?_⟩
    · rw [tirBargain_share, hp']
      simp only [Nat.zero_mod, ↓reduceIte]
      rw [← finP_one_eq hδ0]
      obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
      simp [BargainingGame.finP]
    · refine (hr _ (hσ.1 [])).2 ?_
      rw [hp]
  · have := (BargainingGame.example_9_AA_1_limit (v := 1) hδ0 hδ1).1
    simp_rw [finP_one_eq hδ0] at this
    exact this

/-- Stationary offers: when player 1 proposes he always claims `x₁` (offers `1 − x₁`), when
player 2 proposes he always offers player 1 the share `x₂`. -/
noncomputable def rubStat (x1 x2 : ℝ) (t : ℕ) : ℝ := if t % 2 = 0 then 1 - x1 else x2

/-- **Claim** (Tirole, §11.3.1, p. 431). Valuations of the stationary strategies (offers as
above, accepted iff at least as favourable to the responder): when player 1 is to offer,
`V₁ = x₁` and `W₂ = 1 − x₁`; when player 2 is to offer, `V₂ = 1 − x₂` and `W₁ = x₂`; hence
`V₁ + W₂ = V₂ + W₁ = 1`. -/
theorem claim_11_3_k {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (x1 x2 : ℝ) (h : List ℝ) :
    (h.length % 2 = 0 →
      (tirBargain δ hδ0 hδ1 ⊤).value (BargainingGame.threshold (rubStat x1 x2)) h 0 = x1 ∧
      (tirBargain δ hδ0 hδ1 ⊤).value (BargainingGame.threshold (rubStat x1 x2)) h 1 = 1 - x1) ∧
    (h.length % 2 = 1 →
      (tirBargain δ hδ0 hδ1 ⊤).value (BargainingGame.threshold (rubStat x1 x2)) h 1 = 1 - x2 ∧
      (tirBargain δ hδ0 hδ1 ⊤).value (BargainingGame.threshold (rubStat x1 x2)) h 0 = x2) := by
  set B := tirBargain δ hδ0 hδ1 ⊤
  have hl := B.live_of_top rfl h.length
  obtain ⟨v1, v2⟩ := B.value_threshold (rubStat x1 x2) hl
  have hv : B.v = 1 := rfl
  refine ⟨fun he => ?_, fun ho => ?_⟩
  · have hp : BargainingGame.proposer h.length = 0 := by simp [BargainingGame.proposer, he]
    rw [hp] at v1 v2
    have ho : BargainingGame.other 0 = 1 := rfl
    rw [ho] at v2
    simp only [rubStat, he, ↓reduceIte, hv] at v1 v2
    exact ⟨by rw [v1]; ring, v2⟩
  · have hp : BargainingGame.proposer h.length = 1 := by simp [BargainingGame.proposer, ho]
    rw [hp] at v1 v2
    have ho' : BargainingGame.other 1 = 0 := rfl
    rw [ho'] at v2
    simp only [rubStat, ho, one_ne_zero, ↓reduceIte, hv] at v1 v2
    exact ⟨v1, v2⟩

/-- **Claim** (Tirole, §11.3.1, p. 431). If the stationary strategies form a perfect
equilibrium, the proposer makes the responder just indifferent between accepting now and waiting:
`1 − x₁ = δ(1 − x₂)` (`W₂ = δ V₂`) and `x₂ = δ x₁` (`W₁ = δ V₁`). -/
theorem claim_11_3_l {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {x1 x2 : ℝ}
    (h : (tirBargain δ hδ0 hδ1 ⊤).IsSPNE (BargainingGame.threshold (rubStat x1 x2))) :
    1 - x1 = δ * (1 - x2) ∧ x2 = δ * x1 := by
  set B := tirBargain δ hδ0 hδ1 ⊤
  have hU := (B.example_9_AA_2 rfl rfl).2.2 _ h
  have h0 := (hU [] B.validHist_nil).1
  have h1 := (hU [0] (B.validHist_cons B.validHist_nil ⟨le_rfl, zero_le_one⟩)).1
  simp only [BargainingGame.threshold, rubStat, List.length_nil, Nat.zero_mod, ↓reduceIte,
    List.length_cons, zero_add, Nat.one_mod, one_ne_zero] at h0 h1
  have hd : B.δ 0 = δ := rfl
  have hv : B.v = 1 := rfl
  rw [hd, hv, mul_one] at h0 h1
  have h2 : (1 : ℝ) + δ ≠ 0 := by linarith
  have e1 : x1 = 1 / (1 + δ) := by
    field_simp at h0 ⊢
    linarith
  rw [h1, e1]
  constructor
  · field_simp
    ring
  · field_simp

/-- **Claim** (Tirole, §11.3.1, p. 431). The system `W = δV`, `V + W = 1` has the unique
solution `V = 1/(1 + δ)`, `W = δ/(1 + δ)`; equivalently `1 − x₁ = δ(1 − x₂)`, `x₂ = δx₁` give
`x₁ = 1/(1 + δ)`, `x₂ = δ/(1 + δ)`. The stationary strategies with these offers (the proposer
offers `δ/(1 + δ)`, the responder accepts any share at least `δ/(1 + δ)`) form a perfect
equilibrium, and they are the only stationary ones that do. -/
theorem claim_11_3_m {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (∀ V W : ℝ, (W = δ * V ∧ V + W = 1) ↔ (V = 1 / (1 + δ) ∧ W = δ / (1 + δ))) ∧
    ∀ x1 x2 : ℝ, (tirBargain δ hδ0 hδ1 ⊤).IsSPNE (BargainingGame.threshold (rubStat x1 x2)) ↔
      (x1 = 1 / (1 + δ) ∧ x2 = δ / (1 + δ)) := by
  have h2 : (1 : ℝ) + δ ≠ 0 := by linarith
  refine ⟨fun V W => ⟨fun ⟨h1, h3⟩ => ?_, fun ⟨h1, h3⟩ => ?_⟩, fun x1 x2 => ⟨fun h => ?_, ?_⟩⟩
  · have hV : V = 1 / (1 + δ) := by
      field_simp
      linarith
    exact ⟨hV, by rw [h1, hV]; ring⟩
  · rw [h1, h3]
    constructor
    · ring
    · field_simp
  · obtain ⟨e1, e2⟩ := claim_11_3_l hδ0 hδ1 h
    have hx1 : x1 = 1 / (1 + δ) := by
      field_simp
      nlinarith
    exact ⟨hx1, by rw [e2, hx1]; ring⟩
  · rintro ⟨rfl, rfl⟩
    set B := tirBargain δ hδ0 hδ1 ⊤
    have hS := (B.example_9_AA_2 rfl rfl).1
    have hoff := (B.example_9_AA_2 rfl rfl).2.1
    have he : rubStat (1 / (1 + δ)) (δ / (1 + δ)) = B.rubOffer := by
      funext t
      rw [hoff t]
      have hd : B.δ 0 = δ := rfl
      have hv : B.v = 1 := rfl
      rw [hd, hv]
      unfold rubStat
      split_ifs
      · field_simp; ring
      · ring
    rw [he]
    exact hS

/-- **Claim** (Tirole, §11.3.1, p. 431; Exercise 11.7). The infinite-horizon equilibrium is the
limit of the finite-horizon one: player 1's finite-horizon share `x₁(T)` tends to `1/(1 + δ)`,
his share in every perfect equilibrium of the infinite-horizon game (Rubinstein: the
infinite-horizon equilibrium is unique, Exercise 11.8). -/
theorem claim_11_3_n {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Filter.Tendsto (fun N => BargainingGame.finP 1 δ N) Filter.atTop (nhds (1 / (1 + δ))) ∧
      ∀ σ, (tirBargain δ hδ0 hδ1 ⊤).IsSPNE σ →
        (tirBargain δ hδ0 hδ1 ⊤).value σ [] 0 = 1 / (1 + δ) := by
  refine ⟨(BargainingGame.example_9_AA_1_limit (v := 1) hδ0 hδ1).1, fun σ hσ => ?_⟩
  set B := tirBargain δ hδ0 hδ1 ⊤
  have := ((B.example_9_AA_2 rfl rfl).2.2 σ hσ [] B.validHist_nil).2.2.1
  exact this

/-- **Exercise 11.8** (Tirole, p. 431; Rubinstein 1982). The infinite-horizon equilibrium is
unique: in every perfect equilibrium, at every history, the proposer offers the responder
`δ/(1 + δ)`, the responder accepts exactly the shares `≥ δ/(1 + δ)`, and the proposer obtains
`1/(1 + δ)`, the responder `δ/(1 + δ)`. MWG's Example 9.AA.2. -/
theorem exercise_11_8 {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (tirBargain δ hδ0 hδ1 ⊤).IsSPNE (BargainingGame.threshold fun _ => δ / (1 + δ)) ∧
    ∀ σ, (tirBargain δ hδ0 hδ1 ⊤).IsSPNE σ → ∀ h, (tirBargain δ hδ0 hδ1 ⊤).ValidHist h →
      σ.prop h = δ / (1 + δ) ∧
      (∀ y ∈ Set.Icc (0 : ℝ) 1, σ.resp h y = true ↔ δ / (1 + δ) ≤ y) ∧
      (tirBargain δ hδ0 hδ1 ⊤).value σ h (BargainingGame.proposer h.length) = 1 / (1 + δ) ∧
      (tirBargain δ hδ0 hδ1 ⊤).value σ h
        (BargainingGame.other (BargainingGame.proposer h.length)) = δ / (1 + δ) := by
  set B := tirBargain δ hδ0 hδ1 ⊤
  obtain ⟨hS, hoff, hU⟩ := B.example_9_AA_2 rfl rfl
  have hd : B.δ 0 = δ := rfl
  have hv : B.v = 1 := rfl
  rw [hd, hv, mul_one] at hoff hU
  refine ⟨?_, hU⟩
  have : B.rubOffer = fun _ => δ / (1 + δ) := funext hoff
  rw [← this]
  exact hS

/-- Tirole's `V̄_i` (Answer 11.8): the highest payoff of player `i` in the set of perfect
equilibria of the infinite-horizon game when it is his turn to make the offer (over all
perfect equilibria and all feasible histories). -/
noncomputable def tirVbar {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (i : Fin 2) : ℝ :=
  sSup ((tirBargain δ hδ0 hδ1 ⊤).spnePayoffs i)

/-- Tirole's `V̲_i`: the lowest such payoff. -/
noncomputable def tirVlow {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (i : Fin 2) : ℝ :=
  sInf ((tirBargain δ hδ0 hδ1 ⊤).spnePayoffs i)

/-- The perfect-equilibrium payoffs of player `i` when the other player is to make the offer
(Tirole's `W_i`). -/
def tirWset {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (i : Fin 2) : Set ℝ :=
  {x | ∃ σ, (tirBargain δ hδ0 hδ1 ⊤).IsSPNE σ ∧ ∃ h, (tirBargain δ hδ0 hδ1 ⊤).ValidHist h ∧
    BargainingGame.proposer h.length = BargainingGame.other i ∧
      x = (tirBargain δ hδ0 hδ1 ⊤).value σ h i}

/-- The sets of perfect-equilibrium payoffs are nonempty and bounded by `[0, 1]`. -/
theorem tir_spnePayoffs_bdd {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (i : Fin 2) :
    ((tirBargain δ hδ0 hδ1 ⊤).spnePayoffs i).Nonempty ∧
      BddAbove ((tirBargain δ hδ0 hδ1 ⊤).spnePayoffs i) ∧
      BddBelow ((tirBargain δ hδ0 hδ1 ⊤).spnePayoffs i) := by
  set B := tirBargain δ hδ0 hδ1 ⊤
  refine ⟨?_, ⟨B.v, fun x ⟨σ, hσ, h, _, _, hx⟩ => ?_⟩, ⟨0, fun x ⟨σ, hσ, h, _, _, hx⟩ => ?_⟩⟩
  · rcases BargainingGame.eq_or_eq_other 0 i with h0 | h1
    · exact ⟨_, BargainingGame.threshold B.rubOffer, B.rubinstein_isSPNE rfl, [],
        B.validHist_nil, by rw [h0]; rfl, rfl⟩
    · refine ⟨_, BargainingGame.threshold B.rubOffer, B.rubinstein_isSPNE rfl, [0],
        B.validHist_cons B.validHist_nil ⟨le_rfl, B.v_pos.le⟩, ?_, rfl⟩
      rw [h1]; rfl
  · rw [hx]
    have := B.value_bounds hσ.1 h i
    have := (B.value_bounds hσ.1 h (BargainingGame.other i)).1
    linarith
  · rw [hx]; exact (B.value_bounds hσ.1 h i).1

/-- Shaked-Sutton lower bound `V̲_i ≥ 1 − δ V̄_j`. -/
theorem tir_lo {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (i : Fin 2) :
    1 - δ * tirVbar hδ0 hδ1 (BargainingGame.other i) ≤ tirVlow hδ0 hδ1 i := by
  set B := tirBargain δ hδ0 hδ1 ⊤
  refine le_csInf (tir_spnePayoffs_bdd hδ0 hδ1 i).1 fun x ⟨σ, hσ, h, hv, hp, hx⟩ => ?_
  rw [hx, ← hp]
  have := B.value_ge_of_isSPNE hσ hv (B.live_of_top rfl _)
    (M := tirVbar hδ0 hδ1 (BargainingGame.other (BargainingGame.proposer h.length)))
    fun y hy => le_csSup (tir_spnePayoffs_bdd hδ0 hδ1 _).2.1
      ⟨σ, hσ, y :: h, B.validHist_cons hv hy, BargainingGame.proposer_succ _, rfl⟩
  exact this

/-- Shaked-Sutton upper bound `V̄_i ≤ 1 − δ V̲_j`. -/
theorem tir_hi {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (i : Fin 2) :
    tirVbar hδ0 hδ1 i ≤ 1 - δ * tirVlow hδ0 hδ1 (BargainingGame.other i) := by
  set B := tirBargain δ hδ0 hδ1 ⊤
  have hm0 : ∀ j, 0 ≤ tirVlow hδ0 hδ1 j := fun j =>
    le_csInf (tir_spnePayoffs_bdd hδ0 hδ1 j).1 fun x ⟨σ, hσ, h, _, _, hx⟩ => by
      rw [hx]; exact (B.value_bounds hσ.1 h j).1
  refine csSup_le (tir_spnePayoffs_bdd hδ0 hδ1 i).1 fun x ⟨σ, hσ, h, hv, hp, hx⟩ => ?_
  rw [hx, ← hp]
  exact B.value_le_of_isSPNE hσ hv (B.live_of_top rfl _) (hm0 _) fun y hy =>
    csInf_le (tir_spnePayoffs_bdd hδ0 hδ1 _).2.2
      ⟨σ, hσ, y :: h, B.validHist_cons hv hy, BargainingGame.proposer_succ _, rfl⟩

/-- **Equation (11.24)** (Tirole, Answer 11.8, p. 455; Shaked and Sutton 1984). Player 2 gets
at most `V̄₂` in the next period, so the offer leaving him `δV̄₂` (or any more) is accepted:
`V̲₁ ≥ 1 − δV̄₂`. -/
theorem eq_11_24 {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ * tirVbar hδ0 hδ1 1 ≤ tirVlow hδ0 hδ1 0 :=
  tir_lo hδ0 hδ1 0

/-- **Equation (11.25)** (Tirole, Answer 11.8, p. 455). Player 2 can always reject and wait
for his turn, so `V̄₁ ≤ 1 − δV̲₂`. -/
theorem eq_11_25 {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    tirVbar hδ0 hδ1 0 ≤ 1 - δ * tirVlow hδ0 hδ1 1 :=
  tir_hi hδ0 hδ1 0

/-- **Equation (11.26)** (Tirole, Answer 11.8, p. 455): `V̲₂ ≥ 1 − δV̄₁`. -/
theorem eq_11_26 {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ * tirVbar hδ0 hδ1 0 ≤ tirVlow hδ0 hδ1 1 :=
  tir_lo hδ0 hδ1 1

/-- **Equation (11.27)** (Tirole, Answer 11.8, p. 455): `V̄₂ ≤ 1 − δV̲₁`. -/
theorem eq_11_27 {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    tirVbar hδ0 hδ1 1 ≤ 1 - δ * tirVlow hδ0 hδ1 0 :=
  tir_hi hδ0 hδ1 1

/-- **Equation (11.28)** (Tirole, Answer 11.8, p. 455). (11.24) and (11.27) give
`V̲₁ ≥ 1 − δ + δ²V̲₁`, hence `V̲₁ ≥ 1/(1 + δ)`. -/
theorem eq_11_28 {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ + δ ^ 2 * tirVlow hδ0 hδ1 0 ≤ tirVlow hδ0 hδ1 0 ∧
      1 / (1 + δ) ≤ tirVlow hδ0 hδ1 0 := by
  have h24 := eq_11_24 hδ0 hδ1
  have h27 := eq_11_27 hδ0 hδ1
  have h1 : 1 - δ + δ ^ 2 * tirVlow hδ0 hδ1 0 ≤ tirVlow hδ0 hδ1 0 := by nlinarith
  refine ⟨h1, ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- **Equation (11.29)** (Tirole, Answer 11.8, p. 455). (11.25) and (11.26) give
`V̄₁ ≤ 1 − δ + δ²V̄₁`, hence `V̄₁ ≤ 1/(1 + δ)`. -/
theorem eq_11_29 {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    tirVbar hδ0 hδ1 0 ≤ 1 - δ + δ ^ 2 * tirVbar hδ0 hδ1 0 ∧
      tirVbar hδ0 hδ1 0 ≤ 1 / (1 + δ) := by
  have h25 := eq_11_25 hδ0 hδ1
  have h26 := eq_11_26 hδ0 hδ1
  have h1 : tirVbar hδ0 hδ1 0 ≤ 1 - δ + δ ^ 2 * tirVbar hδ0 hδ1 0 := by nlinarith
  refine ⟨h1, ?_⟩
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- **Answer 11.8** (Tirole, p. 455). Since `V̲₁ ≤ V̄₁`, `V̲₁ = V̄₁ = 1/(1 + δ)`; similarly
`W̲₁ = W̄₁ = δ/(1 + δ)`, and the same holds for player 2. (Uniqueness of the strategies themselves
is `exercise_11_8`.) -/
theorem answer_11_8 {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (i : Fin 2) :
    tirVlow hδ0 hδ1 i = 1 / (1 + δ) ∧ tirVbar hδ0 hδ1 i = 1 / (1 + δ) ∧
      sInf (tirWset hδ0 hδ1 i) = δ / (1 + δ) ∧ sSup (tirWset hδ0 hδ1 i) = δ / (1 + δ) := by
  have hle : ∀ j, tirVlow hδ0 hδ1 j ≤ tirVbar hδ0 hδ1 j := fun j => by
    obtain ⟨⟨x, hx⟩, ha, hb⟩ := tir_spnePayoffs_bdd hδ0 hδ1 j
    exact (csInf_le hb hx).trans (le_csSup ha hx)
  have hpos : (0 : ℝ) < 1 + δ := by linarith
  have hV : ∀ j, tirVlow hδ0 hδ1 j = 1 / (1 + δ) ∧ tirVbar hδ0 hδ1 j = 1 / (1 + δ) := by
    have h0 : tirVlow hδ0 hδ1 0 = 1 / (1 + δ) ∧ tirVbar hδ0 hδ1 0 = 1 / (1 + δ) := by
      have := (eq_11_28 hδ0 hδ1).2
      have := (eq_11_29 hδ0 hδ1).2
      have := hle 0
      constructor <;> linarith
    have h1 : tirVlow hδ0 hδ1 1 = 1 / (1 + δ) ∧ tirVbar hδ0 hδ1 1 = 1 / (1 + δ) := by
      have h24 := tir_lo hδ0 hδ1 1
      have h25 := tir_hi hδ0 hδ1 1
      have ho : BargainingGame.other 1 = 0 := rfl
      rw [ho, h0.1] at h25
      rw [ho, h0.2] at h24
      have := hle 1
      have e : 1 - δ * (1 / (1 + δ)) = 1 / (1 + δ) := by field_simp; ring
      constructor <;> linarith
    intro j; fin_cases j
    · exact h0
    · exact h1
  have hW : tirWset hδ0 hδ1 i = {δ / (1 + δ)} := by
    set B := tirBargain δ hδ0 hδ1 ⊤
    ext x
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨σ, hσ, h, hv, hp, rfl⟩
      have := ((exercise_11_8 hδ0 hδ1).2 σ hσ h hv).2.2.2
      rwa [hp, BargainingGame.other_other] at this
    · rintro rfl
      have hS := (exercise_11_8 hδ0 hδ1).1
      rcases BargainingGame.eq_or_eq_other 1 i with h1 | h0
      · subst h1
        refine ⟨_, hS, [], B.validHist_nil, rfl, ?_⟩
        exact ((exercise_11_8 hδ0 hδ1).2 _ hS [] B.validHist_nil).2.2.2.symm
      · subst h0
        have hv0 : B.ValidHist [0] := B.validHist_cons B.validHist_nil ⟨le_rfl, zero_le_one⟩
        refine ⟨_, hS, [0], hv0, rfl, ?_⟩
        exact ((exercise_11_8 hδ0 hδ1).2 _ hS [0] hv0).2.2.2.symm
  rw [hW, csInf_singleton, csSup_singleton]
  exact ⟨(hV i).1, (hV i).2, rfl, rfl⟩

/-! ### Exercise 11.9: the inspection game (p. 431; Answer, p. 455) -/

/-- **Exercise 11.9** (Tirole, p. 431). Payoffs of the inspection game. The firm (player `0`)
preys (`0`) or not (`1`); the antitrust authority (player `1`) inspects (`0`) or not (`1`).
Firm: `g − p` if it preys and is inspected, `g` if it preys and is not inspected, `0` if it does
not prey. Authority: `s − c` after predation and inspection, `−c` after inspection without
predation, `0` without inspection. -/
def inspOut (g p c s : ℝ) (i a b : Fin 2) : ℝ :=
  if i = 0 then (if a = 0 then (if b = 0 then g - p else g) else 0)
  else (if a = 0 then (if b = 0 then s - c else 0) else (if b = 0 then -c else 0))

/-- Terminal payoffs of the inspection game trees (the node `[b, a]`: firm `a`, then
authority `b`). -/
def inspTermPay (g p c s : ℝ) (i : Fin 2) (z : List (Fin 2)) : ℝ :=
  match z with
  | b :: a :: _ => inspOut g p c s i a b
  | _ => 0

/-- **Exercise 11.9 (i)** (Tirole, p. 431; Answer, p. 455). When the authority observes whether
predation occurred, the game tree is `peTree` (three decision nodes, each its own information
set) and, for `g > 0`, `p > g`, `c > 0`, `s − c > 0`, Kuhn's algorithm gives the unique perfect
equilibrium (in behaviour strategies): the authority inspects if and only if it observes
predation, and the firm does not prey. -/
theorem exercise_11_9_i {g p c s : ℝ} (hgp : g < p) (hc : 0 < c) (hcs : c < s)
    {F : Fin 2 → Fin 3 → Fin 2 → ℝ} (hF : IsBehaviorProfile (peTree (inspTermPay g p c s)) F) :
    IsSPNE (peTree (inspTermPay g p c s)) F ↔ (F 1 1 0 = 1 ∧ F 1 1 1 = 0) ∧
      (F 1 2 0 = 0 ∧ F 1 2 1 = 1) ∧ (F 0 0 0 = 0 ∧ F 0 0 1 = 1) := by
  obtain ⟨n0, s0, n1, s1, n2, s2⟩ := peTree_beh _ hF
  rw [peTree_isSPNE_iff _ hF]
  simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, inspTermPay,
    inspOut]
  norm_num
  constructor
  · rintro ⟨⟨a1, -⟩, ⟨-, b2⟩, -, c2⟩
    have h11 : F 1 1 1 = 0 := by
      by_contra hne
      have : 0 < F 1 1 1 := lt_of_le_of_ne (n1 1) (Ne.symm hne)
      nlinarith
    have h20 : F 1 2 0 = 0 := by
      by_contra hne
      have : 0 < F 1 2 0 := lt_of_le_of_ne (n2 0) (Ne.symm hne)
      nlinarith
    have h11' : F 1 1 0 = 1 := by linarith
    rw [h11, h11'] at c2
    have h00 : F 0 0 0 = 0 := by
      by_contra hne
      have : 0 < F 0 0 0 := lt_of_le_of_ne (n0 0) (Ne.symm hne)
      nlinarith
    exact ⟨⟨h11', h11⟩, ⟨h20, by linarith⟩, h00, by linarith⟩
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c1, c2⟩
    simp only [a1, a2, b1, c1]
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- **Exercise 11.9 (ii)** (Tirole, p. 431; Answer, p. 455). When predation is not observed, the
tree is the same except that the authority's two nodes form a single information set (MWG's
`matchingPenniesC` with the inspection payoffs). -/
def inspTreeII (g p c s : ℝ) : ExtensiveForm (Fin 2) (Fin 2) (Fin 2) :=
  { matchingPenniesC with payoff := inspTermPay g p c s }

/-- **Exercise 11.9 (ii)**, the tree. The game does not have perfect information and its only
subgame is the game itself. -/
theorem exercise_11_9_ii_tree (g p c s : ℝ) :
    ¬ (inspTreeII g p c s).PerfectInformation ∧
      ∀ x, IsSubgameRoot (inspTreeII g p c s) x ↔ x = [] := by
  have hdn : (inspTreeII g p c s).decisionNodes = {[], [0], [1]} :=
    (by decide : matchingPenniesC.decisionNodes = {[], [0], [1]})
  have hd : ∀ x, (inspTreeII g p c s).IsDecision x ↔ x = [] ∨ x = [0] ∨ x = [1] := by
    intro x
    rw [← mem_decisionNodes, hdn]
    simp
  have hNA : (inspTreeII g p c s).NoAbsentMindedness := example_7_C_3.2.1.1
  have he : (inspTreeII g p c s).info [0] = (inspTreeII g p c s).info [1] := rfl
  refine ⟨example_7_C_3.1, fun x => ⟨fun h => ?_, ?_⟩⟩
  · rcases (hd x).1 h.1 with rfl | rfl | rfl
    · rfl
    · exact absurd (h.2.1 [1] ((hd _).2 (by simp)) he.symm) (by decide)
    · exact absurd (h.2.1 [0] ((hd _).2 (by simp)) he) (by decide)
  · rintro rfl
    exact isSubgameRoot_nil _ hNA ((hd _).2 (by simp))

/-- The firm's payoff table of the simultaneous inspection game (rows: prey, not prey;
columns: inspect, not inspect). -/
def inspU₁ (g p : ℝ) : Fin 2 → Fin 2 → ℝ := ![![g - p, g], ![0, 0]]

/-- The authority's payoff table of the simultaneous inspection game. -/
def inspU₂ (c s : ℝ) : Fin 2 → Fin 2 → ℝ := ![![s - c, 0], ![-c, 0]]

/-- The tables are the payoffs `inspOut`. -/
theorem inspU_eq (g p c s : ℝ) (a b : Fin 2) :
    inspU₁ g p a b = inspOut g p c s 0 a b ∧ inspU₂ c s a b = inspOut g p c s 1 a b := by
  fin_cases a <;> fin_cases b <;> simp [inspU₁, inspU₂, inspOut]

/-- The mixed equilibrium strategies: the firm preys with probability `x = c/s`, the authority
inspects with probability `y = g/p`. -/
noncomputable def inspMix (g p c s : ℝ) : (i : Fin 2) → S2 2 2 i → ℝ :=
  mp ![c / s, 1 - c / s] ![g / p, 1 - g / p]

/-- **Exercise 11.9 (ii)** (Tirole, p. 431; Answer, p. 455). For `g > 0`, `p > g`, `c > 0`,
`s > c`: there is no pure-strategy equilibrium (if the firm preys the authority inspects, and
then the firm should not prey; if it does not prey there is no inspection, and preying pays);
the unique (mixed) equilibrium has the firm prey with probability `x = c/s` and the authority
inspect with probability `y = g/p` (each party indifferent: `xs = c`, `yp = g`). -/
theorem exercise_11_9_ii {g p c s : ℝ} (hg : 0 < g) (hgp : g < p) (hc : 0 < c) (hcs : c < s) :
    (∀ a b : Fin 2, ¬ IsNashEquilibrium (bimatrix (inspU₁ g p) (inspU₂ c s)) (pp a b)) ∧
      IsMixedNash (bimatrix (inspU₁ g p) (inspU₂ c s)) (inspMix g p c s) ∧
      ∀ τ, IsMixedNash (bimatrix (inspU₁ g p) (inspU₂ c s)) τ → τ = inspMix g p c s := by
  have hp : 0 < p := by linarith
  have hs : 0 < s := by linarith
  have hx0 : 0 < c / s := div_pos hc hs
  have hx1 : c / s < 1 := (div_lt_one hs).2 hcs
  have hy0 : 0 < g / p := div_pos hg hp
  have hy1 : g / p < 1 := (div_lt_one hp).2 hgp
  refine ⟨fun a b h => ?_, ?_, fun τ hτ => ?_⟩
  · rw [bimatrix_isNash_iff] at h
    obtain ⟨h1, h2⟩ := h
    fin_cases a <;> fin_cases b
    · have := h1 1; simp [inspU₁] at this; linarith
    · have := h2 0; simp [inspU₂] at this; linarith
    · have := h2 1; simp [inspU₂] at this; linarith
    · have := h1 0; simp [inspU₁] at this; linarith
  · have hxm : IsMixedStrategy (![c / s, 1 - c / s] : Fin 2 → ℝ) :=
      ⟨fun a => by fin_cases a <;> simp <;> linarith, by simp [Fin.sum_univ_two]⟩
    have hym : IsMixedStrategy (![g / p, 1 - g / p] : Fin 2 → ℝ) :=
      ⟨fun a => by fin_cases a <;> simp <;> linarith, by simp [Fin.sum_univ_two]⟩
    unfold inspMix
    rw [bimatrix_isMixedNash_support _ _ hxm hym]
    refine ⟨fun a _ a' => le_of_eq ?_, fun b _ b' => le_of_eq ?_⟩
    · have e0 : g / p * (g - p) + (1 - g / p) * g = 0 := by field_simp; ring
      fin_cases a <;> fin_cases a' <;> simp [Fin.sum_univ_two, inspU₁, e0]
    · have e0 : c / s * (s - c) + -((1 - c / s) * c) = 0 := by field_simp; ring
      fin_cases b <;> fin_cases b' <;> simp [Fin.sum_univ_two, inspU₂, e0]
  · set x : Fin 2 → ℝ := τ 0
    set y : Fin 2 → ℝ := τ 1
    have hx : IsMixedStrategy x := hτ.1 0
    have hy : IsMixedStrategy y := hτ.1 1
    have hτ' : IsMixedNash (bimatrix (inspU₁ g p) (inspU₂ c s)) (mp x y) := (eq_mp τ) ▸ hτ
    obtain ⟨h1, h2⟩ := (bimatrix_isMixedNash_support _ _ hx hy).1 hτ'
    have hxs : x 0 + x 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2
    have hys : y 0 + y 1 = 1 := by simpa [Fin.sum_univ_two] using hy.2
    have hxn := hx.1
    have hyn := hy.1
    simp only [Fin.sum_univ_two, inspU₁, inspU₂, Matrix.cons_val_zero, Matrix.cons_val_one]
      at h1 h2
    -- firm: `A₀ = y₀(g − p) + y₁ g` from preying, `0` from not preying
    -- authority: `B₀ = x₀(s − c) − x₁ c` from inspecting, `0` from not inspecting
    have hx0pos : 0 < x 0 := by
      by_contra hne
      have hx0 : x 0 = 0 := le_antisymm (not_lt.1 hne) (hxn 0)
      have hx1 : x 1 = 1 := by linarith
      have hy0 : y 0 = 0 := by
        by_contra hne'
        have := h2 0 (lt_of_le_of_ne (hyn 0) (Ne.symm hne')) 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
        rw [hx0, hx1] at this
        linarith
      have := h1 1 (by linarith) 0
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
      rw [hy0, show y 1 = 1 by linarith] at this
      linarith
    have hx1pos : 0 < x 1 := by
      by_contra hne
      have hx1 : x 1 = 0 := le_antisymm (not_lt.1 hne) (hxn 1)
      have hy1 : y 1 = 0 := by
        by_contra hne'
        have := h2 1 (lt_of_le_of_ne (hyn 1) (Ne.symm hne')) 0
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
        rw [hx1, show x 0 = 1 by linarith] at this
        linarith
      have := h1 0 hx0pos 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
      rw [hy1, show y 0 = 1 by linarith] at this
      linarith
    have hA1 := h1 0 hx0pos 1
    have hA2 := h1 1 hx1pos 0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero] at hA1 hA2
    have hyp : y 0 * p = g := by
      have hA : y 0 * (g - p) + y 1 * g = 0 := le_antisymm hA2 hA1
      linear_combination (-1 : ℝ) * hA + g * hys
    have hyv : y 0 = g / p := by rw [eq_div_iff hp.ne']; exact hyp
    have hy0pos : 0 < y 0 := by rw [hyv]; exact hy0
    have hy1pos : 0 < y 1 := by linarith
    have hB1 := h2 0 hy0pos 1
    have hB2 := h2 1 hy1pos 0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero] at hB1 hB2
    have hxs' : x 0 * s = c := by
      have hB : x 0 * (s - c) + x 1 * -c = 0 := le_antisymm hB2 hB1
      linear_combination hB + c * hxs
    have hxv : x 0 = c / s := by rw [eq_div_iff hs.ne']; exact hxs'
    rw [eq_mp τ]
    unfold inspMix
    have ex : τ 0 = ![c / s, 1 - c / s] := by
      funext a; fin_cases a
      · exact hxv
      · change x 1 = 1 - c / s; linarith
    have ey : τ 1 = ![g / p, 1 - g / p] := by
      funext a; fin_cases a
      · exact hyv
      · change y 1 = 1 - g / p; linarith
    rw [ex, ey]
    rfl

/-- **Exercise 11.9 (ii)**, comparative statics (Tirole, p. 431). A higher penalty `p` lowers
the equilibrium probability of inspection `y = g/p` and leaves the probability of predation
`x = c/s` unchanged. -/
theorem exercise_11_9_ii_penalty {g p p' c s : ℝ} (hg : 0 < g) (hgp : g < p) (hpp : p < p') :
    g / p' < g / p ∧ inspMix g p' c s 0 = inspMix g p c s 0 := by
  have hp : 0 < p := by linarith
  exact ⟨div_lt_div_of_pos_left hg hp hpp, rfl⟩

end TIO.GameTheoryManual

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Games of "almost perfect" information: repeated games

Tirole, §11.3.2 (pp. 431-432) and footnotes 10-13. A game of "almost perfect" information is
MWG's multi-stage game with observed actions (`OSHist`, `OSProfile`, `osValue`), and a perfect
equilibrium of the infinitely repeated game is MWG's `IsRepeatedSPNE` (every history starts a
subgame, footnote 11); finite repetition uses MWG's history model of Proposition 9.B.4
(`RHist`, `IsRSPNE`), with period-`t` payoffs discounted by `δ^t` (`scaleNF`).

* **Finite horizon**: a unique one-period equilibrium is repeated `T` times in the unique
  perfect equilibrium (`claim_11_3_p`, MWG Proposition 9.B.4); in the prisoner's dilemma both
  players fink at every date after every history (`claim_11_3_o`, `tpd_unique_mixed_nash`);
  any date-indexed sequence of one-period equilibria is perfect (`footnote_11_12`), but with
  several one-period equilibria there are others: in the twice-repeated prisoner's dilemma
  extended by a "punish" action (`tbkStage`, two pure equilibria, `footnote_11_12_stage`),
  cooperating at date 0, rewarded by the good equilibrium at date 1, is perfect for
  `δ ≥ 1/2` (`footnote_11_12_many`).
* **Infinite horizon** (Figure 11.5 payoffs, `tpdG`): always fink is perfect for every `δ`
  (`claim_11_3_q_a`); grim trigger is perfect iff `δ ≥ 1/5` (`tGrim_spe_iff`, via MWG's
  one-shot deviation principle), with Tirole's computations (`claim_11_3_q_b`); both coexist
  (`claim_11_3_r`), so infinite-horizon equilibria need not be limits of finite-horizon ones
  (`footnote_11_10`).
* **Folk theorem** (footnote 13): MWG's `folk_theorem` (`footnote_11_13`); in the prisoner's
  dilemma the individually rational payoff is `−2` (`footnote_11_13_minimax`), every strictly
  individually rational feasible payoff is sustained for `δ` near 1 (`footnote_11_13_pd`), and
  every perfect-equilibrium payoff is individually rational (`footnote_11_13_pd_ir`).

Departures: the folk-theorem sentence of footnote 13 cites Figure 11.4 (meant: 11.5) and omits
the individual-rationality restriction (`footnote_11_13_counterexample`); the `δ = 1` folk
theorem (Aumann-Shapley, Rubinstein) is a citation, not formalised; footnote 12's "only some of
many equilibria" (Benoit-Krishna) is shown by one instance, not in general.
-/

namespace TIO.GameTheoryManual

open MWG.SimultaneousMoveGames MWG.NoncooperativeGames MWG.DynamicGames MWG.MarketPower
  Function

/-! ### Discounted finite repetition (pp. 431-432) -/

/-- The normal form `N` with all payoffs multiplied by `c` (period-`t` payoffs discounted by
`c = δ^t`). -/
def scaleNF {I : Type*} {S : I → Type*} (c : ℝ) (N : NormalForm I S) : NormalForm I S :=
  ⟨fun i s => c * N.payoff i s⟩

/-- Scaling multiplies expected payoffs. -/
theorem mixedPayoff_scaleNF {I : Type*} [Fintype I] [DecidableEq I] {S : I → Type*}
    [∀ i, Fintype (S i)]
    (c : ℝ) (N : NormalForm I S) (σ : (i : I) → S i → ℝ) (i : I) :
    (scaleNF c N).mixedPayoff σ i = c * N.mixedPayoff σ i := by
  unfold NormalForm.mixedPayoff scaleNF
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-- Multiplying payoffs by `c > 0` does not change the mixed Nash equilibria. -/
theorem isMixedNash_scaleNF {I : Type*} [Fintype I] [DecidableEq I] {S : I → Type*}
    [∀ i, Fintype (S i)] {c : ℝ} (hc : 0 < c) (N : NormalForm I S) (σ : (i : I) → S i → ℝ) :
    IsMixedNash (scaleNF c N) σ ↔ IsMixedNash N σ := by
  simp only [IsMixedNash, mixedPayoff_scaleNF, mul_le_mul_iff_right₀ hc]

/-- **Claim** (Tirole, §11.3.2, p. 432), the general result (MWG, Proposition 9.B.4). If the
one-period game `N` has a unique (mixed) equilibrium `σ`, then in the `T`-period repeated game
with discount factor `δ > 0` (period-`t` payoffs `δ^t Π`) the perfect equilibrium is unique and
is the `T`-fold repetition of `σ`: playing `σ` after every history is perfect, every perfect
equilibrium plays `σ` after every history, and its payoff from date `n` on is
`∑_{n ≤ t < T} δ^t Π^i(σ)`. -/
theorem claim_11_3_p {I : Type*} [Fintype I] [DecidableEq I] {S : I → Type*}
    [∀ i, Fintype (S i)] (N : NormalForm I S) (σ : (i : I) → S i → ℝ)
    (hσ : IsMixedNash N σ ∧ ∀ τ, IsMixedNash N τ → τ = σ) {δ : ℝ} (hδ : 0 < δ) (T : ℕ) :
    IsRSPNE (S := fun _ => S) (fun t => scaleNF (δ ^ t) N) T (fun i _ _ => σ i) ∧
    ∀ F, IsRSPNE (S := fun _ => S) (fun t => scaleNF (δ ^ t) N) T F →
      (∀ n < T, ∀ h : RHist (fun _ => S) n, rstage F n h = σ) ∧
      ∀ n ≤ T, ∀ (h : RHist (fun _ => S) n) i,
        rval (fun t => scaleNF (δ ^ t) N) F i (T - n) n h =
          ∑ t ∈ Finset.Ico n T, δ ^ t * N.mixedPayoff σ i := by
  obtain ⟨hE, hU⟩ := proposition_9_B_4 (S := fun _ => S) (fun t => scaleNF (δ ^ t) N) T
    (fun _ => σ) fun t _ => ⟨(isMixedNash_scaleNF (pow_pos hδ t) N σ).2 hσ.1,
      fun τ hτ => hσ.2 τ ((isMixedNash_scaleNF (pow_pos hδ t) N τ).1 hτ)⟩
  refine ⟨hE, fun F hF => ⟨(hU F hF).1, fun n hn h i => ?_⟩⟩
  rw [(hU F hF).2 n hn h i]
  exact Finset.sum_congr rfl fun t _ => mixedPayoff_scaleNF _ N σ i

/-- The prisoner's dilemma of Figure 11.5 has a unique Nash equilibrium, pure or mixed: both
fink (`F` is strictly dominant, `claim_11_2_d`). -/
theorem tpd_unique_mixed_nash :
    IsMixedNash (bimatrix tpdU₁ tpdU₂) (pureProfile (pp (0 : Fin 2) (0 : Fin 2))) ∧
    ∀ τ, IsMixedNash (bimatrix tpdU₁ tpdU₂) τ → τ = pureProfile (pp (0 : Fin 2) (0 : Fin 2)) := by
  refine ⟨(corollary_8_D_1 _ _).1 ((claim_11_2_d.2.2.1 0 0).2 ⟨rfl, rfl⟩), fun τ hτ => ?_⟩
  set x : Fin 2 → ℝ := τ 0 with hxdef
  set y : Fin 2 → ℝ := τ 1 with hydef
  have hx : IsMixedStrategy x := hτ.1 0
  have hy : IsMixedStrategy y := hτ.1 1
  have hτ' : IsMixedNash (bimatrix tpdU₁ tpdU₂) (mp x y) := (eq_mp τ) ▸ hτ
  obtain ⟨h1, h2⟩ := (bimatrix_isMixedNash_support _ _ hx hy).1 hτ'
  have hx2 : x 0 + x 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2
  have hy2 : y 0 + y 1 = 1 := by simpa [Fin.sum_univ_two] using hy.2
  have hx1 : x 1 = 0 := by
    by_contra hne
    have := h1 1 (lt_of_le_of_ne (hx.1 1) (Ne.symm hne)) 0
    simp only [Fin.sum_univ_two, tpdU₁] at this
    norm_num at this
    linarith [hy.1 0, hy.1 1]
  have hy1 : y 1 = 0 := by
    by_contra hne
    have := h2 1 (lt_of_le_of_ne (hy.1 1) (Ne.symm hne)) 0
    simp only [Fin.sum_univ_two, tpdU₂] at this
    norm_num at this
    linarith [hx.1 0, hx.1 1]
  have hx0 : x 0 = 1 := by linarith
  have hy0 : y 0 = 1 := by linarith
  have ex : x = pureMixed (0 : Fin 2) := by
    funext a; fin_cases a <;> simp [pureMixed, hx0, hx1]
  have ey : y = pureMixed (0 : Fin 2) := by
    funext a; fin_cases a <;> simp [pureMixed, hy0, hy1]
  rw [eq_mp τ, eq_mp (pureProfile (pp (0 : Fin 2) (0 : Fin 2)))]
  change mp x y = mp (pureMixed (0 : Fin 2)) (pureMixed (0 : Fin 2))
  rw [ex, ey]

/-- **Claim** (Tirole, §11.3.2, p. 432). In the prisoner's dilemma repeated `T` times (finite),
with payoffs discounted by `δ > 0`, the unique perfect equilibrium has both players fink at
every date, whatever the history: at date `T` the strategies must form a Nash equilibrium of
the one-period game for any history, and backward induction does the rest. -/
theorem claim_11_3_o {δ : ℝ} (hδ : 0 < δ) (T : ℕ) :
    IsRSPNE (S := fun _ => S2 2 2) (fun t => scaleNF (δ ^ t) (bimatrix tpdU₁ tpdU₂)) T
      (fun i _ _ => pureProfile (pp (0 : Fin 2) (0 : Fin 2)) i) ∧
    ∀ F, IsRSPNE (S := fun _ => S2 2 2) (fun t => scaleNF (δ ^ t) (bimatrix tpdU₁ tpdU₂)) T F →
      ∀ n < T, ∀ h, rstage F n h = pureProfile (pp (0 : Fin 2) (0 : Fin 2)) := by
  obtain ⟨hE, hU⟩ := claim_11_3_p (bimatrix tpdU₁ tpdU₂) _ tpd_unique_mixed_nash hδ T
  exact ⟨hE, fun F hF => (hU F hF).1⟩

/-! ### Sequences of one-period equilibria (footnote 12) -/

/-- Per-period payoffs that depend on the date (the length of the history): `w t` is the
one-period game of date `t` (e.g. `0` after a finite horizon `T`). -/
def seqU {I : Type*} {A : I → Type*} (w : ℕ → I → ((i : I) → A i) → ℝ) :
    I → OSHist A → ((i : I) → A i) → ℝ :=
  fun i h x => w h.length i x

/-- The history-independent profile playing the one-period profile `q t` at date `t`. -/
def seqProfile {I : Type*} {A : I → Type*} (q : ℕ → (i : I) → A i) : OSProfile A :=
  fun i h => q h.length i

/-- The continuation payoff of `seqProfile q` from a history of length `m` is
`∑ₙ δⁿ w_{m+n}(q_{m+n})`; it depends on the history only through its length. -/
theorem osValue_seqProfile {I : Type*} {A : I → Type*} (w : ℕ → I → ((i : I) → A i) → ℝ)
    (δ : ℝ) (q : ℕ → (i : I) → A i) (h : OSHist A) (i : I) :
    osValue (seqU w) δ (seqProfile q) h i =
      ∑' n : ℕ, δ ^ n * w (h.length + n) i (q (h.length + n)) := by
  unfold osValue
  refine tsum_congr fun n => ?_
  have hp : osPlay (seqProfile q) (osPath (seqProfile q) h n) = q (h.length + n) := by
    funext j
    simp [osPlay, seqProfile, osPath_length]
  rw [hp]
  simp [seqU, osPath_length]

/-- **Footnote 12** (Tirole, p. 432), the precise part. In a repeated game with discount factor
`δ ∈ [0, 1)` and bounded one-period payoffs that may vary with the date (a finite horizon `T`
is the case `w t = 0` for `t ≥ T`), playing at each date `t` a Nash equilibrium `q t` of the
date-`t` game, whatever the history, is a perfect equilibrium. (That such combinations are only
some of many equilibria when the one-period game has several equilibria — Benoit and Krishna
1985 — is shown by the instance `footnote_11_12_many`.) -/
theorem footnote_11_12 {I : Type*} [DecidableEq I] {A : I → Type*}
    {w : ℕ → I → ((i : I) → A i) → ℝ} {δ M : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hw : ∀ t i x, |w t i x| ≤ M) (q : ℕ → (i : I) → A i)
    (hq : ∀ t i a, w t i (update (q t) i a) ≤ w t i (q t)) :
    ∀ i (τ : OSHist A → A i) h,
      osValue (seqU w) δ (update (seqProfile q) i τ) h i ≤
        osValue (seqU w) δ (seqProfile q) h i := by
  have hu : ∀ i h x, |seqU w i h x| ≤ M := fun i h x => hw _ _ _
  rw [oneShot_deviation_principle_discounted_iff hδ0 hδ1 hu]
  intro i h a
  have hp : osPlay (seqProfile q) h = q h.length := by
    funext j; rfl
  rw [osValue_succ hδ0 hδ1 hu (seqProfile q) h i, hp]
  have e : osValue (seqU w) δ (seqProfile q) (update (q h.length) i a :: h) i =
      osValue (seqU w) δ (seqProfile q) (q h.length :: h) i := by
    rw [osValue_seqProfile, osValue_seqProfile]
    rfl
  rw [e]
  have := hq h.length i a
  simp only [seqU]
  linarith

/-! ### Footnote 12: perfect equilibria that are not combinations of one-period equilibria -/

/-- Footnote 12 instance: the prisoner's dilemma of Figure 11.5 (`0` = fink, `1` = cooperate)
extended by a third action `2` ("punish", Benoit-Krishna style); row player's payoff
`tbkU a b` when he plays `a` and the rival plays `b`. -/
def tbkU : Fin 3 → Fin 3 → ℝ := ![![-2, 3, -3], ![-3, 2, -3], ![-3, -3, 0]]

/-- The symmetric one-period game with payoffs `tbkU`. -/
def tbkStage : NormalForm (Fin 2) (fun _ => Fin 3) :=
  ⟨fun i x => if i = 0 then tbkU (x 0) (x 1) else tbkU (x 1) (x 0)⟩

/-- The two-period game (dates `0` and `1`; payoffs `0` from date `2` on), with date-dependent
one-period payoffs as in `seqU`. -/
def tbkW (t : ℕ) (i : Fin 2) (x : Fin 2 → Fin 3) : ℝ := if t < 2 then tbkStage.payoff i x else 0

/-- The profile: cooperate at date 0; at date 1 both play `2` if both cooperated at date 0,
both fink otherwise. -/
def tbkPlay : OSHist (fun _ : Fin 2 => Fin 3) → Fin 3
  | [] => 1
  | [x] => if x = (fun _ => 1) then 2 else 0
  | _ :: _ :: _ => 0

/-- The profile `tbkPlay` for both players. -/
def tbkProfile : OSProfile (fun _ : Fin 2 => Fin 3) := fun _ h => tbkPlay h

theorem tbkW_bound (t : ℕ) (i : Fin 2) (x : Fin 2 → Fin 3) : |tbkW t i x| ≤ 3 := by
  unfold tbkW tbkStage
  split_ifs <;> simp only [abs_zero] <;> try norm_num
  all_goals
    generalize x 0 = a
    generalize x 1 = b
    fin_cases a <;> fin_cases b <;> norm_num [tbkU] <;> split_ifs <;> norm_num

/-- **Footnote 12** (Tirole, p. 432), the stage game: the extended prisoner's dilemma has
(at least) two pure Nash equilibria, both fink and both punish, and mutual cooperation is not
an equilibrium. -/
theorem footnote_11_12_stage :
    IsNashEquilibrium tbkStage (fun _ => 0) ∧ IsNashEquilibrium tbkStage (fun _ => 2) ∧
    ¬ IsNashEquilibrium tbkStage (fun _ => 1) := by
  refine ⟨fun i a => ?_, fun i a => ?_, fun h => ?_⟩
  · fin_cases i <;> fin_cases a <;> norm_num [tbkStage, tbkU, update]
  · fin_cases i <;> fin_cases a <;> norm_num [tbkStage, tbkU, update]
  · have := h 0 0
    norm_num [tbkStage, tbkU, update] at this

theorem tbk_hu : ∀ (i : Fin 2) (h : OSHist (fun _ : Fin 2 => Fin 3)) x, |seqU tbkW i h x| ≤ 3 :=
  fun i h x => tbkW_bound h.length i x

/-- From date 2 on all payoffs are zero. -/
theorem tbk_value_long (δ : ℝ) (σ : OSProfile (fun _ : Fin 2 => Fin 3))
    (h : OSHist (fun _ : Fin 2 => Fin 3)) (hh : 2 ≤ h.length) (i : Fin 2) :
    osValue (seqU tbkW) δ σ h i = 0 := by
  unfold osValue
  have : ∀ n, ¬ (osPath σ h n).length < 2 := fun n => by rw [osPath_length]; omega
  simp [seqU, tbkW, this]

/-- The continuation payoff of `tbkProfile` after a date-0 profile `y`. -/
theorem tbk_value_one {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (y : Fin 2 → Fin 3) (i : Fin 2) :
    osValue (seqU tbkW) δ tbkProfile [y] i =
      tbkStage.payoff i (fun _ => if y = (fun _ => 1) then 2 else 0) := by
  rw [osValue_succ hδ0 hδ1 tbk_hu, tbk_value_long δ _ _ (by simp)]
  simp only [mul_zero, add_zero, seqU, tbkW, List.length_singleton]
  rfl

/-- **Footnote 12** (Tirole, p. 432). "The combinations of one-period equilibria are only some
of many equilibria if the one-period game has multiple equilibria": in the twice-repeated
extended prisoner's dilemma (`tbkStage`, which has the two equilibria of
`footnote_11_12_stage`) with `δ ∈ [1/2, 1)`, the profile "cooperate at date 0; at date 1 punish
(the good equilibrium) after mutual cooperation and fink (the bad one) otherwise" is perfect
(no player gains by any change of strategy at any history), although its date-0 profile is not
a one-period equilibrium; so it is not a combination of one-period equilibria. -/
theorem footnote_11_12_many {δ : ℝ} (hδ : 1 / 2 ≤ δ) (hδ1 : δ < 1) :
    (∀ i (τ : OSHist (fun _ : Fin 2 => Fin 3) → Fin 3) h,
      osValue (seqU tbkW) δ (update tbkProfile i τ) h i ≤
        osValue (seqU tbkW) δ tbkProfile h i) ∧
    ¬ IsNashEquilibrium tbkStage (osPlay tbkProfile []) := by
  have hδ0 : 0 ≤ δ := by linarith
  refine ⟨(oneShot_deviation_principle_discounted_iff hδ0 hδ1 tbk_hu tbkProfile).2 ?_,
    footnote_11_12_stage.2.2⟩
  intro i h a
  rcases h with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · rw [osValue_succ hδ0 hδ1 tbk_hu tbkProfile [] i, tbk_value_one hδ0 hδ1,
      tbk_value_one hδ0 hδ1]
    have hp : osPlay tbkProfile [] = fun _ => 1 := rfl
    rw [hp]
    simp only [seqU, tbkW, List.length_nil]
    fin_cases i <;> fin_cases a <;> norm_num [tbkStage, tbkU, update, funext_iff] <;> linarith
  · rw [osValue_succ hδ0 hδ1 tbk_hu tbkProfile [x] i, tbk_value_long δ _ _ (by simp),
      tbk_value_long δ _ _ (by simp)]
    simp only [mul_zero, add_zero, seqU, tbkW, List.length_singleton, Nat.one_lt_two,
      ↓reduceIte]
    have hp : osPlay tbkProfile [x] = fun _ => if x = (fun _ => 1) then 2 else 0 := rfl
    rw [hp]
    split_ifs
    · exact footnote_11_12_stage.2.1 i a
    · exact footnote_11_12_stage.1 i a
  · rw [osValue_succ hδ0 hδ1 tbk_hu tbkProfile (x :: y :: rest) i,
      tbk_value_long δ _ _ (by simp), tbk_value_long δ _ _ (by simp)]
    simp [seqU, tbkW]

/-! ### The infinitely repeated prisoner's dilemma (p. 432) -/

/-- The prisoner's dilemma of Figure 11.5 as a stage game on action profiles (`0 = F`,
`1 = C`). -/
def tpdG (i : Fin 2) (x : Fin 2 → Fin 2) : ℝ :=
  if i = 0 then tpdU₁ (x 0) (x 1) else tpdU₂ (x 0) (x 1)

theorem tpdU_bound (a b : Fin 2) : |tpdU₁ a b| ≤ 3 ∧ |tpdU₂ a b| ≤ 3 := by
  fin_cases a <;> fin_cases b <;> norm_num [tpdU₁, tpdU₂, abs_le]

theorem tpdG_bound (i : Fin 2) (x : Fin 2 → Fin 2) : |tpdG i x| ≤ 3 := by
  unfold tpdG
  split_ifs
  · exact (tpdU_bound _ _).1
  · exact (tpdU_bound _ _).2

/-- Both players fink. -/
def tFink : Fin 2 → Fin 2 := fun _ => 0

/-- Fink at every date whatever the history (MWG's Nash reversion profile with the constant
path `(F, F)`). -/
noncomputable def tFinkForever : OSProfile fun _ : Fin 2 => Fin 2 :=
  nashReversion (fun _ => tFink) tFink

/-- **Claim** (Tirole, §11.3.2, p. 432). In the infinitely repeated prisoner's dilemma, both
players finking at each period whatever the history is still a perfect equilibrium, for every
`δ ∈ [0, 1)`: future outcomes do not depend on current play, so each player maximises his
instantaneous payoff by finking. -/
theorem claim_11_3_q_a {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsRepeatedSPNE tpdG δ tFinkForever ∧ ∀ h, osPlay tFinkForever h = tFink := by
  refine ⟨stage_nash_spne hδ0 hδ1 tpdG_bound fun i a => ?_, fun h => ?_⟩
  · fin_cases i <;> fin_cases a <;> simp [tpdG, tFink, tpdU₁, tpdU₂] <;> norm_num
  · funext j
    simp only [osPlay, tFinkForever, nashReversion]
    split_ifs <;> rfl

/-- Both players have cooperated at every date so far. -/
def tClean (h : OSHist fun _ : Fin 2 => Fin 2) : Bool := h.all fun x => decide (x = fun _ => 1)

/-- **Grim trigger** (Tirole, §11.3.2, p. 432): cooperate at date `t` iff both players have
always cooperated between dates `1` and `t − 1` (in particular, cooperate at date 1). -/
def tGrim : OSProfile fun _ : Fin 2 => Fin 2 := fun _ h => if tClean h then 1 else 0

theorem tGrim_play_clean {h : OSHist fun _ : Fin 2 => Fin 2} (hc : tClean h = true) :
    osPlay tGrim h = fun _ => 1 := by
  funext j; simp [osPlay, tGrim, hc]

theorem tGrim_play_dirty {h : OSHist fun _ : Fin 2 => Fin 2} (hc : tClean h = false) :
    osPlay tGrim h = fun _ => 0 := by
  funext j; simp [osPlay, tGrim, hc]

theorem tClean_cons (x : Fin 2 → Fin 2) (h : OSHist fun _ : Fin 2 => Fin 2) :
    tClean (x :: h) = (decide (x = fun _ => 1) && tClean h) := by
  simp [tClean]

/-- On the cooperative path the grim-trigger value is `2(1 + δ + δ² + ⋯) = 2/(1 − δ)`. -/
theorem tGrim_value_clean {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {h : OSHist fun _ : Fin 2 => Fin 2} (hc : tClean h = true) (i : Fin 2) :
    osValue (stageU tpdG) δ tGrim h i = 2 / (1 - δ) := by
  have hpath : ∀ n (h : OSHist fun _ : Fin 2 => Fin 2), tClean h = true →
      tClean (osPath tGrim h n) = true := by
    intro n
    induction n with
    | zero => intro h hc; exact hc
    | succ n ih =>
      intro h hc
      refine ih _ ?_
      rw [tClean_cons, tGrim_play_clean hc, hc]
      simp
  have hterm : ∀ n, δ ^ n * stageU tpdG i (osPath tGrim h n)
      (osPlay tGrim (osPath tGrim h n)) = 2 * δ ^ n := by
    intro n
    rw [tGrim_play_clean (hpath n h hc)]
    fin_cases i <;> simp [stageU, tpdG, tpdU₁, tpdU₂] <;> ring
  unfold osValue
  simp only [hterm]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hδ0 hδ1, div_eq_mul_inv]

/-- After any deviation the grim-trigger value is `−2/(1 − δ)` (fink forever). -/
theorem tGrim_value_dirty {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {h : OSHist fun _ : Fin 2 => Fin 2} (hc : tClean h = false) (i : Fin 2) :
    osValue (stageU tpdG) δ tGrim h i = -2 / (1 - δ) := by
  have hpath : ∀ n (h : OSHist fun _ : Fin 2 => Fin 2), tClean h = false →
      tClean (osPath tGrim h n) = false := by
    intro n
    induction n with
    | zero => intro h hc; exact hc
    | succ n ih =>
      intro h hc
      refine ih _ ?_
      rw [tClean_cons, hc]
      simp
  have hterm : ∀ n, δ ^ n * stageU tpdG i (osPath tGrim h n)
      (osPlay tGrim (osPath tGrim h n)) = -2 * δ ^ n := by
    intro n
    rw [tGrim_play_dirty (hpath n h hc)]
    fin_cases i <;> simp [stageU, tpdG, tpdU₁, tpdU₂] <;> ring
  unfold osValue
  simp only [hterm]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hδ0 hδ1, div_eq_mul_inv]

/-- **Claim** (Tirole, §11.3.2, p. 432), exact form. In the infinitely repeated prisoner's
dilemma with `δ ∈ [0, 1)`, grim trigger is a perfect equilibrium iff `δ ≥ 1/5`: by the one-shot
deviation principle (MWG) only a one-period deviation matters, and the only one that can gain is
finking on the cooperative path, which yields `3 − 2δ/(1 − δ)` against `2/(1 − δ)`. -/
theorem tGrim_spe_iff {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsRepeatedSPNE tpdG δ tGrim ↔ 1 / 5 ≤ δ := by
  have h1 : 0 < 1 - δ := by linarith
  have hb : ∀ i h x, |stageU tpdG i h x| ≤ 3 := fun i _ x => tpdG_bound i x
  unfold IsRepeatedSPNE
  rw [oneShot_deviation_principle_discounted_iff hδ0 hδ1 hb]
  have hinv : (1 - δ)⁻¹ * (1 - δ) = 1 := inv_mul_cancel₀ h1.ne'
  constructor
  · intro hos
    have := hos 0 [] 0
    have hc : tClean ([] : OSHist fun _ : Fin 2 => Fin 2) = true := rfl
    rw [tGrim_value_clean hδ0 hδ1 hc, tGrim_play_clean hc] at this
    have hd : tClean (update (fun _ : Fin 2 => (1 : Fin 2)) 0 0 :: []) = false := by
      rw [tClean_cons]
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      left
      intro he
      have := congrFun he 0
      simp at this
    rw [tGrim_value_dirty hδ0 hδ1 hd] at this
    have hs : stageU tpdG 0 [] (update (fun _ : Fin 2 => (1 : Fin 2)) 0 0) = 3 := by
      simp [stageU, tpdG, tpdU₁]
    rw [hs, div_eq_mul_inv, div_eq_mul_inv] at this
    nlinarith [inv_pos.2 h1]
  · intro hδ i h a
    cases hc : tClean h with
    | false =>
      have hd : tClean (update (osPlay tGrim h) i a :: h) = false := by
        rw [tClean_cons, hc]; simp
      rw [tGrim_value_dirty hδ0 hδ1 hc, tGrim_value_dirty hδ0 hδ1 hd]
      have hs : stageU tpdG i h (update (osPlay tGrim h) i a) ≤ -2 := by
        rw [tGrim_play_dirty hc]
        fin_cases i <;> fin_cases a <;> simp [stageU, tpdG, tpdU₁, tpdU₂] <;> norm_num
      have e1 : -2 / (1 - δ) * (1 - δ) = -2 := div_mul_cancel₀ _ h1.ne'
      nlinarith
    | true =>
      rw [tGrim_play_clean hc]
      rcases Fin.exists_fin_two.1 ⟨a, rfl⟩ with ha | ha <;> subst ha
      · have hd : tClean (update (fun _ : Fin 2 => (1 : Fin 2)) i 0 :: h) = false := by
          rw [tClean_cons]
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
          left
          intro he
          have := congrFun he i
          simp at this
        rw [tGrim_value_clean hδ0 hδ1 hc, tGrim_value_dirty hδ0 hδ1 hd]
        have hs : stageU tpdG i h (update (fun _ : Fin 2 => (1 : Fin 2)) i 0) = 3 := by
          fin_cases i <;> simp [stageU, tpdG, tpdU₁, tpdU₂]
        rw [hs, div_eq_mul_inv, div_eq_mul_inv]
        nlinarith [inv_pos.2 h1]
      · have hu : update (fun _ : Fin 2 => (1 : Fin 2)) i 1 = fun _ => 1 := by
          funext j; by_cases hj : j = i
          · subst hj; simp
          · simp [update_of_ne hj]
        have hd : tClean ((fun _ : Fin 2 => (1 : Fin 2)) :: h) = true := by
          rw [tClean_cons, hc]; simp
        rw [hu, tGrim_value_clean hδ0 hδ1 hc, tGrim_value_clean hδ0 hδ1 hd]
        have hs : stageU tpdG i h (fun _ => 1) = 2 := by
          fin_cases i <;> simp [stageU, tpdG, tpdU₁, tpdU₂]
        rw [hs]
        have e2 : 2 / (1 - δ) * (1 - δ) = 2 := div_mul_cancel₀ 2 h1.ne'
        nlinarith

/-- **Claim** (Tirole, §11.3.2, p. 432). The grim-trigger strategies form a perfect equilibrium
if `δ > 1/5`: on the cooperative path a player gets `2(1 + δ + δ² + ⋯) = 2/(1 − δ)`; finking
at date `t` gives `3 − 2(δ + δ² + ⋯) = 3 − 2δ/(1 − δ) = (3 − 5δ)/(1 − δ)`, and
`2/(1 − δ) > (3 − 5δ)/(1 − δ)` amounts to `δ > 1/5`. Both players cooperate at every date.
(At `δ = 1/5` the strategies are still perfect, by indifference: `tGrim_spe_iff`.) -/
theorem claim_11_3_q_b {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (1 / 5 < δ → IsRepeatedSPNE tpdG δ tGrim) ∧
    (∀ i, osValue (stageU tpdG) δ tGrim [] i = 2 / (1 - δ)) ∧
    (∀ i, osValue (stageU tpdG) δ tGrim [] i = ∑' n : ℕ, 2 * δ ^ n) ∧
    3 - 2 * δ / (1 - δ) = (3 - 5 * δ) / (1 - δ) ∧
    ((3 - 5 * δ) / (1 - δ) < 2 / (1 - δ) ↔ 1 / 5 < δ) ∧
    ∀ t : ℕ, osPlay tGrim (List.replicate t fun _ => 1) = fun _ => 1 := by
  have h1 : 0 < 1 - δ := by linarith
  have hc : tClean ([] : OSHist fun _ : Fin 2 => Fin 2) = true := rfl
  refine ⟨fun h => (tGrim_spe_iff hδ0 hδ1).2 h.le, fun i => tGrim_value_clean hδ0 hδ1 hc i,
    fun i => ?_, ?_, ?_, fun t => tGrim_play_clean ?_⟩
  · rw [tGrim_value_clean hδ0 hδ1 hc, tsum_mul_left, tsum_geometric_of_lt_one hδ0 hδ1,
      div_eq_mul_inv]
  · field_simp
    ring
  · rw [div_lt_div_iff_of_pos_right h1]
    constructor <;> intro h <;> linarith
  · induction t with
    | zero => rfl
    | succ t ih => rw [List.replicate_succ, tClean_cons, ih]; simp

/-- **Footnote 10** (Tirole, p. 431), an instance from §11.3.2. Infinite-horizon games may have
equilibria other than the limits of finite-horizon equilibria: in the prisoner's dilemma every
finite repetition has the unique perfect equilibrium "always fink" (`claim_11_3_o`), whereas for
`δ ≥ 1/5` the infinitely repeated game also has the grim-trigger perfect equilibrium, in which
both players cooperate at every date. -/
theorem footnote_11_10 {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδ : 1 / 5 ≤ δ) :
    (∀ T : ℕ, ∀ F, IsRSPNE (S := fun _ => S2 2 2)
      (fun t => scaleNF (δ ^ t) (bimatrix tpdU₁ tpdU₂)) T F →
      ∀ n < T, ∀ h, rstage F n h = pureProfile (pp (0 : Fin 2) (0 : Fin 2))) ∧
    IsRepeatedSPNE tpdG δ tGrim ∧ osPlay tGrim [] = fun _ => 1 :=
  ⟨fun T => (claim_11_3_o hδ0 T).2, (tGrim_spe_iff hδ0.le hδ1).2 hδ,
    (claim_11_3_q_b hδ0.le hδ1).2.2.2.2.2 0⟩

/-- **Claim** (Tirole, §11.3.2, p. 432). There are many other equilibria for the infinite
horizon: for every `δ ∈ [1/5, 1)` both "always fink" and grim trigger are perfect equilibria of
the infinitely repeated prisoner's dilemma, with different outcomes (`(F, F)` and `(C, C)` at
date 1). The exact characterisation for `δ` near `1` is the folk theorem (`footnote_11_13`). -/
theorem claim_11_3_r {δ : ℝ} (hδ1 : δ < 1) (hδ : 1 / 5 ≤ δ) :
    IsRepeatedSPNE tpdG δ tFinkForever ∧ IsRepeatedSPNE tpdG δ tGrim ∧
      osPlay tFinkForever [] ≠ osPlay tGrim [] := by
  have hδ0 : 0 ≤ δ := by linarith
  refine ⟨(claim_11_3_q_a hδ0 hδ1).1, (tGrim_spe_iff hδ0 hδ1).2 hδ, ?_⟩
  rw [(claim_11_3_q_a hδ0 hδ1).2, tGrim_play_clean rfl]
  intro h
  have := congrFun h 0
  simp [tFink] at this

/-! ### The folk theorem (footnote 13) -/

/-- **Footnote 13** (Tirole, p. 432). In the prisoner's dilemma the individually rational payoff
`min_{a_{−i}} max_{a_i} Π^i(a_i, a_{−i})` of each player is `−2`, the payoff of the one-period
equilibrium `(F, F)`. -/
theorem footnote_11_13_minimax (i : Fin 2) :
    minimaxValue tpdG i = -2 ∧ tpdG i tFink = -2 ∧ bestReplyValue tpdG i tFink = -2 := by
  have hlow : ∀ x, -2 ≤ bestReplyValue tpdG i x := by
    intro x
    refine le_trans ?_ (le_bestReplyValue tpdG_bound i x 0)
    fin_cases i
    · have e : tpdG 0 (update x 0 0) = tpdU₁ 0 (x 1) := by simp [tpdG]
      change -2 ≤ tpdG 0 (update x 0 0)
      rw [e]
      generalize x 1 = b
      fin_cases b <;> norm_num [tpdU₁]
    · have e : tpdG 1 (update x 1 0) = tpdU₂ (x 0) 0 := by simp [tpdG]
      change -2 ≤ tpdG 1 (update x 1 0)
      rw [e]
      generalize x 0 = b
      fin_cases b <;> norm_num [tpdU₂]
  have hF : bestReplyValue tpdG i tFink = -2 := by
    refine le_antisymm ?_ (hlow _)
    refine ciSup_le fun a => ?_
    fin_cases i <;> fin_cases a <;> simp [tpdG, tFink, tpdU₁, tpdU₂] <;> norm_num
  refine ⟨le_antisymm ?_ (le_ciInf hlow), by fin_cases i <;> simp [tpdG, tFink, tpdU₁, tpdU₂], hF⟩
  rw [← hF]
  exact ciInf_le ⟨-2, fun _ ⟨x, hx⟩ => hx ▸ hlow x⟩ tFink

/-- **Footnote 13** (Tirole, p. 432; Fudenberg and Maskin 1986), in MWG's form (Proposition
12.AA.5, two players, pure strategies): if the individually rational payoffs are attained, every
feasible payoff (a convex combination, with positive weights, of payoffs of pure profiles)
strictly above them is the average payoff of a perfect equilibrium of the infinitely repeated
game for all `δ` close enough to `1`. -/
theorem footnote_11_13 {A : Fin 2 → Type*} {g : Fin 2 → ((i : Fin 2) → A i) → ℝ} {M : ℝ}
    (hg : ∀ i x, |g i x| ≤ M) (xs : Fin 2 → (i : Fin 2) → A i)
    (hxs : ∀ i, bestReplyValue g i (xs i) = minimaxValue g i) {n : ℕ}
    (a : Fin (n + 1) → (i : Fin 2) → A i) (wt : Fin (n + 1) → ℝ) (hwt : ∀ l, 0 < wt l)
    (hsum : ∑ l, wt l = 1) (v : Fin 2 → ℝ) (hv : ∀ i, v i = ∑ l, wt l * g i (a l))
    (hIR : ∀ i, minimaxValue g i < v i) :
    ∃ δ₀ < 1, ∀ δ, δ₀ < δ → δ < 1 → ∃ σ : OSProfile A,
      IsRepeatedSPNE g δ σ ∧ ∀ i, (1 - δ) * osValue (stageU g) δ σ [] i = v i :=
  folk_theorem hg xs hxs a wt hwt hsum v hv hIR

/-- **Footnote 13** (Tirole, p. 432), the prisoner's dilemma, corrected. Every convex combination
(with positive weights) of payoff couples of Figure 11.5 in which each player gets more than his
individually rational payoff `−2` is the average payoff of a perfect equilibrium for all `δ`
close enough to `1`. -/
theorem footnote_11_13_pd {n : ℕ} (a : Fin (n + 1) → Fin 2 → Fin 2) (wt : Fin (n + 1) → ℝ)
    (hwt : ∀ l, 0 < wt l) (hsum : ∑ l, wt l = 1) (v : Fin 2 → ℝ)
    (hv : ∀ i, v i = ∑ l, wt l * tpdG i (a l)) (hIR : ∀ i, -2 < v i) :
    ∃ δ₀ < 1, ∀ δ, δ₀ < δ → δ < 1 → ∃ σ : OSProfile fun _ : Fin 2 => Fin 2,
      IsRepeatedSPNE tpdG δ σ ∧ ∀ i, (1 - δ) * osValue (stageU tpdG) δ σ [] i = v i :=
  footnote_11_13 tpdG_bound (fun _ => tFink)
    (fun i => by rw [(footnote_11_13_minimax i).1, (footnote_11_13_minimax i).2.2]) a wt hwt hsum
    v hv (fun i => by rw [(footnote_11_13_minimax i).1]; exact hIR i)

/-- **Footnote 13** (Tirole, p. 432), the converse in the prisoner's dilemma (MWG, p. 421): every
perfect-equilibrium average payoff is individually rational, at least `−2` for each player
(after every history). -/
theorem footnote_11_13_pd_ir {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : OSProfile fun _ : Fin 2 => Fin 2} (hσ : IsRepeatedSPNE tpdG δ σ) (h : OSHist _)
    (i : Fin 2) : -2 ≤ (1 - δ) * osValue (stageU tpdG) δ σ h i := by
  rw [← (footnote_11_13_minimax i).1]
  exact minimax_le_spne_value hδ0 hδ1 tpdG_bound hσ i h

/-- **Correction** (Tirole, footnote 13, p. 432). "The set of equilibrium payoffs in the
infinitely repeated game is thus the set of convex combinations of the four payoff couples of
figure 11.4" is wrong as printed (the prisoner's dilemma is Figure 11.5, and the set must be
restricted to individually rational payoffs): `(3, −3)`, the payoff couple of `(F, C)`, is such a
convex combination, but it is not a perfect-equilibrium average payoff for any `δ ∈ [0, 1)`,
since player 2 would get less than `−2`. -/
theorem footnote_11_13_counterexample :
    (tpdG 0 ![0, 1] = 3 ∧ tpdG 1 ![0, 1] = -3) ∧
    ∀ δ, 0 ≤ δ → δ < 1 → ¬ ∃ σ : OSProfile fun _ : Fin 2 => Fin 2,
      IsRepeatedSPNE tpdG δ σ ∧ (1 - δ) * osValue (stageU tpdG) δ σ [] 1 = -3 := by
  refine ⟨⟨by simp [tpdG, tpdU₁], by simp [tpdG, tpdU₂]⟩, fun δ hδ0 hδ1 ⟨σ, hσ, hv⟩ => ?_⟩
  have := footnote_11_13_pd_ir hδ0 hδ1 hσ [] 1
  linarith

end TIO.GameTheoryManual

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Bayesian equilibrium

Tirole, §11.4 (pp. 432-436), footnotes 14-19, Figures 11.8-11.9, Exercises 11.10-11.11 with their
Answers and footnote 40 (pp. 455-456).

* **Tirole's definition** of a Bayesian equilibrium (p. 433: each type maximises
  `∑_{t_{−i}} p_i(t_{−i} | t_i) Π^i(a_1*(t_1), …, a_i, …, a_n*(t_n), t)`), stated for MWG's
  finite-type `BayesianGame` with the conditional probabilities `tCondProb`
  (`IsTBayesEq`, `condPayoff_eq_tCondProb`), and bridged to MWG's Definition 8.E.1
  (`isTBayesEq_iff`, through MWG's Proposition 8.E.1).
* **Incarnations** (`claim_11_4_a`): a profile is a Bayesian equilibrium iff it is a Nash
  equilibrium of the `∑_i |T_i|`-player game `bayesAgentForm` of the pairs `(i, t_i)`.
  Existence of a mixed Bayesian equilibrium is MWG's `exists_mixed_BNE` (`claim_11_4_exists`).
* **Example 1, Game 4** (Figure 11.8, `figure_11_8`, `game4`): each type of player 2 has a
  dominant strategy, player 1 then plays `U`, and this is the unique Bayesian equilibrium
  (`claim_11_4_b`, `claim_11_4_b_unique`).
* **Example 2**, Cournot with a privately known cost (`cournot2`): the reaction functions
  (`claim_11_4_c`) and the unique Bayesian equilibrium `q_1 = 1/3`, `q_2^L = 11/24`,
  `q_2^H = 5/24` on nonnegative outputs (`claim_11_4_d`), also as the unique Nash equilibrium
  of the three-player game of incarnations (`claim_11_4_d_threePlayer`).
* **Continuum of types** (Mathlib interval integrals; `IsTSymBayesEq` is a symmetric Bayesian
  equilibrium): **Example 3**, the first-price auction with uniform valuations:
  `Prob{b_j < b} = Φ(b)` (`claim_11_4_e`), the first-order condition and the differential
  equation (`claim_11_4_f`), `b*(t) = t/2` is a Bayesian equilibrium, every type's bid being
  globally optimal against every real deviation (`claim_11_4_g`, bridged to MWG's Exercise
  8.E.2 by `claim_11_4_g_mwg`), and the unique one among linear bid functions
  (`claim_11_4_g_linear_unique`); footnote 18's uniqueness holds among strictly increasing bid
  functions differentiable on `(0, 1)` with `b(0) = 0` (`footnote_11_18_unique`, via the
  linear differential equation of `fb_ode_unique`).
* **Exercise 11.10** (`n` bidders, `F(t) = t^α`): `b(t) = (n − 1)αt/((n − 1)α + 1)` is a
  Bayesian equilibrium (`exercise_11_10`, weighted AM-GM), tending to `t` as `n → ∞`
  (`exercise_11_10_limit`); Answer 11.10's first-order condition and `k = 1 + 1/(α(n − 1))`
  (`answer_11_10_foc`, `answer_11_10`); every equilibrium in the same regularity class is this
  linear one (`exercise_11_10_unique`).
* **Exercise 11.11** (common value `θ = x_1 + x_2`): the winner's expected payoff
  `x_i + E[x_j | x_j ≤ Φ(b_i)] − b_i ≤ x_i + ½ − b_i` (`exercise_11_11_i`, equality at the top,
  `exercise_11_11_i_not_strict`), the objective of (ii) (`exercise_11_11_ii`), the equilibrium
  `b(x) = x` (`exercise_11_11_iii`), Answer (iii) (`answer_11_11_iii`) and footnote 40's
  monotonicity argument (`footnote_11_40`, `footnote_11_40_auction`).
* **Example 4**, purification in "grab the dollar" (Figure 11.9): pure equilibria are
  asymmetric and the only symmetric one is the ½-½ mixture (`claim_11_4_h`); with types
  uniform on `[−ε, ε]` "invest iff `t ≥ 0`" is a Bayesian equilibrium with unique best actions
  for `t ≠ 0` (`claim_11_4_i`), inducing investment with probability ½ for every `ε`
  (`claim_11_4_j`).

Departures (see the corrections file): player 1's single type in Examples 1-2 is `Fin 1`;
outputs in Example 2 are nonnegative; in the `n`-bidder auction ties are dropped from the
winning probability (they have probability zero, `fbTie_eq_zero`); Exercise 11.11 (i) holds
with `≤`, strictly only when `Φ(b_i) < 1`; "the bid function is linear" (Exercise 11.10) and
uniqueness of the first-bid equilibrium (footnote 18, Maskin-Riley) are proved among strictly
increasing bid functions differentiable on `(0, 1)` with `b(0) = 0` (the general theorem, for
any measurable strategy with random tie-breaking, is in `AuctionUniqueness`); "converges" in
Example 4 is the statement that the induced investment probability equals ½ for every `ε`.
-/

namespace TIO.GameTheoryManual

open MWG.SimultaneousMoveGames MWG.NoncooperativeGames Function

/-! ### Tirole's definition of a Bayesian equilibrium (p. 433) -/

variable {I : Type*} {S Θ : I → Type*} [Fintype I] [DecidableEq I] [∀ i, Fintype (Θ i)]
  [∀ i, DecidableEq (Θ i)]

/-- **Definition** (Tirole, §11.4.1, p. 433). Player `i`'s conditional probability
`p_i(t_{−i} | t_i)` of the type profile `θ` (whose `i`-th entry is `t_i`) given his own type. -/
noncomputable def tCondProb (G : BayesianGame I S Θ) (i : I) (θ : (j : I) → Θ j) : ℝ :=
  G.prior θ / G.typeProb i (θ i)

/-- **Definition** (Tirole, §11.4.2, p. 433). The expected payoff of type `t` of player `i`
who plays `a` when the others follow `s`, written with Tirole's conditional probabilities:
`∑_{t_{−i}} p_i(t_{−i} | t_i) Π^i(a_1*(t_1), …, a, …, a_n*(t_n), t_1, …, t_n)`; it is MWG's
conditional payoff (8.E.2). -/
theorem condPayoff_eq_tCondProb (G : BayesianGame I S Θ) (s : (i : I) → Θ i → S i) (i : I)
    (t : Θ i) (a : S i) :
    G.condPayoff s i t a = ∑ θ ∈ Finset.univ.filter (fun θ : (j : I) → Θ j => θ i = t),
      tCondProb G i θ * G.payoff i (update (BayesianGame.play s θ) i a) θ := by
  unfold BayesianGame.condPayoff BayesianGame.typeGain
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun θ hθ => ?_
  rw [tCondProb, (Finset.mem_filter.1 hθ).2]
  ring

/-- **Definition** (Tirole, §11.4.2, p. 433). A Bayesian equilibrium: type-contingent strategies
`{a_i*(t_i)}` such that every type `t_i` of every player (with positive prior probability, so
that `p_i(· | t_i)` is defined) maximises his conditional expected payoff, taking the other
players' type-contingent strategies as given. -/
def IsTBayesEq (G : BayesianGame I S Θ) (s : (i : I) → Θ i → S i) : Prop :=
  ∀ i (t : Θ i), 0 < G.typeProb i t → ∀ a : S i,
    G.condPayoff s i t a ≤ G.condPayoff s i t (s i t)

/-- **Bridge** (Tirole, p. 433 = MWG Definition 8.E.1 via Proposition 8.E.1). Tirole's Bayesian
equilibrium is MWG's Bayesian Nash equilibrium. -/
theorem isTBayesEq_iff (G : BayesianGame I S Θ) (hG : G.IsPrior) (s : (i : I) → Θ i → S i) :
    IsTBayesEq G s ↔ G.IsBNE s :=
  (G.proposition_8_E_1 hG s).symm

omit [Fintype I] [∀ i, Fintype (Θ i)] [∀ i, DecidableEq (Θ i)] in
/-- The payoff of type `t` of player `i` does not depend on player `i`'s own decision rule. -/
theorem bePlay_update_update (s : (i : I) → Θ i → S i) (i : I) (x : Θ i → S i)
    (θ : (j : I) → Θ j) (a : S i) :
    update (BayesianGame.play (update s i x) θ) i a = update (BayesianGame.play s θ) i a := by
  rw [BayesianGame.play_update, update_idem]

theorem typeGain_update_self (G : BayesianGame I S Θ) (s : (i : I) → Θ i → S i) (i : I)
    (x : Θ i → S i) (t : Θ i) (a : S i) :
    G.typeGain (update s i x) i t a = G.typeGain s i t a := by
  unfold BayesianGame.typeGain
  simp only [bePlay_update_update]

/-- A Bayesian Nash equilibrium is a profile in which no type gains by deviating, in terms of
the unnormalised gains (no division by the type's probability). -/
theorem isBNE_iff_typeGain (G : BayesianGame I S Θ) (hG : G.IsPrior)
    (s : (i : I) → Θ i → S i) :
    G.IsBNE s ↔ ∀ i (t : Θ i) (a : S i), G.typeGain s i t a ≤ G.typeGain s i t (s i t) := by
  rw [G.proposition_8_E_1 hG s]
  constructor
  · intro h i t a
    have hnn : 0 ≤ G.typeProb i t := Finset.sum_nonneg fun θ _ => hG.1 θ
    rcases hnn.eq_or_lt with h0 | hpos
    · rw [BayesianGame.typeGain_eq_zero G hG s i t h0.symm,
        BayesianGame.typeGain_eq_zero G hG s i t h0.symm]
    · exact (div_le_div_iff_of_pos_right hpos).1 (h i t hpos a)
  · intro h i t hpos a
    exact div_le_div_of_nonneg_right (h i t a) hpos.le

/-- **Section 11.4.2** (Tirole, p. 434). The game with `∑_i |T_i|` players, the
"incarnations" `(i, t_i)`: incarnation `(i, t_i)` chooses an action of player `i` and receives
type `t_i`'s expected payoff (not normalised by the probability of `t_i`). -/
noncomputable def bayesAgentForm (G : BayesianGame I S Θ) :
    NormalForm ((i : I) × Θ i) (fun p => S p.1) where
  payoff p σ := G.typeGain (fun i t => σ ⟨i, t⟩) p.1 p.2 (σ p)

omit [Fintype I] [∀ i, Fintype (Θ i)] in
theorem agentForm_curry_update (s : (i : I) → Θ i → S i) (i : I) (t : Θ i) (a : S i) :
    (fun j u => update (fun p : (k : I) × Θ k => s p.1 p.2) ⟨i, t⟩ a ⟨j, u⟩) =
      update s i (update (s i) t a) := by
  funext j u
  by_cases hj : j = i
  · subst hj
    by_cases hu : u = t
    · subst hu; simp
    · have hne : (⟨j, u⟩ : (k : I) × Θ k) ≠ ⟨j, t⟩ := fun h => hu (sigma_mk_injective h)
      rw [update_of_ne hne, update_self, update_of_ne hu]
  · have hne : (⟨j, u⟩ : (k : I) × Θ k) ≠ ⟨i, t⟩ := fun h => hj (congrArg Sigma.fst h)
    rw [update_of_ne hne, update_of_ne hj]

/-- **Claim** (Tirole, §11.4.2, p. 434). "A Bayesian equilibrium can be seen as a Nash
equilibrium with `∑_i |T_i|` players": `s` is a Bayesian (Nash) equilibrium iff the profile
`(i, t_i) ↦ s_i(t_i)` is a Nash equilibrium of the game of incarnations `bayesAgentForm`. -/
theorem claim_11_4_a (G : BayesianGame I S Θ) (hG : G.IsPrior) (s : (i : I) → Θ i → S i) :
    G.IsBNE s ↔ IsNashEquilibrium (bayesAgentForm G) (fun p => s p.1 p.2) := by
  rw [isBNE_iff_typeGain G hG]
  unfold IsNashEquilibrium bayesAgentForm
  simp only
  constructor
  · rintro h ⟨i, t⟩ a
    simp only [update_self]
    rw [agentForm_curry_update, typeGain_update_self]
    exact h i t a
  · intro h i t a
    have := h ⟨i, t⟩ a
    simp only [update_self] at this
    rwa [agentForm_curry_update, typeGain_update_self] at this

/-- **Claim** (Tirole, §11.4.2, pp. 433-434, with finitely many types and actions). A Bayesian
game has a Bayesian equilibrium in mixed strategies (MWG's `exists_mixed_BNE`, Proposition
8.D.2 applied to the normal form of decision rules). -/
theorem claim_11_4_exists [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    (G : BayesianGame I S Θ) : ∃ σ, IsMixedNash G.toNormalForm σ :=
  G.exists_mixed_BNE

/-! ### Example 1: Game 4 (Figure 11.8)

Player 1 (`0`) has the single type `0 : Fin 1`; player 2 (`1`) has the types `0 = t_2` and
`1 = t_2'`. Actions `Fin 2`: player 1's `0 = U`, `1 = D`; player 2's `0 = L`, `1 = R`. -/

/-- The type sets of Examples 1 and 2: player 1 has one type, player 2 has two. -/
abbrev T4 : Fin 2 → Type := fun i => Fin (i.val + 1)

/-- The type profile in which player 2 has type `b`. -/
def t4θ (b : Fin 2) : (i : Fin 2) → T4 i := Fin.cons (0 : Fin 1) (Fin.cons b finZeroElim)

/-- A sum over the two type profiles. -/
theorem t4_sum (f : ((i : Fin 2) → T4 i) → ℝ) : ∑ θ, f θ = f (t4θ 0) + f (t4θ 1) := by
  rw [← (piFinTwoEquiv T4).symm.sum_comp, Fintype.sum_prod_type]
  change ∑ x : Fin 1, ∑ y : Fin 2, f (Fin.cons x (Fin.cons y finZeroElim)) = _
  rw [Fin.sum_univ_one, Fin.sum_univ_two]
  rfl

/-- **Figure 11.8, Game 4** (Tirole, p. 434). The payoff of player `i` when player 1 plays `a`,
player 2 plays `b` and player 2's type is `t`. Player 1: `(U,L) ↦ 3`, `(U,R) ↦ 2`, `(D,L) ↦ 0`,
`(D,R) ↦ 4` whatever the type; player 2 of type `t_2`: `L ↦ 1`, `R ↦ 0`; of type `t_2'`:
`L ↦ 0`, `R ↦ 1`. -/
def g4Pay (i a b t : Fin 2) : ℝ :=
  if i = 0 then ![![3, 2], ![0, 4]] a b else if t = 0 then ![1, 0] b else ![0, 1] b

/-- **Figure 11.8** (Tirole, p. 434). The payoff table of Game 4 as printed, the pairs
(player 1, player 2) for type `t_2` and for type `t_2'`:
`U : (3,1) (2,0) | (3,0) (2,1)`, `D : (0,1) (4,0) | (0,0) (4,1)`. -/
theorem figure_11_8 :
    (g4Pay 0 0 0 0, g4Pay 1 0 0 0) = (3, 1) ∧ (g4Pay 0 0 1 0, g4Pay 1 0 1 0) = (2, 0) ∧
    (g4Pay 0 0 0 1, g4Pay 1 0 0 1) = (3, 0) ∧ (g4Pay 0 0 1 1, g4Pay 1 0 1 1) = (2, 1) ∧
    (g4Pay 0 1 0 0, g4Pay 1 1 0 0) = (0, 1) ∧ (g4Pay 0 1 1 0, g4Pay 1 1 1 0) = (4, 0) ∧
    (g4Pay 0 1 0 1, g4Pay 1 1 0 1) = (0, 0) ∧ (g4Pay 0 1 1 1, g4Pay 1 1 1 1) = (4, 1) := by
  simp [g4Pay]

/-- **Figure 11.8** (Tirole, p. 434). "Player 1's payoff depends only on the chosen actions, and
not on who player 2 is." -/
theorem figure_11_8_player1 (a b : Fin 2) : g4Pay 0 a b 0 = g4Pay 0 a b 1 := by
  simp [g4Pay]

/-- **Example 1, Game 4** (Tirole, p. 434). Game 4 as an MWG Bayesian game: the two types of
player 2 are equally likely. -/
noncomputable def game4 : BayesianGame (Fin 2) (fun _ => Fin 2) T4 where
  prior _ := 1 / 2
  payoff i a θ := g4Pay i (a 0) (a 1) (θ 1)

theorem game4_isPrior : game4.IsPrior := by
  refine ⟨fun _ => by norm_num [game4], ?_⟩
  rw [t4_sum]
  norm_num [game4]

/-- Player 1's (only) type's expected payoff from `a`: `½ Π¹(a, a_2(t_2)) + ½ Π¹(a, a_2(t_2'))`. -/
theorem game4_typeGain_zero (s : (i : Fin 2) → T4 i → Fin 2) (t : T4 0) (a : Fin 2) :
    game4.typeGain s 0 t a = (g4Pay 0 a (s 1 0) 0 + g4Pay 0 a (s 1 1) 1) / 2 := by
  have ht : t = 0 := Subsingleton.elim (α := Fin 1) _ _
  subst ht
  unfold BayesianGame.typeGain
  rw [Finset.sum_filter, t4_sum]
  simp [game4, t4θ, BayesianGame.play]
  ring

/-- Player 2's type `t`'s expected payoff from `a`, before dividing by its probability `½`. -/
theorem game4_typeGain_one (s : (i : Fin 2) → T4 i → Fin 2) (t : T4 1) (a : Fin 2) :
    game4.typeGain s 1 t a = g4Pay 1 (s 0 0) a t / 2 := by
  unfold BayesianGame.typeGain
  rw [Finset.sum_filter, t4_sum]
  fin_cases t <;> simp [game4, t4θ, BayesianGame.play] <;> ring

/-- **Claim** (Tirole, §11.4.2, p. 434). In Game 4 each type of player 2 has a (strictly)
dominant strategy: whatever player 1 does, type `t_2` chooses `L` and type `t_2'` chooses `R`.
Against `a_2*(t_2) = L`, `a_2*(t_2') = R`, player 1 gets `½(3 + 2)` from `U` and `½(0 + 4)` from
`D`, so `a_1* = U`; and `(U; L, R)` is a Bayesian equilibrium. -/
theorem claim_11_4_b :
    (∀ a : Fin 2, g4Pay 1 a 1 0 < g4Pay 1 a 0 0) ∧ (∀ a : Fin 2, g4Pay 1 a 0 1 < g4Pay 1 a 1 1) ∧
    (g4Pay 0 0 0 0 + g4Pay 0 0 1 1) / 2 = 1 / 2 * (3 + 2) ∧
    (g4Pay 0 1 0 0 + g4Pay 0 1 1 1) / 2 = 1 / 2 * (0 + 4) ∧
    1 / 2 * (0 + 4) < (1 / 2 * (3 + 2) : ℝ) ∧
    IsTBayesEq game4 (Fin.cons (fun _ => 0) (Fin.cons ![0, 1] finZeroElim)) := by
  refine ⟨fun a => by fin_cases a <;> norm_num [g4Pay], fun a => by fin_cases a <;>
    norm_num [g4Pay], by norm_num [g4Pay], by norm_num [g4Pay], by norm_num, ?_⟩
  rw [isTBayesEq_iff _ game4_isPrior, isBNE_iff_typeGain _ game4_isPrior]
  refine Fin.forall_fin_two.2 ⟨fun t a => ?_, fun t a => ?_⟩
  · rw [game4_typeGain_zero, game4_typeGain_zero]
    fin_cases a <;> norm_num [g4Pay]
  · rw [game4_typeGain_one, game4_typeGain_one]
    fin_cases t <;> fin_cases a <;> norm_num [g4Pay]

/-- **Claim** (Tirole, §11.4.2, p. 434; uniqueness implicit in "Hence, `a_1* = U`"). The
Bayesian equilibrium of Game 4 is unique: `a_1* = U`, `a_2*(t_2) = L`, `a_2*(t_2') = R`. -/
theorem claim_11_4_b_unique (s : (i : Fin 2) → T4 i → Fin 2) :
    game4.IsBNE s ↔ s 0 0 = 0 ∧ s 1 0 = 0 ∧ s 1 1 = 1 := by
  rw [isBNE_iff_typeGain _ game4_isPrior]
  constructor
  · intro h
    have h1 := h 1 0 0
    have h2 := h 1 1 1
    have h0 := h 0 0 0
    rw [game4_typeGain_one, game4_typeGain_one] at h1 h2
    rw [game4_typeGain_zero, game4_typeGain_zero] at h0
    have e1 : s 1 0 = 0 := by
      revert h1
      generalize s 1 0 = x
      generalize s 0 0 = y
      fin_cases x <;> fin_cases y <;> norm_num [g4Pay]
    have e2 : s 1 1 = 1 := by
      revert h2
      generalize s 1 1 = x
      generalize s 0 0 = y
      fin_cases x <;> fin_cases y <;> norm_num [g4Pay]
    refine ⟨?_, e1, e2⟩
    rw [e1, e2] at h0
    revert h0
    generalize s 0 0 = y
    fin_cases y <;> norm_num [g4Pay]
  · rintro ⟨e0, e1, e2⟩
    refine Fin.forall_fin_two.2 ⟨fun t a => ?_, fun t a => ?_⟩
    · have ht : t = 0 := Subsingleton.elim (α := Fin 1) _ _
      subst ht
      rw [game4_typeGain_zero, game4_typeGain_zero, e1, e2, e0]
      fin_cases a <;> norm_num [g4Pay]
    · rw [game4_typeGain_one, game4_typeGain_one, e0]
      fin_cases t
      · change g4Pay 1 0 a 0 / 2 ≤ g4Pay 1 0 (s 1 0) 0 / 2
        rw [e1]
        fin_cases a <;> norm_num [g4Pay]
      · change g4Pay 1 0 a 1 / 2 ≤ g4Pay 1 0 (s 1 1) 1 / 2
        rw [e2]
        fin_cases a <;> norm_num [g4Pay]

/-! ### Example 2: Cournot competition with a privately known cost (p. 434)

Firm 1 (`0`) has the single type `t_1 = 1`; firm 2's types are `0 ↦ t_2 = 3/4` (the
"high-cost type", output `q_2^H`) and `1 ↦ t_2 = 5/4` (the "low-cost type", output `q_2^L`),
equally likely. Outputs are nonnegative reals. -/

/-- Firm 2's parameter `t_2` (intercept minus unit cost) for its two types. -/
noncomputable def c2t (t : Fin 2) : ℝ := if t = 0 then 3 / 4 else 5 / 4

/-- The parameter `t_i` of firm `i` when firm 2's type is `t`: `t_1 = 1`. -/
noncomputable def c2par (i t : Fin 2) : ℝ := if i = 0 then 1 else c2t t

/-- **Example 2** (Tirole, p. 434). The Cournot duopoly with profits
`Π^i = q_i(t_i − q_i − q_j)`, `t_1 = 1` common knowledge and `t_2 ∈ {3/4, 5/4}` with equal
probabilities, known to firm 2 only. -/
noncomputable def cournot2 : BayesianGame (Fin 2) (fun _ => NNReal) T4 where
  prior _ := 1 / 2
  payoff i q θ := (q i : ℝ) * (c2par i (θ 1) - q i - q (1 - i))

theorem cournot2_isPrior : cournot2.IsPrior := by
  refine ⟨fun _ => by norm_num [cournot2], ?_⟩
  rw [t4_sum]
  norm_num [cournot2]

/-- Firm 1's expected profit from `a`: `½a(1 − a − q_2^H) + ½a(1 − a − q_2^L)`. -/
theorem cournot2_typeGain_zero (s : (i : Fin 2) → T4 i → NNReal) (t : T4 0) (a : NNReal) :
    cournot2.typeGain s 0 t a =
      1 / 2 * (a * (1 - a - s 1 0)) + 1 / 2 * (a * (1 - a - s 1 1)) := by
  have ht : t = 0 := Subsingleton.elim (α := Fin 1) _ _
  subst ht
  unfold BayesianGame.typeGain
  rw [Finset.sum_filter, t4_sum]
  simp [cournot2, t4θ, BayesianGame.play, c2par]

/-- Type `t` of firm 2's expected profit from `a`, before dividing by its probability `½`. -/
theorem cournot2_typeGain_one (s : (i : Fin 2) → T4 i → NNReal) (t : T4 1) (a : NNReal) :
    cournot2.typeGain s 1 t a = 1 / 2 * (a * (c2t t - a - s 0 0)) := by
  unfold BayesianGame.typeGain
  rw [Finset.sum_filter, t4_sum]
  fin_cases t
  · simp [cournot2, t4θ, BayesianGame.play, c2par]
  · simp [cournot2, t4θ, BayesianGame.play, c2par]

/-- The best response of a firm maximising `a(c − a)` over outputs `a ≥ 0` is
`max(0, c/2)`. -/
theorem be_quad_br (c : ℝ) (q : NNReal) :
    (∀ a : NNReal, (a : ℝ) * (c - a) ≤ q * (c - q)) ↔ (q : ℝ) = max 0 (c / 2) := by
  have hq : (0 : ℝ) ≤ q := NNReal.coe_nonneg _
  constructor
  · intro h
    rcases le_or_gt c 0 with hc | hc
    · have := h 0
      simp only [NNReal.coe_zero, zero_mul] at this
      rw [max_eq_left (by linarith)]
      nlinarith
    · have := h ⟨c / 2, by linarith⟩
      change c / 2 * (c - c / 2) ≤ q * (c - q) at this
      rw [max_eq_right (by linarith)]
      nlinarith [sq_nonneg ((q : ℝ) - c / 2)]
  · intro hq' a
    have ha : (0 : ℝ) ≤ a := NNReal.coe_nonneg _
    rw [hq']
    rcases le_or_gt c 0 with hc | hc
    · rw [max_eq_left (by linarith)]
      nlinarith
    · rw [max_eq_right (by linarith)]
      nlinarith [sq_nonneg ((a : ℝ) - c / 2)]

/-- **Claim** (Tirole, §11.4.2, p. 434). The reaction functions: type `t_2` of firm 2 maximises
`q_2(t_2 − q_2 − q_1)` at `q_2(t_2) = (t_2 − q_1)/2` (when this is nonnegative; in general at
`max(0, (t_2 − q_1)/2)`); firm 1 maximises `½q_1(1 − q_1 − q_2^H) + ½q_1(1 − q_1 − q_2^L)` at
`q_1 = (1 − Eq_2)/2` (in general `max(0, (1 − Eq_2)/2)`), with `Eq_2 = ½q_2^H + ½q_2^L`; and
when both types are interior, `Eq_2 = (Et_2 − q_1)/2 = (1 − q_1)/2`. -/
theorem claim_11_4_c :
    (∀ (t : Fin 2) (q₁ q : NNReal), (∀ a : NNReal, (a : ℝ) * (c2t t - a - q₁) ≤
      q * (c2t t - q - q₁)) ↔ (q : ℝ) = max 0 ((c2t t - q₁) / 2)) ∧
    (∀ qH qL q : NNReal, (∀ a : NNReal, 1 / 2 * ((a : ℝ) * (1 - a - qH)) +
      1 / 2 * (a * (1 - a - qL)) ≤ 1 / 2 * (q * (1 - q - qH)) + 1 / 2 * (q * (1 - q - qL))) ↔
      (q : ℝ) = max 0 ((1 - (1 / 2 * (qH : ℝ) + 1 / 2 * qL)) / 2)) ∧
    (1 / 2 * c2t 0 + 1 / 2 * c2t 1 = 1) ∧
    ∀ q₁ : ℝ, 1 / 2 * ((c2t 0 - q₁) / 2) + 1 / 2 * ((c2t 1 - q₁) / 2) =
      (1 / 2 * c2t 0 + 1 / 2 * c2t 1 - q₁) / 2 := by
  refine ⟨fun t q₁ q => ?_, fun qH qL q => ?_, by norm_num [c2t], fun q₁ => by ring⟩
  · rw [← be_quad_br]
    refine forall_congr' fun a => ?_
    constructor <;> intro h <;> linarith
  · rw [← be_quad_br]
    refine forall_congr' fun a => ?_
    constructor <;> intro h <;> linarith

/-- **Claim** (Tirole, §11.4.2, p. 434). `{q_1 = 1/3, q_2^L = 11/24, q_2^H = 5/24}` is the unique
Bayesian equilibrium of Example 2 ("a (provably unique) Bayesian equilibrium"). -/
theorem claim_11_4_d (s : (i : Fin 2) → T4 i → NNReal) :
    cournot2.IsBNE s ↔
      (s 0 0 : ℝ) = 1 / 3 ∧ (s 1 1 : ℝ) = 11 / 24 ∧ (s 1 0 : ℝ) = 5 / 24 := by
  have hbr := claim_11_4_c
  rw [isBNE_iff_typeGain _ cournot2_isPrior]
  have key : (∀ (i : Fin 2) (t : T4 i) (a : NNReal), cournot2.typeGain s i t a ≤
      cournot2.typeGain s i t (s i t)) ↔
      ((s 0 0 : ℝ) = max 0 ((1 - (1 / 2 * (s 1 0 : ℝ) + 1 / 2 * s 1 1)) / 2) ∧
      (s 1 0 : ℝ) = max 0 ((c2t 0 - s 0 0) / 2) ∧ (s 1 1 : ℝ) = max 0 ((c2t 1 - s 0 0) / 2)) := by
    rw [← hbr.2.1, ← hbr.1, ← hbr.1]
    constructor
    · intro h
      refine ⟨fun a => ?_, fun a => ?_, fun a => ?_⟩
      · have := h 0 0 a
        rwa [cournot2_typeGain_zero, cournot2_typeGain_zero] at this
      · have := h 1 0 a
        rw [cournot2_typeGain_one, cournot2_typeGain_one] at this
        linarith
      · have := h 1 1 a
        rw [cournot2_typeGain_one, cournot2_typeGain_one] at this
        linarith
    · rintro ⟨h0, h1, h2⟩
      refine Fin.forall_fin_two.2 ⟨fun t a => ?_, fun t a => ?_⟩
      · have ht : t = 0 := Subsingleton.elim (α := Fin 1) _ _
        subst ht
        rw [cournot2_typeGain_zero, cournot2_typeGain_zero]
        exact h0 a
      · rw [cournot2_typeGain_one, cournot2_typeGain_one]
        fin_cases t
        · have := h1 a
          change 1 / 2 * ((a : ℝ) * (c2t 0 - a - s 0 0)) ≤
            1 / 2 * ((s 1 0 : ℝ) * (c2t 0 - s 1 0 - s 0 0))
          linarith
        · have := h2 a
          change 1 / 2 * ((a : ℝ) * (c2t 1 - a - s 0 0)) ≤
            1 / 2 * ((s 1 1 : ℝ) * (c2t 1 - s 1 1 - s 0 0))
          linarith
  rw [key]
  have c0 : c2t 0 = 3 / 4 := by norm_num [c2t]
  have c1 : c2t 1 = 5 / 4 := by norm_num [c2t]
  rw [c0, c1]
  have p1 : (0 : ℝ) ≤ s 0 0 := NNReal.coe_nonneg _
  have pH : (0 : ℝ) ≤ s 1 0 := NNReal.coe_nonneg _
  have pL : (0 : ℝ) ≤ s 1 1 := NNReal.coe_nonneg _
  clear key hbr
  generalize (s 0 0 : ℝ) = x at *
  generalize (s 1 0 : ℝ) = y at *
  generalize (s 1 1 : ℝ) = z at *
  constructor
  · rintro ⟨h0, h1, h2⟩
    have hy : y ≤ 3 / 8 := by rw [h1]; exact max_le (by norm_num) (by linarith)
    have hz : z ≤ 5 / 8 := by rw [h2]; exact max_le (by norm_num) (by linarith)
    rw [max_eq_right (by linarith)] at h0
    rw [max_eq_right (by linarith)] at h1 h2
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h2, h1⟩
    subst h0 h1 h2
    norm_num [max_eq_right]

/-- **Claim** (Tirole, §11.4.2, p. 434). "One can compute the Bayesian equilibrium as a Nash
equilibrium of a three-player game": the game of incarnations of Example 2 has `1 + 2 = 3`
players, and its unique Nash equilibrium is `q_1 = 1/3`, `q_2^H = 5/24`, `q_2^L = 11/24`. -/
theorem claim_11_4_d_threePlayer (s : (i : Fin 2) → T4 i → NNReal) :
    Fintype.card ((i : Fin 2) × T4 i) = 3 ∧
    (IsNashEquilibrium (bayesAgentForm cournot2) (fun p => s p.1 p.2) ↔
      (s 0 0 : ℝ) = 1 / 3 ∧ (s 1 1 : ℝ) = 11 / 24 ∧ (s 1 0 : ℝ) = 5 / 24) := by
  refine ⟨by simp [Fintype.card_sigma, Fin.sum_univ_two], ?_⟩
  rw [← claim_11_4_a _ cournot2_isPrior, claim_11_4_d]

/-! ### Static games with a continuum of types

Types are drawn from an interval with a density; the probability of an event is the interval
integral of the density over it (Mathlib's `intervalIntegral`). -/

/-- **Definition** (Tirole, §11.4.2, p. 433, symmetric games with a continuum of types). A
symmetric Bayesian equilibrium: when the rivals use the type-contingent strategy `a`, every type
`t ∈ T` maximises his expected payoff `U a t d` over all actions `d` by playing `a t`. -/
def IsTSymBayesEq {A : Type*} (U : (ℝ → A) → ℝ → A → ℝ) (T : Set ℝ) (a : ℝ → A) : Prop :=
  ∀ t ∈ T, ∀ d : A, U a t d ≤ U a t (a t)

/-- Interval integrals do not see the value of the integrand at a single point. -/
theorem be_integral_congr_off (p : ℝ) {f g : ℝ → ℝ} {a b : ℝ} (h : ∀ x, x ≠ p → f x = g x) :
    ∫ x in a..b, f x = ∫ x in a..b, g x := by
  refine intervalIntegral.integral_congr_ae ?_
  have hp : ∀ᵐ x ∂MeasureTheory.volume, x ∉ ({p} : Set ℝ) :=
    MeasureTheory.measure_eq_zero_iff_ae_notMem.1 (MeasureTheory.measure_singleton p)
  filter_upwards [hp] with x hx _ using h x hx

/-- For a density `f` on `[0, 1]` and `y ∈ [0, 1]`, `∫₀¹ f(x) 1{x < y} dx = ∫₀^y f`. -/
theorem be_step_integral {f : ℝ → ℝ} (hf : IntervalIntegrable f MeasureTheory.volume 0 1)
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∫ x in (0 : ℝ)..1, f x * (if x < y then 1 else 0) = ∫ x in (0 : ℝ)..y, f x := by
  have h01 : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have hf0y : IntervalIntegrable f MeasureTheory.volume 0 y :=
    hf.mono_set (by rw [Set.uIcc_of_le hy0, h01]; exact Set.Icc_subset_Icc le_rfl hy1)
  have e1 : Set.EqOn f (fun x => f x * (if x < y then 1 else 0)) (Set.uIoo 0 y) := by
    intro x hx
    rw [Set.uIoo_of_le hy0] at hx
    simp [hx.2]
  have e2 : Set.EqOn (fun _ => (0 : ℝ)) (fun x => f x * (if x < y then 1 else 0))
      (Set.uIoo y 1) := by
    intro x hx
    rw [Set.uIoo_of_le hy1] at hx
    simp [not_lt.2 hx.1.le]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf0y.congr_uIoo e1)
    (intervalIntegrable_const.congr_uIoo e2), ← intervalIntegral.integral_congr_uIoo e1,
    ← intervalIntegral.integral_congr_uIoo e2]
  simp

/-- For `y ≤ 0`, `∫₀¹ f(x) 1{x < y} dx = 0`. -/
theorem be_step_integral_nonpos (f : ℝ → ℝ) {y : ℝ} (hy : y ≤ 0) :
    ∫ x in (0 : ℝ)..1, f x * (if x < y then 1 else 0) = 0 := by
  have e : Set.EqOn (fun x => f x * (if x < y then 1 else 0)) (fun _ => (0 : ℝ))
      (Set.uIoo 0 1) := by
    intro x hx
    rw [Set.uIoo_of_le zero_le_one] at hx
    simp [not_lt.2 (hy.trans hx.1.le)]
  rw [intervalIntegral.integral_congr_uIoo e]
  simp

/-- For `y ≥ 1`, `∫₀¹ f(x) 1{x < y} dx = ∫₀¹ f`. -/
theorem be_step_integral_ge (f : ℝ → ℝ) {y : ℝ} (hy : 1 ≤ y) :
    ∫ x in (0 : ℝ)..1, f x * (if x < y then 1 else 0) = ∫ x in (0 : ℝ)..1, f x := by
  have e : Set.EqOn (fun x => f x * (if x < y then 1 else 0)) f (Set.uIoo 0 1) := by
    intro x hx
    rw [Set.uIoo_of_le zero_le_one] at hx
    simp [hx.2.trans_le hy]
  exact intervalIntegral.integral_congr_uIoo e

/-- With uniformly distributed types on `[0, 1]`, `Prob{x < y} = max(0, min(1, y))`. -/
theorem be_unif_step (y : ℝ) :
    ∫ x in (0 : ℝ)..1, (if x < y then (1 : ℝ) else 0) = max 0 (min 1 y) := by
  rcases le_or_gt y 0 with hy | hy
  · have h := be_step_integral_nonpos (fun _ => (1 : ℝ)) hy
    simp only [one_mul] at h
    rw [h, max_eq_left (min_le_of_right_le hy)]
  rcases le_or_gt 1 y with hy1 | hy1
  · have h := be_step_integral_ge (fun _ => (1 : ℝ)) hy1
    simp only [one_mul] at h
    rw [h, min_eq_left hy1, max_eq_right zero_le_one]
    simp
  · have h := be_step_integral (f := fun _ => (1 : ℝ)) intervalIntegrable_const hy.le hy1.le
    simp only [one_mul] at h
    rw [h, min_eq_right hy1.le, max_eq_right hy.le]
    simp

/-! ### Example 3: the first-price auction (pp. 434-435) -/

/-- The probability that bidder `i`, bidding `b`, wins against a rival bid `c`: the highest bid
wins and ties are broken at random. -/
noncomputable def fbWin (c b : ℝ) : ℝ := if c < b then 1 else if c = b then 1 / 2 else 0

/-- **Example 3** (Tirole, pp. 434-435). The expected payoff of a bidder of valuation `t` who
bids `b` when the rival, whose valuation is uniform on `[0, 1]`, bids `s(t_j)`:
`E[(t − b) · 1{i wins}] = ∫₀¹ (t − b) · fbWin(s(x), b) dx`. -/
noncomputable def fbPay (s : ℝ → ℝ) (t b : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, (t - b) * fbWin (s x) b

/-- **Claim** (Tirole, §11.4.2, p. 435). With a strictly increasing rival strategy `b*` and
uniform valuations, for every bid `b = b*(y)` in its range (`y ∈ [0, 1]`):
`Prob{b_j < b} = Prob{b_j ≤ b} = Prob{t_j < Φ(b)} = Φ(b) = y` (ties have probability zero),
and the probability of winning with random tie-breaking is also `Φ(b)`; in particular
`Prob{θ ≤ k} = k` for `θ` uniform on `[0, 1]` and `k ∈ [0, 1]`. -/
theorem claim_11_4_e {s : ℝ → ℝ} (hs : StrictMono s) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∫ x in (0 : ℝ)..1, (if s x < s y then (1 : ℝ) else 0) = y ∧
    ∫ x in (0 : ℝ)..1, (if s x ≤ s y then (1 : ℝ) else 0) = y ∧
    ∫ x in (0 : ℝ)..1, (if s x = s y then (1 : ℝ) else 0) = 0 ∧
    ∫ x in (0 : ℝ)..1, fbWin (s x) (s y) = y ∧
    ∫ x in (0 : ℝ)..1, (if x ≤ y then (1 : ℝ) else 0) = y := by
  have hunif : ∫ x in (0 : ℝ)..1, (if x < y then (1 : ℝ) else 0) = y := by
    rw [be_unif_step, min_eq_right hy1, max_eq_right hy0]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp_rw [hs.lt_iff_lt]
    exact hunif
  · rw [be_integral_congr_off y (g := fun x => if x < y then (1 : ℝ) else 0)]
    · exact hunif
    · intro x hx
      simp only [hs.le_iff_le, lt_iff_le_and_ne, hx, ne_eq, not_false_eq_true, and_true]
  · rw [be_integral_congr_off y (g := fun _ => (0 : ℝ))]
    · simp
    · intro x hx
      simp [hs.injective.eq_iff, hx]
  · rw [be_integral_congr_off y (g := fun x => if x < y then (1 : ℝ) else 0)]
    · exact hunif
    · intro x hx
      simp [fbWin, hs.lt_iff_lt, hs.injective.eq_iff, hx]
  · rw [be_integral_congr_off y (g := fun x => if x < y then (1 : ℝ) else 0)]
    · exact hunif
    · intro x hx
      simp only [lt_iff_le_and_ne, hx, ne_eq, not_false_eq_true, and_true]

/-- **Claim** (Tirole, §11.4.2, p. 435). The first-order condition: if bidding `b` maximises
`Π^i = (t − b)Φ(b)` locally and `Φ` is differentiable at `b`, then `−Φ(b) + (t − b)Φ'(b) = 0`;
and if moreover the bidder is of type `t = Φ(b)` (so that `b*` is his optimal strategy), then
`Φ(b) = [Φ(b) − b]Φ'(b)`. -/
theorem claim_11_4_f {Φ : ℝ → ℝ} {Φ' t b : ℝ} (hΦ : HasDerivAt Φ Φ' b)
    (hmax : IsLocalMax (fun b' => (t - b') * Φ b') b) :
    -Φ b + (t - b) * Φ' = 0 ∧ (t = Φ b → Φ b = (Φ b - b) * Φ') := by
  have hd : HasDerivAt (fun b' => (t - b') * Φ b') (-1 * Φ b + (t - b) * Φ') b :=
    ((hasDerivAt_id' b).const_sub t).mul hΦ
  have h0 := hmax.hasDerivAt_eq_zero hd
  refine ⟨by linarith, fun ht => ?_⟩
  rw [← ht]
  linarith

/-- The payoff of a bidder against a rival who bids half his valuation:
`(t − b) · max(0, min(1, 2b))`. -/
theorem fbPay_half (t b : ℝ) :
    fbPay (fun x => x / 2) t b = (t - b) * max 0 (min 1 (2 * b)) := by
  unfold fbPay
  rw [be_integral_congr_off (2 * b) (g := fun x => (t - b) * if x < 2 * b then 1 else 0)]
  · rw [intervalIntegral.integral_const_mul, be_unif_step]
  · intro x hx
    have h1 : x / 2 < b ↔ x < 2 * b := by constructor <;> intro h <;> linarith
    have h2 : x / 2 = b ↔ x = 2 * b := by constructor <;> intro h <;> linarith
    simp only [fbWin, h1, h2, hx, ite_false]

/-- **Claim** (Tirole, §11.4.2, p. 435). The differential equation `Φ(b) = [Φ(b) − b]Φ'(b)` has
the solution `Φ(b) = 2b`, and bidding half one's valuation, `b*(t) = t/2`, is a (symmetric)
Bayesian equilibrium: every type `t ∈ [0, 1]` maximises his expected payoff over all real bids. -/
theorem claim_11_4_g :
    (∀ b : ℝ, 2 * b = (2 * b - b) * 2) ∧
    IsTSymBayesEq fbPay (Set.Icc 0 1) (fun t => t / 2) := by
  refine ⟨fun b => by ring, fun t ht b => ?_⟩
  obtain ⟨ht0, ht1⟩ := ht
  rw [fbPay_half, fbPay_half]
  have hstar : max 0 (min 1 (2 * (t / 2))) = t := by
    rw [show 2 * (t / 2) = t by ring, min_eq_right ht1, max_eq_right ht0]
  rw [hstar]
  rcases le_or_gt b 0 with hb | hb
  · rw [max_eq_left (min_le_of_right_le (by linarith))]
    nlinarith
  rcases le_or_gt 1 (2 * b) with hb1 | hb1
  · rw [min_eq_left hb1, max_eq_right zero_le_one]
    nlinarith [sq_nonneg (t - 1)]
  · rw [min_eq_right hb1.le, max_eq_right (by linarith)]
    nlinarith [sq_nonneg (t - 2 * b)]

/-- **Bridge** (Tirole, Example 3 = MWG Exercise 8.E.2(a) with `v̄ = 1`). Tirole's expected
payoff against a rival bidding `x/2` is MWG's `fpExp 1 (1/2) 1`, so `claim_11_4_g` is also MWG's
`exercise_8_E_2a`. -/
theorem claim_11_4_g_mwg (t b : ℝ) : fbPay (fun x => x / 2) t b = fpExp 1 (1 / 2) 1 t b := by
  rw [fbPay_half, fpExp, pow_one]
  rcases le_or_gt b 0 with hb | hb
  · rw [fpBelow_nonpos (by norm_num) hb, max_eq_left (min_le_of_right_le (by linarith))]
  · rw [fpBelow_eq one_pos (by norm_num) hb.le, max_eq_right (le_min zero_le_one (by linarith))]
    congr 2
    ring

/-- **Claim** (Tirole, §11.4.2, p. 435, uniqueness among linear strategies). If every bidder
bidding `b(t) = kt` with `k > 0` is a symmetric Bayesian equilibrium, then `k = 1/2`. (General
uniqueness, Maskin and Riley 1983, is cited in footnote 18 and left open.) -/
theorem claim_11_4_g_linear_unique {k : ℝ} (hk : 0 < k)
    (h : IsTSymBayesEq fbPay (Set.Icc 0 1) (fun t => k * t)) : k = 1 / 2 := by
  have hpay : ∀ t b, fbPay (fun x => k * x) t b = (t - b) * max 0 (min 1 (b / k)) := by
    intro t b
    unfold fbPay
    rw [be_integral_congr_off (b / k) (g := fun x => (t - b) * if x < b / k then 1 else 0)]
    · rw [intervalIntegral.integral_const_mul, be_unif_step]
    · intro x hx
      have h1 : k * x < b ↔ x < b / k := by rw [lt_div_iff₀ hk, mul_comm]
      have h2 : k * x = b ↔ x = b / k := by rw [eq_div_iff hk.ne', mul_comm]
      simp only [fbWin, h1, h2, hx, ite_false]
  set t := min 1 k with htdef
  have ht0 : 0 < t := lt_min one_pos hk
  have ht1 : t ≤ 1 := min_le_left _ _
  have htk : t ≤ k := min_le_right _ _
  have hdev := h t ⟨ht0.le, ht1⟩ (t / 2)
  rw [hpay, hpay] at hdev
  have e1 : max 0 (min 1 (t / 2 / k)) = t / (2 * k) := by
    rw [min_eq_right, max_eq_right]
    · field_simp
    · positivity
    · rw [div_le_one hk]; linarith
  have e2 : max 0 (min 1 (k * t / k)) = t := by
    rw [mul_div_cancel_left₀ _ hk.ne', min_eq_right ht1, max_eq_right ht0.le]
  rw [e1, e2] at hdev
  have key : t * t * (2 * k - 1) ^ 2 / (4 * k) ≤ 0 := by
    have : (t - t / 2) * (t / (2 * k)) - (t - k * t) * t = t * t * (2 * k - 1) ^ 2 / (4 * k) := by
      field_simp
      ring
    linarith
  have hsq : (2 * k - 1) ^ 2 = 0 := by
    by_contra hne
    have : 0 < t * t * (2 * k - 1) ^ 2 / (4 * k) := by positivity
    linarith
  have : 2 * k - 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hsq
  linarith

/-! ### Exercise 11.10: the `n`-bidder first-bid auction with `F(t) = t^α` -/

/-- The density `f(x) = αx^{α−1}` of the distribution `F(t) = t^α` on `[0, 1]`. -/
noncomputable def powDens (α x : ℝ) : ℝ := α * x ^ (α - 1)

/-- `F(y) = ∫₀^y f = y^α` for `y ≥ 0` and `α > 0`. -/
theorem powDens_cdf {α : ℝ} (hα : 0 < α) (y : ℝ) :
    ∫ x in (0 : ℝ)..y, powDens α x = y ^ α := by
  unfold powDens
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
  rw [sub_add_cancel, Real.zero_rpow hα.ne', sub_zero]
  field_simp

theorem powDens_intervalIntegrable {α : ℝ} (hα : 0 < α) (a b : ℝ) :
    IntervalIntegrable (powDens α) MeasureTheory.volume a b :=
  (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)).const_mul α

/-- **Exercise 11.10** (Tirole, p. 435). The probability that a rival with valuation drawn from
`F(t) = t^α` on `[0, 1]` who bids `s(x)` at valuation `x` bids strictly below `b`. -/
noncomputable def fbBelow (α : ℝ) (s : ℝ → ℝ) (b : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, powDens α x * (if s x < b then 1 else 0)

/-- The probability that such a rival bids exactly `b`. -/
noncomputable def fbTie (α : ℝ) (s : ℝ → ℝ) (b : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, powDens α x * (if s x = b then 1 else 0)

/-- Against a strictly increasing strategy ties have probability zero. -/
theorem fbTie_eq_zero (α : ℝ) {s : ℝ → ℝ} (hs : StrictMono s) (b : ℝ) : fbTie α s b = 0 := by
  unfold fbTie
  by_cases hb : ∃ y, s y = b
  · obtain ⟨y, rfl⟩ := hb
    rw [be_integral_congr_off y (g := fun _ => (0 : ℝ))]
    · simp
    · intro x hx
      simp [hs.injective.eq_iff, hx]
  · push Not at hb
    simp [hb]

/-- **Exercise 11.10** (Tirole, p. 435). The expected payoff of a bidder of valuation `t` who
bids `b` when each of his `n − 1` rivals, with independent valuations distributed as `F`, bids
`s(x)`: he wins iff all rivals bid less (ties have probability zero, `fbTie_eq_zero`), which by
independence has probability `fbBelow ^ (n − 1)`. -/
noncomputable def fbPayN (α : ℝ) (n : ℕ) (s : ℝ → ℝ) (t b : ℝ) : ℝ :=
  (t - b) * fbBelow α s b ^ (n - 1)

/-- The equilibrium bid coefficient `(n − 1)α / ((n − 1)α + 1)`. -/
noncomputable def fbBidN (α : ℝ) (n : ℕ) : ℝ := ((n - 1 : ℕ) * α) / ((n - 1 : ℕ) * α + 1)

/-- Against rivals bidding `βx` (`β > 0`), a single rival bids below `b` with probability
`max(0, min(1, b/β))^α`. -/
theorem fbBelow_linear {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (b : ℝ) :
    fbBelow α (fun x => β * x) b = max 0 (min 1 (b / β)) ^ α := by
  unfold fbBelow
  have e : ∀ x, (β * x < b) ↔ (x < b / β) := fun x => by rw [lt_div_iff₀ hβ, mul_comm]
  simp only [e]
  rcases le_or_gt (b / β) 0 with hy | hy
  · rw [be_step_integral_nonpos _ hy, max_eq_left (min_le_of_right_le hy),
      Real.zero_rpow hα.ne']
  rcases le_or_gt 1 (b / β) with hy1 | hy1
  · rw [be_step_integral_ge _ hy1, min_eq_left hy1, max_eq_right zero_le_one, powDens_cdf hα,
      Real.one_rpow]
  · rw [be_step_integral (powDens_intervalIntegrable hα 0 1) hy.le hy1.le, powDens_cdf hα,
      min_eq_right hy1.le, max_eq_right hy.le]

/-- The core inequality: with `γ > 0` and `β = γ/(γ + 1)`, `(t − βy) y^γ ≤ t^{γ+1}/(γ + 1)` for
`t, y ≥ 0` (weighted AM-GM with weights `1/(γ + 1)` and `γ/(γ + 1)`). -/
theorem fb_core {γ t y : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t) (hy : 0 ≤ y) :
    (t - γ / (γ + 1) * y) * y ^ γ ≤ t ^ (γ + 1) / (γ + 1) := by
  have hγ1 : 0 < γ + 1 := by linarith
  have hR : 0 ≤ t ^ (γ + 1) / (γ + 1) := by positivity
  rcases le_or_gt (t - γ / (γ + 1) * y) 0 with hneg | hpos
  · exact (mul_nonpos_of_nonpos_of_nonneg hneg (Real.rpow_nonneg hy γ)).trans hR
  set p₁ := (γ + 1) * t - γ * y with hp₁
  have hp₁pos : 0 < p₁ := by
    have : p₁ = (γ + 1) * (t - γ / (γ + 1) * y) := by rw [hp₁]; field_simp
    rw [this]; positivity
  have hw₁ : (0 : ℝ) ≤ 1 / (γ + 1) := by positivity
  have hw₂ : (0 : ℝ) ≤ γ / (γ + 1) := by positivity
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ hp₁pos.le hy
    (by rw [← add_div, add_comm, div_self hγ1.ne'])
  have hsum : 1 / (γ + 1) * p₁ + γ / (γ + 1) * y = t := by rw [hp₁]; field_simp; ring
  rw [hsum] at hamgm
  have hlhs0 : 0 ≤ p₁ ^ (1 / (γ + 1)) * y ^ (γ / (γ + 1)) := by positivity
  have hpow := Real.rpow_le_rpow hlhs0 hamgm hγ1.le
  have e : (p₁ ^ (1 / (γ + 1)) * y ^ (γ / (γ + 1))) ^ (γ + 1) = p₁ * y ^ γ := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hp₁pos.le,
      ← Real.rpow_mul hy]
    rw [show 1 / (γ + 1) * (γ + 1) = 1 by field_simp, show γ / (γ + 1) * (γ + 1) = γ by
      field_simp, Real.rpow_one]
  rw [e] at hpow
  have : (t - γ / (γ + 1) * y) * y ^ γ = p₁ * y ^ γ / (γ + 1) := by
    rw [hp₁]; field_simp
  rw [this]
  exact div_le_div_of_nonneg_right hpow hγ1.le

/-- **Exercise 11.10** (Tirole, p. 435). In the `n`-bidder (`n ≥ 2`) first-bid auction with
valuations i.i.d. with distribution `F(t) = t^α` (`α > 0`) on `[0, 1]`, the linear bid function
`b(t) = (n − 1)α t / ((n − 1)α + 1)` is a symmetric Bayesian equilibrium: against rivals using
it, every type `t ∈ [0, 1]` maximises his expected payoff over all real bids. -/
theorem exercise_11_10 {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 2 ≤ n) :
    IsTSymBayesEq (fbPayN α n) (Set.Icc 0 1) (fun t => fbBidN α n * t) := by
  intro t ht b
  obtain ⟨ht0, ht1⟩ := ht
  have hm : 1 ≤ n - 1 := by omega
  set m := n - 1 with hmdef
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set γ : ℝ := m * α with hγdef
  have hγ : 0 < γ := by positivity
  have hβ : fbBidN α n = γ / (γ + 1) := rfl
  have hβ0 : 0 < γ / (γ + 1) := by positivity
  have hβ1 : γ / (γ + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  -- the payoff as a function of the clamped quantile `y`
  have hpowm : ∀ y : ℝ, 0 ≤ y → (y ^ α) ^ m = y ^ γ := by
    intro y hy
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy, hγdef, mul_comm]
  unfold fbPayN
  simp only [hβ]
  rw [← hmdef, fbBelow_linear hα hβ0, fbBelow_linear hα hβ0]
  have hstar : max 0 (min 1 (γ / (γ + 1) * t / (γ / (γ + 1)))) = t := by
    rw [mul_div_cancel_left₀ _ hβ0.ne', min_eq_right ht1, max_eq_right ht0]
  rw [hstar, hpowm t ht0]
  have hbound := fb_core hγ ht0 ht0
  have heq : (t - γ / (γ + 1) * t) * t ^ γ = t ^ (γ + 1) / (γ + 1) := by
    rw [Real.rpow_add' ht0 (by linarith), Real.rpow_one]
    field_simp
    ring
  rw [heq]
  rcases le_or_gt b 0 with hb | hb
  · rw [max_eq_left (min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg hb hβ0.le)),
      Real.zero_rpow hα.ne', zero_pow (by omega), mul_zero]
    positivity
  rcases le_or_gt (γ / (γ + 1)) b with hb1 | hb1
  · rw [min_eq_left ((one_le_div hβ0).2 hb1), max_eq_right zero_le_one, Real.one_rpow,
      one_pow, mul_one]
    have := fb_core hγ ht0 zero_le_one
    rw [Real.one_rpow, mul_one, mul_one] at this
    linarith
  · have hy1 : b / (γ / (γ + 1)) ≤ 1 := by rw [div_le_one hβ0]; exact hb1.le
    have hy0 : 0 ≤ b / (γ / (γ + 1)) := by positivity
    rw [min_eq_right hy1, max_eq_right hy0, hpowm _ hy0]
    have := fb_core hγ ht0 hy0
    rwa [mul_div_cancel₀ _ hβ0.ne'] at this

/-- **Exercise 11.10** (Tirole, p. 435). "What happens when `n` tends to infinity?": the
equilibrium bid `(n − 1)α t/((n − 1)α + 1)` tends to the valuation `t`. -/
theorem exercise_11_10_limit {α : ℝ} (hα : 0 < α) (t : ℝ) :
    Filter.Tendsto (fun n : ℕ => fbBidN α n * t) Filter.atTop (nhds t) := by
  have h1 : Filter.Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) * α + 1) Filter.atTop
      Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ _
      ((tendsto_natCast_atTop_atTop.comp (Filter.tendsto_sub_atTop_nat 1)).atTop_mul_const hα)
  have h2 : Filter.Tendsto (fun n : ℕ => (1 - (((n - 1 : ℕ) : ℝ) * α + 1)⁻¹) * t)
      Filter.atTop (nhds ((1 - 0) * t)) :=
    ((tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp h1)).mul_const t)
  rw [sub_zero, one_mul] at h2
  refine h2.congr fun n => ?_
  unfold fbBidN
  have : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) * α + 1 := by positivity
  field_simp
  ring

/-- **Answer 11.10** (Tirole, p. 455). The first-order condition. If `Φ` is differentiable at `b`
and `F` at `Φ(b)` with density `f`, the derivative of `(t − b)F(Φ(b))^{n−1}` is
`−F^{n−1} + (t − b)(n − 1)F^{n−2} f Φ'`; when `F(Φ(b)) > 0` and `f > 0` it vanishes iff
`(t − b)Φ'(b) = F(Φ(b)) / ((n − 1) f(Φ(b)))`. -/
theorem answer_11_10_foc {F Φ : ℝ → ℝ} {f Φ' t b : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hΦ : HasDerivAt Φ Φ' b) (hF : HasDerivAt F f (Φ b)) (hFpos : 0 < F (Φ b)) (hf : 0 < f) :
    HasDerivAt (fun b' => (t - b') * F (Φ b') ^ m)
      (-1 * F (Φ b) ^ m + (t - b) * (m * F (Φ b) ^ (m - 1) * (f * Φ'))) b ∧
    (-1 * F (Φ b) ^ m + (t - b) * (m * F (Φ b) ^ (m - 1) * (f * Φ')) = 0 ↔
      (t - b) * Φ' = F (Φ b) / (m * f)) := by
  refine ⟨((hasDerivAt_id' b).const_sub t).mul ((hF.comp b hΦ).pow m), ?_⟩
  set G := F (Φ b)
  have hP : 0 < G ^ (m - 1) := pow_pos hFpos _
  have hGm : G ^ m = G ^ (m - 1) * G := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [eq_div_iff (by positivity), hGm]
  constructor
  · intro h
    have h' : G ^ (m - 1) * ((t - b) * Φ' * (m * f) - G) = 0 := by linear_combination h
    have := (mul_eq_zero.1 h').resolve_left hP.ne'
    linarith
  · intro h
    linear_combination G ^ (m - 1) * h

/-- **Answer 11.10** (Tirole, p. 455). For `F(x) = x^α` the first-order condition holds at
`t = Φ(b)` with the linear inverse bid function `Φ(b) = kb`, `k = 1 + 1/(α(n − 1))`, which is the
inverse of the equilibrium bid of `exercise_11_10`; and the bid tends to the true valuation
(`k → 1`) as `n → ∞`. -/
theorem answer_11_10 {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 2 ≤ n) {b : ℝ} (hb : 0 < b) :
    let k := 1 + 1 / (α * (n - 1 : ℕ))
    fbBidN α n * k = 1 ∧
    (k * b - b) * k = (k * b) ^ α / ((n - 1 : ℕ) * powDens α (k * b)) ∧
    Filter.Tendsto (fun n : ℕ => 1 + 1 / (α * (n - 1 : ℕ))) Filter.atTop (nhds 1) := by
  intro k
  have hm : (1 : ℝ) ≤ (n - 1 : ℕ) := by exact_mod_cast (show 1 ≤ n - 1 by omega)
  have hk : 0 < k := by positivity
  refine ⟨?_, ?_, ?_⟩
  · unfold fbBidN
    simp only [k]
    field_simp
  · have hkb : k * b ≠ 0 := by positivity
    unfold powDens
    rw [Real.rpow_sub_one hkb]
    have : (0 : ℝ) < (k * b) ^ α := by positivity
    simp only [k] at this ⊢
    field_simp
    ring
  · have h1 : Filter.Tendsto (fun n : ℕ => α * ((n - 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
      (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_sub_atTop_nat 1)).const_mul_atTop hα
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.comp h1)
    rw [add_zero] at h2
    refine h2.congr fun n => ?_
    simp [one_div]

/-! ### Uniqueness in the first-bid auction (footnote 18, Exercise 11.10) -/

/-- The uniqueness core for first-bid auctions (Tirole, pp. 435, 455). Let `b` be strictly
increasing and differentiable on `(0, 1)`, and suppose that every type `t ∈ (0, 1]` prefers his
own bid `b(t)` to mimicking any type `y ∈ (0, 1)`, when mimicking `y` wins with probability
`y^γ` (`γ > 0`): `(t − b(y)) y^γ ≤ (t − b(t)) t^γ`. Then `b(t) = γ t/(γ + 1)` on `(0, 1]`.
The first-order condition at `y = t` is the linear differential equation
`(t^γ b)' = γ t^γ` (Tirole's `(F^{n−1} b)' = t (F^{n−1})'`), whose solutions are
`t^γ b(t) = γ t^{γ+1}/(γ + 1) + c`; boundedness of the monotone `b` near `0` forces `c = 0`. -/
theorem fb_ode_unique {γ : ℝ} (hγ : 0 < γ) {b : ℝ → ℝ} (hs : StrictMono b)
    (hd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ b t)
    (hmax : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      (t - b y) * y ^ γ ≤ (t - b t) * t ^ γ) :
    ∀ t ∈ Set.Ioc (0 : ℝ) 1, b t = γ / (γ + 1) * t := by
  set β := γ / (γ + 1) with hβ
  have hβ0 : 0 < β := by positivity
  -- the first-order condition on `(0, 1)`
  have hfoc : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      -deriv b t * t ^ γ + (t - b t) * (γ * t ^ (γ - 1)) = 0 := by
    intro t ht
    have hder : HasDerivAt (fun y => (t - b y) * y ^ γ)
        (-deriv b t * t ^ γ + (t - b t) * (γ * t ^ (γ - 1))) t := by
      have := ((hd t ht).hasDerivAt.const_sub t).mul (Real.hasDerivAt_rpow_const
        (p := γ) (Or.inl ht.1.ne'))
      convert this using 1
    have hloc : IsLocalMax (fun y => (t - b y) * y ^ γ) t :=
      Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) fun y hy =>
        hmax t ⟨ht.1, ht.2.le⟩ y hy
    exact hloc.hasDerivAt_eq_zero hder
  -- `G(y) = y^γ b(y) − β y^γ y` is constant on `(0, 1)`
  set G : ℝ → ℝ := fun y => y ^ γ * b y - β * (y ^ γ * y) with hG
  have hGd : ∀ y ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt G 0 y := by
    intro y hy
    have hy0 : y ≠ 0 := hy.1.ne'
    have hp := Real.hasDerivAt_rpow_const (p := γ) (x := y) (Or.inl hy0)
    have h1 := (hp.mul (hd y hy).hasDerivAt).sub ((hp.mul (hasDerivAt_id y)).const_mul β)
    convert h1 using 1
    · funext x
      simp [hG]
    have hfy := hfoc y hy
    have e : y ^ (γ - 1) = y ^ γ / y := Real.rpow_sub_one hy0 γ
    rw [e] at hfy ⊢
    simp only [id, hβ]
    have hγ1 : γ + 1 ≠ 0 := by linarith
    field_simp
    field_simp at hfy
    linear_combination hfy
  have hGc : ∀ y ∈ Set.Ioo (0 : ℝ) 1, ContinuousAt G y := fun y hy => (hGd y hy).continuousAt
  have hconst : ∀ s t, 0 < s → s < t → t < 1 → G s = G t := by
    intro s t hs0 hst ht1
    obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope G (fun _ => (0 : ℝ)) hst
      (fun x hx => (hGc x ⟨by linarith [hx.1], by linarith [hx.2]⟩).continuousWithinAt)
      (fun x hx => hGd x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have hne : t - s ≠ 0 := by linarith
    rw [eq_div_iff hne, zero_mul] at hcd
    linarith
  -- `b` is bounded on `(0, 1)`
  set M := |b 0| + |b 1| with hM
  have hbM : ∀ s ∈ Set.Ioo (0 : ℝ) 1, |b s| ≤ M := by
    intro s hs'
    rw [abs_le]
    constructor
    · have := hs hs'.1
      linarith [neg_abs_le (b 0), abs_nonneg (b 1)]
    · have := hs hs'.2
      linarith [le_abs_self (b 1), abs_nonneg (b 0)]
  have hinterior : ∀ t ∈ Set.Ioo (0 : ℝ) 1, b t = β * t := by
    intro t ht
    have hbound : ∀ s ∈ Set.Ioo (0 : ℝ) t, |G t| ≤ s ^ γ * (M + β) := by
      intro s hs
      rw [← hconst s t hs.1 hs.2 ht.2]
      have hs1 : s < 1 := hs.2.trans ht.2
      have hsγ : 0 ≤ s ^ γ := Real.rpow_nonneg hs.1.le γ
      have hb := hbM s ⟨hs.1, hs1⟩
      simp only [hG]
      calc |s ^ γ * b s - β * (s ^ γ * s)| ≤ |s ^ γ * b s| + |β * (s ^ γ * s)| :=
            abs_sub _ _
        _ = s ^ γ * |b s| + β * (s ^ γ * s) := by
            rw [abs_mul, abs_of_nonneg hsγ,
              abs_of_nonneg (mul_nonneg hβ0.le (mul_nonneg hsγ hs.1.le))]
        _ ≤ s ^ γ * M + β * (s ^ γ * 1) := by gcongr
        _ = s ^ γ * (M + β) := by ring
    have hlim : Filter.Tendsto (fun s : ℝ => s ^ γ * (M + β)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((0 : ℝ) ^ γ * (M + β))) :=
      (((Real.continuousAt_rpow_const 0 γ (Or.inr hγ.le)).mul continuousAt_const).tendsto).mono_left
        nhdsWithin_le_nhds
    rw [Real.zero_rpow hγ.ne', zero_mul] at hlim
    have hG0 : |G t| ≤ 0 := ge_of_tendsto hlim
      (Filter.mem_of_superset (Ioo_mem_nhdsGT ht.1) fun s hs => hbound s hs)
    have hGt : G t = 0 := abs_nonpos_iff.1 hG0
    have htγ : 0 < t ^ γ := Real.rpow_pos_of_pos ht.1 γ
    simp only [hG] at hGt
    have : t ^ γ * (b t - β * t) = 0 := by linear_combination hGt
    have := (mul_eq_zero.1 this).resolve_left htγ.ne'
    linarith
  intro t ht
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · subst h1
    -- the top type: squeeze `b(1)` between the limits of `β y` and `(1 − β y) y^γ`
    have hev : ∀ᶠ y in nhdsWithin (1 : ℝ) (Set.Iio 1), y ∈ Set.Ioo (0 : ℝ) 1 :=
      Ioo_mem_nhdsLT one_pos
    have hlo : β * 1 ≤ b 1 := by
      have hl : Filter.Tendsto (fun y : ℝ => β * y) (nhdsWithin 1 (Set.Iio 1)) (nhds (β * 1)) :=
        ((show Continuous fun y : ℝ => β * y from
          continuous_const.mul continuous_id).tendsto 1).mono_left nhdsWithin_le_nhds
      refine le_of_tendsto hl (hev.mono fun y hy => ?_)
      rw [← hinterior y hy]
      exact (hs hy.2).le
    have hhi : (1 - β * 1) * (1 : ℝ) ^ γ ≤ (1 - b 1) * (1 : ℝ) ^ γ := by
      have hc : ContinuousAt (fun y : ℝ => (1 - β * y) * y ^ γ) 1 :=
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).mul
          (Real.continuousAt_rpow_const 1 γ (Or.inl one_ne_zero))
      refine le_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds) (hev.mono fun y hy => ?_)
      have := hmax 1 ⟨one_pos, le_rfl⟩ y hy
      rw [hinterior y hy] at this
      exact this
    rw [Real.one_rpow, mul_one, mul_one] at hhi
    linarith
  · exact hinterior t ⟨ht.1, h1⟩

/-- **Footnote 18** (Tirole, p. 435; Maskin-Riley uniqueness, in a regularity class). In the
two-bidder first-price auction with uniform valuations, every symmetric Bayesian equilibrium
`b` that is strictly increasing, differentiable on `(0, 1)` and satisfies `b(0) = 0` is
`b(t) = t/2` on `[0, 1]`. Type `t` mimicking type `y` wins with probability `y`
(`claim_11_4_e`), so the first-order condition of `claim_11_4_f` becomes `(t b(t))' = t`;
`b(0) = 0` pins the constant. -/
theorem footnote_11_18_unique {b : ℝ → ℝ} (hs : StrictMono b)
    (hd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ b t) (h0 : b 0 = 0)
    (heq : IsTSymBayesEq fbPay (Set.Icc 0 1) b) : ∀ t ∈ Set.Icc (0 : ℝ) 1, b t = t / 2 := by
  have hpay : ∀ t y, y ∈ Set.Icc (0 : ℝ) 1 → fbPay b t (b y) = (t - b y) * y := by
    intro t y hy
    unfold fbPay
    rw [intervalIntegral.integral_const_mul, (claim_11_4_e hs hy.1 hy.2).2.2.2.1]
  have hmax : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      (t - b y) * y ^ (1 : ℝ) ≤ (t - b t) * t ^ (1 : ℝ) := by
    intro t ht y hy
    have := heq t ⟨ht.1.le, ht.2⟩ (b y)
    rw [Real.rpow_one, Real.rpow_one]
    rwa [hpay t y ⟨hy.1.le, hy.2.le⟩, hpay t t ⟨ht.1.le, ht.2⟩] at this
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h, h0]
    ring
  · rw [fb_ode_unique one_pos hs hd hmax t ⟨h, ht.2⟩]
    ring

/-- **Footnote 18** (Tirole, p. 435): the regularity class of `footnote_11_18_unique` is
nonempty; `b(t) = t/2` is strictly increasing, differentiable, `b(0) = 0`, and an equilibrium
(`claim_11_4_g`). -/
theorem footnote_11_18_unique_instance :
    StrictMono (fun t : ℝ => t / 2) ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (fun t : ℝ => t / 2) t) ∧
    (fun t : ℝ => t / 2) 0 = 0 ∧ IsTSymBayesEq fbPay (Set.Icc 0 1) (fun t => t / 2) :=
  ⟨fun a b hab => by simp only; linarith, fun _ _ => by fun_prop, by norm_num, claim_11_4_g.2⟩

/-- **Exercise 11.10** (Tirole, p. 435), "every equilibrium is linear", in a regularity class.
With `n ≥ 2` bidders and `F(t) = t^α` (`α > 0`), every symmetric Bayesian equilibrium `b` that is
strictly increasing, differentiable on `(0, 1)` and satisfies `b(0) = 0` is the linear bid
`b(t) = (n − 1)αt/((n − 1)α + 1)` of `exercise_11_10`: mimicking type `y` wins with
probability `F(y)^{n−1} = y^{(n−1)α}`, and the first-order condition is the linear equation
`(F^{n−1} b)' = t (F^{n−1})'`, solved with `b(0) = 0`. -/
theorem exercise_11_10_unique {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 2 ≤ n) {b : ℝ → ℝ}
    (hs : StrictMono b) (hd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ b t) (h0 : b 0 = 0)
    (heq : IsTSymBayesEq (fbPayN α n) (Set.Icc 0 1) b) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, b t = fbBidN α n * t := by
  have hm : 1 ≤ n - 1 := by omega
  set m := n - 1 with hmdef
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set γ : ℝ := m * α with hγdef
  have hγ : 0 < γ := by positivity
  have hβ : fbBidN α n = γ / (γ + 1) := rfl
  have hpay : ∀ t y, y ∈ Set.Icc (0 : ℝ) 1 → fbPayN α n b t (b y) = (t - b y) * y ^ γ := by
    intro t y hy
    unfold fbPayN fbBelow
    simp_rw [hs.lt_iff_lt]
    rw [be_step_integral (powDens_intervalIntegrable hα 0 1) hy.1 hy.2, powDens_cdf hα, ← hmdef,
      ← Real.rpow_natCast, ← Real.rpow_mul hy.1, hγdef, mul_comm α]
  have hmax : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      (t - b y) * y ^ γ ≤ (t - b t) * t ^ γ := by
    intro t ht y hy
    have := heq t ⟨ht.1.le, ht.2⟩ (b y)
    rwa [hpay t y ⟨hy.1.le, hy.2.le⟩, hpay t t ⟨ht.1.le, ht.2⟩] at this
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h, h0, mul_zero]
  · rw [hβ, fb_ode_unique hγ hs hd hmax t ⟨h, ht.2⟩]

/-- **Exercise 11.10** (Tirole, p. 435): the regularity class of `exercise_11_10_unique` is
nonempty; the linear bid is strictly increasing, differentiable, vanishes at `0` and is an
equilibrium (`exercise_11_10`). -/
theorem exercise_11_10_unique_instance {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 2 ≤ n) :
    StrictMono (fun t : ℝ => fbBidN α n * t) ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (fun t : ℝ => fbBidN α n * t) t) ∧
    (fun t : ℝ => fbBidN α n * t) 0 = 0 ∧
    IsTSymBayesEq (fbPayN α n) (Set.Icc 0 1) (fun t => fbBidN α n * t) := by
  have hpos : 0 < fbBidN α n := by
    have : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - 1 by omega)
    unfold fbBidN
    positivity
  exact ⟨fun a b hab => by simp only; exact mul_lt_mul_of_pos_left hab hpos,
    fun _ _ => by fun_prop, by simp, exercise_11_10 hα hn⟩

/-! ### Exercise 11.11: the common-value first-bid auction -/

/-- **Exercise 11.11** (Tirole, p. 435). The expected payoff of bidder `i` with estimate `x` who
bids `b` when the rival, whose estimate `x_j` is uniform on `[0, 1]`, bids `s(x_j)`; the common
value is `θ = x + x_j`, the highest bid wins and ties are broken at random:
`∫₀¹ (x + y − b) · fbWin(s(y), b) dy`. -/
noncomputable def cvPay (s : ℝ → ℝ) (x b : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, (x + y - b) * fbWin (s y) b

/-- `E[x_j | x_j ≤ z] = (∫₀^z y dy)/z` for `x_j` uniform on `[0, 1]` and `z ∈ (0, 1]`. -/
noncomputable def cvCondMean (z : ℝ) : ℝ := (∫ y in (0 : ℝ)..z, y) / z

theorem cvCondMean_eq {z : ℝ} (hz : 0 < z) : cvCondMean z = z / 2 := by
  unfold cvCondMean
  rw [integral_id]
  field_simp
  ring

/-- `∫₀^z (x + y − b) dy = (x − b)z + z²/2`. -/
theorem cv_integral_affine (x b z : ℝ) :
    ∫ y in (0 : ℝ)..z, (x + y - b) = (x - b) * z + z ^ 2 / 2 := by
  have e : (fun y : ℝ => x + y - b) = fun y => (x - b) + y := funext fun y => by ring
  rw [e, intervalIntegral.integral_add intervalIntegrable_const
    intervalIntegral.intervalIntegrable_id,
    intervalIntegral.integral_const, integral_id, smul_eq_mul]
  ring

/-- With a strictly increasing rival strategy, the payoff of a bid `b = s(z)` in its range is
`∫₀^z (x + y − b) dy`. -/
theorem cvPay_range {s : ℝ → ℝ} (hs : StrictMono s) (x : ℝ) {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1) : cvPay s x (s z) = (x - s z) * z + z ^ 2 / 2 := by
  unfold cvPay
  rw [be_integral_congr_off z (g := fun y => (x + y - s z) * if y < z then 1 else 0)]
  · rw [be_step_integral ((by fun_prop : Continuous fun y : ℝ => x + y - s z).intervalIntegrable
      0 1) hz0 hz1, cv_integral_affine]
  · intro y hy
    simp only [fbWin, hs.lt_iff_lt, hs.injective.eq_iff, hy, ite_false]

/-- **Exercise 11.11 (ii)** (Tirole, p. 435). With a strictly increasing rival strategy `s`
(inverse bid function `Φ = s⁻¹`), bidding `b = s(z)` (so `Φ(b) = z ∈ (0, 1]`) yields
`{x_i + E[x_j | x_j ≤ Φ(b)] − b} Φ(b)`; hence in a symmetric equilibrium `s`, for a given `x_i`
the bid `b_i = Φ⁻¹(x_i) = s(x_i)` maximises this expression over all bids in the range. -/
theorem exercise_11_11_ii {s : ℝ → ℝ} (hs : StrictMono s) :
    (∀ x z : ℝ, 0 < z → z ≤ 1 → cvPay s x (s z) = (x + cvCondMean z - s z) * z) ∧
    (IsTSymBayesEq cvPay (Set.Icc 0 1) s → ∀ x z : ℝ, 0 < x → x ≤ 1 → 0 < z → z ≤ 1 →
      (x + cvCondMean z - s z) * z ≤ (x + cvCondMean x - s x) * x) := by
  have hid : ∀ x z : ℝ, 0 < z → z ≤ 1 → cvPay s x (s z) = (x + cvCondMean z - s z) * z := by
    intro x z hz0 hz1
    rw [cvPay_range hs x hz0.le hz1, cvCondMean_eq hz0]
    ring
  refine ⟨hid, fun heq x z hx0 hx1 hz0 hz1 => ?_⟩
  rw [← hid x z hz0 hz1, ← hid x x hx0 hx1]
  exact heq x ⟨hx0.le, hx1⟩ (s z)

/-- **Exercise 11.11 (i)** (Tirole, p. 435), made precise. In a symmetric equilibrium with a
strictly increasing bid function, the winner's expected payoff given that he wins with the bid
`b = s(z)` (`z = Φ(b) ∈ (0, 1]`) is `x_i + E[x_j | x_j ≤ Φ(b)] − b`, which is at most
`x_i + ½ − b` (`½ = E[x_j]`), strictly less iff `Φ(b) < 1`. -/
theorem exercise_11_11_i (x b : ℝ) {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    (∫ y in (0 : ℝ)..1, y) = 1 / 2 ∧
    x + cvCondMean z - b ≤ x + (∫ y in (0 : ℝ)..1, y) - b ∧
    (x + cvCondMean z - b < x + 1 / 2 - b ↔ z < 1) := by
  rw [cvCondMean_eq hz0, integral_id]
  refine ⟨by norm_num, by linarith, ?_⟩
  constructor <;> intro h <;> linarith

/-- **Exercise 11.11 (i)** (Tirole, p. 435): the printed "necessarily smaller" fails at the top.
When `Φ(b) = 1` (the bid wins against every rival type), the winner's expected payoff is exactly
`x_i + ½ − b`. -/
theorem exercise_11_11_i_not_strict (x b : ℝ) : x + cvCondMean 1 - b = x + 1 / 2 - b := by
  rw [cvCondMean_eq one_pos]

/-- The payoff against a rival who bids his own estimate. -/
theorem cvPay_id (x b : ℝ) :
    cvPay (fun y => y) x b =
      if b ≤ 0 then 0 else if b ≤ 1 then (x - b) * b + b ^ 2 / 2 else x + 1 / 2 - b := by
  unfold cvPay
  rw [be_integral_congr_off b (g := fun y => (x + y - b) * if y < b then 1 else 0)]
  · split_ifs with h0 h1
    · exact be_step_integral_nonpos _ h0
    · rw [be_step_integral ((by fun_prop : Continuous fun y : ℝ => x + y - b).intervalIntegrable
        0 1) (not_le.1 h0).le h1, cv_integral_affine]
    · rw [be_step_integral_ge _ (not_le.1 h1).le, cv_integral_affine]
      ring
  · intro y hy
    simp only [fbWin, hy, ite_false]

/-- **Exercise 11.11 (iii)** (Tirole, p. 435). The equilibrium bid function is linear: each bidder
bidding his own estimate, `b(x) = x`, is a symmetric Bayesian equilibrium (every estimate
`x ∈ [0, 1]` maximises his expected payoff over all real bids). -/
theorem exercise_11_11_iii : IsTSymBayesEq cvPay (Set.Icc 0 1) (fun y => y) := by
  intro x hx b
  obtain ⟨hx0, hx1⟩ := hx
  have hstar : cvPay (fun y => y) x x = x ^ 2 / 2 := by
    rw [cvPay_id]
    split_ifs with h0
    · have : x = 0 := le_antisymm h0 hx0
      subst this; norm_num
    · ring
  change cvPay (fun y => y) x b ≤ cvPay (fun y => y) x x
  rw [hstar, cvPay_id]
  split_ifs with h0 h1
  · positivity
  · nlinarith [sq_nonneg (x - b)]
  · nlinarith [sq_nonneg (x - 1), not_le.1 h1]

/-- **Answer 11.11** (Tirole, p. 456). (iii): with `Φ(b) = kb` the objective
`(x + Φ(b)/2 − b)Φ(b)` has derivative `k(x + (k − 2)b)`, which vanishes at `b = Φ⁻¹(x) = x/k`
(`x, k > 0`) iff `k = 1`; equivalently `k = 2 − 1/k`, i.e. `k = 1`: each bidder bids his private
information. -/
theorem answer_11_11_iii (x k b : ℝ) :
    HasDerivAt (fun b' => (x + k * b' / 2 - b') * (k * b')) (k * (x + (k - 2) * b)) b ∧
    (0 < x → 0 < k → (k * (x + (k - 2) * (x / k)) = 0 ↔ k = 1)) ∧
    (k ≠ 0 → (k = 2 - 1 / k ↔ k = 1)) := by
  refine ⟨?_, fun hx hk => ?_, fun hk => ?_⟩
  · have h1 : HasDerivAt (fun b' => x + k * b' / 2 - b') (k / 2 - 1) b := by
      have := ((((hasDerivAt_id' b).const_mul k).div_const 2).const_add x).sub
        (hasDerivAt_id' b)
      convert this using 1
      ring
    have h2 : HasDerivAt (fun b' => k * b') k b := by
      simpa using (hasDerivAt_id' b).const_mul k
    convert h1.mul h2 using 1
    ring
  · have e : k * (x + (k - 2) * (x / k)) = 2 * x * (k - 1) := by
      field_simp
      ring
    rw [e]
    constructor
    · intro h
      have : k - 1 = 0 := by
        rcases mul_eq_zero.1 h with h' | h'
        · linarith
        · exact h'
      linarith
    · intro h
      rw [h]
      ring
  · constructor
    · intro h
      have h' : (k - 1) ^ 2 = 0 := by
        field_simp at h
        nlinarith
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h'
      linarith
    · intro h
      rw [h]
      norm_num

/-- **Footnote 40** (Tirole, p. 456). The incentive-compatibility argument: if the payoff is
`x · P(b) + R(b)`, the bid `b` is optimal for the estimate `x`, the bid `b'` for `x'`, and
`x < x'`, then `P(b) ≤ P(b')`: the winning probability is nondecreasing in the estimate. -/
theorem footnote_11_40 {P R : ℝ → ℝ} {x x' b b' : ℝ} (hx : x < x')
    (h : x * P b' + R b' ≤ x * P b + R b) (h' : x' * P b + R b ≤ x' * P b' + R b') :
    P b ≤ P b' := by
  nlinarith

/-- The winning probability of the bid `b` against a rival strategy `s`. -/
noncomputable def cvWinProb (s : ℝ → ℝ) (b : ℝ) : ℝ := ∫ y in (0 : ℝ)..1, fbWin (s y) b

theorem fbWin_antitone {s : ℝ → ℝ} (hs : Monotone s) (b : ℝ) :
    Antitone fun y => fbWin (s y) b := by
  intro y₁ y₂ h
  have := hs h
  simp only [fbWin]
  split_ifs <;> first | linarith |
    (exfalso; apply ‹¬s y₁ = b›; linarith [not_lt.1 ‹¬s y₁ < b›])

/-- **Footnote 40** (Tirole, p. 456), in the common-value auction. Against any nondecreasing
rival strategy `s`, if `b` is an optimal bid for the estimate `x` and `b'` for `x' > x`, then the
probability of winning (`Φ(b_i)` in a symmetric equilibrium) is no smaller at `b'`. -/
theorem footnote_11_40_auction {s : ℝ → ℝ} (hs : Monotone s) {x x' b b' : ℝ} (hx : x < x')
    (hb : ∀ c, cvPay s x c ≤ cvPay s x b) (hb' : ∀ c, cvPay s x' c ≤ cvPay s x' b') :
    cvWinProb s b ≤ cvWinProb s b' := by
  have hsplit : ∀ z c, cvPay s z c = z * cvWinProb s c +
      ∫ y in (0 : ℝ)..1, (y - c) * fbWin (s y) c := by
    intro z c
    have hw : IntervalIntegrable (fun y => fbWin (s y) c) MeasureTheory.volume 0 1 :=
      (fbWin_antitone hs c).intervalIntegrable
    have hr : IntervalIntegrable (fun y => (y - c) * fbWin (s y) c) MeasureTheory.volume 0 1 :=
      hw.continuousOn_mul (by fun_prop)
    unfold cvPay cvWinProb
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (hw.const_mul z) hr]
    congr 1
    funext y
    ring
  have h1 := hb b'
  have h2 := hb' b
  rw [hsplit, hsplit] at h1 h2
  exact footnote_11_40 (R := fun c => ∫ y in (0 : ℝ)..1, (y - c) * fbWin (s y) c) hx h1 h2

/-! ### Example 4: purification in "grab the dollar" (Figure 11.9, p. 436)

Actions `Fin 2`: `0 = I` (invest), `1 = N` (no investment). -/

/-- **Figure 11.9** (Tirole, p. 436). Player 1's payoffs in "grab the dollar". -/
def gdU₁ : Fin 2 → Fin 2 → ℝ := ![![-1, 1], ![0, 0]]

/-- **Figure 11.9** (Tirole, p. 436). Player 2's payoffs in "grab the dollar". -/
def gdU₂ : Fin 2 → Fin 2 → ℝ := ![![-1, 0], ![1, 0]]

/-- **Figure 11.9** (Tirole, p. 436). The payoff table as printed:
`(I,I) ↦ (−1,−1)`, `(I,N) ↦ (1,0)`, `(N,I) ↦ (0,1)`, `(N,N) ↦ (0,0)`. -/
theorem figure_11_9 :
    (gdU₁ 0 0, gdU₂ 0 0) = (-1, -1) ∧ (gdU₁ 0 1, gdU₂ 0 1) = (1, 0) ∧
    (gdU₁ 1 0, gdU₂ 1 0) = (0, 1) ∧ (gdU₁ 1 1, gdU₂ 1 1) = (0, 0) := by
  simp [gdU₁, gdU₂]

/-- **Claim** (Tirole, §11.4.2, p. 436). In the complete-information game the pure equilibria are
the asymmetric `(I, N)` and `(N, I)`; the only symmetric equilibrium is mixed, each firm
investing with probability `½`; and it is an equilibrium because each firm makes `0` if it does
not invest and `½(1) + ½(−1) = 0` if it does. -/
theorem claim_11_4_h :
    (∀ a b : Fin 2, IsNashEquilibrium (bimatrix gdU₁ gdU₂) (pp a b) ↔
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) ∧
    (∀ x : Fin 2 → ℝ, IsMixedStrategy x →
      (IsMixedNash (bimatrix gdU₁ gdU₂) (mp x x) ↔ x = halfHalf)) ∧
    ∑ b, halfHalf b * gdU₁ 1 b = 0 ∧ ∑ b, halfHalf b * gdU₁ 0 b = 0 := by
  refine ⟨fun a b => ?_, fun x hx => ?_, by norm_num [Fin.sum_univ_two, halfHalf, gdU₁],
    by norm_num [Fin.sum_univ_two, halfHalf, gdU₁]⟩
  · rw [bimatrix_isNash_iff]
    fin_cases a <;> fin_cases b <;> norm_num [Fin.forall_fin_two, gdU₁, gdU₂]
  · rw [bimatrix_isMixedNash_iff _ _ hx hx]
    have sx := hx.2
    have n0 := hx.1 0
    have n1 := hx.1 1
    simp only [Fin.sum_univ_two] at sx
    constructor
    · rintro ⟨h1, _⟩
      have a0 := h1 0
      have a1 := h1 1
      simp only [Fin.sum_univ_two, gdU₁] at a0 a1
      norm_num at a0 a1
      have hd : x 1 - x 0 = 0 := by
        rcases lt_trichotomy (x 1 - x 0) 0 with hlt | heq | hgt
        · nlinarith
        · exact heq
        · nlinarith
      funext a
      fin_cases a <;> simp [halfHalf] <;> linarith
    · rintro rfl
      refine ⟨fun a' => ?_, fun b' => ?_⟩
      · fin_cases a' <;> norm_num [Fin.sum_univ_two, halfHalf, gdU₁]
      · fin_cases b' <;> norm_num [Fin.sum_univ_two, halfHalf, gdU₂]

/-- **Example 4** (Tirole, p. 436). The probability that the rival invests when his type `t` is
uniform on `[−ε, ε]` (density `1/(2ε)`) and he invests iff `a(t)`. -/
noncomputable def gdInvProb (ε : ℝ) (a : ℝ → Bool) : ℝ :=
  ∫ t in (-ε)..ε, 1 / (2 * ε) * (if a t then 1 else 0)

/-- **Example 4** (Tirole, p. 436). The incomplete-information "grab the dollar": a firm of type
`t` gets `1 + t` if it is the only one to invest, `−1` if both invest, and `0` if it does not
invest; `d = true` means "invest". -/
noncomputable def gdPay (ε : ℝ) (a : ℝ → Bool) (t : ℝ) (d : Bool) : ℝ :=
  if d then (1 - gdInvProb ε a) * (1 + t) + gdInvProb ε a * (-1) else 0

/-- The strategy "invest iff `t ≥ 0`". -/
noncomputable def gdStar (t : ℝ) : Bool := decide (0 ≤ t)

theorem gdInvProb_star {ε : ℝ} (hε : 0 < ε) : gdInvProb ε gdStar = 1 / 2 := by
  unfold gdInvProb gdStar
  have e1 : Set.EqOn (fun _ => (0 : ℝ))
      (fun t => 1 / (2 * ε) * (if decide (0 ≤ t) = true then 1 else 0)) (Set.uIoo (-ε) 0) := by
    intro t ht
    rw [Set.uIoo_of_le (by linarith)] at ht
    simp [not_le.2 ht.2]
  have e2 : Set.EqOn (fun _ => 1 / (2 * ε))
      (fun t => 1 / (2 * ε) * (if decide (0 ≤ t) = true then 1 else 0)) (Set.uIoo 0 ε) := by
    intro t ht
    rw [Set.uIoo_of_le hε.le] at ht
    simp [ht.1.le]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_const.congr_uIoo e1) (intervalIntegrable_const.congr_uIoo e2),
    ← intervalIntegral.integral_congr_uIoo e1, ← intervalIntegral.integral_congr_uIoo e2]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

/-- **Claim** (Tirole, §11.4.2, p. 436). With incomplete information (`ε > 0`), the symmetric pure
strategies "`a(t < 0)` = do not invest, `a(t ≥ 0)` = invest" form a Bayesian equilibrium: the
other firm invests with probability `½`, investing yields `½(1 + t) + ½(−1)`, so the firm should
invest iff `t ≥ 0`; and each type `t ≠ 0` has a unique best action. -/
theorem claim_11_4_i {ε : ℝ} (hε : 0 < ε) :
    gdInvProb ε gdStar = 1 / 2 ∧
    (∀ t, gdPay ε gdStar t true = 1 / 2 * (1 + t) + 1 / 2 * (-1)) ∧
    IsTSymBayesEq (gdPay ε) (Set.Icc (-ε) ε) gdStar ∧
    (∀ t, 0 < t → gdPay ε gdStar t false < gdPay ε gdStar t true) ∧
    (∀ t, t < 0 → gdPay ε gdStar t true < gdPay ε gdStar t false) := by
  have hp := gdInvProb_star hε
  have hI : ∀ t, gdPay ε gdStar t true = 1 / 2 * (1 + t) + 1 / 2 * (-1) := by
    intro t
    simp only [gdPay, hp, ite_true]
    ring
  have hN : ∀ t, gdPay ε gdStar t false = 0 := fun t => by simp [gdPay]
  refine ⟨hp, hI, fun t _ d => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rcases le_or_gt 0 t with h0 | h0
    · have hs : gdStar t = true := by simp [gdStar, h0]
      rw [hs]
      cases d
      · rw [hN, hI]; linarith
      · exact le_rfl
    · have hs : gdStar t = false := by simp [gdStar, not_le.2 h0]
      rw [hs]
      cases d
      · exact le_rfl
      · rw [hN, hI]; linarith
  · rw [hN, hI]; linarith
  · rw [hN, hI]; linarith

/-- **Claim** (Tirole, §11.4.2, p. 436), made precise. For every `ε > 0` the pure-strategy
Bayesian equilibrium induces investment with probability `½`, exactly the mixed-strategy Nash
equilibrium of the complete-information game; so as `ε → 0` the induced probability converges
(trivially) to it, and every type's equilibrium payoff, at most `ε/2` in absolute value,
converges to the mixed equilibrium payoff `0`. Harsanyi's (1973) general purification theorem
is cited only and left open. -/
theorem claim_11_4_j :
    (∀ ε : ℝ, 0 < ε → gdInvProb ε gdStar = halfHalf 0) ∧
    IsMixedNash (bimatrix gdU₁ gdU₂) (mp halfHalf halfHalf) ∧
    Filter.Tendsto (fun ε => gdInvProb ε gdStar) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (halfHalf 0)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ t ∈ Set.Icc (-ε) ε, |gdPay ε gdStar t (gdStar t)| ≤ ε / 2) := by
  have hhalf : halfHalf 0 = 1 / 2 := by simp [halfHalf]
  have h1 : ∀ ε : ℝ, 0 < ε → gdInvProb ε gdStar = halfHalf 0 := fun ε hε => by
    rw [gdInvProb_star hε, hhalf]
  refine ⟨h1, ?_, ?_, fun ε hε t ht => ?_⟩
  · exact (claim_11_4_h.2.1 halfHalf isMixedStrategy_halfHalf).2 rfl
  · exact tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun ε hε => (h1 ε hε).symm)
  · obtain ⟨ht0, ht1⟩ := ht
    have hI := (claim_11_4_i hε).2.1 t
    rcases le_or_gt 0 t with h0 | h0
    · have hs : gdStar t = true := by simp [gdStar, h0]
      rw [hs, hI, abs_le]
      constructor <;> linarith
    · have hs : gdStar t = false := by simp [gdStar, not_le.2 h0]
      rw [hs]
      simp only [gdPay, Bool.false_eq_true, ite_false, abs_zero]
      linarith

end TIO.GameTheoryManual

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Uniqueness of the first-bid auction equilibrium without regularity assumptions

Tirole, footnote 18 (p. 435, Maskin-Riley) and Exercise 11.10 (p. 435, "the equilibrium bid
function is linear").

`BayesianEquilibrium` proves uniqueness only among strictly increasing bid functions
differentiable on `(0, 1)` with `b(0) = 0`. Here no regularity is assumed beyond measurability
of the strategy (needed for the expected payoff, an integral over the rival's type, to be
meaningful).

* **Tie rule.** Tirole's two-bidder payoff `fbPay` breaks ties by a fair coin. The `n`-bidder
  payoff `fbPayN` of `BayesianEquilibrium` counts ties as losses, and with that rule uniqueness
  is false: everybody bidding `1` is an equilibrium (`exercise_11_10_ties_lose_pooling`). The
  `n`-bidder model with ties broken uniformly at random is `fbPayNR` (winning probability
  `fbWinN`); the linear bid is an equilibrium of it (`exercise_11_10_random_ties`) and
  `fbPay` is its case `n = 2`, `α = 1` (`fbPay_eq_fbPayNR`).
* **Uniqueness** (`fb_unique_core`): every symmetric equilibrium bids
  `(n − 1)αt/((n − 1)α + 1)` at every type `t ∈ (0, 1]` and `b(0) ≤ 0`
  (`exercise_11_10_unique_general`, `footnote_11_18_unique_general`), and conversely
  (`exercise_11_10_unique_general_iff`, `footnote_11_18_unique_general_iff`). Type `0` is not
  pinned down: `b(0) = −1` also works (`exercise_11_10_bottom_type`,
  `footnote_11_18_bottom_type`).
* **Route**: no atoms in the bid distribution; the probability of outbidding a rival is
  nondecreasing in type (revealed preference), without flats at a positive level and positive
  for `t > 0`, so `b` is strictly increasing on `(0, 1]`; the envelope lemma `fb_envelope`
  (`U(t) = U(0) + ∫₀ᵗ s^γ ds`, no differentiability assumed) then pins `b`, type `0`'s
  optimality giving `U(0) = 0`. The measure theory used is dominated convergence
  (`fbBelow_eq_zero_of_lt`, `fbBelow_exists_pos`).
-/

namespace TIO.GameTheoryManual

open MeasureTheory Filter Topology Set

/-! ### Random tie-breaking among `n` bidders -/

/-- The probability of winning with random tie-breaking against `m` independent rivals, each
bidding strictly below the bid with probability `L` and exactly at it with probability `T`:
with `k` tied rivals (probability `C(m, k) L^{m−k} T^k`) the bidder wins with probability
`1/(k + 1)`. -/
noncomputable def fbWinN (m : ℕ) (L T : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * L ^ (m - k) * T ^ k / (k + 1)

/-- Without ties the winning probability is `L^m`. -/
theorem fbWinN_zero (m : ℕ) (L : ℝ) : fbWinN m L 0 = L ^ m := by
  unfold fbWinN
  rw [Finset.sum_range_succ']
  simp

/-- The winning probability is at least `L^m` (win when every rival bids below). -/
theorem fbWinN_ge {m : ℕ} {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) : L ^ m ≤ fbWinN m L T := by
  unfold fbWinN
  rw [Finset.sum_range_succ']
  have : 0 ≤ ∑ k ∈ Finset.range m,
      (m.choose (k + 1) : ℝ) * L ^ (m - (k + 1)) * T ^ (k + 1) / ((k + 1 : ℕ) + 1) :=
    Finset.sum_nonneg fun k _ => by positivity
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, pow_zero, one_mul, mul_one,
    Nat.cast_zero, zero_add, div_one] at this ⊢
  push_cast at this ⊢
  linarith

/-- With a positive tie probability the winning probability is positive. -/
theorem fbWinN_pos {m : ℕ} {L T : ℝ} (hL : 0 ≤ L) (hT : 0 < T) : 0 < fbWinN m L T := by
  unfold fbWinN
  refine Finset.sum_pos' (fun k _ => by positivity) ⟨m, Finset.self_mem_range_succ m, ?_⟩
  simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul]
  positivity

/-- With a positive tie probability and `m ≥ 1`, the winning probability is strictly below
`(L + T)^m`, the probability of winning when every tie is won. -/
theorem fbWinN_lt {m : ℕ} (hm : 1 ≤ m) {L T : ℝ} (hL : 0 ≤ L) (hT : 0 < T) :
    fbWinN m L T < (L + T) ^ m := by
  rw [add_comm, add_pow]
  unfold fbWinN
  refine Finset.sum_lt_sum (fun k _ => ?_) ⟨m, Finset.self_mem_range_succ m, ?_⟩
  · have h0 : 0 ≤ (m.choose k : ℝ) * L ^ (m - k) * T ^ k := by positivity
    have h1 : (1 : ℝ) ≤ k + 1 := by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith
    calc (m.choose k : ℝ) * L ^ (m - k) * T ^ k / (k + 1)
        ≤ (m.choose k : ℝ) * L ^ (m - k) * T ^ k := div_le_self h0 h1
      _ = T ^ k * L ^ (m - k) * m.choose k := by ring
  · simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul, mul_one]
    have hTm : 0 < T ^ m := pow_pos hT m
    have : (1 : ℝ) < m + 1 := by have : (1 : ℝ) ≤ m := by exact_mod_cast hm
                                 linarith
    exact div_lt_self hTm this

/-- With two bidders the winning probability is `L + T/2` (ties broken by a fair coin). -/
theorem fbWinN_one (L T : ℝ) : fbWinN 1 L T = L + T / 2 := by
  unfold fbWinN
  simp [Finset.sum_range_succ]
  ring

/-! ### The bid distribution of a measurable strategy -/

/-- The density `αx^{α−1}` is nonnegative on `[0, ∞)`. -/
theorem powDens_nonneg {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) : 0 ≤ powDens α x :=
  mul_nonneg hα.le (Real.rpow_nonneg hx _)

/-- For a measurable event `P`, `x ↦ f(x) 1{P x}` is integrable on `[0, 1]`. -/
theorem fb_indic_integrable {α : ℝ} (hα : 0 < α) {P : ℝ → Prop} [DecidablePred P]
    (hP : MeasurableSet {x | P x}) :
    IntervalIntegrable (fun x => powDens α x * (if P x then 1 else 0)) volume 0 1 := by
  have h := powDens_intervalIntegrable hα 0 1
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h ⊢
  refine (h.indicator hP).congr_fun (fun x _ => ?_) measurableSet_Ioc
  by_cases hx : P x <;> simp [hx]

/-- The probability of a bid below `c` is nonnegative. -/
theorem fbBelow_nonneg {α : ℝ} (hα : 0 < α) (s : ℝ → ℝ) (c : ℝ) : 0 ≤ fbBelow α s c :=
  intervalIntegral.integral_nonneg zero_le_one fun x hx =>
    mul_nonneg (powDens_nonneg hα hx.1) (by split_ifs <;> norm_num)

/-- The probability of a bid exactly at `c` is nonnegative. -/
theorem fbTie_nonneg {α : ℝ} (hα : 0 < α) (s : ℝ → ℝ) (c : ℝ) : 0 ≤ fbTie α s c :=
  intervalIntegral.integral_nonneg zero_le_one fun x hx =>
    mul_nonneg (powDens_nonneg hα hx.1) (by split_ifs <;> norm_num)

/-- `Prob{bid < c} + Prob{bid = c} ≤ Prob{bid < c'}` for `c < c'`. -/
theorem fbBelow_add_tie_le {α : ℝ} (hα : 0 < α) {s : ℝ → ℝ} (hs : Measurable s) {c c' : ℝ}
    (hcc : c < c') : fbBelow α s c + fbTie α s c ≤ fbBelow α s c' := by
  have i1 := fb_indic_integrable hα (P := fun x => s x < c) (measurableSet_lt hs measurable_const)
  have i2 := fb_indic_integrable hα (P := fun x => s x = c)
    (measurableSet_eq_fun hs measurable_const)
  have i3 := fb_indic_integrable hα (P := fun x => s x < c')
    (measurableSet_lt hs measurable_const)
  unfold fbBelow fbTie
  rw [← intervalIntegral.integral_add i1 i2]
  refine intervalIntegral.integral_mono_on zero_le_one (i1.add i2) i3 fun x hx => ?_
  have hf := powDens_nonneg hα hx.1
  by_cases h1 : s x < c
  · simp [h1, hcc.trans' h1, h1.ne]
  · by_cases h2 : s x = c
    · simp [h2, hcc]
    · simp only [h1, h2, ite_false, mul_zero, add_zero]
      split_ifs <;> linarith

/-- `c ↦ Prob{bid < c}` is monotone. -/
theorem fbBelow_mono {α : ℝ} (hα : 0 < α) {s : ℝ → ℝ} (hs : Measurable s) {c c' : ℝ}
    (hcc : c ≤ c') : fbBelow α s c ≤ fbBelow α s c' := by
  rcases eq_or_lt_of_le hcc with h | h
  · rw [h]
  · linarith [fbBelow_add_tie_le hα hs h, fbTie_nonneg hα s c]

/-- A tie at `c` has positive probability only if some type `x ∈ (0, 1]` other than `x = c`
bids `c`. -/
theorem fbTie_witness {α : ℝ} {s : ℝ → ℝ} {c : ℝ} (h : fbTie α s c ≠ 0) :
    ∃ x ∈ Ioc (0 : ℝ) 1, x ≠ c ∧ s x = c := by
  by_contra hne
  push Not at hne
  apply h
  unfold fbTie
  have hp : ∀ᵐ x ∂volume, x ∉ ({c} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.1 (measure_singleton c)
  rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))]
  · simp
  filter_upwards [hp] with x hx hmem
  rw [Set.uIoc_of_le zero_le_one] at hmem
  simp [hne x hmem hx]

/-- `Prob{bid < c}` only depends on the strategy on `(0, 1]`. -/
theorem fbBelow_congr {α : ℝ} {s s' : ℝ → ℝ} (h : ∀ x ∈ Ioc (0 : ℝ) 1, s x = s' x) (c : ℝ) :
    fbBelow α s c = fbBelow α s' c := by
  unfold fbBelow
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => ?_)
  rw [Set.uIoc_of_le zero_le_one] at hx
  rw [h x hx]

/-- `Prob{bid = c}` only depends on the strategy on `(0, 1]`. -/
theorem fbTie_congr {α : ℝ} {s s' : ℝ → ℝ} (h : ∀ x ∈ Ioc (0 : ℝ) 1, s x = s' x) (c : ℝ) :
    fbTie α s c = fbTie α s' c := by
  unfold fbTie
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => ?_)
  rw [Set.uIoc_of_le zero_le_one] at hx
  rw [h x hx]

/-- If the types in `(0, 1]` bidding below `c` are exactly those below `t ∈ [0, 1]`, then
`Prob{bid < c} = F(t) = t^α`. -/
theorem fbBelow_eq_of_iff {α : ℝ} (hα : 0 < α) {s : ℝ → ℝ} {c t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : ∀ x ∈ Ioc (0 : ℝ) 1, (s x < c ↔ x < t)) : fbBelow α s c = t ^ α := by
  unfold fbBelow
  rw [intervalIntegral.integral_congr_ae (g := fun x => powDens α x * (if x < t then 1 else 0))]
  · rw [be_step_integral (powDens_intervalIntegrable hα 0 1) ht.1 ht.2, powDens_cdf hα]
  refine Eventually.of_forall fun x hx => ?_
  rw [Set.uIoc_of_le zero_le_one] at hx
  simp only [h x hx]

/-- If every type in `[x, t]` bids `c`, then `Prob{bid = c} ≥ F(t) − F(x)`. -/
theorem fbTie_ge {α : ℝ} (hα : 0 < α) {s : ℝ → ℝ} (hs : Measurable s) {c x t : ℝ}
    (hx : 0 ≤ x) (ht : t ≤ 1) (hxt : x ≤ t) (h : ∀ z ∈ Icc x t, s z = c) :
    t ^ α - x ^ α ≤ fbTie α s c := by
  have it := fb_indic_integrable hα (P := fun z => z < t) (measurableSet_lt measurable_id
    measurable_const)
  have ix := fb_indic_integrable hα (P := fun z => z < x) (measurableSet_lt measurable_id
    measurable_const)
  have ic := fb_indic_integrable hα (P := fun z => s z = c)
    (measurableSet_eq_fun hs measurable_const)
  have e1 := be_step_integral (powDens_intervalIntegrable hα 0 1) (hx.trans hxt) ht
  have e2 := be_step_integral (powDens_intervalIntegrable hα 0 1) hx (hxt.trans ht)
  rw [powDens_cdf hα] at e1 e2
  rw [← e1, ← e2, ← intervalIntegral.integral_sub it ix]
  unfold fbTie
  refine intervalIntegral.integral_mono_on zero_le_one (it.sub ix) ic fun z hz => ?_
  have hf := powDens_nonneg hα hz.1
  by_cases h1 : z < x
  · simp only [h1, h1.trans_le hxt, ite_true, mul_one, sub_self]
    split_ifs <;> linarith
  · by_cases h2 : z < t
    · simp [h1, h2, h z ⟨not_lt.1 h1, h2.le⟩]
    · simp only [h1, h2, ite_false, mul_zero, sub_self]
      split_ifs <;> linarith

/-- Left continuity of the bid distribution: if `Prob{bid < c} = 0` for every `c < d`, then
`Prob{bid < d} = 0` (dominated convergence along `c_k = d − 1/(k + 1)`). -/
theorem fbBelow_eq_zero_of_lt {α : ℝ} (hα : 0 < α) {s : ℝ → ℝ} (hs : Measurable s) {d : ℝ}
    (h : ∀ c < d, fbBelow α s c = 0) : fbBelow α s d = 0 := by
  have hT := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (a := 0) (b := 1) (l := atTop)
    (F := fun k : ℕ => fun x => powDens α x * (if s x < d - 1 / ((k : ℝ) + 1) then 1 else 0))
    (f := fun x => powDens α x * (if s x < d then 1 else 0)) (powDens α)
    (Eventually.of_forall fun k => (fb_indic_integrable hα
      (P := fun x => s x < d - 1 / ((k : ℝ) + 1))
      (measurableSet_lt hs measurable_const)).def'.aestronglyMeasurable)
    (Eventually.of_forall fun k => Eventually.of_forall fun x hx => by
      rw [Set.uIoc_of_le zero_le_one] at hx
      have hf := powDens_nonneg hα hx.1.le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hf (by split_ifs <;> norm_num))]
      split_ifs <;> linarith)
    (powDens_intervalIntegrable hα 0 1)
    (Eventually.of_forall fun x _ => by
      by_cases hx : s x < d
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
        refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n, fun k hk => ?_⟩)
        have hk' : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
          gcongr
        have : s x < d - 1 / ((k : ℝ) + 1) := by linarith
        simp only
        rw [ite_eq_left hx, ite_eq_left this]
      · refine tendsto_const_nhds.congr' (Eventually.of_forall fun k => ?_)
        have : ¬ s x < d - 1 / ((k : ℝ) + 1) := by
          have : 0 < 1 / ((k : ℝ) + 1) := by positivity
          intro h'; exact hx (by linarith)
        simp only
        rw [ite_eq_right hx, ite_eq_right this])
  have h0 : (fun k : ℕ => ∫ x in (0 : ℝ)..1,
      powDens α x * (if s x < d - 1 / ((k : ℝ) + 1) then 1 else 0)) = fun _ => 0 := by
    funext k
    exact h _ (by have : 0 < 1 / ((k : ℝ) + 1) := by positivity
                  linarith)
  rw [h0] at hT
  exact tendsto_nhds_unique hT tendsto_const_nhds

/-- Some bid is beaten with positive probability: `Prob{bid < k} → 1` as `k → ∞` (dominated
convergence). -/
theorem fbBelow_exists_pos {α : ℝ} (hα : 0 < α) {s : ℝ → ℝ} (hs : Measurable s) :
    ∃ c, 0 < fbBelow α s c := by
  have hT := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (a := 0) (b := 1) (l := atTop)
    (F := fun k : ℕ => fun x => powDens α x * (if s x < (k : ℝ) then 1 else 0))
    (f := powDens α) (powDens α)
    (Eventually.of_forall fun k => (fb_indic_integrable hα (P := fun x => s x < (k : ℝ))
      (measurableSet_lt hs measurable_const)).def'.aestronglyMeasurable)
    (Eventually.of_forall fun k => Eventually.of_forall fun x hx => by
      rw [Set.uIoc_of_le zero_le_one] at hx
      have hf := powDens_nonneg hα hx.1.le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hf (by split_ifs <;> norm_num))]
      split_ifs <;> linarith)
    (powDens_intervalIntegrable hα 0 1)
    (Eventually.of_forall fun x _ => by
      obtain ⟨n, hn⟩ := exists_nat_gt (s x)
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n, fun k hk => ?_⟩)
      have : s x < (k : ℝ) := hn.trans_le (by exact_mod_cast hk)
      simp [this])
  rw [powDens_cdf hα, Real.one_rpow] at hT
  obtain ⟨k, hk⟩ := (hT.eventually (eventually_gt_nhds one_pos)).exists
  exact ⟨k, hk⟩

/-! ### The envelope (integral) form of the equilibrium payoff -/

/-- **Envelope lemma** (no differentiability assumed). Let `U` be the equilibrium payoff on
`[0, 1]` and `p(y)` the winning probability of type `y`, with `p(y) = y^γ` for `y ∈ (0, 1]` and
`p(0) ≥ 0`. If no type `t` gains by mimicking any type `y`, `U(y) + (t − y)p(y) ≤ U(t)`, then
`p(0) = 0` and `U(t) = U(0) + ∫₀ᵗ s^γ ds = U(0) + t^{γ+1}/(γ + 1)`. The payoff `U` is
`1`-Lipschitz, and its right derivative at `x` is squeezed between `x^γ` and `y^γ → x^γ`. -/
theorem fb_envelope {γ : ℝ} (hγ : 0 < γ) {U p : ℝ → ℝ}
    (hp : ∀ y ∈ Ioc (0 : ℝ) 1, p y = y ^ γ) (hp0 : 0 ≤ p 0)
    (henv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, U y + (t - y) * p y ≤ U t) :
    p 0 = 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1, U t = U 0 + t ^ (γ + 1) / (γ + 1) := by
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- `p(0) = 0`
  have hle : ∀ y ∈ Ioo (0 : ℝ) 1, p 0 ≤ y ^ γ := by
    intro y hy
    have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
    have h1 := henv y hyI 0 h0I
    have h2 := henv 0 h0I y hyI
    rw [hp y ⟨hy.1, hy.2.le⟩] at h2
    have : y * p 0 ≤ y * y ^ γ := by linarith
    exact le_of_mul_le_mul_left this hy.1
  have hlim : Tendsto (fun y : ℝ => y ^ γ) (𝓝[>] 0) (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 γ (Or.inr hγ.le)).tendsto).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [Real.zero_rpow hγ.ne'] at this
  have hp00 : p 0 = 0 :=
    le_antisymm (ge_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsGT one_pos) hle)) hp0
  have hpall : ∀ y ∈ Icc (0 : ℝ) 1, p y = y ^ γ := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with h | h
    · rw [← h, hp00, Real.zero_rpow hγ.ne']
    · exact hp y ⟨h, hy.2⟩
  refine ⟨hp00, ?_⟩
  -- `U` is `1`-Lipschitz on `[0, 1]`
  have hp01 : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ p y ∧ p y ≤ 1 := fun y hy => by
    rw [hpall y hy]
    exact ⟨Real.rpow_nonneg hy.1 γ, Real.rpow_le_one hy.1 hy.2 hγ.le⟩
  have hlip : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, dist (U y) (U x) ≤ dist y x := by
    intro x hx y hy
    have h1 := henv y hy x hx
    have h2 := henv x hx y hy
    obtain ⟨hx0, hx1⟩ := hp01 x hx
    obtain ⟨hy0, hy1⟩ := hp01 y hy
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total x y with hxy | hxy
    · rw [abs_of_nonneg (sub_nonneg.2 hxy), abs_le]
      constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 hxy) hx0,
        mul_le_mul_of_nonneg_left hy1 (sub_nonneg.2 hxy)]
    · rw [abs_of_nonpos (sub_nonpos.2 hxy), abs_le]
      constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 hxy) hy0,
        mul_le_mul_of_nonneg_left hx1 (sub_nonneg.2 hxy)]
  have hUc : ContinuousOn U (Icc 0 1) := Metric.continuousOn_iff.2 fun x hx ε hε =>
    ⟨ε, hε, fun y hy hd => (hlip x hx y hy).trans_lt hd⟩
  have hγ1 : 0 < γ + 1 := by linarith
  have hgc : ContinuousOn (fun t : ℝ => t ^ (γ + 1) / (γ + 1)) (Icc 0 1) :=
    ((Real.continuous_rpow_const hγ1.le).div_const _).continuousOn
  -- right derivatives
  have hderiv : ∀ x ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt (fun t => U t - t ^ (γ + 1) / (γ + 1)) 0 (Ici x) x := by
    intro x hx
    have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.le⟩
    have hU : HasDerivWithinAt U (x ^ γ) (Ici x) x := by
      refine hasDerivWithinAt_Ioi_iff_Ici.1 ?_
      rw [hasDerivWithinAt_iff_tendsto_slope' (s := Ioi x) (fun h => lt_irrefl x h)]
      have hup : Tendsto (fun y : ℝ => y ^ γ) (𝓝[>] x) (𝓝 (x ^ γ)) :=
        ((Real.continuousAt_rpow_const x γ (Or.inr hγ.le)).tendsto).mono_left
          nhdsWithin_le_nhds
      have hev : ∀ᶠ y in 𝓝[>] x, y ∈ Ioo x 1 := Ioo_mem_nhdsGT hx.2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
        (hev.mono fun y hy => ?_) (hev.mono fun y hy => ?_)
      · have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hx.1.trans hy.1.le, hy.2.le⟩
        have h1 := henv y hyI x hxI
        rw [hpall x hxI] at h1
        rw [slope_def_field, le_div_iff₀ (sub_pos.2 hy.1)]
        linarith
      · have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hx.1.trans hy.1.le, hy.2.le⟩
        have h2 := henv x hxI y hyI
        rw [hpall y hyI] at h2
        rw [slope_def_field, div_le_iff₀ (sub_pos.2 hy.1)]
        linarith
    have hg : HasDerivWithinAt (fun t : ℝ => t ^ (γ + 1) / (γ + 1)) (x ^ γ) (Ici x) x := by
      have := (Real.hasDerivAt_rpow_const (x := x) (p := γ + 1)
        (Or.inr (by linarith))).div_const (γ + 1)
      rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hγ1.ne'] at this
      exact this.hasDerivWithinAt
    have h := hU.sub hg
    rw [sub_self] at h
    exact h
  intro t ht
  have := constant_of_has_deriv_right_zero (hUc.sub hgc) hderiv t ht
  simp only [Pi.sub_apply, Real.zero_rpow hγ1.ne', zero_div, sub_zero] at this
  linarith

/-- If every type in `(0, t)` bids at most `c`, then `Prob{bid ≤ c} ≥ F(t) = t^α`. -/
theorem fbBelow_add_tie_ge {α : ℝ} (hα : 0 < α) {s : ℝ → ℝ} (hs : Measurable s) {c t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (h : ∀ z ∈ Ioo (0 : ℝ) t, s z ≤ c) :
    t ^ α ≤ fbBelow α s c + fbTie α s c := by
  have it := fb_indic_integrable hα (P := fun z => z < t) (measurableSet_lt measurable_id
    measurable_const)
  have i1 := fb_indic_integrable hα (P := fun x => s x < c) (measurableSet_lt hs measurable_const)
  have i2 := fb_indic_integrable hα (P := fun x => s x = c)
    (measurableSet_eq_fun hs measurable_const)
  have e := be_step_integral (powDens_intervalIntegrable hα 0 1) ht0 ht1
  rw [powDens_cdf hα] at e
  rw [← e]
  unfold fbBelow fbTie
  rw [← intervalIntegral.integral_add i1 i2]
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one it (i1.add i2) fun z hz => ?_
  have hf := powDens_nonneg hα hz.1.le
  by_cases hzt : z < t
  · rcases lt_or_eq_of_le (h z ⟨hz.1, hzt⟩) with h1 | h1
    · simp [hzt, h1, h1.ne]
    · simp [hzt, h1]
  · simp only [hzt, ite_false, mul_zero]
    have : 0 ≤ powDens α z * (if s z < c then 1 else 0) := mul_nonneg hf (by split_ifs <;> norm_num)
    have : 0 ≤ powDens α z * (if s z = c then 1 else 0) := mul_nonneg hf (by split_ifs <;> norm_num)
    linarith

/-! ### Every symmetric equilibrium is the linear one -/

/-- **Uniqueness core** (Maskin-Riley for `F(t) = t^α`, no regularity assumed). Let `m ≥ 1`
rivals with types drawn from `F(t) = t^α` use the measurable strategy `b`, ties being broken at
random (`fbWinN`), and suppose every type `t ∈ [0, 1]` maximises
`(t − c) · Prob{win | bid c}` over all real `c` at `c = b(t)`. Then
`b(t) = γ t/(γ + 1)` (`γ = mα`) for every `t ∈ (0, 1]`, and `b(0) ≤ 0`.

Steps: (1) the bid distribution has no atoms (a type above an atom gains by overbidding it, a
type below it loses money, and the atom contains a type `x ≠` its bid); (2) the probability
`q(t)` of outbidding a rival at `b(t)` is nondecreasing (revealed preference); (3) `q` has no
flat at a positive level (on a flat every type bids the same, an atom); (4) `q > 0` on `(0, 1]`
(otherwise the types in `(0, t)` all bid the essential infimum of the bids, an atom); hence
`b` is strictly increasing on `(0, 1]` and `q(t) = F(t)`; (5) the envelope lemma
`fb_envelope` gives `U(t) = ∫₀ᵗ s^γ ds` and pins `b`; type `0`'s optimality forces `U(0) = 0`. -/
theorem fb_unique_core {α : ℝ} (hα : 0 < α) {m : ℕ} (hm : 1 ≤ m) {b : ℝ → ℝ} (hb : Measurable b)
    (heq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c : ℝ,
      (t - c) * fbWinN m (fbBelow α b c) (fbTie α b c) ≤
        (t - b t) * fbWinN m (fbBelow α b (b t)) (fbTie α b (b t))) :
    (∀ t ∈ Ioc (0 : ℝ) 1, b t = (m * α) / (m * α + 1) * t) ∧ b 0 ≤ 0 := by
  have hG0 : ∀ c, 0 ≤ fbBelow α b c := fbBelow_nonneg hα b
  have hT0 : ∀ c, 0 ≤ fbTie α b c := fbTie_nonneg hα b
  have hm0 : m ≠ 0 := by omega
  -- (1) no atoms
  have hnoatom : ∀ c, fbTie α b c = 0 := by
    intro c
    by_contra hne
    obtain ⟨x, hx, hxc, hbx⟩ := fbTie_witness hne
    have hTpos : 0 < fbTie α b c := lt_of_le_of_ne (hT0 c) (Ne.symm hne)
    have hW : 0 < fbWinN m (fbBelow α b c) (fbTie α b c) := fbWinN_pos (hG0 c) hTpos
    have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    have hown := heq x hxI
    rw [hbx] at hown
    rcases lt_or_gt_of_ne hxc with hlt | hgt
    · have h1 := hown x
      have hW' : 0 ≤ fbWinN m (fbBelow α b x) (fbTie α b x) :=
        (pow_nonneg (hG0 x) m).trans (fbWinN_ge (hG0 x) (hT0 x))
      have : (x - c) * fbWinN m (fbBelow α b c) (fbTie α b c) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) hW
      rw [sub_self, zero_mul] at h1
      linarith
    · set B := fbWinN m (fbBelow α b c) (fbTie α b c) with hB
      set A := (fbBelow α b c + fbTie α b c) ^ m with hA
      have hAB : B < A := fbWinN_lt hm (hG0 c) hTpos
      have hA0 : 0 < A := hW.trans hAB
      set d := x - c with hd
      have hd0 : 0 < d := by rw [hd]; linarith
      set ε := d * (A - B) / (2 * A) with hε
      have hε0 : 0 < ε := by rw [hε]; have := sub_pos.2 hAB; positivity
      have hεd : ε < d := by
        rw [hε, div_lt_iff₀ (by positivity)]
        nlinarith [hW]
      have hdev := hown (c + ε)
      have hWA : A ≤ fbWinN m (fbBelow α b (c + ε)) (fbTie α b (c + ε)) :=
        (pow_le_pow_left₀ (add_nonneg (hG0 c) (hT0 c))
          (fbBelow_add_tie_le hα hb (by linarith : c < c + ε)) m).trans
          (fbWinN_ge (hG0 _) (hT0 _))
      have h1 : (d - ε) * A ≤
          (x - (c + ε)) * fbWinN m (fbBelow α b (c + ε)) (fbTie α b (c + ε)) := by
        rw [show x - (c + ε) = d - ε by rw [hd]; ring]
        exact mul_le_mul_of_nonneg_left hWA (by linarith)
      have h2 : (d - ε) * A = d * (A + B) / 2 := by
        rw [hε]; field_simp; ring
      have h3 : d * (A - B) / 2 ≤ 0 := by
        have : (x - c) * B = d * B := by rw [hd]
        nlinarith
      have : 0 < d * (A - B) / 2 := by have := sub_pos.2 hAB; positivity
      linarith
  have hW : ∀ c, fbWinN m (fbBelow α b c) (fbTie α b c) = fbBelow α b c ^ m := fun c => by
    rw [hnoatom c, fbWinN_zero]
  have heq' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c : ℝ,
      (t - c) * fbBelow α b c ^ m ≤ (t - b t) * fbBelow α b (b t) ^ m := by
    intro t ht c
    have := heq t ht c
    rwa [hW, hW] at this
  -- (2) monotonicity of `q(t) = Prob{rival bid < b(t)}`
  have hmono : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, x < t →
      fbBelow α b (b x) ≤ fbBelow α b (b t) := by
    intro x hx t ht hxt
    have h1 := heq' t ht (b x)
    have h2 := heq' x hx (b t)
    have : (t - x) * fbBelow α b (b x) ^ m ≤ (t - x) * fbBelow α b (b t) ^ m := by nlinarith
    exact (pow_le_pow_iff_left₀ (hG0 _) (hG0 _) hm0).1 (le_of_mul_le_mul_left this (by linarith))
  have hlt_b : ∀ x t, fbBelow α b (b x) < fbBelow α b (b t) → b x < b t := by
    intro x t h
    by_contra h'
    exact absurd (fbBelow_mono hα hb (not_lt.1 h')) (not_le.2 h)
  -- (3) no flat at a positive level
  have hflat : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, x < t →
      fbBelow α b (b x) = fbBelow α b (b t) → 0 < fbBelow α b (b t) → False := by
    intro x hx t ht hxt hq hpos
    have hR : 0 < fbBelow α b (b t) ^ m := pow_pos hpos m
    have hbz : ∀ z ∈ Icc x t, b z = b x := by
      intro z hz
      have hzI : z ∈ Icc (0 : ℝ) 1 := ⟨hx.1.trans hz.1, hz.2.trans ht.2⟩
      have hqz : fbBelow α b (b z) = fbBelow α b (b t) := by
        rcases eq_or_lt_of_le hz.1 with h | h
        · rw [← h, hq]
        rcases eq_or_lt_of_le hz.2 with h' | h'
        · rw [h']
        exact le_antisymm (hmono z hzI t ht h') (hq ▸ hmono x hx z hzI h)
      have h1 := heq' z hzI (b x)
      have h2 := heq' x hx (b z)
      rw [hqz] at h1 h2
      rw [hq] at h1 h2
      have e1 : b z * fbBelow α b (b t) ^ m ≤ b x * fbBelow α b (b t) ^ m := by nlinarith
      have e2 : b x * fbBelow α b (b t) ^ m ≤ b z * fbBelow α b (b t) ^ m := by nlinarith
      exact le_antisymm (le_of_mul_le_mul_right e1 hR) (le_of_mul_le_mul_right e2 hR)
    have hge := fbTie_ge hα hb hx.1 ht.2 hxt.le hbz
    rw [hnoatom] at hge
    have := Real.rpow_lt_rpow hx.1 hxt hα
    linarith
  have hstrict : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, x < t → 0 < fbBelow α b (b t) →
      fbBelow α b (b x) < fbBelow α b (b t) := fun x hx t ht hxt hpos =>
    lt_of_le_of_ne (hmono x hx t ht hxt) fun h => hflat x hx t ht hxt h hpos
  -- (4) every positive type outbids a rival with positive probability
  have hpos : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < fbBelow α b (b t) := by
    intro t ht
    by_contra hnot
    have hqt : fbBelow α b (b t) = 0 := le_antisymm (not_lt.1 hnot) (hG0 _)
    set Z := {c | fbBelow α b c = 0} with hZ
    have hZne : Z.Nonempty := ⟨b t, hqt⟩
    obtain ⟨k, hk⟩ := fbBelow_exists_pos hα hb
    have hZbdd : BddAbove Z := ⟨k, fun c hc => by
      by_contra h
      have := fbBelow_mono hα hb (not_le.1 h).le
      rw [show fbBelow α b c = 0 from hc] at this
      linarith⟩
    have hbelow : ∀ c < sSup Z, fbBelow α b c = 0 := by
      intro c hc
      obtain ⟨c', hc', hcc'⟩ := exists_lt_of_lt_csSup hZne hc
      exact le_antisymm ((fbBelow_mono hα hb hcc'.le).trans_eq hc') (hG0 c)
    have hGs := fbBelow_eq_zero_of_lt hα hb hbelow
    have hTs := hnoatom (sSup Z)
    have hall : ∀ z ∈ Ioo (0 : ℝ) t, b z ≤ sSup Z := by
      intro z hz
      have hzI : z ∈ Icc (0 : ℝ) 1 := ⟨hz.1.le, hz.2.le.trans ht.2⟩
      have := hmono z hzI t ⟨ht.1.le, ht.2⟩ hz.2
      rw [hqt] at this
      exact le_csSup hZbdd (le_antisymm this (hG0 _))
    have hge := fbBelow_add_tie_ge hα hb ht.1.le ht.2 hall
    rw [hGs, hTs] at hge
    have := Real.rpow_pos_of_pos ht.1 α
    linarith
  -- hence `b` is strictly increasing on `(0, 1]` and `q(t) = F(t)`
  have hiff : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Ioc (0 : ℝ) 1, (b x < b t ↔ x < t) := by
    intro t ht x hx
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    constructor
    · intro hbxt
      by_contra hxt
      rcases eq_or_lt_of_le (not_lt.1 hxt) with h | h
      · rw [h] at hbxt; exact lt_irrefl _ hbxt
      · exact lt_asymm hbxt (hlt_b t x (hstrict t htI x hxI h (hpos x hx)))
    · intro hxt
      exact hlt_b x t (hstrict x hxI t htI hxt (hpos t ht))
  have hq : ∀ t ∈ Ioc (0 : ℝ) 1, fbBelow α b (b t) = t ^ α := fun t ht =>
    fbBelow_eq_of_iff hα ⟨ht.1.le, ht.2⟩ fun x hx => hiff t ht x hx
  -- (5) the envelope formula
  set γ : ℝ := m * α with hγdef
  have hγ : 0 < γ := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    positivity
  have hp : ∀ y ∈ Ioc (0 : ℝ) 1, fbBelow α b (b y) ^ m = y ^ γ := by
    intro y hy
    rw [hq y hy, ← Real.rpow_natCast, ← Real.rpow_mul hy.1.le, hγdef, mul_comm]
  have henv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      (y - b y) * fbBelow α b (b y) ^ m + (t - y) * fbBelow α b (b y) ^ m ≤
        (t - b t) * fbBelow α b (b t) ^ m := by
    intro t ht y _
    have := heq' t ht (b y)
    linarith
  obtain ⟨hp00, hU⟩ := fb_envelope (U := fun t => (t - b t) * fbBelow α b (b t) ^ m)
    (p := fun t => fbBelow α b (b t) ^ m) hγ hp (pow_nonneg (hG0 _) m) henv
  have hγ1 : 0 < γ + 1 := by linarith
  have hlin : ∀ t ∈ Ioc (0 : ℝ) 1, b t = γ / (γ + 1) * t := by
    intro t ht
    have h := hU t ⟨ht.1.le, ht.2⟩
    rw [hp00, mul_zero, zero_add, hp t ht, Real.rpow_add_one ht.1.ne'] at h
    have htγ : 0 < t ^ γ := Real.rpow_pos_of_pos ht.1 γ
    have : t - b t = t / (γ + 1) := by
      have h' : (t - b t) * t ^ γ = t / (γ + 1) * t ^ γ := by rw [h]; ring
      exact mul_right_cancel₀ htγ.ne' h'
    have e : b t = t - t / (γ + 1) := by linarith
    rw [e]
    field_simp
    ring
  refine ⟨hlin, ?_⟩
  -- `b(0) ≤ 0`: type `0` wins with probability `0`
  by_contra hb0
  push Not at hb0
  have hG : fbBelow α b (b 0) = 0 := (pow_eq_zero_iff hm0).1 hp00
  set β := γ / (γ + 1) with hβ
  have hβ0 : 0 < β := by positivity
  set y := min 1 (b 0 / β) with hy
  have hy0 : 0 < y := lt_min one_pos (by positivity)
  have hy1 : y ≤ 1 := min_le_left _ _
  have hby : b y ≤ b 0 := by
    rw [hlin y ⟨hy0, hy1⟩]
    calc β * y ≤ β * (b 0 / β) := by gcongr; exact min_le_right _ _
      _ = b 0 := by field_simp
  have := fbBelow_mono hα hb hby
  rw [hG, hq y ⟨hy0, hy1⟩] at this
  have := Real.rpow_pos_of_pos hy0 α
  linarith

/-! ### Exercise 11.10 with random tie-breaking -/

/-- **Exercise 11.10** (Tirole, p. 435) with Tirole's tie rule. The expected payoff of a bidder
of valuation `t` bidding `b` against `n − 1` rivals with independent valuations distributed as
`F(t) = t^α` who bid `s(x)`, the object going to a highest bidder and ties among highest
bidders being broken uniformly at random (`fbWinN`). `fbPayN` instead drops ties from the
winning probability (ties lose). -/
noncomputable def fbPayNR (α : ℝ) (n : ℕ) (s : ℝ → ℝ) (t b : ℝ) : ℝ :=
  (t - b) * fbWinN (n - 1) (fbBelow α s b) (fbTie α s b)

/-- Against strictly increasing rivals ties have probability zero, so the two tie rules agree. -/
theorem fbPayNR_of_strictMono (α : ℝ) (n : ℕ) {s : ℝ → ℝ} (hs : StrictMono s) (t b : ℝ) :
    fbPayNR α n s t b = fbPayN α n s t b := by
  unfold fbPayNR fbPayN
  rw [fbTie_eq_zero α hs, fbWinN_zero]

/-- **Exercise 11.10** (Tirole, p. 435), random tie-breaking: the linear bid
`b(t) = (n − 1)αt/((n − 1)α + 1)` is a symmetric Bayesian equilibrium. -/
theorem exercise_11_10_random_ties {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 2 ≤ n) :
    IsTSymBayesEq (fbPayNR α n) (Icc 0 1) (fun t => fbBidN α n * t) := by
  have hpos : 0 < fbBidN α n := by
    have : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - 1 by omega)
    unfold fbBidN
    positivity
  have hs : StrictMono (fun t : ℝ => fbBidN α n * t) := fun a b hab =>
    mul_lt_mul_of_pos_left hab hpos
  intro t ht d
  rw [fbPayNR_of_strictMono α n hs, fbPayNR_of_strictMono α n hs]
  exact exercise_11_10 hα hn t ht d

/-- **Exercise 11.10** (Tirole, p. 435), "the equilibrium bid function is linear", in full
generality (Maskin-Riley). With `n ≥ 2` bidders, `F(t) = t^α` (`α > 0`) and random
tie-breaking, every symmetric pure-strategy Bayesian equilibrium `b` (any measurable bid
function, no monotonicity, continuity, differentiability or boundary condition assumed) is the
linear bid `b(t) = (n − 1)αt/((n − 1)α + 1)` at every type `t ∈ (0, 1]`; type `0` may bid any
`b(0) ≤ 0` (`exercise_11_10_bottom_type`). -/
theorem exercise_11_10_unique_general {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 2 ≤ n) {b : ℝ → ℝ}
    (hb : Measurable b) (heq : IsTSymBayesEq (fbPayNR α n) (Icc 0 1) b) :
    (∀ t ∈ Ioc (0 : ℝ) 1, b t = fbBidN α n * t) ∧ b 0 ≤ 0 :=
  fb_unique_core hα (m := n - 1) (by omega) hb heq

/-- **Exercise 11.10** (Tirole, p. 435): the converse of `exercise_11_10_unique_general`. Any
bid function equal to the linear bid on `(0, 1]` with `b(0) ≤ 0` is a symmetric Bayesian
equilibrium (no measurability needed: it agrees with the linear bid off a null set). -/
theorem exercise_11_10_general_suff {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 2 ≤ n) {b : ℝ → ℝ}
    (hlin : ∀ t ∈ Ioc (0 : ℝ) 1, b t = fbBidN α n * t) (hb0 : b 0 ≤ 0) :
    IsTSymBayesEq (fbPayNR α n) (Icc 0 1) b := by
  have hpos : 0 < fbBidN α n := by
    have : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - 1 by omega)
    unfold fbBidN
    positivity
  have hs : StrictMono (fun t : ℝ => fbBidN α n * t) := fun a b hab =>
    mul_lt_mul_of_pos_left hab hpos
  have hpay : ∀ t c, fbPayNR α n b t c = fbPayN α n (fun t => fbBidN α n * t) t c := by
    intro t c
    unfold fbPayNR
    rw [fbBelow_congr hlin, fbTie_congr hlin]
    exact fbPayNR_of_strictMono α n hs t c
  intro t ht d
  rw [hpay, hpay]
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst h
    have hown : fbPayN α n (fun t => fbBidN α n * t) 0 (b 0) = 0 := by
      unfold fbPayN
      rw [fbBelow_linear hα hpos, max_eq_left (min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg
        hb0 hpos.le)), Real.zero_rpow hα.ne', zero_pow (by omega), mul_zero]
    have hstar := exercise_11_10 hα hn 0 ⟨le_rfl, zero_le_one⟩ d
    rw [hown]
    simpa [fbPayN] using hstar
  · rw [hlin t ⟨h, ht.2⟩]
    exact exercise_11_10 hα hn t ht d

/-- **Exercise 11.10** (Tirole, p. 435), the complete characterisation: a measurable bid
function is a symmetric Bayesian equilibrium (random tie-breaking) iff it is the linear bid on
`(0, 1]` and `b(0) ≤ 0`. -/
theorem exercise_11_10_unique_general_iff {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 2 ≤ n)
    {b : ℝ → ℝ} (hb : Measurable b) :
    IsTSymBayesEq (fbPayNR α n) (Icc 0 1) b ↔
      (∀ t ∈ Ioc (0 : ℝ) 1, b t = fbBidN α n * t) ∧ b 0 ≤ 0 :=
  ⟨exercise_11_10_unique_general hα hn hb, fun h => exercise_11_10_general_suff hα hn h.1 h.2⟩

/-- **Exercise 11.10** (correction: `b(0) = 0` is not forced). Type `0` is indifferent among all
bids `b(0) ≤ 0`: the linear bid modified to `b(0) = −1` is still a symmetric Bayesian
equilibrium. -/
theorem exercise_11_10_bottom_type {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 2 ≤ n) :
    IsTSymBayesEq (fbPayNR α n) (Icc 0 1) (fun t => if t = 0 then -1 else fbBidN α n * t) :=
  exercise_11_10_general_suff hα hn (fun t ht => by simp [ht.1.ne']) (by norm_num)

/-- **Exercise 11.10** (correction: the tie rule matters). Under the rule of `fbPayN`, where
ties lose, uniqueness fails: every bidder bidding `1` whatever his valuation is a symmetric
Bayesian equilibrium (each type wins with probability `0` and any winning bid exceeds his
valuation), and it is not the linear bid. -/
theorem exercise_11_10_ties_lose_pooling {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 2 ≤ n) :
    IsTSymBayesEq (fbPayN α n) (Icc 0 1) (fun _ => 1) ∧ fbBidN α n * 1 ≠ 1 := by
  have hbelow : ∀ c, fbBelow α (fun _ => (1 : ℝ)) c = if 1 < c then 1 else 0 := by
    intro c
    unfold fbBelow
    by_cases h : (1 : ℝ) < c
    · simp only [h, ite_true, mul_one]
      rw [powDens_cdf hα, Real.one_rpow]
    · simp [h]
  refine ⟨fun t ht d => ?_, ?_⟩
  · unfold fbPayN
    rw [hbelow, hbelow, ite_eq_right (lt_irrefl 1), zero_pow (by omega), mul_zero]
    by_cases h : (1 : ℝ) < d
    · rw [ite_eq_left h, one_pow, mul_one]
      linarith [ht.2]
    · rw [ite_eq_right h, zero_pow (by omega), mul_zero]
  · have : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - 1 by omega)
    have hγ : 0 < ((n - 1 : ℕ) : ℝ) * α := by positivity
    unfold fbBidN
    rw [mul_one]
    intro h
    rw [div_eq_one_iff_eq (by positivity)] at h
    linarith

/-! ### Footnote 18: the two-bidder uniform auction -/

/-- Tirole's two-bidder payoff (ties broken by a fair coin) is the random-tie payoff with
`n = 2` and `F(t) = t` (`α = 1`), for a measurable rival strategy. -/
theorem fbPay_eq_fbPayNR {s : ℝ → ℝ} (hs : Measurable s) (t c : ℝ) :
    fbPay s t c = fbPayNR 1 2 s t c := by
  have hpd : ∀ x, powDens 1 x = 1 := fun x => by simp [powDens]
  have i1 := fb_indic_integrable one_pos (P := fun x => s x < c)
    (measurableSet_lt hs measurable_const)
  have i2 := fb_indic_integrable one_pos (P := fun x => s x = c)
    (measurableSet_eq_fun hs measurable_const)
  simp only [hpd, one_mul] at i1 i2
  unfold fbPay fbPayNR fbBelow fbTie
  rw [intervalIntegral.integral_const_mul, show 2 - 1 = 1 from rfl, fbWinN_one]
  congr 1
  simp only [hpd, one_mul]
  rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_add i1 (i2.div_const 2)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [fbWin]
  by_cases h1 : s x < c
  · simp [h1, h1.ne]
  · by_cases h2 : s x = c
    · simp [h2]
    · simp [h1, h2]

/-- **Footnote 18** (Tirole, p. 435; Maskin-Riley 1983) in full generality. In the two-bidder
first-price auction with uniform valuations and ties broken by a fair coin, every symmetric
pure-strategy Bayesian equilibrium `b` (any measurable bid function; no monotonicity,
continuity, differentiability or `b(0) = 0` assumed) bids `b(t) = t/2` at every type
`t ∈ (0, 1]`, and `b(0) ≤ 0`. -/
theorem footnote_11_18_unique_general {b : ℝ → ℝ} (hb : Measurable b)
    (heq : IsTSymBayesEq fbPay (Icc 0 1) b) :
    (∀ t ∈ Ioc (0 : ℝ) 1, b t = t / 2) ∧ b 0 ≤ 0 := by
  have heq' : IsTSymBayesEq (fbPayNR 1 2) (Icc 0 1) b := fun t ht d => by
    rw [← fbPay_eq_fbPayNR hb, ← fbPay_eq_fbPayNR hb]
    exact heq t ht d
  obtain ⟨h1, h2⟩ := exercise_11_10_unique_general one_pos le_rfl hb heq'
  refine ⟨fun t ht => ?_, h2⟩
  rw [h1 t ht]
  norm_num [fbBidN]
  ring

/-- **Footnote 18** (Tirole, p. 435), the complete characterisation: a measurable bid function
is a symmetric Bayesian equilibrium of the uniform two-bidder auction iff `b(t) = t/2` on
`(0, 1]` and `b(0) ≤ 0`. -/
theorem footnote_11_18_unique_general_iff {b : ℝ → ℝ} (hb : Measurable b) :
    IsTSymBayesEq fbPay (Icc 0 1) b ↔ (∀ t ∈ Ioc (0 : ℝ) 1, b t = t / 2) ∧ b 0 ≤ 0 := by
  have hc : fbBidN 1 2 = 1 / 2 := by norm_num [fbBidN]
  have e : IsTSymBayesEq fbPay (Icc 0 1) b ↔ IsTSymBayesEq (fbPayNR 1 2) (Icc 0 1) b := by
    unfold IsTSymBayesEq
    simp only [fbPay_eq_fbPayNR hb]
  rw [e, exercise_11_10_unique_general_iff one_pos le_rfl hb, hc]
  refine and_congr_left' (forall₂_congr fun t _ => ?_)
  rw [div_mul_eq_mul_div, one_mul]

/-- **Footnote 18** (correction: `b(0) = 0` is not forced). Bidding `t/2` for `t > 0` and `−1` at
`t = 0` is a symmetric Bayesian equilibrium of the uniform two-bidder auction. -/
theorem footnote_11_18_bottom_type :
    IsTSymBayesEq fbPay (Icc 0 1) (fun t => if t = 0 then -1 else t / 2) := by
  have hb : Measurable (fun t : ℝ => if t = 0 then (-1 : ℝ) else t / 2) :=
    Measurable.ite (measurableSet_singleton 0) measurable_const (measurable_id.div_const 2)
  refine (footnote_11_18_unique_general_iff hb).2 ⟨fun t ht => by simp [ht.1.ne'], by norm_num⟩

end TIO.GameTheoryManual

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Mixed strategies in the first-bid auction

Tirole, footnote 18 and Exercise 11.10 (p. 435), continued from `AuctionUniqueness`: uniqueness
among mixed strategies.

* **Bid distributions** (`BidDist`): the properties of a rival's bid distribution that the
  uniqueness arguments use, with `R x c` meaning "type `x` may bid `c`". A mixed strategy is a
  Markov kernel `κ` from types to bids (`fbBelowK`, `fbTieK`); its distribution satisfies
  `BidDist` with `R` any relation holding almost surely under each `κ x` (`bidDist_kernel`,
  dominated convergence and continuity of measures); a measurable pure strategy is the
  deterministic kernel (`bidDist_pure`).
* **Relational uniqueness core** (`fb_unique_core_rel`): the argument of `fb_unique_core` for any
  such relation, run on an arbitrary selection and then on every modification of it at one
  type, so that every bid of every type `t ∈ (0, 1]` is pinned down.
* **Mixed equilibria** (`IsTSymMixedEq`: for every type almost every bid is a best reply;
  payoff `fbPayK`): every symmetric mixed equilibrium is the pure linear one, `κ t` the Dirac
  mass at `(n − 1)αt/((n − 1)α + 1)` for every `t ∈ (0, 1]`, and type `0` bids `≤ 0` almost
  surely (`exercise_11_10_mixed`, `footnote_11_18_mixed`; nonvacuous,
  `exercise_11_10_mixed_instance`).
-/

namespace TIO.GameTheoryManual

open MeasureTheory Filter Topology Set ProbabilityTheory

/-! ### Bid distributions -/

/-- The properties of a rival's bid distribution used by the uniqueness proofs. `G c` is the
probability that the rival bids below `c`, `T c` that he bids exactly `c`, his valuation being
drawn from `F(t) = t^α` on `[0, 1]`, and `R x c` says that bid `c` is one his type `x` may use
(all his bids lie in `R x`). Pure strategies (`bidDist_pure`) and mixed strategies
(`bidDist_kernel`) both provide it. -/
structure BidDist (α : ℝ) (G T : ℝ → ℝ) (R : ℝ → ℝ → Prop) : Prop where
  /-- `Prob{bid < c} ≥ 0`. -/
  nonneg_G : ∀ c, 0 ≤ G c
  /-- `Prob{bid = c} ≥ 0`. -/
  nonneg_T : ∀ c, 0 ≤ T c
  /-- `Prob{bid ≤ c} ≤ 1`. -/
  le_one : ∀ c, G c + T c ≤ 1
  /-- `Prob{bid ≤ c} ≤ Prob{bid < c'}` for `c < c'`. -/
  add_le : ∀ c c', c < c' → G c + T c ≤ G c'
  /-- An atom at `c` is used by some type `x ∈ (0, 1]` other than `x = c`. -/
  witness : ∀ c, T c ≠ 0 → ∃ x ∈ Ioc (0 : ℝ) 1, x ≠ c ∧ R x c
  /-- If every type in `[x, t]` bids only `c`, the atom at `c` is at least `F(t) − F(x)`. -/
  tie_ge : ∀ c x t, 0 ≤ x → x ≤ t → t ≤ 1 → (∀ z ∈ Icc x t, ∀ c', R z c' → c' = c) →
    t ^ α - x ^ α ≤ T c
  /-- If, apart from type `t`, the types bidding below `c` are those below `t`, then
  `Prob{bid < c} = F(t)`. -/
  rank : ∀ c t, t ∈ Icc (0 : ℝ) 1 →
    (∀ x ∈ Ioc (0 : ℝ) 1, x ≠ t → ∀ c', R x c' → (c' < c ↔ x < t)) → G c = t ^ α
  /-- If the types in `(0, t)` bid at most `c`, then `Prob{bid ≤ c} ≥ F(t)`. -/
  below_ge : ∀ c t, 0 ≤ t → t ≤ 1 → (∀ z ∈ Ioo (0 : ℝ) t, ∀ c', R z c' → c' ≤ c) →
    t ^ α ≤ G c + T c
  /-- If the types in `(0, t)` bid below `c`, then `Prob{bid < c} ≥ F(t)`. -/
  below_ge_lt : ∀ c t, 0 ≤ t → t ≤ 1 → (∀ z ∈ Ioo (0 : ℝ) t, ∀ c', R z c' → c' < c) →
    t ^ α ≤ G c
  /-- If the types in `(0, t)` bid below `c'` or at most `c`, then
  `Prob{bid < c'} + Prob{bid ≤ c} ≥ F(t)`. -/
  below_union : ∀ c c' t, 0 ≤ t → t ≤ 1 →
    (∀ z ∈ Ioo (0 : ℝ) t, ∀ c'', R z c'' → c'' < c' ∨ c'' ≤ c) → t ^ α ≤ G c' + (G c + T c)
  /-- If no type bids below `c`, then `Prob{bid < c} = 0`. -/
  zero_of_ge : ∀ c, (∀ x ∈ Ioc (0 : ℝ) 1, ∀ c', R x c' → c ≤ c') → G c = 0
  /-- If no type bids in `[c₁, c₂)`, then `Prob{bid < c₁} = Prob{bid < c₂}`. -/
  gap : ∀ c₁ c₂, c₁ ≤ c₂ → (∀ x ∈ Ioc (0 : ℝ) 1, ∀ c', R x c' → ¬(c₁ ≤ c' ∧ c' < c₂)) →
    G c₁ = G c₂
  /-- Left continuity of `c ↦ Prob{bid < c}`. -/
  left_lim : ∀ c ε, 0 < ε → ∃ δ > 0, G c ≤ G (c - δ) + ε
  /-- The right limit of `c ↦ Prob{bid < c}` is `Prob{bid ≤ c}`. -/
  right_lim : ∀ c ε, 0 < ε → ∃ δ > 0, G (c + δ) ≤ G c + T c + ε
  /-- Some bid is beaten with positive probability. -/
  exists_pos : ∃ c, 0 < G c

/-! ### The bid distribution of a mixed strategy -/

/-- **Mixed strategies.** For a Markov kernel `κ` (type `x ↦` distribution `κ x` of his bid), the
probability that a rival with valuation drawn from `F(t) = t^α` bids strictly below `c`. -/
noncomputable def fbBelowK (α : ℝ) (κ : Kernel ℝ ℝ) (c : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, powDens α x * (κ x).real (Iio c)

/-- The probability that such a rival bids exactly `c`. -/
noncomputable def fbTieK (α : ℝ) (κ : Kernel ℝ ℝ) (c : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, powDens α x * (κ x).real {c}

/-- `x ↦ f(x) κ_x(S)` is integrable on `[0, 1]` for a measurable `S`. -/
theorem fbK_integrable {α : ℝ} (hα : 0 < α) (κ : Kernel ℝ ℝ) [IsMarkovKernel κ] {S : Set ℝ}
    (hS : MeasurableSet S) :
    IntervalIntegrable (fun x => powDens α x * (κ x).real S) volume 0 1 := by
  have h := powDens_intervalIntegrable hα 0 1
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h ⊢
  refine h.mul_bdd (c := 1) ?_ (Eventually.of_forall fun x => ?_)
  · exact ((κ.measurable_coe hS).ennreal_toReal).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one

/-- If almost every bid of a probability measure `μ` satisfies `R` and every bid satisfying `R`
lies in the measurable set `S`, then `μ(S) = 1`. -/
theorem fb_real_eq_one {μ : Measure ℝ} [IsProbabilityMeasure μ] {R : ℝ → Prop}
    (hR : ∀ᵐ c ∂μ, R c) {S : Set ℝ} (hS : MeasurableSet S) (h : ∀ c, R c → c ∈ S) :
    μ.real S = 1 := by
  have h0 : μ Sᶜ = 0 := measure_mono_null (fun c hc hRc => hc (h c hRc)) (ae_iff.1 hR)
  have h1 : μ.real Sᶜ = 0 := by rw [measureReal_def, h0, ENNReal.toReal_zero]
  rw [probReal_compl_eq_one_sub hS] at h1
  linarith

/-- If almost every bid of `μ` satisfies `R` and no bid satisfying `R` lies in `S`, then
`μ(S) = 0`. -/
theorem fb_real_eq_zero {μ : Measure ℝ} {R : ℝ → Prop} (hR : ∀ᵐ c ∂μ, R c) {S : Set ℝ}
    (h : ∀ c, R c → c ∉ S) : μ.real S = 0 := by
  have h0 : μ S = 0 := measure_mono_null (fun c hc hRc => h c hRc hc) (ae_iff.1 hR)
  rw [measureReal_def, h0, ENNReal.toReal_zero]

/-- `μ(Iio c) + μ{c} = μ(Iic c)`. -/
theorem fb_real_Iic (μ : Measure ℝ) [IsFiniteMeasure μ] (c : ℝ) :
    μ.real (Iio c) + μ.real {c} = μ.real (Iic c) := by
  rw [← Iio_union_right]
  exact (measureReal_union (by simp) (measurableSet_singleton c)).symm

/-- Dominated convergence for kernel bid distributions: if `κ_x(S_k) → κ_x(S)` for every `x`,
then `∫₀¹ f(x) κ_x(S_k) dx → ∫₀¹ f(x) κ_x(S) dx`. -/
theorem fbK_tendsto {α : ℝ} (hα : 0 < α) (κ : Kernel ℝ ℝ) [IsMarkovKernel κ] {S : ℕ → Set ℝ}
    {S' : Set ℝ} (hS : ∀ k, MeasurableSet (S k))
    (hlim : ∀ x, Tendsto (fun k => (κ x).real (S k)) atTop (𝓝 ((κ x).real S'))) :
    Tendsto (fun k => ∫ x in (0 : ℝ)..1, powDens α x * (κ x).real (S k)) atTop
      (𝓝 (∫ x in (0 : ℝ)..1, powDens α x * (κ x).real S')) :=
  intervalIntegral.tendsto_integral_filter_of_dominated_convergence (powDens α)
    (Eventually.of_forall fun k => (fbK_integrable hα κ (hS k)).def'.aestronglyMeasurable)
    (Eventually.of_forall fun k => Eventually.of_forall fun x hx => by
      rw [Set.uIoc_of_le zero_le_one] at hx
      have hf := powDens_nonneg hα hx.1.le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hf measureReal_nonneg)]
      exact mul_le_of_le_one_right hf measureReal_le_one)
    (powDens_intervalIntegrable hα 0 1)
    (Eventually.of_forall fun x _ => (hlim x).const_mul _)

/-- **Mixed strategies.** The bid distribution of a Markov kernel `κ` whose type `x ∈ (0, 1]`
bids almost surely in `R x` has the properties `BidDist`. -/
theorem bidDist_kernel {α : ℝ} (hα : 0 < α) (κ : Kernel ℝ ℝ) [IsMarkovKernel κ]
    {R : ℝ → ℝ → Prop} (hR : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ᵐ c ∂(κ x), R x c) :
    BidDist α (fbBelowK α κ) (fbTieK α κ) R := by
  have hf0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ powDens α x := fun x hx => powDens_nonneg hα hx.1
  have iI : ∀ c, IntervalIntegrable (fun x => powDens α x * (κ x).real (Iio c)) volume 0 1 :=
    fun c => fbK_integrable hα κ measurableSet_Iio
  have iT : ∀ c, IntervalIntegrable (fun x => powDens α x * (κ x).real {c}) volume 0 1 :=
    fun c => fbK_integrable hα κ (measurableSet_singleton c)
  have iC : ∀ c, IntervalIntegrable (fun x => powDens α x * (κ x).real (Iic c)) volume 0 1 :=
    fun c => fbK_integrable hα κ measurableSet_Iic
  have iS : ∀ t, IntervalIntegrable (fun x => powDens α x * (if x < t then 1 else 0)) volume 0 1 :=
    fun t => fb_indic_integrable hα (P := fun z => z < t)
      (measurableSet_lt measurable_id measurable_const)
  have hGT : ∀ c, fbBelowK α κ c + fbTieK α κ c =
      ∫ x in (0 : ℝ)..1, powDens α x * (κ x).real (Iic c) := by
    intro c
    unfold fbBelowK fbTieK
    rw [← intervalIntegral.integral_add (iI c) (iT c)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [← mul_add, fb_real_Iic]
  have hcdf : ∀ t, 0 ≤ t → t ≤ 1 →
      ∫ x in (0 : ℝ)..1, powDens α x * (if x < t then 1 else 0) = t ^ α := fun t h0 h1 => by
    rw [be_step_integral (powDens_intervalIntegrable hα 0 1) h0 h1, powDens_cdf hα]
  -- a lower bound `F(t) ≤ ∫ f κ(S)` when the types below `t` bid in `S` almost surely
  have hlow : ∀ t, 0 ≤ t → t ≤ 1 → ∀ S : Set ℝ, MeasurableSet S →
      (∀ x ∈ Ioo (0 : ℝ) 1, x < t → ∀ c, R x c → c ∈ S) →
      t ^ α ≤ ∫ x in (0 : ℝ)..1, powDens α x * (κ x).real S := by
    intro t h0 h1 S hS h
    rw [← hcdf t h0 h1]
    refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (iS t)
      (fbK_integrable hα κ hS) fun x hx => ?_
    have hf := powDens_nonneg hα hx.1.le
    by_cases hxt : x < t
    · rw [ite_eq_left hxt, mul_one,
        fb_real_eq_one (hR x ⟨hx.1, hx.2.le⟩) hS (h x hx hxt), mul_one]
    · rw [ite_eq_right hxt, mul_zero]
      exact mul_nonneg hf measureReal_nonneg
  -- limits
  have hleft : ∀ c, Tendsto (fun k : ℕ => fbBelowK α κ (c - 1 / ((k : ℝ) + 1))) atTop
      (𝓝 (fbBelowK α κ c)) := by
    intro c
    refine fbK_tendsto hα κ (fun k => measurableSet_Iio) fun x => ?_
    have hmono : Monotone fun k : ℕ => Iio (c - 1 / ((k : ℝ) + 1)) := by
      intro k l hkl y hy
      simp only [mem_Iio] at hy ⊢
      have : 1 / ((l : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by gcongr
      linarith
    have hU : (⋃ k : ℕ, Iio (c - 1 / ((k : ℝ) + 1))) = Iio c := by
      ext y
      simp only [mem_iUnion, mem_Iio]
      constructor
      · rintro ⟨k, hk⟩
        have : 0 < 1 / ((k : ℝ) + 1) := by positivity
        linarith
      · intro hy
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hy)
        exact ⟨n, by linarith⟩
    have h := tendsto_measure_iUnion_atTop (μ := κ x) hmono
    rw [hU] at h
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h
  have hright : ∀ c, Tendsto (fun k : ℕ => fbBelowK α κ (c + 1 / ((k : ℝ) + 1))) atTop
      (𝓝 (fbBelowK α κ c + fbTieK α κ c)) := by
    intro c
    rw [hGT]
    refine fbK_tendsto hα κ (fun k => measurableSet_Iio) fun x => ?_
    have hanti : Antitone fun k : ℕ => Iio (c + 1 / ((k : ℝ) + 1)) := by
      intro k l hkl y hy
      simp only [mem_Iio] at hy ⊢
      have : 1 / ((l : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by gcongr
      linarith
    have hI : (⋂ k : ℕ, Iio (c + 1 / ((k : ℝ) + 1))) = Iic c := by
      ext y
      simp only [mem_iInter, mem_Iio, mem_Iic]
      constructor
      · intro h
        by_contra hy
        push Not at hy
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hy)
        have := h n
        linarith
      · intro hy k
        have : 0 < 1 / ((k : ℝ) + 1) := by positivity
        linarith
    have h := tendsto_measure_iInter_atTop (μ := κ x)
      (fun k => measurableSet_Iio.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    rw [hI] at h
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_, fun c c' hcc => ?_, fun c hc => ?_,
    fun c x t hx hxt ht h => ?_, fun c t ht h => ?_, fun c t h0 h1 h => ?_,
    fun c t h0 h1 h => ?_, fun c c' t h0 h1 h => ?_, fun c h => ?_, fun c₁ c₂ hc h => ?_,
    fun c ε hε => ?_, fun c ε hε => ?_, ?_⟩
  -- nonneg_G
  · exact intervalIntegral.integral_nonneg zero_le_one fun x hx =>
      mul_nonneg (hf0 x hx) measureReal_nonneg
  -- nonneg_T
  · exact intervalIntegral.integral_nonneg zero_le_one fun x hx =>
      mul_nonneg (hf0 x hx) measureReal_nonneg
  -- le_one
  · rw [hGT]
    have h1 : ∫ x in (0 : ℝ)..1, powDens α x = 1 := by rw [powDens_cdf hα, Real.one_rpow]
    refine le_trans (intervalIntegral.integral_mono_on zero_le_one (iC c)
      (powDens_intervalIntegrable hα 0 1) fun x hx => ?_) h1.le
    exact mul_le_of_le_one_right (hf0 x hx) measureReal_le_one
  -- add_le
  · rw [hGT]
    refine intervalIntegral.integral_mono_on zero_le_one (iC c) (iI c') fun x hx => ?_
    exact mul_le_mul_of_nonneg_left (measureReal_mono fun y hy => lt_of_le_of_lt hy hcc)
      (hf0 x hx)
  -- witness
  · by_contra hne
    push Not at hne
    apply hc
    unfold fbTieK
    have hp : ∀ᵐ x ∂volume, x ∉ ({c} : Set ℝ) :=
      measure_eq_zero_iff_ae_notMem.1 (measure_singleton c)
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))]
    · simp
    filter_upwards [hp] with x hx hmem
    rw [Set.uIoc_of_le zero_le_one] at hmem
    rw [fb_real_eq_zero (hR x hmem) (S := {c}) fun c' hc' hcc' => hne x hmem hx
      (by rw [mem_singleton_iff] at hcc'; rwa [hcc'] at hc'), mul_zero]
  -- tie_ge
  · have e1 := hcdf t (hx.trans hxt) ht
    have e2 := hcdf x hx (hxt.trans ht)
    rw [← e1, ← e2, ← intervalIntegral.integral_sub (iS t) (iS x)]
    unfold fbTieK
    refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one ((iS t).sub (iS x)) (iT c)
      fun z hz => ?_
    have hf := powDens_nonneg hα hz.1.le
    have hT0 : 0 ≤ powDens α z * (κ z).real {c} := mul_nonneg hf measureReal_nonneg
    by_cases h1 : z < x
    · rw [ite_eq_left h1, ite_eq_left (h1.trans_le hxt), sub_self]
      exact hT0
    · by_cases h2 : z < t
      · rw [ite_eq_right h1, ite_eq_left h2, mul_zero, sub_zero, mul_one,
          fb_real_eq_one (hR z ⟨hz.1, hz.2.le⟩) (measurableSet_singleton c)
            (fun c' hc' => h z ⟨not_lt.1 h1, h2.le⟩ c' hc'), mul_one]
      · rw [ite_eq_right h1, ite_eq_right h2, sub_self]
        exact hT0
  -- rank
  · unfold fbBelowK
    rw [← hcdf t ht.1 ht.2]
    have hp : ∀ᵐ x ∂volume, x ∉ ({t} : Set ℝ) :=
      measure_eq_zero_iff_ae_notMem.1 (measure_singleton t)
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hp] with x hx hmem
    rw [Set.uIoc_of_le zero_le_one] at hmem
    have hxt : x ≠ t := hx
    by_cases hlt : x < t
    · rw [ite_eq_left hlt, fb_real_eq_one (hR x hmem) measurableSet_Iio
        (fun c' hc' => (h x hmem hxt c' hc').2 hlt)]
    · rw [ite_eq_right hlt, fb_real_eq_zero (hR x hmem) (S := Iio c)
        (fun c' hc' hlt' => hlt ((h x hmem hxt c' hc').1 hlt'))]
  -- below_ge
  · rw [hGT]
    exact hlow t h0 h1 _ measurableSet_Iic fun x hx hxt c' hc' => h x ⟨hx.1, hxt⟩ c' hc'
  -- below_ge_lt
  · exact hlow t h0 h1 _ measurableSet_Iio fun x hx hxt c' hc' => h x ⟨hx.1, hxt⟩ c' hc'
  -- below_union
  · rw [hGT]
    refine (hlow t h0 h1 (Iio c' ∪ Iic c) (measurableSet_Iio.union measurableSet_Iic)
      fun x hx hxt c'' hc'' => h x ⟨hx.1, hxt⟩ c'' hc'').trans ?_
    unfold fbBelowK
    rw [← intervalIntegral.integral_add (iI c') (iC c)]
    refine intervalIntegral.integral_mono_on zero_le_one
      (fbK_integrable hα κ (measurableSet_Iio.union measurableSet_Iic)) ((iI c').add (iC c))
      fun x hx => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (measureReal_union_le _ _) (hf0 x hx)
  -- zero_of_ge
  · unfold fbBelowK
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))]
    · simp
    refine Eventually.of_forall fun x hmem => ?_
    rw [Set.uIoc_of_le zero_le_one] at hmem
    rw [fb_real_eq_zero (hR x hmem) (S := Iio c) fun c' hc' hlt => not_lt.2 (h x hmem c' hc') hlt,
      mul_zero]
  -- gap
  · unfold fbBelowK
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hmem => ?_)
    rw [Set.uIoc_of_le zero_le_one] at hmem
    have h0 := fb_real_eq_zero (hR x hmem) (S := Ico c₁ c₂) fun c' hc' hmem' =>
      h x hmem c' hc' hmem'
    have e : Iio c₂ = Iio c₁ ∪ Ico c₁ c₂ := (Iio_union_Ico_eq_Iio hc).symm
    rw [e, measureReal_union (s₁ := Iio c₁) (s₂ := Ico c₁ c₂)
      (fun u hu1 hu2 y hy => absurd (hu2 hy).1 (not_le.2 (hu1 hy))) measurableSet_Ico, h0,
      add_zero]
  -- left_lim
  · have hev := (hleft c).eventually (eventually_gt_nhds (by linarith : fbBelowK α κ c - ε <
      fbBelowK α κ c))
    obtain ⟨k, hk⟩ := hev.exists
    exact ⟨1 / ((k : ℝ) + 1), by positivity, by linarith⟩
  -- right_lim
  · have hev := (hright c).eventually (eventually_lt_nhds (by linarith :
      fbBelowK α κ c + fbTieK α κ c < fbBelowK α κ c + fbTieK α κ c + ε))
    obtain ⟨k, hk⟩ := hev.exists
    exact ⟨1 / ((k : ℝ) + 1), by positivity, hk.le⟩
  -- exists_pos
  · have hT : Tendsto (fun k : ℕ => fbBelowK α κ k) atTop (𝓝 1) := by
      have h1 : ∫ x in (0 : ℝ)..1, powDens α x * (κ x).real univ = 1 := by
        simp only [probReal_univ, mul_one]
        rw [powDens_cdf hα, Real.one_rpow]
      rw [← h1]
      refine fbK_tendsto hα κ (fun k => measurableSet_Iio) fun x => ?_
      have hmono : Monotone fun k : ℕ => Iio (k : ℝ) := fun k l hkl y hy => by
        simp only [mem_Iio] at hy ⊢
        exact lt_of_lt_of_le hy (by exact_mod_cast hkl)
      have hU : (⋃ k : ℕ, Iio (k : ℝ)) = univ := by
        ext y
        simp only [mem_iUnion, mem_Iio, mem_univ, iff_true]
        exact exists_nat_gt y
      have h := tendsto_measure_iUnion_atTop (μ := κ x) hmono
      rw [hU] at h
      exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h
    obtain ⟨k, hk⟩ := (hT.eventually (eventually_gt_nhds one_pos)).exists
    exact ⟨k, hk⟩

/-- A pure (measurable) strategy is the deterministic kernel: its bid distribution `fbBelow`,
`fbTie` has the properties `BidDist`, type `x` bidding only `b(x)`. -/
theorem bidDist_pure {α : ℝ} (hα : 0 < α) {b : ℝ → ℝ} (hb : Measurable b) :
    BidDist α (fbBelow α b) (fbTie α b) (fun x c => b x = c) := by
  have e1 : fbBelow α b = fbBelowK α (Kernel.deterministic b hb) := by
    funext c
    unfold fbBelow fbBelowK
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [Kernel.deterministic_apply]
    by_cases h : b x < c
    · simp [measureReal_def, h]
    · simp [measureReal_def, h]
  have e2 : fbTie α b = fbTieK α (Kernel.deterministic b hb) := by
    funext c
    unfold fbTie fbTieK
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [Kernel.deterministic_apply]
    by_cases h : b x = c
    · simp [measureReal_def, h]
    · simp [measureReal_def, h]
  rw [e1, e2]
  refine bidDist_kernel hα _ fun x _ => ?_
  rw [Kernel.deterministic_apply, ae_dirac_eq]
  exact Filter.eventually_pure.2 rfl

/-- The bid distribution function is monotone. -/
theorem BidDist.mono {α : ℝ} {G T : ℝ → ℝ} {R : ℝ → ℝ → Prop} (D : BidDist α G T R) {c c' : ℝ}
    (h : c ≤ c') : G c ≤ G c' := by
  rcases eq_or_lt_of_le h with h | h
  · rw [h]
  · linarith [D.add_le c c' h, D.nonneg_T c]

/-- If `Prob{bid < c} = 0` for every `c < d`, then `Prob{bid < d} = 0`. -/
theorem BidDist.left_cont {α : ℝ} {G T : ℝ → ℝ} {R : ℝ → ℝ → Prop} (D : BidDist α G T R)
    {d : ℝ} (h : ∀ c < d, G c = 0) : G d = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (D.nonneg_G d)
  obtain ⟨δ, hδ, hle⟩ := D.left_lim d ε hε
  rw [h (d - δ) (by linarith), zero_add] at hle
  linarith

/-- Without atoms the bid distribution function is continuous. -/
theorem BidDist.continuous_of_noatom {α : ℝ} {G T : ℝ → ℝ} {R : ℝ → ℝ → Prop}
    (D : BidDist α G T R) (h0 : ∀ c, T c = 0) : Continuous G := by
  refine Metric.continuous_iff.2 fun c ε hε => ?_
  obtain ⟨δ₁, hδ₁, h₁⟩ := D.left_lim c (ε / 2) (by positivity)
  obtain ⟨δ₂, hδ₂, h₂⟩ := D.right_lim c (ε / 2) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun c' hc' => ?_⟩
  rw [Real.dist_eq] at hc' ⊢
  rw [h0, add_zero] at h₂
  have hd1 := min_le_left δ₁ δ₂
  have hd2 := min_le_right δ₁ δ₂
  rw [abs_lt] at hc' ⊢
  rcases le_total c' c with h | h
  · have a1 := D.mono h
    have a2 := D.mono (show c - δ₁ ≤ c' by linarith)
    constructor <;> linarith
  · have a1 := D.mono h
    have a2 := D.mono (show c' ≤ c + δ₂ by linarith)
    constructor <;> linarith

/-! ### The symmetric uniqueness argument for any strategy relation -/

/-- **Uniqueness core, relational form** (covers mixed strategies). Let the `m ≥ 1` rivals' bids
have distribution `(G, T)` with types `x` bidding in `R x` (`BidDist`), ties broken at random,
every type `t ∈ [0, 1]` using some bid, and every bid `c ∈ R t` being a best reply of type `t`.
Then every type `t ∈ (0, 1]` bids only `mα t/(mα + 1)` and type `0` only bids `≤ 0`. The proof is
that of `fb_unique_core`, run for an arbitrary selection `b(t) ∈ R t`. -/
theorem fb_unique_core_rel {α : ℝ} (hα : 0 < α) {m : ℕ} (hm : 1 ≤ m) {G T : ℝ → ℝ}
    {R : ℝ → ℝ → Prop} (D : BidDist α G T R) (hE1 : ∀ t ∈ Icc (0 : ℝ) 1, ∃ c, R t c)
    (hE2 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, R t c → ∀ d,
      (t - d) * fbWinN m (G d) (T d) ≤ (t - c) * fbWinN m (G c) (T c)) :
    (∀ t ∈ Ioc (0 : ℝ) 1, ∀ c, R t c → c = (m * α) / (m * α + 1) * t) ∧
      (∀ c, R 0 c → c ≤ 0) := by
  have hG0 := D.nonneg_G
  have hT0 := D.nonneg_T
  have hm0 : m ≠ 0 := by omega
  -- (1) no atoms
  have hnoatom : ∀ c, T c = 0 := by
    intro c
    by_contra hne
    obtain ⟨x, hx, hxc, hRx⟩ := D.witness c hne
    have hTpos : 0 < T c := lt_of_le_of_ne (hT0 c) (Ne.symm hne)
    have hW : 0 < fbWinN m (G c) (T c) := fbWinN_pos (hG0 c) hTpos
    have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    have hown := hE2 x hxI c hRx
    rcases lt_or_gt_of_ne hxc with hlt | hgt
    · have h1 := hown x
      have : (x - c) * fbWinN m (G c) (T c) < 0 := mul_neg_of_neg_of_pos (by linarith) hW
      rw [sub_self, zero_mul] at h1
      linarith
    · set B := fbWinN m (G c) (T c) with hB
      set A := (G c + T c) ^ m with hA
      have hAB : B < A := fbWinN_lt hm (hG0 c) hTpos
      have hA0 : 0 < A := hW.trans hAB
      set d := x - c with hd
      have hd0 : 0 < d := by rw [hd]; linarith
      set ε := d * (A - B) / (2 * A) with hε
      have hε0 : 0 < ε := by rw [hε]; have := sub_pos.2 hAB; positivity
      have hεd : ε < d := by
        rw [hε, div_lt_iff₀ (by positivity)]
        nlinarith [hW]
      have hdev := hown (c + ε)
      have hWA : A ≤ fbWinN m (G (c + ε)) (T (c + ε)) :=
        (pow_le_pow_left₀ (add_nonneg (hG0 c) (hT0 c))
          (D.add_le c (c + ε) (by linarith)) m).trans (fbWinN_ge (hG0 _) (hT0 _))
      have h1 : (d - ε) * A ≤ (x - (c + ε)) * fbWinN m (G (c + ε)) (T (c + ε)) := by
        rw [show x - (c + ε) = d - ε by rw [hd]; ring]
        exact mul_le_mul_of_nonneg_left hWA (by linarith)
      have h2 : (d - ε) * A = d * (A + B) / 2 := by
        rw [hε]; field_simp; ring
      have h3 : d * (A - B) / 2 ≤ 0 := by
        have : (x - c) * B = d * B := by rw [hd]
        nlinarith
      have : 0 < d * (A - B) / 2 := by have := sub_pos.2 hAB; positivity
      linarith
  have hW : ∀ c, fbWinN m (G c) (T c) = G c ^ m := fun c => by rw [hnoatom c, fbWinN_zero]
  have heq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, R t c → ∀ d, (t - d) * G d ^ m ≤ (t - c) * G c ^ m := by
    intro t ht c hc d
    have := hE2 t ht c hc d
    rwa [hW, hW] at this
  -- (2) monotonicity
  have hmono : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, x < t → ∀ c c', R x c → R t c' →
      G c ≤ G c' := by
    intro x hx t ht hxt c c' hc hc'
    have h1 := heq t ht c' hc' c
    have h2 := heq x hx c hc c'
    have : (t - x) * G c ^ m ≤ (t - x) * G c' ^ m := by nlinarith
    exact (pow_le_pow_iff_left₀ (hG0 _) (hG0 _) hm0).1 (le_of_mul_le_mul_left this (by linarith))
  -- (3) no flat at a positive level
  have hflat : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, x < t → ∀ c c', R x c → R t c' →
      G c = G c' → 0 < G c' → False := by
    intro x hx t ht hxt c c' hc hc' hq hpos
    have hR0 : 0 < G c' ^ m := pow_pos hpos m
    set x' := (2 * x + t) / 3 with hx'
    set t' := (x + 2 * t) / 3 with ht'
    have hz : ∀ z ∈ Icc x' t', ∀ c'', R z c'' → c'' = c := by
      intro z hz c'' hc''
      have hzI : z ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hz.1, hx.1], by linarith [hz.2, ht.2]⟩
      have hxz : x < z := by linarith [hz.1]
      have hzt : z < t := by linarith [hz.2]
      have hq'' : G c'' = G c' :=
        le_antisymm (hmono z hzI t ht hzt c'' c' hc'' hc') (hq ▸ hmono x hx z hzI hxz c c'' hc hc'')
      have h1 := heq z hzI c'' hc'' c
      have h2 := heq x hx c hc c''
      rw [hq'', ← hq] at h1 h2
      have hRc : 0 < G c ^ m := by rwa [hq]
      have e1 : c'' * G c ^ m ≤ c * G c ^ m := by nlinarith
      have e2 : c * G c ^ m ≤ c'' * G c ^ m := by nlinarith
      exact le_antisymm (le_of_mul_le_mul_right e1 hRc) (le_of_mul_le_mul_right e2 hRc)
    have hge := D.tie_ge c x' t' (by linarith [hx.1]) (by linarith) (by linarith [ht.2]) hz
    rw [hnoatom] at hge
    have := Real.rpow_lt_rpow (by linarith [hx.1] : (0 : ℝ) ≤ x') (by linarith : x' < t') hα
    linarith
  have hstrict : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, x < t → ∀ c c', R x c → R t c' →
      0 < G c' → G c < G c' := fun x hx t ht hxt c c' hc hc' hpos =>
    lt_of_le_of_ne (hmono x hx t ht hxt c c' hc hc') fun h => hflat x hx t ht hxt c c' hc hc' h hpos
  have hlt_b : ∀ c c', G c < G c' → c < c' := fun c c' h => by
    by_contra h'
    exact absurd (D.mono (not_lt.1 h')) (not_le.2 h)
  -- (4) positivity
  have hpos : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ c, R t c → 0 < G c := by
    intro t ht c0 hc0
    by_contra hnot
    have hq0 : G c0 = 0 := le_antisymm (not_lt.1 hnot) (hG0 _)
    set Z := {c | G c = 0} with hZ
    have hZne : Z.Nonempty := ⟨c0, hq0⟩
    obtain ⟨k, hk⟩ := D.exists_pos
    have hZbdd : BddAbove Z := ⟨k, fun c hc => by
      by_contra h
      have := D.mono (not_le.1 h).le
      rw [show G c = 0 from hc] at this
      linarith⟩
    have hbelow : ∀ c < sSup Z, G c = 0 := by
      intro c hc
      obtain ⟨c', hc', hcc'⟩ := exists_lt_of_lt_csSup hZne hc
      exact le_antisymm ((D.mono hcc'.le).trans_eq hc') (hG0 c)
    have hGs := D.left_cont hbelow
    have hall : ∀ z ∈ Ioo (0 : ℝ) t, ∀ c'', R z c'' → c'' ≤ sSup Z := by
      intro z hz c'' hc''
      have hzI : z ∈ Icc (0 : ℝ) 1 := ⟨hz.1.le, hz.2.le.trans ht.2⟩
      have := hmono z hzI t ⟨ht.1.le, ht.2⟩ hz.2 c'' c0 hc'' hc0
      rw [hq0] at this
      exact le_csSup hZbdd (le_antisymm this (hG0 _))
    have hge := D.below_ge (sSup Z) t ht.1.le ht.2 hall
    rw [hGs, hnoatom, add_zero] at hge
    have := Real.rpow_pos_of_pos ht.1 α
    linarith
  -- (5) every bid of type `t` is beaten with probability `F(t)`
  have hq : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ c, R t c → G c = t ^ α := by
    intro t ht c hc
    refine D.rank c t ⟨ht.1.le, ht.2⟩ fun x hx hxt c' hc' => ?_
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    constructor
    · intro hlt
      by_contra hge
      have hgt : t < x := lt_of_le_of_ne (not_lt.1 hge) (Ne.symm hxt)
      exact lt_asymm hlt (hlt_b _ _ (hstrict t htI x hxI hgt c c' hc hc' (hpos x hx c' hc')))
    · intro hlt
      exact hlt_b _ _ (hstrict x hxI t htI hlt c' c hc' hc (hpos t ht c hc))
  -- (6) the envelope formula, for an arbitrary selection
  set γ : ℝ := m * α with hγdef
  have hγ : 0 < γ := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    positivity
  have hγ1 : 0 < γ + 1 := by linarith
  have key : ∀ b : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, R t (b t)) →
      (∀ t ∈ Ioc (0 : ℝ) 1, b t = γ / (γ + 1) * t) ∧ G (b 0) = 0 := by
    intro b hb
    have hp : ∀ y ∈ Ioc (0 : ℝ) 1, G (b y) ^ m = y ^ γ := by
      intro y hy
      rw [hq y hy _ (hb y ⟨hy.1.le, hy.2⟩), ← Real.rpow_natCast, ← Real.rpow_mul hy.1.le,
        hγdef, mul_comm]
    have henv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        (y - b y) * G (b y) ^ m + (t - y) * G (b y) ^ m ≤ (t - b t) * G (b t) ^ m := by
      intro t ht y _
      have := heq t ht (b t) (hb t ht) (b y)
      linarith
    obtain ⟨hp00, hU⟩ := fb_envelope (U := fun t => (t - b t) * G (b t) ^ m)
      (p := fun t => G (b t) ^ m) hγ hp (pow_nonneg (hG0 _) m) henv
    refine ⟨fun t ht => ?_, (pow_eq_zero_iff hm0).1 hp00⟩
    have h := hU t ⟨ht.1.le, ht.2⟩
    rw [hp00, mul_zero, zero_add, hp t ht, Real.rpow_add_one ht.1.ne'] at h
    have htγ : 0 < t ^ γ := Real.rpow_pos_of_pos ht.1 γ
    have : t - b t = t / (γ + 1) := by
      have h' : (t - b t) * t ^ γ = t / (γ + 1) * t ^ γ := by rw [h]; ring
      exact mul_right_cancel₀ htγ.ne' h'
    have e : b t = t - t / (γ + 1) := by linarith
    rw [e]
    field_simp
    ring
  have hsel : ∀ t, ∃ c, t ∈ Icc (0 : ℝ) 1 → R t c := fun t => by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · obtain ⟨c, hc⟩ := hE1 t ht
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose b hb using hsel
  have hupd : ∀ t0 c0, R t0 c0 → ∀ t ∈ Icc (0 : ℝ) 1, R t (Function.update b t0 c0 t) := by
    intro t0 c0 hc0 t ht
    by_cases h : t = t0
    · subst h; rw [Function.update_self]; exact hc0
    · rw [Function.update_of_ne h]; exact hb t ht
  have hlin := (key b fun t ht => hb t ht).1
  refine ⟨fun t ht c hc => ?_, fun c hc => ?_⟩
  · have := (key _ (hupd t c hc)).1 t ht
    rwa [Function.update_self] at this
  · have hG := (key _ (hupd 0 c hc)).2
    rw [Function.update_self] at hG
    by_contra hc0
    push Not at hc0
    set β := γ / (γ + 1) with hβ
    have hβ0 : 0 < β := by positivity
    set y := min 1 (c / β) with hy
    have hy0 : 0 < y := lt_min one_pos (by positivity)
    have hy1 : y ≤ 1 := min_le_left _ _
    have hby : b y ≤ c := by
      rw [hlin y ⟨hy0, hy1⟩]
      calc β * y ≤ β * (c / β) := by gcongr; exact min_le_right _ _
        _ = c := by field_simp
    have := D.mono hby
    rw [hG, hq y ⟨hy0, hy1⟩ _ (hb y ⟨hy0.le, hy1⟩)] at this
    have := Real.rpow_pos_of_pos hy0 α
    linarith

/-- A probability measure on bids that is almost surely equal to `a` is the Dirac mass at `a`. -/
theorem fb_eq_dirac {μ : Measure ℝ} [IsProbabilityMeasure μ] {a : ℝ} (h : ∀ᵐ c ∂μ, c = a) :
    μ = Measure.dirac a := by
  ext S hS
  rw [Measure.dirac_apply' _ hS]
  have hnull := ae_iff.1 h
  by_cases ha : a ∈ S
  · rw [Set.indicator_of_mem ha, Pi.one_apply]
    exact (prob_compl_eq_zero_iff hS).1
      (measure_mono_null (fun c (hc : c ∈ Sᶜ) (hca : c = a) => hc (by rw [hca]; exact ha)) hnull)
  · rw [Set.indicator_of_notMem ha]
    exact measure_mono_null (fun c (hc : c ∈ S) (hca : c = a) => ha (by rw [← hca]; exact hc))
      hnull

/-! ### Exercise 11.10 and footnote 18 with mixed strategies -/

/-- **Mixed strategies** (Tirole, p. 435). The expected payoff of a bidder of valuation `t`
bidding `c` against `n − 1` rivals who use the mixed strategy `κ` (a Markov kernel from types to
bids), valuations i.i.d. `F(t) = t^α`, ties broken at random. -/
noncomputable def fbPayK (α : ℝ) (n : ℕ) (κ : Kernel ℝ ℝ) (t c : ℝ) : ℝ :=
  (t - c) * fbWinN (n - 1) (fbBelowK α κ c) (fbTieK α κ c)

/-- **Definition.** A symmetric mixed-strategy Bayesian equilibrium: when the rivals use the
kernel `κ`, for every type `t ∈ T` almost every bid drawn from `κ t` maximises `U κ t` over all
bids. -/
def IsTSymMixedEq (U : Kernel ℝ ℝ → ℝ → ℝ → ℝ) (T : Set ℝ) (κ : Kernel ℝ ℝ) : Prop :=
  ∀ t ∈ T, ∀ᵐ c ∂(κ t), ∀ d, U κ t d ≤ U κ t c

/-- **Exercise 11.10** (Tirole, p. 435) with mixed strategies. With `n ≥ 2` bidders,
`F(t) = t^α` and random tie-breaking, in every symmetric mixed-strategy Bayesian equilibrium `κ`
every type `t ∈ (0, 1]` bids the linear bid `(n − 1)αt/((n − 1)α + 1)` with probability one
(`κ t` is the Dirac mass there), and type `0` bids `≤ 0` almost surely: every mixed equilibrium is
the pure linear one. -/
theorem exercise_11_10_mixed {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 2 ≤ n) (κ : Kernel ℝ ℝ)
    [IsMarkovKernel κ] (heq : IsTSymMixedEq (fbPayK α n) (Icc 0 1) κ) :
    (∀ t ∈ Ioc (0 : ℝ) 1, κ t = Measure.dirac (fbBidN α n * t)) ∧ ∀ᵐ c ∂(κ 0), c ≤ 0 := by
  set R : ℝ → ℝ → Prop := fun x c => ∀ d, fbPayK α n κ x d ≤ fbPayK α n κ x c with hRdef
  have D := bidDist_kernel hα κ (R := R) fun x hx => heq x ⟨hx.1.le, hx.2⟩
  obtain ⟨h1, h0⟩ := fb_unique_core_rel hα (m := n - 1) (by omega) D
    (fun t ht => (heq t ht).exists) (fun t _ c hc d => hc d)
  refine ⟨fun t ht => fb_eq_dirac ?_, (heq 0 ⟨le_rfl, zero_le_one⟩).mono fun c hc => h0 c hc⟩
  exact (heq t ⟨ht.1.le, ht.2⟩).mono fun c hc => h1 t ht c hc

/-- **Footnote 18** (Tirole, p. 435) with mixed strategies: in the two-bidder uniform auction
(ties broken by a fair coin), in every symmetric mixed-strategy equilibrium each type
`t ∈ (0, 1]` bids `t/2` with probability one, and type `0` bids `≤ 0` almost surely. -/
theorem footnote_11_18_mixed (κ : Kernel ℝ ℝ) [IsMarkovKernel κ]
    (heq : IsTSymMixedEq (fbPayK 1 2) (Icc 0 1) κ) :
    (∀ t ∈ Ioc (0 : ℝ) 1, κ t = Measure.dirac (t / 2)) ∧ ∀ᵐ c ∂(κ 0), c ≤ 0 := by
  obtain ⟨h1, h0⟩ := exercise_11_10_mixed one_pos le_rfl κ heq
  refine ⟨fun t ht => ?_, h0⟩
  rw [h1 t ht]
  congr 1
  norm_num [fbBidN]
  ring

/-- **Mixed strategies**: the pure linear equilibrium, as the deterministic kernel, is a
symmetric mixed-strategy equilibrium (`exercise_11_10_mixed` is not vacuous). -/
theorem exercise_11_10_mixed_instance {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 2 ≤ n) :
    IsTSymMixedEq (fbPayK α n) (Icc 0 1)
      (Kernel.deterministic (fun t => fbBidN α n * t) (measurable_const.mul measurable_id)) := by
  set b : ℝ → ℝ := fun t => fbBidN α n * t
  have hb : Measurable b := measurable_const.mul measurable_id
  have e1 : ∀ c, fbBelowK α (Kernel.deterministic b hb) c = fbBelow α b c := by
    intro c
    unfold fbBelow fbBelowK
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [Kernel.deterministic_apply]
    by_cases h : b x < c
    · simp [measureReal_def, h]
    · simp [measureReal_def, h]
  have e2 : ∀ c, fbTieK α (Kernel.deterministic b hb) c = fbTie α b c := by
    intro c
    unfold fbTie fbTieK
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [Kernel.deterministic_apply]
    by_cases h : b x = c
    · simp [measureReal_def, h]
    · simp [measureReal_def, h]
  intro t ht
  rw [Kernel.deterministic_apply, ae_dirac_eq]
  refine Filter.eventually_pure.2 fun d => ?_
  have := exercise_11_10_random_ties hα hn t ht d
  unfold fbPayNR at this
  unfold fbPayK
  rwa [e1, e2, e1, e2]

end TIO.GameTheoryManual

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Asymmetric equilibria of the two-bidder first-bid auction

Tirole, footnote 18 and Exercise 11.10 (p. 435) with two bidders who may use different (pure or
mixed) strategies; valuations i.i.d. `F(t) = t^α`, ties broken at random.

* `AsymEq2` bundles the equilibrium conditions for two bid distributions (`BidDist`).
* **Structure of any equilibrium** (`fb_asym_core`, Maskin-Riley/Lebrun for identical priors):
  no atoms (`fb_asym_noatom`), bids strictly increasing in type (`fb_asym_mono`, `fb_asym_flat`,
  `fb_asym_pos`, `fb_asym_order`), own rank `G(b(t)) = F(t)` (`fb_asym_rank`), bids below
  values (`fb_asym_below`), a common top bid (`fb_asym_top`), no gaps (`fb_asym_nogapL`,
  `fb_asym_nogapR`, `fb_asym_range`); then the comparison of the two bid distributions
  (`fb_asym_compare`): where bidder 1's type at a bid is the higher one, the ratio of the bid
  distribution functions can only increase with the bid, which contradicts their equality at
  the top; so `b₁ = b₂` on `(0, 1]` (`fb_asym_not_lt`) and the envelope lemma pins the bids.
* **Results**: every asymmetric pure equilibrium with measurable strategies is the symmetric
  linear one on `(0, 1]` (`exercise_11_10_asym_two`, `footnote_11_18_asym`; nonvacuous,
  `exercise_11_10_asym_two_instance`), and so is every asymmetric mixed equilibrium
  (`exercise_11_10_mixed_asym_two`, `footnote_11_18_mixed_asym`). The `n`-bidder asymmetric case
  is in `AuctionAsymmetricN`.
-/

namespace TIO.GameTheoryManual

open MeasureTheory Filter Topology Set ProbabilityTheory

/-! ### Two bidders using possibly different strategies -/

/-- A strategy relation: `R x c` says that type `x` may bid `c`. -/
abbrev BidRel : Type := ℝ → ℝ → Prop

/-- The hypotheses of an equilibrium of the two-bidder auction with random tie-breaking, from
the point of view of bidder 1 (unprimed: distribution `(G, T)`, bids `R`) facing bidder 2
(primed). Bidder `i` wins against a bid distribution `(G, T)` at bid `c` with probability
`G c + T c / 2`. -/
structure AsymEq2 (α : ℝ) (G T : ℝ → ℝ) (R : BidRel) (G' T' : ℝ → ℝ) (R' : BidRel) : Prop where
  /-- Bidder 1's bid distribution. -/
  dist : BidDist α G T R
  /-- Bidder 2's bid distribution. -/
  dist' : BidDist α G' T' R'
  /-- Every type of bidder 1 uses some bid. -/
  uses : ∀ t ∈ Icc (0 : ℝ) 1, ∃ c, R t c
  /-- Every type of bidder 2 uses some bid. -/
  uses' : ∀ t ∈ Icc (0 : ℝ) 1, ∃ c, R' t c
  /-- Every bid of bidder 1 is a best reply to bidder 2. -/
  best : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, R t c → ∀ d,
    (t - d) * (G' d + T' d / 2) ≤ (t - c) * (G' c + T' c / 2)
  /-- Every bid of bidder 2 is a best reply to bidder 1. -/
  best' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, R' t c → ∀ d,
    (t - d) * (G d + T d / 2) ≤ (t - c) * (G c + T c / 2)

/-- Exchanging the roles of the two bidders. -/
theorem AsymEq2.swap {α : ℝ} {G T : ℝ → ℝ} {R : ℝ → ℝ → Prop} {G' T' : ℝ → ℝ}
    {R' : ℝ → ℝ → Prop} (h : AsymEq2 α G T R G' T' R') : AsymEq2 α G' T' R' G T R :=
  ⟨h.dist', h.dist, h.uses', h.uses, h.best', h.best⟩

/-- **Overbidding an atom.** If type `x > c` bidding `c` wins with probability `B`, while every bid
`c + ε` wins with probability at least `A > B`, then bidding `c` is not optimal. -/
theorem fb_overbid {x c A B : ℝ} {W : ℝ → ℝ} (hxc : c < x) (hB : 0 ≤ B) (hBA : B < A)
    (hW : ∀ ε > 0, A ≤ W (c + ε)) (hopt : ∀ d, (x - d) * W d ≤ (x - c) * B) : False := by
  have hA0 : 0 < A := lt_of_le_of_lt hB hBA
  set d := x - c with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  set ε := d * (A - B) / (2 * A) with hε
  have hε0 : 0 < ε := by rw [hε]; have := sub_pos.2 hBA; positivity
  have hεd : ε < d := by
    rw [hε, div_lt_iff₀ (by positivity)]
    nlinarith
  have h1 : (d - ε) * A ≤ (x - (c + ε)) * W (c + ε) := by
    rw [show x - (c + ε) = d - ε by rw [hd]; ring]
    exact mul_le_mul_of_nonneg_left (hW ε hε0) (by linarith)
  have h2 : (d - ε) * A = d * (A + B) / 2 := by
    rw [hε]; field_simp; ring
  have h3 := hopt (c + ε)
  have : 0 < d * (A - B) / 2 := by have := sub_pos.2 hBA; positivity
  nlinarith

/-- **No atoms** (asymmetric two-bidder auction). In an equilibrium (`AsymEq2`), bidder 2's bid
distribution has no atom. Writing `c` for a putative atom, `w` for the probability that bidder 2
wins at `c`: if `w = 0`, an atom type gains by bidding half his value; otherwise bidder 1 has no
atom at `c` (else bidder 2 overbids), and either some type of bidder 1 above `c` bids below `c`,
which leaves a gap in bidder 1's bids just below `c` into which bidder 2's atom types can lower
their bid, or all of bidder 1's types above `c` bid at least `c`, which forces bidder 2 to bid at
least `c` almost surely and his types below `c` to lose money. -/
theorem fb_asym_noatom {α : ℝ} {G T : ℝ → ℝ} {R : ℝ → ℝ → Prop} {G' T' : ℝ → ℝ}
    {R' : ℝ → ℝ → Prop} (h : AsymEq2 α G T R G' T' R') : ∀ c, T' c = 0 := by
  have D := h.dist
  have D' := h.dist'
  have hG := D.nonneg_G
  have hT := D.nonneg_T
  have hG' := D'.nonneg_G
  have hT' := D'.nonneg_T
  -- winning probabilities: `W'` for bidder 1 (facing 2), `W` for bidder 2 (facing 1)
  have hW'mono : ∀ c c', c ≤ c' → G' c + T' c / 2 ≤ G' c' + T' c' / 2 := by
    intro c c' hcc
    rcases eq_or_lt_of_le hcc with e | hlt
    · rw [e]
    · linarith [D'.add_le c c' hlt, hT' c, hT' c']
  have hWmono : ∀ c c', c ≤ c' → G c + T c / 2 ≤ G c' + T c' / 2 := by
    intro c c' hcc
    rcases eq_or_lt_of_le hcc with e | hlt
    · rw [e]
    · linarith [D.add_le c c' hlt, hT c, hT c']
  intro c
  by_contra hne
  obtain ⟨x0, hx0, hx0c, hRx0⟩ := D'.witness c hne
  have hx0I : x0 ∈ Icc (0 : ℝ) 1 := ⟨hx0.1.le, hx0.2⟩
  have hτ : 0 < T' c := lt_of_le_of_ne (hT' c) (Ne.symm hne)
  have hown' := h.best' x0 hx0I c hRx0
  set w := G c + T c / 2 with hw
  have hw0 : 0 ≤ w := by rw [hw]; linarith [hG c, hT c]
  -- above an atom bidder 1 wins with probability at least `G' c + T' c`
  have hjump : ∀ d, c < d → G' c + T' c ≤ G' d + T' d / 2 := fun d hd => by
    linarith [D'.add_le c d hd, hT' d]
  rcases eq_or_lt_of_le hw0 with hw00 | hwpos
  · -- (A1) `w = 0`
    have hGc : G c = 0 := by linarith [hG c, hT c]
    have hTc : T c = 0 := by linarith [hG c, hT c]
    have hu := D.below_union c (x0 / 2) (x0 / 2) (by linarith [hx0.1]) (by linarith [hx0.2])
      (fun z hz c'' hc'' => by
        by_cases hle : c'' ≤ c
        · exact Or.inr hle
        · left
          push Not at hle
          have hzI : z ∈ Icc (0 : ℝ) 1 := ⟨hz.1.le, by linarith [hz.2, hx0.2]⟩
          have h1 := h.best z hzI c'' hc'' z
          rw [sub_self, zero_mul] at h1
          have hpos : 0 < G' c'' + T' c'' / 2 :=
            lt_of_lt_of_le (by linarith [hG' c]) (hjump c'' hle)
          by_contra hge
          push Not at hge
          have : (z - c'') * (G' c'' + T' c'' / 2) < 0 :=
            mul_neg_of_neg_of_pos (by linarith [hz.2]) hpos
          linarith)
    rw [hGc, hTc, add_zero, add_zero] at hu
    have hdev := hown' (x0 / 2)
    rw [← hw00, mul_zero] at hdev
    have hpos : 0 < (x0 / 2) ^ α := Real.rpow_pos_of_pos (by linarith [hx0.1]) α
    have : 0 < (x0 - x0 / 2) * (G (x0 / 2) + T (x0 / 2) / 2) := by
      have := hT (x0 / 2)
      apply mul_pos (by linarith [hx0.1])
      linarith
    linarith
  -- (A2) `w > 0`: the atom types are above `c`
  have hcx0 : c < x0 := by
    have h1 := hown' x0
    rw [sub_self, zero_mul] at h1
    rcases lt_or_gt_of_ne hx0c with hlt | hgt
    · have : (x0 - c) * w < 0 := mul_neg_of_neg_of_pos (by linarith) hwpos
      linarith
    · exact hgt
  -- (A3) bidder 1 has no atom at `c`
  have hTc : T c = 0 := by
    by_contra hT0
    have hTpos : 0 < T c := lt_of_le_of_ne (hT c) (Ne.symm hT0)
    refine fb_overbid (W := fun d => G d + T d / 2) (A := G c + T c) hcx0 hw0 (by linarith)
      (fun ε hε => ?_) hown'
    linarith [D.add_le c (c + ε) (by linarith), hT (c + ε)]
  have hwG : w = G c := by rw [hw, hTc, zero_div, add_zero]
  by_cases hα' : ∃ y0 ∈ Ioc (0 : ℝ) 1, c < y0 ∧ ∃ c0, R y0 c0 ∧ c0 < c
  · obtain ⟨y0, hy0, hcy0, c0, hRc0, hc0c⟩ := hα'
    have hy0I : y0 ∈ Icc (0 : ℝ) 1 := ⟨hy0.1.le, hy0.2⟩
    have hown0 := h.best y0 hy0I c0 hRc0
    have hWc0 : G' c0 + T' c0 / 2 ≤ (G' c) := by
      linarith [D'.add_le c0 c hc0c, hT' c0]
    -- bidding just above `c` gives type `y0` a positive payoff
    have hUpos : 0 < (y0 - c0) * (G' c0 + T' c0 / 2) := by
      have h1 := hown0 (c + (y0 - c) / 2)
      have h2 := hjump (c + (y0 - c) / 2) (by linarith)
      have : 0 < (y0 - (c + (y0 - c) / 2)) * (G' (c + (y0 - c) / 2) + T' (c + (y0 - c) / 2) / 2) :=
        mul_pos (by linarith) (by linarith [hG' c])
      linarith
    rcases eq_or_lt_of_le (hG' c) with hK0 | hKpos
    · -- `(G' c) = 0`
      have : G' c0 + T' c0 / 2 ≤ 0 := by rw [← hK0] at hWc0; linarith
      have : (y0 - c0) * (G' c0 + T' c0 / 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) this
      linarith
    -- `(G' c) > 0`: a type `y > c` bidding below `c` bids at most `c − (y − c)(T' c)/(G' c)`
    have hbound : ∀ y ∈ Ioc (0 : ℝ) 1, c < y → ∀ c'', R y c'' → c'' < c →
        (y - c) * (T' c) ≤ (c - c'') * (G' c) := by
      intro y hy hcy c'' hc'' hc''c
      by_contra hlt
      push Not at hlt
      have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
      have hWc'' : G' c'' + T' c'' / 2 ≤ (G' c) := by
        linarith [D'.add_le c'' c hc''c, hT' c'']
      set ε := ((y - c) * (T' c) - (c - c'') * (G' c)) / (2 * ((G' c) + (T' c))) with hε
      have hKτ : 0 < (G' c) + (T' c) := by linarith
      have hε0 : 0 < ε := by rw [hε]; apply div_pos <;> linarith
      have hεy : ε < y - c := by
        rw [hε, div_lt_iff₀ (by linarith)]
        nlinarith
      have h1 := h.best y hyI c'' hc'' (c + ε)
      have h2 := hjump (c + ε) (by linarith)
      have h3 : (y - (c + ε)) * ((G' c) + (T' c)) ≤ (y - c'') * (G' c) := by
        calc (y - (c + ε)) * ((G' c) + (T' c))
            ≤ (y - (c + ε)) * (G' (c + ε) + T' (c + ε) / 2) :=
              mul_le_mul_of_nonneg_left h2 (by linarith)
          _ ≤ (y - c'') * (G' c'' + T' c'' / 2) := h1
          _ ≤ (y - c'') * (G' c) := mul_le_mul_of_nonneg_left hWc'' (by linarith)
      have h4 : ε * (2 * ((G' c) + (T' c))) = (y - c) * (T' c) - (c - c'') * (G' c) := by
        rw [hε]; field_simp
      nlinarith
    set g := (y0 - c) * (T' c) / (G' c) with hg
    have hg0 : 0 < g := by rw [hg]; apply div_pos (mul_pos (by linarith) hτ) hKpos
    have hc0g : c0 ≤ c - g := by
      have := hbound y0 hy0 hcy0 c0 hRc0 hc0c
      have : g ≤ c - c0 := by
        rw [hg, div_le_iff₀ hKpos]
        nlinarith
      linarith
    have hgap : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ c'', R x c'' → ¬(c - g / 2 ≤ c'' ∧ c'' < c) := by
      intro x hx c'' hc'' ⟨h1, h2⟩
      have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
      rcases lt_or_ge x y0 with hxy | hxy
      · -- below `y0` the bids are at most `c0`
        have hle : c'' ≤ c0 := by
          by_contra hlt
          push Not at hlt
          have hm := hW'mono c0 c'' hlt.le
          have e1 := hown0 c''
          have e2 := h.best x hxI c'' hc'' c0
          have hle' : (y0 - x) * (G' c'' + T' c'' / 2) ≤ (y0 - x) * (G' c0 + T' c0 / 2) := by
            nlinarith
          have heq' : G' c'' + T' c'' / 2 = G' c0 + T' c0 / 2 :=
            le_antisymm (le_of_mul_le_mul_left hle' (by linarith)) hm
          have hr : 0 < G' c0 + T' c0 / 2 := by
            by_contra hr
            push Not at hr
            have : (y0 - c0) * (G' c0 + T' c0 / 2) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by linarith) hr
            linarith
          rw [heq'] at e2
          have : c'' * (G' c0 + T' c0 / 2) ≤ c0 * (G' c0 + T' c0 / 2) := by nlinarith
          have := le_of_mul_le_mul_right this hr
          linarith
        linarith
      · have hcx : c < x := lt_of_lt_of_le hcy0 hxy
        have hb := hbound x hx hcx c'' hc'' h2
        have : g ≤ c - c'' := by
          rw [hg, div_le_iff₀ hKpos]
          nlinarith
        linarith
    have hGgap := D.gap (c - g / 2) c (by linarith) hgap
    have hdev := hown' (c - g / 2)
    have hWlow : w ≤ G (c - g / 2) + T (c - g / 2) / 2 := by
      rw [hwG, ← hGgap]
      linarith [hT (c - g / 2)]
    have : (x0 - c) * w < (x0 - (c - g / 2)) * w := by nlinarith
    have : (x0 - (c - g / 2)) * w ≤ (x0 - (c - g / 2)) * (G (c - g / 2) + T (c - g / 2) / 2) :=
      mul_le_mul_of_nonneg_left hWlow (by linarith)
    linarith
  · -- (β) every type of bidder 1 above `c` bids at least `c`
    push Not at hα'
    rcases le_or_gt c 0 with hc0 | hc0
    · have hG0 : G c = 0 := D.zero_of_ge c fun x hx c' hc' =>
        hα' x hx (by linarith [hx.1]) c' hc'
      rw [hG0] at hwG
      linarith
    have hc1 : c < 1 := lt_of_lt_of_le hcx0 hx0.2
    -- bidder 2 bids below `c` with probability zero
    have hlow : ∀ c' < c, G' c' = 0 := by
      intro c' hc'
      by_contra hne'
      have hpos : 0 < G' c' := lt_of_le_of_ne (hG' c') (Ne.symm hne')
      set hh := min (1 - c) ((c - c') * G' c' / 2) with hhdef
      have hh0 : 0 < hh := lt_min (by linarith) (by have := sub_pos.2 hc'; positivity)
      set y := c + hh with hy
      have hmin := min_le_left (1 - c) ((c - c') * G' c' / 2)
      have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      obtain ⟨c'', hc''⟩ := h.uses y hyI
      have hcc'' : c ≤ c'' := hα' y ⟨by linarith, hyI.2⟩ (by linarith) c'' hc''
      have h1 := h.best y hyI c'' hc'' c'
      have hW1 : G' c'' + T' c'' / 2 ≤ 1 := by linarith [D'.le_one c'', hT' c'']
      have hW0 : 0 ≤ G' c'' + T' c'' / 2 := by linarith [hG' c'', hT' c'']
      have h2 : (y - c'') * (G' c'' + T' c'' / 2) ≤ hh := by
        rcases le_or_gt (y - c'') 0 with hneg | hpos'
        · have := mul_nonpos_of_nonpos_of_nonneg hneg hW0
          linarith
        · have : (y - c'') * (G' c'' + T' c'' / 2) ≤ (y - c'') * 1 :=
            mul_le_mul_of_nonneg_left hW1 hpos'.le
          linarith
      have h3 : (c - c') * G' c' ≤ (y - c') * (G' c' + T' c' / 2) := by
        have := hT' c'
        nlinarith
      have h4 : hh ≤ (c - c') * G' c' / 2 := min_le_right _ _
      have : 0 < (c - c') * G' c' := mul_pos (by linarith) hpos
      linarith
    have hK0 : (G' c) = 0 := D'.left_cont hlow
    -- so some type of bidder 2 below `c` bids at least `c`, and loses money
    by_cases hex : ∃ z ∈ Ioo (0 : ℝ) c, ∃ c''', R' z c''' ∧ c ≤ c'''
    · obtain ⟨z, hz, c''', hRz, hcz⟩ := hex
      have hzI : z ∈ Icc (0 : ℝ) 1 := ⟨hz.1.le, by linarith [hz.2]⟩
      have h1 := h.best' z hzI c''' hRz z
      rw [sub_self, zero_mul] at h1
      have hWz : w ≤ G c''' + T c''' / 2 := hWmono c c''' hcz
      have : (z - c''') * (G c''' + T c''' / 2) < 0 :=
        mul_neg_of_neg_of_pos (by linarith [hz.2]) (by linarith)
      linarith
    · push Not at hex
      have := D'.below_ge_lt c c hc0.le hc1.le hex
      rw [hK0] at this
      have := Real.rpow_pos_of_pos hc0 α
      linarith

/-- Without atoms bidder 1's type `t` maximises `(t − d) G'(d)`. -/
theorem fb_asym_best {α : ℝ} {G T : ℝ → ℝ} {R : ℝ → ℝ → Prop} {G' T' : ℝ → ℝ}
    {R' : ℝ → ℝ → Prop} (h : AsymEq2 α G T R G' T' R') (hT' : ∀ c, T' c = 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, R t c → ∀ d, (t - d) * G' d ≤ (t - c) * G' c := by
  intro t ht c hc d
  have := h.best t ht c hc d
  rwa [hT', hT', zero_div, add_zero, add_zero] at this

/-- Revealed preference: bidder 1's probability of outbidding bidder 2 is nondecreasing in his
type. -/
theorem fb_asym_mono {α : ℝ} {G T : ℝ → ℝ} {R : ℝ → ℝ → Prop} {G' T' : ℝ → ℝ}
    {R' : ℝ → ℝ → Prop} (h : AsymEq2 α G T R G' T' R') (hT' : ∀ c, T' c = 0) :
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, x < t → ∀ c c', R x c → R t c' → G' c ≤ G' c' := by
  intro x hx t ht hxt c c' hc hc'
  have h1 := fb_asym_best h hT' t ht c' hc' c
  have h2 := fb_asym_best h hT' x hx c hc c'
  have : (t - x) * G' c ≤ (t - x) * G' c' := by nlinarith
  exact le_of_mul_le_mul_left this (by linarith)

/-- No flat at a positive level: two types of bidder 1 with the same positive probability of
outbidding bidder 2 would make every type between them bid the same, an atom. -/
theorem fb_asym_flat {α : ℝ} (hα : 0 < α) {G T : ℝ → ℝ} {R : ℝ → ℝ → Prop} {G' T' : ℝ → ℝ}
    {R' : ℝ → ℝ → Prop} (h : AsymEq2 α G T R G' T' R') (hT : ∀ c, T c = 0)
    (hT' : ∀ c, T' c = 0) :
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, x < t → ∀ c c', R x c → R t c' →
      G' c = G' c' → 0 < G' c' → False := by
  intro x hx t ht hxt c c' hc hc' hq hpos
  set x' := (2 * x + t) / 3 with hx'
  set t' := (x + 2 * t) / 3 with ht'
  have hz : ∀ z ∈ Icc x' t', ∀ c'', R z c'' → c'' = c := by
    intro z hz c'' hc''
    have hzI : z ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hz.1, hx.1], by linarith [hz.2, ht.2]⟩
    have hxz : x < z := by linarith [hz.1]
    have hzt : z < t := by linarith [hz.2]
    have hq'' : G' c'' = G' c' := le_antisymm (fb_asym_mono h hT' z hzI t ht hzt c'' c' hc'' hc')
      (hq ▸ fb_asym_mono h hT' x hx z hzI hxz c c'' hc hc'')
    have h1 := fb_asym_best h hT' z hzI c'' hc'' c
    have h2 := fb_asym_best h hT' x hx c hc c''
    rw [hq'', ← hq] at h1 h2
    have hRc : 0 < G' c := by rwa [hq]
    have e1 : c'' * G' c ≤ c * G' c := by nlinarith
    have e2 : c * G' c ≤ c'' * G' c := by nlinarith
    exact le_antisymm (le_of_mul_le_mul_right e1 hRc) (le_of_mul_le_mul_right e2 hRc)
  have hge := h.dist.tie_ge c x' t' (by linarith [hx.1]) (by linarith) (by linarith [ht.2]) hz
  rw [hT] at hge
  have := Real.rpow_lt_rpow (by linarith [hx.1] : (0 : ℝ) ≤ x') (by linarith : x' < t') hα
  linarith

/-- **Positivity** (asymmetric). Every type `t ∈ (0, 1]` of bidder 1 outbids bidder 2 with
positive probability. Otherwise bidder 2 bids at least `t` almost surely; the types of bidder 1
below `t` bid at most the essential infimum `s` of bidder 2's bids, so bidder 1 bids at most `s`
with probability `≥ F(t)`; but some type of bidder 2 below `t` bids above `s` and then wins with
positive probability at a price above his value. -/
theorem fb_asym_pos {α : ℝ} {G T : ℝ → ℝ} {R : ℝ → ℝ → Prop} {G' T' : ℝ → ℝ}
    {R' : ℝ → ℝ → Prop} (h : AsymEq2 α G T R G' T' R') (hT : ∀ c, T c = 0)
    (hT' : ∀ c, T' c = 0) : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ c, R t c → 0 < G' c := by
  have D := h.dist
  have D' := h.dist'
  intro t ht c0 hc0
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  by_contra hnot
  have hq0 : G' c0 = 0 := le_antisymm (not_lt.1 hnot) (D'.nonneg_G _)
  set Z := {c | G' c = 0} with hZ
  have hZne : Z.Nonempty := ⟨c0, hq0⟩
  obtain ⟨k, hk⟩ := D'.exists_pos
  have hZbdd : BddAbove Z := ⟨k, fun c hc => by
    by_contra hck
    have := D'.mono (not_le.1 hck).le
    rw [show G' c = 0 from hc] at this
    linarith⟩
  have hbelow : ∀ c < sSup Z, G' c = 0 := by
    intro c hc
    obtain ⟨c', hc', hcc'⟩ := exists_lt_of_lt_csSup hZne hc
    exact le_antisymm ((D'.mono hcc'.le).trans_eq hc') (D'.nonneg_G c)
  have hGs := D'.left_cont hbelow
  -- bidder 2 bids below `t` with probability zero
  have hts : t ≤ sSup Z := by
    by_contra hlt
    push Not at hlt
    set c := (sSup Z + t) / 2 with hc
    have h1 := fb_asym_best h hT' t htI c0 hc0 c
    rw [hq0, mul_zero] at h1
    have hz : G' c = 0 := by
      by_contra hne
      have := mul_pos (by linarith : 0 < t - c) (lt_of_le_of_ne (D'.nonneg_G c) (Ne.symm hne))
      linarith
    have := le_csSup hZbdd (show c ∈ Z from hz)
    linarith
  have hall : ∀ z ∈ Ioo (0 : ℝ) t, ∀ c'', R z c'' → c'' ≤ sSup Z := by
    intro z hz c'' hc''
    have hzI : z ∈ Icc (0 : ℝ) 1 := ⟨hz.1.le, hz.2.le.trans ht.2⟩
    have := fb_asym_mono h hT' z hzI t htI hz.2 c'' c0 hc'' hc0
    rw [hq0] at this
    exact le_csSup hZbdd (le_antisymm this (D'.nonneg_G _))
  have hge := D.below_ge (sSup Z) t ht.1.le ht.2 hall
  rw [hT, add_zero] at hge
  have htα := Real.rpow_pos_of_pos ht.1 α
  by_cases hex : ∃ z ∈ Ioo (0 : ℝ) t, ∃ e, R' z e ∧ sSup Z < e
  · obtain ⟨z, hz, e, hRz, hsc⟩ := hex
    have hzI : z ∈ Icc (0 : ℝ) 1 := ⟨hz.1.le, hz.2.le.trans ht.2⟩
    have h1 := h.best' z hzI e hRz z
    rw [sub_self, zero_mul, hT, zero_div, add_zero] at h1
    have hGc := D.mono hsc.le
    have : (z - e) * G e < 0 := mul_neg_of_neg_of_pos (by linarith [hz.2]) (by linarith)
    linarith
  · push Not at hex
    have := D'.below_ge (sSup Z) t ht.1.le ht.2 hex
    rw [hGs, hT', add_zero] at this
    linarith

/-- Strict ordering of bidder 1's bids: a lower type bids strictly less. -/
theorem fb_asym_order {α : ℝ} (hα : 0 < α) {G T : ℝ → ℝ} {R : ℝ → ℝ → Prop} {G' T' : ℝ → ℝ}
    {R' : ℝ → ℝ → Prop} (h : AsymEq2 α G T R G' T' R') (hT : ∀ c, T c = 0)
    (hT' : ∀ c, T' c = 0) :
    ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1, x < t → ∀ c c', R x c' → R t c → c' < c := by
  intro t ht x hx hxt c c' hc' hc
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have hlt : G' c' < G' c := lt_of_le_of_ne (fb_asym_mono h hT' x hx t htI hxt c' c hc' hc)
    fun e => fb_asym_flat hα h hT hT' x hx t htI hxt c' c hc' hc e
      (fb_asym_pos h hT hT' t ht c hc)
  by_contra hge
  exact absurd (h.dist'.mono (not_lt.1 hge)) (not_le.2 hlt)

/-- **Own rank** (asymmetric): bidder 1's type `t ∈ (0, 1]` is outbid by his own other types with
probability `F(t)`: `G(c) = t^α` at every bid `c` of type `t`. -/
theorem fb_asym_rank {α : ℝ} (hα : 0 < α) {G T : ℝ → ℝ} {R : ℝ → ℝ → Prop} {G' T' : ℝ → ℝ}
    {R' : ℝ → ℝ → Prop} (h : AsymEq2 α G T R G' T' R') (hT : ∀ c, T c = 0)
    (hT' : ∀ c, T' c = 0) : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ c, R t c → G c = t ^ α := by
  intro t ht c hc
  refine h.dist.rank c t ⟨ht.1.le, ht.2⟩ fun x hx hxt c' hc' => ?_
  have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
  constructor
  · intro hlt
    by_contra hge
    have hgt : t < x := lt_of_le_of_ne (not_lt.1 hge) (Ne.symm hxt)
    exact lt_asymm hlt (fb_asym_order hα h hT hT' x hx t ⟨ht.1.le, ht.2⟩ hgt c' c hc hc')
  · intro hlt
    exact fb_asym_order hα h hT hT' t ht x hxI hlt c c' hc' hc

/-- Every type `t ∈ (0, 1]` of bidder 1 bids strictly below his valuation. -/
theorem fb_asym_below {α : ℝ} {G T : ℝ → ℝ} {R : ℝ → ℝ → Prop} {G' T' : ℝ → ℝ}
    {R' : ℝ → ℝ → Prop} (h : AsymEq2 α G T R G' T' R') (hT : ∀ c, T c = 0)
    (hT' : ∀ c, T' c = 0) : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ c, R t c → c < t := by
  intro t ht c hc
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have hq := fb_asym_pos h hT hT' t ht c hc
  have h1 := fb_asym_best h hT' t htI c hc t
  rw [sub_self, zero_mul] at h1
  have hct : c ≤ t := by
    by_contra hlt
    push Not at hlt
    have : (t - c) * G' c < 0 := mul_neg_of_neg_of_pos (by linarith) hq
    linarith
  rcases eq_or_lt_of_le hct with e | hlt
  · obtain ⟨δ, hδ, hle⟩ := h.dist'.left_lim c (G' c / 2) (by linarith)
    have h2 := fb_asym_best h hT' t htI c hc (c - δ)
    rw [← e, sub_self, zero_mul] at h2
    have : 0 < (c - (c - δ)) * G' (c - δ) := mul_pos (by linarith) (by linarith)
    linarith
  · exact hlt

/-! ### Selections: common top, no gaps, and the comparison of the two bidders -/

/-- **Common top bid.** If bidder 1's highest type bids less than bidder 2's, bidder 2's highest
type wins for sure at any bid in between and gains by lowering his bid. -/
theorem fb_asym_top {α : ℝ} (hα : 0 < α) {G T : ℝ → ℝ} {R : ℝ → ℝ → Prop} {G' T' : ℝ → ℝ}
    {R' : ℝ → ℝ → Prop} (h : AsymEq2 α G T R G' T' R') (hT : ∀ c, T c = 0)
    (hT' : ∀ c, T' c = 0) {b b' : ℝ → ℝ} (hb : ∀ t ∈ Icc (0 : ℝ) 1, R t (b t))
    (hb' : ∀ t ∈ Icc (0 : ℝ) 1, R' t (b' t)) : ¬ b 1 < b' 1 := by
  intro hlt
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set d := (b 1 + b' 1) / 2 with hd
  have hGd : 1 ≤ G d := by
    have := h.dist.below_ge_lt d 1 zero_le_one le_rfl fun z hz c'' hc'' => by
      have := fb_asym_order hα h hT hT' 1 ⟨one_pos, le_rfl⟩ z ⟨hz.1.le, hz.2.le⟩ hz.2 (b 1)
        c'' hc'' (hb 1 h1I)
      linarith
    rwa [Real.one_rpow] at this
  have hb1 := fb_asym_below h.swap hT' hT 1 ⟨one_pos, le_rfl⟩ (b' 1) (hb' 1 h1I)
  have h2 := fb_asym_best h.swap hT 1 h1I (b' 1) (hb' 1 h1I) d
  have hle1 : G (b' 1) ≤ 1 := by have := h.dist.le_one (b' 1); rw [hT, add_zero] at this; exact this
  have h3 : (1 - b' 1) * G (b' 1) ≤ 1 - b' 1 := by nlinarith [h.dist.nonneg_G (b' 1)]
  have h4 : 1 - d ≤ (1 - d) * G d := by nlinarith
  linarith

/-- **No gap from the left.** A type `t ∈ (0, 1]` of bidder 1 bids at most the supremum of the
bids of the types below him: otherwise bidder 2 does not bid in the gap and type `t` could
lower his bid without lowering his probability of winning. -/
theorem fb_asym_nogapL {α : ℝ} (hα : 0 < α) {G T : ℝ → ℝ} {R : ℝ → ℝ → Prop} {G' T' : ℝ → ℝ}
    {R' : ℝ → ℝ → Prop} (h : AsymEq2 α G T R G' T' R') (hT : ∀ c, T c = 0)
    (hT' : ∀ c, T' c = 0) {b : ℝ → ℝ} (hb : ∀ t ∈ Icc (0 : ℝ) 1, R t (b t)) :
    ∀ t ∈ Ioc (0 : ℝ) 1, ∀ d < b t, ∃ x ∈ Ioo (0 : ℝ) t, d < b x := by
  intro t ht d hd
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  by_contra hne
  push Not at hne
  have hGc : ∀ c, d < c → c ≤ b t → G c = t ^ α := by
    intro c hdc hct
    refine h.dist.rank c t htI fun x hx hxt c' hc' => ?_
    have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    rcases lt_or_gt_of_ne hxt with hlt | hgt
    · have hm : (x + t) / 2 ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [ht.2]⟩
      have h1 := fb_asym_order hα h hT hT' _ hm x hxI (by linarith) _ c' hc'
        (hb _ ⟨hm.1.le, hm.2⟩)
      have h2 := hne ((x + t) / 2) ⟨hm.1, by linarith⟩
      exact ⟨fun _ => hlt, fun _ => by linarith⟩
    · have h1 := fb_asym_order hα h hT hT' x hx t htI hgt c' (b t) (hb t htI) hc'
      exact ⟨fun h' => by linarith, fun h' => by linarith⟩
  have htα := Real.rpow_pos_of_pos ht.1 α
  have hgap : ∀ y ∈ Ioc (0 : ℝ) 1, ∀ c', R' y c' → ¬((d + b t) / 2 ≤ c' ∧ c' < b t) := by
    intro y hy c' hc' ⟨h1, h2⟩
    have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
    have e := fb_asym_best h.swap hT y hyI c' hc' ((d + c') / 2)
    rw [hGc c' (by linarith) h2.le, hGc ((d + c') / 2) (by linarith) (by linarith)] at e
    nlinarith
  have hG' := h.dist'.gap ((d + b t) / 2) (b t) (by linarith) hgap
  have e := fb_asym_best h hT' t htI (b t) (hb t htI) ((d + b t) / 2)
  rw [hG'] at e
  have := fb_asym_pos h hT hT' t ht (b t) (hb t htI)
  nlinarith

/-- **No gap from the right.** A type `t ∈ (0, 1)` of bidder 1 bids at least the infimum of the
bids of the types above him: otherwise bidder 2 does not bid in the gap, and types just above
`t` could bid inside it, losing almost no probability of winning but paying discretely less. -/
theorem fb_asym_nogapR {α : ℝ} (hα : 0 < α) {G T : ℝ → ℝ} {R : ℝ → ℝ → Prop} {G' T' : ℝ → ℝ}
    {R' : ℝ → ℝ → Prop} (h : AsymEq2 α G T R G' T' R') (hT : ∀ c, T c = 0)
    (hT' : ∀ c, T' c = 0) {b : ℝ → ℝ} (hb : ∀ t ∈ Icc (0 : ℝ) 1, R t (b t)) :
    ∀ t ∈ Ioo (0 : ℝ) 1, ∀ d, b t < d → ∃ x ∈ Ioc t 1, b x < d := by
  intro t ht d hd
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have htI' : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  by_contra hne
  push Not at hne
  set S := b '' Ioc t 1 with hS
  have hSne : S.Nonempty := ⟨b 1, 1, ⟨ht.2, le_rfl⟩, rfl⟩
  have hSbdd : BddBelow S := ⟨d, by rintro _ ⟨x, hx, rfl⟩; exact hne x hx⟩
  set r := sInf S with hr
  have hdr : d ≤ r := le_csInf hSne (by rintro _ ⟨x, hx, rfl⟩; exact hne x hx)
  have hrb : ∀ x ∈ Ioc t 1, r ≤ b x := fun x hx => csInf_le hSbdd ⟨x, hx, rfl⟩
  have habove : ∀ x ∈ Ioc t 1, ∀ c'', R x c'' → r < c'' := by
    intro x hx c'' hc''
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨ht0, ht1⟩ := ht
    have hm : (t + x) / 2 ∈ Ioc t 1 := ⟨by linarith, by linarith⟩
    have hmI : (t + x) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have := fb_asym_order hα h hT hT' x ⟨by linarith, hx2⟩ ((t + x) / 2) hmI (by linarith) c''
      (b ((t + x) / 2)) (hb _ hmI) hc''
    linarith [hrb _ hm]
  have hGc : ∀ c, b t < c → c ≤ r → G c = t ^ α := by
    intro c hbc hcr
    refine h.dist.rank c t htI fun x hx hxt c' hc' => ?_
    have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    rcases lt_or_gt_of_ne hxt with hlt | hgt
    · have := fb_asym_order hα h hT hT' t htI' x hxI hlt (b t) c' hc' (hb t htI)
      exact ⟨fun _ => hlt, fun _ => by linarith⟩
    · have := habove x ⟨hgt, hx.2⟩ c' hc'
      exact ⟨fun h' => by linarith, fun h' => by linarith⟩
  have htα := Real.rpow_pos_of_pos ht.1 α
  have hbr : b t < r := lt_of_lt_of_le hd hdr
  set m := (b t + r) / 2 with hm
  have hgap : ∀ y ∈ Ioc (0 : ℝ) 1, ∀ c', R' y c' → ¬(m ≤ c' ∧ c' < r) := by
    intro y hy c' hc' ⟨h1, h2⟩
    have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
    have e := fb_asym_best h.swap hT y hyI c' hc' ((b t + c') / 2)
    rw [hGc c' (by linarith) h2.le, hGc ((b t + c') / 2) (by linarith) (by linarith)] at e
    nlinarith
  have hG'm := h.dist'.gap m r (by linarith) hgap
  have hG'r : 0 < G' r := lt_of_lt_of_le (fb_asym_pos h hT hT' t htI' (b t) (hb t htI))
    (h.dist'.mono hbr.le)
  have hb1 := fb_asym_below h hT hT' 1 ⟨one_pos, le_rfl⟩ (b 1) (hb 1 h1I)
  have hr1 : r < 1 := lt_of_le_of_lt (hrb 1 ⟨ht.2, le_rfl⟩) hb1
  set ε := (r - m) * G' r / (2 * (1 - r)) with hε
  have hε0 : 0 < ε := by rw [hε]; apply div_pos (mul_pos (by linarith) hG'r) (by linarith)
  obtain ⟨δ, hδ, hle⟩ := h.dist'.right_lim r ε hε0
  rw [hT', add_zero] at hle
  obtain ⟨_, ⟨x, hx, rfl⟩, hxlt⟩ := exists_lt_of_csInf_lt hSne (by linarith : r < r + δ)
  have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨(ht.1.trans hx.1).le, hx.2⟩
  have hbx := fb_asym_below h hT hT' x ⟨ht.1.trans hx.1, hx.2⟩ (b x) (hb x hxI)
  have hrbx := hrb x hx
  have hGbx : G' (b x) ≤ G' r + ε := (h.dist'.mono hxlt.le).trans hle
  have hGbx0 := h.dist'.nonneg_G (b x)
  have e := fb_asym_best h hT' x hxI (b x) (hb x hxI) m
  rw [hG'm] at e
  have e2 : (x - b x) * G' (b x) ≤ (x - r) * (G' r + ε) := by
    calc (x - b x) * G' (b x) ≤ (x - r) * G' (b x) :=
          mul_le_mul_of_nonneg_right (by linarith) hGbx0
      _ ≤ (x - r) * (G' r + ε) := mul_le_mul_of_nonneg_left hGbx (by linarith)
  have e3 : (x - r) * ε ≤ (1 - r) * ε := mul_le_mul_of_nonneg_right (by linarith [hx.2]) hε0.le
  have h1r : 1 - r ≠ 0 := by linarith
  have e4 : (1 - r) * ε = (r - m) * G' r / 2 := by
    rw [hε]; field_simp
  have e5 : 0 < (r - m) * G' r := mul_pos (by linarith) hG'r
  nlinarith

/-- **Intermediate values.** Every bid between `b(x₁)` and `b(x₂)` is made by some type of
bidder 1 in `[x₁, x₂]` (`b` is strictly increasing with no gaps). -/
theorem fb_asym_range {α : ℝ} (hα : 0 < α) {G T : ℝ → ℝ} {R : ℝ → ℝ → Prop} {G' T' : ℝ → ℝ}
    {R' : ℝ → ℝ → Prop} (h : AsymEq2 α G T R G' T' R') (hT : ∀ c, T c = 0)
    (hT' : ∀ c, T' c = 0) {b : ℝ → ℝ} (hb : ∀ t ∈ Icc (0 : ℝ) 1, R t (b t)) :
    ∀ x₁ ∈ Ioc (0 : ℝ) 1, ∀ x₂ ∈ Ioc (0 : ℝ) 1, x₁ ≤ x₂ → ∀ c, b x₁ ≤ c → c ≤ b x₂ →
      ∃ t ∈ Icc x₁ x₂, b t = c := by
  intro x₁ hx₁ x₂ hx₂ hx12 c hc1 hc2
  have hsm : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Ioc (0 : ℝ) 1, x < y → b x < b y := fun x hx y hy hxy =>
    fb_asym_order hα h hT hT' y hy x ⟨hx.1.le, hx.2⟩ hxy (b y) (b x) (hb x ⟨hx.1.le, hx.2⟩)
      (hb y ⟨hy.1.le, hy.2⟩)
  set S := {x | x ∈ Icc x₁ x₂ ∧ b x ≤ c} with hS
  have hSne : S.Nonempty := ⟨x₁, ⟨le_rfl, hx12⟩, hc1⟩
  have hSbdd : BddAbove S := ⟨x₂, fun x hx => hx.1.2⟩
  set t := sSup S with ht
  have ht1 : x₁ ≤ t := le_csSup hSbdd ⟨⟨le_rfl, hx12⟩, hc1⟩
  have ht2 : t ≤ x₂ := csSup_le hSne fun x hx => hx.1.2
  have htI : t ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_lt_of_le hx₁.1 ht1, ht2.trans hx₂.2⟩
  refine ⟨t, ⟨ht1, ht2⟩, ?_⟩
  rcases lt_trichotomy (b t) c with hlt | heq | hgt
  · exfalso
    have htx2 : t < x₂ := lt_of_le_of_ne ht2 fun e => by rw [e] at hlt; linarith
    obtain ⟨x, hx, hbx⟩ := fb_asym_nogapR hα h hT hT' hb t ⟨htI.1, by linarith [hx₂.2]⟩ c hlt
    by_cases hxx : x ≤ x₂
    · have : x ≤ t := le_csSup hSbdd ⟨⟨ht1.trans hx.1.le, hxx⟩, hbx.le⟩
      linarith [hx.1]
    · have := hsm x₂ hx₂ x ⟨lt_of_lt_of_le htI.1 hx.1.le, hx.2⟩ (not_le.1 hxx)
      linarith
  · exact heq
  · exfalso
    obtain ⟨x, hx, hbx⟩ := fb_asym_nogapL hα h hT hT' hb t htI c hgt
    obtain ⟨s, hs, hxs⟩ := exists_lt_of_lt_csSup hSne hx.2
    have := hsm x ⟨hx.1, hx.2.le.trans htI.2⟩ s ⟨lt_of_lt_of_le hx₁.1 hs.1.1,
      hs.1.2.trans hx₂.2⟩ hxs
    linarith [hs.2]

/-- **The comparison** (Maskin-Riley/Lebrun for identical priors). If at a common bid `c₀`
bidder 1's type `x₀` is above bidder 2's type `y₀`, then the ratio `r(c) = G(c)/G'(c)` of the
two bid distributions satisfies `r(c₀) > 1`; revealed preference of bidder 1's type at a bid `s`
and of bidder 2's type at a slightly higher bid `c'` gives `r(c') ≥ r(s)` whenever bidder 1's
type at `s` is still the higher one, so `r ≥ r(c₀) > 1` up to the common top bid, where
`r = 1`. -/
theorem fb_asym_compare {α : ℝ} (hα : 0 < α) {G T : ℝ → ℝ} {R : ℝ → ℝ → Prop} {G' T' : ℝ → ℝ}
    {R' : ℝ → ℝ → Prop} (h : AsymEq2 α G T R G' T' R') (hT : ∀ c, T c = 0)
    (hT' : ∀ c, T' c = 0) {b b' : ℝ → ℝ} (hb : ∀ t ∈ Icc (0 : ℝ) 1, R t (b t))
    (hb' : ∀ t ∈ Icc (0 : ℝ) 1, R' t (b' t)) (htop : b 1 = b' 1) :
    ∀ x₀ ∈ Ioc (0 : ℝ) 1, ∀ y₀ ∈ Ioc (0 : ℝ) 1, b x₀ = b' y₀ → y₀ < x₀ → False := by
  intro x₀ hx₀ y₀ hy₀ hc₀ hyx
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hs := h.swap
  set c₀ := b x₀ with hc₀def
  set B := b 1 with hB
  have hc₀B : c₀ ≤ B := by
    rcases eq_or_lt_of_le hx₀.2 with e | hlt
    · rw [hc₀def, e]
    · exact (fb_asym_order hα h hT hT' 1 h1 x₀ ⟨hx₀.1.le, hx₀.2⟩ hlt _ _ (hb x₀ ⟨hx₀.1.le,
        hx₀.2⟩) (hb 1 h1I)).le
  -- types of both bidders at every bid of `[c₀, B]`
  have hrange1 : ∀ c ∈ Icc c₀ B, ∃ x ∈ Ioc (0 : ℝ) 1, b x = c := fun c hc => by
    obtain ⟨x, hx, hbx⟩ := fb_asym_range hα h hT hT' hb x₀ hx₀ 1 h1 hx₀.2 c hc.1 hc.2
    exact ⟨x, ⟨lt_of_lt_of_le hx₀.1 hx.1, hx.2⟩, hbx⟩
  have hrange2 : ∀ c ∈ Icc c₀ B, ∃ y ∈ Ioc (0 : ℝ) 1, b' y = c := fun c hc => by
    obtain ⟨y, hy, hby⟩ := fb_asym_range hα hs hT' hT hb' y₀ hy₀ 1 h1 hy₀.2 c
      (by rw [← hc₀]; exact hc.1) (by rw [← htop]; exact hc.2)
    exact ⟨y, ⟨lt_of_lt_of_le hy₀.1 hy.1, hy.2⟩, hby⟩
  have hrk1 : ∀ x ∈ Ioc (0 : ℝ) 1, G (b x) = x ^ α := fun x hx =>
    fb_asym_rank hα h hT hT' x hx _ (hb x ⟨hx.1.le, hx.2⟩)
  have hrk2 : ∀ y ∈ Ioc (0 : ℝ) 1, G' (b' y) = y ^ α := fun y hy =>
    fb_asym_rank hα hs hT' hT y hy _ (hb' y ⟨hy.1.le, hy.2⟩)
  have hGc := h.dist.continuous_of_noatom hT
  have hG'c := h.dist'.continuous_of_noatom hT'
  have hG'pos : ∀ c ∈ Icc c₀ B, 0 < G' c := fun c hc => by
    have := h.dist'.mono (show b' y₀ ≤ c by rw [← hc₀]; exact hc.1)
    rw [hrk2 y₀ hy₀] at this
    linarith [Real.rpow_pos_of_pos hy₀.1 α]
  set r : ℝ → ℝ := fun c => G c / G' c with hr
  have hrc : ContinuousOn r (Icc c₀ B) :=
    hGc.continuousOn.div hG'c.continuousOn fun c hc => (hG'pos c hc).ne'
  have hr0 : 1 < r c₀ := by
    have e1 : G c₀ = x₀ ^ α := hrk1 x₀ hx₀
    have e2 : G' c₀ = y₀ ^ α := by rw [hc₀]; exact hrk2 y₀ hy₀
    simp only [hr]
    rw [e1, e2, one_lt_div (Real.rpow_pos_of_pos hy₀.1 α)]
    exact Real.rpow_lt_rpow hy₀.1.le hyx hα
  have hrB : r B = 1 := by
    have e1 : G B = 1 := by rw [hB, hrk1 1 h1, Real.one_rpow]
    have e2 : G' B = 1 := by rw [htop, hrk2 1 h1, Real.one_rpow]
    simp only [hr]
    rw [e1, e2, div_one]
  set S := Icc c₀ B ∩ r ⁻¹' Ici (r c₀) with hS
  have hSc : IsClosed S := hrc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSne : S.Nonempty := ⟨c₀, ⟨le_rfl, hc₀B⟩, by change r c₀ ≤ r c₀; exact le_rfl⟩
  have hSbdd : BddAbove S := ⟨B, fun c hc => hc.1.2⟩
  set s := sSup S with hsdef
  have hsS : s ∈ S := hSc.csSup_mem hSne hSbdd
  have hsB : s < B := by
    rcases eq_or_lt_of_le hsS.1.2 with e | hlt
    · have := hsS.2
      simp only [mem_preimage, mem_Ici] at this
      rw [e, hrB] at this
      linarith
    · exact hlt
  have hGs : G' s < G s := by
    have h0 := hG'pos s hsS.1
    have := hsS.2
    simp only [mem_preimage, mem_Ici, hr] at this
    have : 1 < G s / G' s := lt_of_lt_of_le hr0 this
    rwa [one_lt_div h0] at this
  obtain ⟨x, hx, hbx⟩ := hrange1 s hsS.1
  have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
  have hxs : s < x := by rw [← hbx]; exact fb_asym_below h hT hT' x hx _ (hb x hxI)
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.1 hG'c s (G s - G' s) (by linarith)
  set c' := min (s + δ / 2) (min B ((s + x) / 2)) with hc'
  have hc's : s < c' := lt_min (by linarith) (lt_min hsB (by linarith))
  have hc'B : c' ≤ B := (min_le_right _ _).trans (min_le_left _ _)
  have hc'x : c' < x := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _))
    (by linarith)
  have hG'c' : G' c' < G s := by
    have hd : dist c' s < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      linarith [min_le_left (s + δ / 2) (min B ((s + x) / 2))]
    have := hcont c' hd
    rw [Real.dist_eq, abs_lt] at this
    linarith
  have hc'I : c' ∈ Icc c₀ B := ⟨by linarith [hsS.1.1], hc'B⟩
  obtain ⟨y, hy, hby⟩ := hrange2 c' hc'I
  have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
  have hyc : c' < y := by rw [← hby]; exact fb_asym_below hs hT' hT y hy _ (hb' y hyI)
  have hyx : y ≤ x := by
    by_contra hlt
    push Not at hlt
    have e1 : G' c' = y ^ α := by rw [← hby]; exact hrk2 y hy
    have e2 : G s = x ^ α := by rw [← hbx]; exact hrk1 x hx
    have := Real.rpow_lt_rpow hx.1.le hlt hα
    linarith
  -- revealed preference of the two types
  have e1 := fb_asym_best h hT' x hxI (b x) (hb x hxI) c'
  have e2 := fb_asym_best hs hT y hyI (b' y) (hb' y hyI) s
  rw [hbx] at e1
  rw [hby] at e2
  have hA := hG'pos s hsS.1
  have hA' := hG'pos c' hc'I
  have hBs : 0 < G s := by linarith
  have hBc' : G s ≤ G c' := h.dist.mono hc's.le
  have hP : (x - s) * (y - c') ≤ (x - c') * (y - s) := by nlinarith
  have hprod : G' c' * (x - c') * (G s * (y - s)) ≤ G' s * (x - s) * (G c' * (y - c')) := by
    apply mul_le_mul (by linarith) (by linarith) (mul_nonneg hBs.le (by linarith))
      (mul_nonneg hA.le (by linarith))
  have hkey : G s * G' c' ≤ G c' * G' s := by
    have hPpos : 0 < (x - c') * (y - s) := mul_pos (by linarith) (by linarith)
    have : G s * G' c' * ((x - c') * (y - s)) ≤ G c' * G' s * ((x - c') * (y - s)) := by
      have h3 : G' s * (x - s) * (G c' * (y - c')) ≤ G' s * G c' * ((x - c') * (y - s)) := by
        have := mul_le_mul_of_nonneg_left hP (mul_nonneg hA.le (by linarith) : 0 ≤ G' s * G c')
        nlinarith
      nlinarith
    exact le_of_mul_le_mul_right this hPpos
  have hc'S : c' ∈ S := by
    refine ⟨hc'I, ?_⟩
    simp only [mem_preimage, mem_Ici, hr]
    have := hsS.2
    simp only [mem_preimage, mem_Ici, hr] at this
    refine this.trans ?_
    rw [div_le_div_iff₀ hA hA']
    linarith
  have := le_csSup hSbdd hc'S
  linarith

/-- **Symmetry** (asymmetric two-bidder auction): bidder 1 never bids less than bidder 2 at the
same type. Otherwise some type of bidder 2 below `t` makes bidder 1's bid at `t`, contradicting
`fb_asym_compare`. -/
theorem fb_asym_not_lt {α : ℝ} (hα : 0 < α) {G T : ℝ → ℝ} {R : ℝ → ℝ → Prop} {G' T' : ℝ → ℝ}
    {R' : ℝ → ℝ → Prop} (h : AsymEq2 α G T R G' T' R') (hT : ∀ c, T c = 0)
    (hT' : ∀ c, T' c = 0) {b b' : ℝ → ℝ} (hb : ∀ t ∈ Icc (0 : ℝ) 1, R t (b t))
    (hb' : ∀ t ∈ Icc (0 : ℝ) 1, R' t (b' t)) (htop : b 1 = b' 1) :
    ∀ t ∈ Ioc (0 : ℝ) 1, ¬ b t < b' t := by
  intro t ht hlt
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have hs := h.swap
  have hpos := fb_asym_pos h hT hT' t ht (b t) (hb t htI)
  have hex : ∃ y ∈ Ioc (0 : ℝ) 1, b' y ≤ b t := by
    by_contra hne
    push Not at hne
    have hz := h.dist'.zero_of_ge (b t) fun y hy c'' hc'' => by
      have hm : y / 2 ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have := fb_asym_order hα hs hT' hT y hy (y / 2) ⟨hm.1.le, hm.2⟩ (by linarith [hy.1])
        c'' (b' (y / 2)) (hb' _ ⟨hm.1.le, hm.2⟩) hc''
      linarith [hne (y / 2) hm]
    linarith
  obtain ⟨y₁, hy₁, hby₁⟩ := hex
  have hy₁t : y₁ ≤ t := by
    by_contra hgt
    push Not at hgt
    have := fb_asym_order hα hs hT' hT y₁ hy₁ t htI hgt (b' y₁) (b' t) (hb' t htI)
      (hb' y₁ ⟨hy₁.1.le, hy₁.2⟩)
    linarith
  obtain ⟨y₀, hy₀, hby₀⟩ := fb_asym_range hα hs hT' hT hb' y₁ hy₁ t ht hy₁t (b t) hby₁ hlt.le
  have hy₀t : y₀ < t := lt_of_le_of_ne hy₀.2 fun e => by rw [e] at hby₀; linarith
  exact fb_asym_compare hα h hT hT' hb hb' htop t ht y₀ ⟨lt_of_lt_of_le hy₁.1 hy₀.1,
    hy₀.2.trans ht.2⟩ hby₀.symm hy₀t

/-- **Uniqueness core, asymmetric two-bidder auction** (no regularity assumed). In every
equilibrium of the two-bidder auction with `F(t) = t^α` and random tie-breaking
(`AsymEq2`, possibly different and mixed strategies), every type `t ∈ (0, 1]` of bidder 1 bids
only `αt/(α + 1)` and type `0` only bids `≤ 0`. -/
theorem fb_asym_core {α : ℝ} (hα : 0 < α) {G T : ℝ → ℝ} {R : ℝ → ℝ → Prop} {G' T' : ℝ → ℝ}
    {R' : ℝ → ℝ → Prop} (h : AsymEq2 α G T R G' T' R') :
    (∀ t ∈ Ioc (0 : ℝ) 1, ∀ c, R t c → c = α / (α + 1) * t) ∧ (∀ c, R 0 c → c ≤ 0) := by
  have hT' := fb_asym_noatom h
  have hT := fb_asym_noatom h.swap
  have hs := h.swap
  have hsel : ∀ t, ∃ c, t ∈ Icc (0 : ℝ) 1 → R t c := fun t => by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · obtain ⟨c, hc⟩ := h.uses t ht
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h ht⟩
  have hsel' : ∀ t, ∃ c, t ∈ Icc (0 : ℝ) 1 → R' t c := fun t => by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · obtain ⟨c, hc⟩ := h.uses' t ht
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose b' hb' using hsel'
  have hα1 : 0 < α + 1 := by linarith
  have hrk2 : ∀ y ∈ Ioc (0 : ℝ) 1, G' (b' y) = y ^ α := fun y hy =>
    fb_asym_rank hα hs hT' hT y hy _ (hb' y ⟨hy.1.le, hy.2⟩)
  have key : ∀ b : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, R t (b t)) →
      (∀ t ∈ Ioc (0 : ℝ) 1, b t = α / (α + 1) * t) ∧ G' (b 0) = 0 ∧
        ∀ t ∈ Ioc (0 : ℝ) 1, b t = b' t := by
    intro b hb
    have htop : b 1 = b' 1 := le_antisymm (not_lt.1 (fb_asym_top hα hs hT' hT hb' hb))
      (not_lt.1 (fb_asym_top hα h hT hT' hb hb'))
    have heq : ∀ t ∈ Ioc (0 : ℝ) 1, b t = b' t := fun t ht =>
      le_antisymm (not_lt.1 (fb_asym_not_lt hα hs hT' hT hb' hb htop.symm t ht))
        (not_lt.1 (fb_asym_not_lt hα h hT hT' hb hb' htop t ht))
    have hp : ∀ y ∈ Ioc (0 : ℝ) 1, G' (b y) = y ^ α := fun y hy => by
      rw [heq y hy]; exact hrk2 y hy
    have henv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        (y - b y) * G' (b y) + (t - y) * G' (b y) ≤ (t - b t) * G' (b t) := by
      intro t ht y _
      have := fb_asym_best h hT' t ht (b t) (hb t ht) (b y)
      linarith
    obtain ⟨hp00, hU⟩ := fb_envelope (U := fun t => (t - b t) * G' (b t))
      (p := fun t => G' (b t)) hα hp (h.dist'.nonneg_G _) henv
    refine ⟨fun t ht => ?_, hp00, heq⟩
    have h1 := hU t ⟨ht.1.le, ht.2⟩
    rw [hp00, mul_zero, zero_add, hp t ht, Real.rpow_add_one ht.1.ne'] at h1
    have htα : 0 < t ^ α := Real.rpow_pos_of_pos ht.1 α
    have : t - b t = t / (α + 1) := by
      have h' : (t - b t) * t ^ α = t / (α + 1) * t ^ α := by rw [h1]; ring
      exact mul_right_cancel₀ htα.ne' h'
    have e : b t = t - t / (α + 1) := by linarith
    rw [e]
    field_simp
    ring
  choose b hb using hsel
  have hupd : ∀ t0 c0, R t0 c0 → ∀ t ∈ Icc (0 : ℝ) 1, R t (Function.update b t0 c0 t) := by
    intro t0 c0 hc0 t ht
    by_cases e : t = t0
    · subst e; rw [Function.update_self]; exact hc0
    · rw [Function.update_of_ne e]; exact hb t ht
  have hlin := (key b fun t ht => hb t ht).1
  refine ⟨fun t ht c hc => ?_, fun c hc => ?_⟩
  · have := (key _ (hupd t c hc)).1 t ht
    rwa [Function.update_self] at this
  · have hG := (key _ (hupd 0 c hc)).2.1
    rw [Function.update_self] at hG
    by_contra hc0
    push Not at hc0
    set β := α / (α + 1) with hβ
    have hβ0 : 0 < β := by positivity
    set y := min 1 (c / β) with hy
    have hy0 : 0 < y := lt_min one_pos (by positivity)
    have hy1 : y ≤ 1 := min_le_left _ _
    -- bidder 2's type `y` bids `βy ≤ c`
    have hb'y : b' y = β * y := by
      rw [← (key b fun t ht => hb t ht).2.2 y ⟨hy0, hy1⟩, hlin y ⟨hy0, hy1⟩]
    have hle : b' y ≤ c := by
      rw [hb'y]
      calc β * y ≤ β * (c / β) := by gcongr; exact min_le_right _ _
        _ = c := by field_simp
    have := h.dist'.mono hle
    rw [hG, hrk2 y ⟨hy0, hy1⟩] at this
    have := Real.rpow_pos_of_pos hy0 α
    linarith

/-! ### Exercise 11.10 and footnote 18: asymmetric equilibria -/

/-- **Definition.** A (possibly asymmetric) pure-strategy Bayesian equilibrium of a two-bidder
game with a continuum of types: bidder 1 uses `b₁`, bidder 2 uses `b₂`, and every type `t ∈ T`
of each bidder maximises his payoff `U (rival's strategy) t` at his own bid. -/
def IsTAsymBayesEq2 (U : (ℝ → ℝ) → ℝ → ℝ → ℝ) (T : Set ℝ) (b₁ b₂ : ℝ → ℝ) : Prop :=
  (∀ t ∈ T, ∀ d, U b₂ t d ≤ U b₂ t (b₁ t)) ∧ (∀ t ∈ T, ∀ d, U b₁ t d ≤ U b₁ t (b₂ t))

/-- **Definition.** A (possibly asymmetric) mixed-strategy Bayesian equilibrium of a two-bidder
game: bidder `i` uses the Markov kernel `κᵢ`, and for every type `t ∈ T` almost every bid of
each bidder maximises his payoff against the rival's kernel. -/
def IsTAsymMixedEq2 (U : Kernel ℝ ℝ → ℝ → ℝ → ℝ) (T : Set ℝ) (κ₁ κ₂ : Kernel ℝ ℝ) : Prop :=
  (∀ t ∈ T, ∀ᵐ c ∂(κ₁ t), ∀ d, U κ₂ t d ≤ U κ₂ t c) ∧
    (∀ t ∈ T, ∀ᵐ c ∂(κ₂ t), ∀ d, U κ₁ t d ≤ U κ₁ t c)

/-- The two-bidder coefficient `fbBidN α 2 = α/(α + 1)`. -/
theorem fbBidN_two (α : ℝ) : fbBidN α 2 = α / (α + 1) := by
  simp [fbBidN]

/-- **Exercise 11.10** (Tirole, p. 435), two bidders, asymmetric equilibria. With `F(t) = t^α`
and random tie-breaking, every (possibly asymmetric) pure-strategy Bayesian equilibrium
`(b₁, b₂)` with measurable bid functions (no monotonicity, continuity or differentiability
assumed) is symmetric and linear: `b₁(t) = b₂(t) = αt/(α + 1)` at every type `t ∈ (0, 1]`, and
`b₁(0), b₂(0) ≤ 0`. -/
theorem exercise_11_10_asym_two {α : ℝ} (hα : 0 < α) {b₁ b₂ : ℝ → ℝ} (hb₁ : Measurable b₁)
    (hb₂ : Measurable b₂) (heq : IsTAsymBayesEq2 (fbPayNR α 2) (Icc 0 1) b₁ b₂) :
    (∀ t ∈ Ioc (0 : ℝ) 1, b₁ t = fbBidN α 2 * t ∧ b₂ t = fbBidN α 2 * t) ∧
      b₁ 0 ≤ 0 ∧ b₂ 0 ≤ 0 := by
  have h : AsymEq2 α (fbBelow α b₁) (fbTie α b₁) (fun x c => b₁ x = c) (fbBelow α b₂)
      (fbTie α b₂) (fun x c => b₂ x = c) :=
    ⟨bidDist_pure hα hb₁, bidDist_pure hα hb₂, fun t _ => ⟨b₁ t, rfl⟩, fun t _ => ⟨b₂ t, rfl⟩,
      fun t ht c hc d => by
        subst hc
        have := heq.1 t ht d
        unfold fbPayNR at this
        rwa [show 2 - 1 = 1 from rfl, fbWinN_one, fbWinN_one] at this,
      fun t ht c hc d => by
        subst hc
        have := heq.2 t ht d
        unfold fbPayNR at this
        rwa [show 2 - 1 = 1 from rfl, fbWinN_one, fbWinN_one] at this⟩
  obtain ⟨h1, h0⟩ := fb_asym_core hα h
  obtain ⟨h1', h0'⟩ := fb_asym_core hα h.swap
  rw [fbBidN_two]
  exact ⟨fun t ht => ⟨h1 t ht _ rfl, h1' t ht _ rfl⟩, h0 _ rfl, h0' _ rfl⟩

/-- **Footnote 18** (Tirole, p. 435; Maskin-Riley), asymmetric equilibria: in the two-bidder
uniform auction (ties broken by a fair coin), every pure-strategy Bayesian equilibrium
`(b₁, b₂)` with measurable bid functions has `b₁(t) = b₂(t) = t/2` at every `t ∈ (0, 1]` and
`b₁(0), b₂(0) ≤ 0`. -/
theorem footnote_11_18_asym {b₁ b₂ : ℝ → ℝ} (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
    (heq : IsTAsymBayesEq2 fbPay (Icc 0 1) b₁ b₂) :
    (∀ t ∈ Ioc (0 : ℝ) 1, b₁ t = t / 2 ∧ b₂ t = t / 2) ∧ b₁ 0 ≤ 0 ∧ b₂ 0 ≤ 0 := by
  have heq' : IsTAsymBayesEq2 (fbPayNR 1 2) (Icc 0 1) b₁ b₂ :=
    ⟨fun t ht d => by
      rw [← fbPay_eq_fbPayNR hb₂, ← fbPay_eq_fbPayNR hb₂]; exact heq.1 t ht d,
     fun t ht d => by
      rw [← fbPay_eq_fbPayNR hb₁, ← fbPay_eq_fbPayNR hb₁]; exact heq.2 t ht d⟩
  obtain ⟨h1, h0⟩ := exercise_11_10_asym_two one_pos hb₁ hb₂ heq'
  refine ⟨fun t ht => ?_, h0⟩
  rw [(h1 t ht).1, (h1 t ht).2, fbBidN_two]
  constructor <;> ring

/-- **Exercise 11.10**: the asymmetric hypotheses are met; the symmetric linear profile is an
equilibrium in the sense of `IsTAsymBayesEq2`. -/
theorem exercise_11_10_asym_two_instance {α : ℝ} (hα : 0 < α) :
    IsTAsymBayesEq2 (fbPayNR α 2) (Icc 0 1) (fun t => fbBidN α 2 * t)
      (fun t => fbBidN α 2 * t) :=
  ⟨exercise_11_10_random_ties hα le_rfl, exercise_11_10_random_ties hα le_rfl⟩

/-- **Exercise 11.10** (Tirole, p. 435), two bidders, asymmetric mixed strategies. With
`F(t) = t^α` and random tie-breaking, in every (possibly asymmetric) mixed-strategy Bayesian
equilibrium `(κ₁, κ₂)` both bidders' types `t ∈ (0, 1]` bid `αt/(α + 1)` with probability one,
and type `0` of each bidder bids `≤ 0` almost surely. -/
theorem exercise_11_10_mixed_asym_two {α : ℝ} (hα : 0 < α) (κ₁ κ₂ : Kernel ℝ ℝ)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (heq : IsTAsymMixedEq2 (fbPayK α 2) (Icc 0 1) κ₁ κ₂) :
    (∀ t ∈ Ioc (0 : ℝ) 1, κ₁ t = Measure.dirac (fbBidN α 2 * t) ∧
      κ₂ t = Measure.dirac (fbBidN α 2 * t)) ∧
      (∀ᵐ c ∂(κ₁ 0), c ≤ 0) ∧ ∀ᵐ c ∂(κ₂ 0), c ≤ 0 := by
  set R₁ : ℝ → ℝ → Prop := fun x c => ∀ d, fbPayK α 2 κ₂ x d ≤ fbPayK α 2 κ₂ x c with hR₁
  set R₂ : ℝ → ℝ → Prop := fun x c => ∀ d, fbPayK α 2 κ₁ x d ≤ fbPayK α 2 κ₁ x c with hR₂
  have hbest : ∀ (κ : Kernel ℝ ℝ) (t c : ℝ), (∀ d, fbPayK α 2 κ t d ≤ fbPayK α 2 κ t c) →
      ∀ d, (t - d) * (fbBelowK α κ d + fbTieK α κ d / 2) ≤
        (t - c) * (fbBelowK α κ c + fbTieK α κ c / 2) := by
    intro κ t c hc d
    have := hc d
    unfold fbPayK at this
    rwa [show 2 - 1 = 1 from rfl, fbWinN_one, fbWinN_one] at this
  have h : AsymEq2 α (fbBelowK α κ₁) (fbTieK α κ₁) R₁ (fbBelowK α κ₂) (fbTieK α κ₂) R₂ :=
    ⟨bidDist_kernel hα κ₁ fun x hx => heq.1 x ⟨hx.1.le, hx.2⟩,
      bidDist_kernel hα κ₂ fun x hx => heq.2 x ⟨hx.1.le, hx.2⟩,
      fun t ht => (heq.1 t ht).exists, fun t ht => (heq.2 t ht).exists,
      fun t _ c hc => hbest κ₂ t c hc, fun t _ c hc => hbest κ₁ t c hc⟩
  obtain ⟨h1, h0⟩ := fb_asym_core hα h
  obtain ⟨h1', h0'⟩ := fb_asym_core hα h.swap
  rw [fbBidN_two]
  refine ⟨fun t ht => ⟨fb_eq_dirac ((heq.1 t ⟨ht.1.le, ht.2⟩).mono fun c hc => h1 t ht c hc),
    fb_eq_dirac ((heq.2 t ⟨ht.1.le, ht.2⟩).mono fun c hc => h1' t ht c hc)⟩,
    (heq.1 0 ⟨le_rfl, zero_le_one⟩).mono fun c hc => h0 c hc,
    (heq.2 0 ⟨le_rfl, zero_le_one⟩).mono fun c hc => h0' c hc⟩

/-- **Footnote 18** (Tirole, p. 435), asymmetric mixed strategies: in the two-bidder uniform
auction with ties broken by a fair coin, in every mixed-strategy equilibrium `(κ₁, κ₂)` both
bidders' types `t ∈ (0, 1]` bid `t/2` with probability one, and type `0` bids `≤ 0` almost
surely. -/
theorem footnote_11_18_mixed_asym (κ₁ κ₂ : Kernel ℝ ℝ) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (heq : IsTAsymMixedEq2 (fbPayK 1 2) (Icc 0 1) κ₁ κ₂) :
    (∀ t ∈ Ioc (0 : ℝ) 1, κ₁ t = Measure.dirac (t / 2) ∧ κ₂ t = Measure.dirac (t / 2)) ∧
      (∀ᵐ c ∂(κ₁ 0), c ≤ 0) ∧ ∀ᵐ c ∂(κ₂ 0), c ≤ 0 := by
  obtain ⟨h1, h0⟩ := exercise_11_10_mixed_asym_two one_pos κ₁ κ₂ heq
  refine ⟨fun t ht => ?_, h0⟩
  rw [(h1 t ht).1, (h1 t ht).2, fbBidN_two]
  constructor <;> (congr 1; ring)

end TIO.GameTheoryManual

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Asymmetric equilibria of the `n`-bidder first-bid auction

Tirole, footnote 18 and Exercise 11.10 (p. 435) with `n ≥ 2` bidders who may use different
(pure or mixed) strategies; valuations i.i.d. `F(t) = t^α`, ties broken uniformly at random.

* **Winning probability against heterogeneous rivals** (`fbWinAsym`): the sum over the set `S` of
  tied rivals of `∏_{S} T_j ∏_{∉ S} G_j / (|S| + 1)`; bounds `∏ G ≤ W ≤ ∏ (G + T)`, equality
  without rival atoms, strict upper bound with one (`fbWinAsym_ge`, `_le`, `_eq`, `_lt`,
  `_pos`); with identical rivals it is the symmetric `fbWinN` (`fbWinAsym_const`,
  `fbPayAsym_const`).
* **Structure of an equilibrium** (`AsymEqN`): every positive type wins with positive
  probability, atoms allowed (`fb_asymN_pos`, via the bidder with the largest essential
  infimum of bids); no atoms (`fb_asymN_noatom`: overbidding a shared atom, and a gap of each
  other bidder just below a solo atom); against `∏_{j ≠ i} G_j` each bidder's bids are strictly
  increasing with own rank `G_i(b_i(t)) = t^α` (`fb_asymN_mono`, `_flat`, `_order`, `_rank`,
  `_lt`).
* **Pairwise comparison** (`fb_asymN_cmp`, `fb_asymN_prop`): for bidders `i ≠ k` the common
  factor `∏_{j ∉ {i, k}} G_j` cancels and the Maskin-Riley/Lebrun ratio argument applies; it
  needs no "no gaps" lemma (gaps of either bidder are handled at the supremum). Hence all bid
  distributions are equal (`fb_asymN_equal`) and the symmetric argument pins every bid
  (`fb_asymN_core`).
* **Results**: `exercise_11_10_asym` (pure, measurable strategies) and
  `exercise_11_10_mixed_asym` (Markov kernels): every equilibrium is the symmetric linear one on
  `(0, 1]`, type `0` bidding `≤ 0`; nonvacuous (`exercise_11_10_asym_instance`).
-/

namespace TIO.GameTheoryManual

open MeasureTheory Filter Topology Set ProbabilityTheory Finset

/-! ### Winning against heterogeneous rivals with random tie-breaking -/

/-- **Winning probability against heterogeneous rivals.** Bidder `i` bids `c` against the other
bidders `j ≠ i`, who independently bid below `c` with probability `G j c` and exactly `c` with
probability `T j c`; the object goes to a highest bidder and ties are broken uniformly at random.
Summing over the set `S` of rivals tied at `c` (all others below), the probability is
`∑_S ∏_{j ∈ S} T_j(c) ∏_{j ∉ S} G_j(c) / (|S| + 1)`. -/
noncomputable def fbWinAsym {n : ℕ} (G T : Fin n → ℝ → ℝ) (i : Fin n) (c : ℝ) : ℝ :=
  ∑ S ∈ (univ.erase i).powerset,
    (∏ j ∈ S, T j c) * (∏ j ∈ univ.erase i \ S, G j c) / (S.card + 1)

variable {n : ℕ} {α : ℝ} {G T : Fin n → ℝ → ℝ} {R : Fin n → BidRel}

/-- The winning probability is at least `∏_{j ≠ i} G_j(c)` (win when every rival bids below). -/
theorem fbWinAsym_ge (hG : ∀ j c, 0 ≤ G j c) (hT : ∀ j c, 0 ≤ T j c) (i : Fin n) (c : ℝ) :
    ∏ j ∈ univ.erase i, G j c ≤ fbWinAsym G T i c := by
  unfold fbWinAsym
  have h := Finset.single_le_sum (f := fun S : Finset (Fin n) =>
      (∏ j ∈ S, T j c) * (∏ j ∈ univ.erase i \ S, G j c) / (S.card + 1))
    (fun S _ => by
      have := Finset.prod_nonneg fun j (_ : j ∈ S) => hT j c
      have := Finset.prod_nonneg fun j (_ : j ∈ univ.erase i \ S) => hG j c
      positivity) (Finset.empty_mem_powerset (univ.erase i))
  simpa using h

/-- The winning probability is at most `∏_{j ≠ i} (G_j(c) + T_j(c))` (win every tie). -/
theorem fbWinAsym_le (hG : ∀ j c, 0 ≤ G j c) (hT : ∀ j c, 0 ≤ T j c) (i : Fin n) (c : ℝ) :
    fbWinAsym G T i c ≤ ∏ j ∈ univ.erase i, (G j c + T j c) := by
  have e : ∏ j ∈ univ.erase i, (G j c + T j c) =
      ∑ S ∈ (univ.erase i).powerset, (∏ j ∈ S, T j c) * ∏ j ∈ univ.erase i \ S, G j c := by
    rw [← Finset.prod_add]
    exact Finset.prod_congr rfl fun j _ => add_comm _ _
  rw [e]
  unfold fbWinAsym
  refine Finset.sum_le_sum fun S _ => ?_
  have h0 : 0 ≤ (∏ j ∈ S, T j c) * ∏ j ∈ univ.erase i \ S, G j c := by
    have := Finset.prod_nonneg fun j (_ : j ∈ S) => hT j c
    have := Finset.prod_nonneg fun j (_ : j ∈ univ.erase i \ S) => hG j c
    positivity
  exact div_le_self h0 (by have := (Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card); linarith)

/-- The winning probability is nonnegative. -/
theorem fbWinAsym_nonneg (hG : ∀ j c, 0 ≤ G j c) (hT : ∀ j c, 0 ≤ T j c) (i : Fin n) (c : ℝ) :
    0 ≤ fbWinAsym G T i c :=
  (Finset.prod_nonneg fun j _ => hG j c).trans (fbWinAsym_ge hG hT i c)

/-- Without rival atoms at `c` the winning probability is `∏_{j ≠ i} G_j(c)`. -/
theorem fbWinAsym_eq (i : Fin n) (c : ℝ) (h : ∀ j ∈ univ.erase i, T j c = 0) :
    fbWinAsym G T i c = ∏ j ∈ univ.erase i, G j c := by
  unfold fbWinAsym
  rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
  · simp
  · intro S hS hne
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 hne
    rw [Finset.prod_eq_zero hj (h j (Finset.mem_powerset.1 hS hj)), zero_mul, zero_div]
  · intro h'
    exact absurd (Finset.empty_mem_powerset _) h'

/-- The term of the tied set `S* = {j ≠ i : T_j(c) > 0}` is positive when every rival bids at
most `c` with positive probability. -/
theorem fbWinAsym_term_pos (hT : ∀ j c, 0 ≤ T j c) (i : Fin n) (c : ℝ)
    (h : ∀ j ∈ univ.erase i, 0 < G j c + T j c) :
    0 < (∏ j ∈ (univ.erase i).filter (fun j => 0 < T j c), T j c) *
      ∏ j ∈ univ.erase i \ (univ.erase i).filter (fun j => 0 < T j c), G j c := by
  apply mul_pos
  · exact Finset.prod_pos fun j hj => (Finset.mem_filter.1 hj).2
  · refine Finset.prod_pos fun j hj => ?_
    rw [Finset.mem_sdiff, Finset.mem_filter] at hj
    have hT0 : T j c = 0 := le_antisymm (not_lt.1 fun h' => hj.2 ⟨hj.1, h'⟩) (hT j c)
    have := h j hj.1
    linarith

/-- If every rival bids at most `c` with positive probability, the winning probability at `c` is
positive. -/
theorem fbWinAsym_pos (hG : ∀ j c, 0 ≤ G j c) (hT : ∀ j c, 0 ≤ T j c) (i : Fin n) (c : ℝ)
    (h : ∀ j ∈ univ.erase i, 0 < G j c + T j c) : 0 < fbWinAsym G T i c := by
  unfold fbWinAsym
  refine Finset.sum_pos' (fun S _ => ?_) ⟨_, Finset.mem_powerset.2 (Finset.filter_subset _ _),
    div_pos (fbWinAsym_term_pos hT i c h) (by positivity)⟩
  have := Finset.prod_nonneg fun j (_ : j ∈ S) => hT j c
  have := Finset.prod_nonneg fun j (_ : j ∈ univ.erase i \ S) => hG j c
  positivity

/-- With a rival atom at `c` and `∏_{j ≠ i} (G_j + T_j)(c) > 0`, the winning probability at `c`
is strictly below `∏_{j ≠ i} (G_j + T_j)(c)`: overbidding wins the ties for sure. -/
theorem fbWinAsym_lt (hG : ∀ j c, 0 ≤ G j c) (hT : ∀ j c, 0 ≤ T j c) (i : Fin n) (c : ℝ)
    (hat : ∃ j ∈ univ.erase i, 0 < T j c) (hpos : 0 < ∏ j ∈ univ.erase i, (G j c + T j c)) :
    fbWinAsym G T i c < ∏ j ∈ univ.erase i, (G j c + T j c) := by
  have hfac : ∀ j ∈ univ.erase i, 0 < G j c + T j c := by
    intro j hj
    by_contra hle
    push Not at hle
    have h0 : G j c + T j c = 0 := le_antisymm hle (add_nonneg (hG j c) (hT j c))
    rw [Finset.prod_eq_zero hj h0] at hpos
    exact lt_irrefl _ hpos
  have e : ∏ j ∈ univ.erase i, (G j c + T j c) =
      ∑ S ∈ (univ.erase i).powerset, (∏ j ∈ S, T j c) * ∏ j ∈ univ.erase i \ S, G j c := by
    rw [← Finset.prod_add]
    exact Finset.prod_congr rfl fun j _ => add_comm _ _
  rw [e]
  unfold fbWinAsym
  set Sx := (univ.erase i).filter (fun j => 0 < T j c) with hSx
  refine Finset.sum_lt_sum (fun S _ => ?_) ⟨Sx, Finset.mem_powerset.2 (Finset.filter_subset _ _),
    ?_⟩
  · have h0 : 0 ≤ (∏ j ∈ S, T j c) * ∏ j ∈ univ.erase i \ S, G j c := by
      have := Finset.prod_nonneg fun j (_ : j ∈ S) => hT j c
      have := Finset.prod_nonneg fun j (_ : j ∈ univ.erase i \ S) => hG j c
      positivity
    exact div_le_self h0 (by have := (Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card); linarith)
  · have hp := fbWinAsym_term_pos hT i c hfac
    obtain ⟨j, hj, hTj⟩ := hat
    have hcard : (1 : ℝ) ≤ Sx.card := by
      have : 0 < Sx.card := Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨hj, hTj⟩⟩
      exact_mod_cast this
    exact div_lt_self hp (by linarith)

/-! ### Equilibria of the `n`-bidder auction with possibly different strategies -/

/-- The hypotheses of a (possibly asymmetric, possibly mixed) equilibrium of the `n`-bidder
auction: bidder `i` has bid distribution `(G i, T i)` with bids `R i` (`BidDist`), every type
uses some bid, and every bid is a best reply against the other bidders (`fbWinAsym`). -/
structure AsymEqN {n : ℕ} (α : ℝ) (G T : Fin n → ℝ → ℝ) (R : Fin n → BidRel) : Prop where
  /-- Each bidder's bid distribution. -/
  dist : ∀ i, BidDist α (G i) (T i) (R i)
  /-- Every type of every bidder uses some bid. -/
  uses : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∃ c, R i t c
  /-- Every bid is a best reply. -/
  best : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, R i t c → ∀ d,
    (t - d) * fbWinAsym G T i d ≤ (t - c) * fbWinAsym G T i c

/-- Bidding above `c` wins with probability at least `∏_{j ≠ i} (G_j + T_j)(c)`. -/
theorem AsymEqN.jump (h : AsymEqN α G T R) (i : Fin n) {c d : ℝ} (hcd : c < d) :
    ∏ j ∈ univ.erase i, (G j c + T j c) ≤ fbWinAsym G T i d :=
  (Finset.prod_le_prod₀ (fun j _ => add_nonneg ((h.dist j).nonneg_G c) ((h.dist j).nonneg_T c))
    fun j _ => (h.dist j).add_le c d hcd).trans
    (fbWinAsym_ge (fun j => (h.dist j).nonneg_G) (fun j => (h.dist j).nonneg_T) i d)

/-- Bidding below `c` wins with probability at most `∏_{j ≠ i} G_j(c)`. -/
theorem AsymEqN.below (h : AsymEqN α G T R) (i : Fin n) {c d : ℝ} (hdc : d < c) :
    fbWinAsym G T i d ≤ ∏ j ∈ univ.erase i, G j c :=
  (fbWinAsym_le (fun j => (h.dist j).nonneg_G) (fun j => (h.dist j).nonneg_T) i d).trans
    (Finset.prod_le_prod₀ (fun j _ => add_nonneg ((h.dist j).nonneg_G d) ((h.dist j).nonneg_T d))
      fun j _ => (h.dist j).add_le d c hdc)

/-- The winning probability is nondecreasing in the bid. -/
theorem AsymEqN.mono (h : AsymEqN α G T R) (i : Fin n) {c d : ℝ} (hcd : c ≤ d) :
    fbWinAsym G T i c ≤ fbWinAsym G T i d := by
  rcases eq_or_lt_of_le hcd with e | hlt
  · rw [e]
  · exact (fbWinAsym_le (fun j => (h.dist j).nonneg_G) (fun j => (h.dist j).nonneg_T) i c).trans
      (h.jump i hlt)

/-- **Pigeonhole for products.** If a finite product of nonnegative nondecreasing functions
vanishes below `t`, one factor vanishes below `t`. -/
theorem fb_prod_zero_pigeon {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf0 : ∀ j c, 0 ≤ f j c) (hmono : ∀ j c c', c ≤ c' → f j c ≤ f j c') {t : ℝ}
    (h : ∀ c < t, ∏ j ∈ s, f j c = 0) : ∃ j ∈ s, ∀ c < t, f j c = 0 := by
  by_contra hne
  push Not at hne
  have hch : ∀ j, ∃ c, j ∈ s → c < t ∧ f j c ≠ 0 := fun j => by
    by_cases hj : j ∈ s
    · obtain ⟨c, hc, hfc⟩ := hne j hj
      exact ⟨c, fun _ => ⟨hc, hfc⟩⟩
    · exact ⟨0, fun h' => absurd h' hj⟩
  choose g hg using hch
  rcases s.eq_empty_or_nonempty with he | hs
  · have := h (t - 1) (by linarith)
    rw [he, Finset.prod_empty] at this
    exact one_ne_zero this
  · set c := s.sup' hs g with hc
    have hct : c < t := (Finset.sup'_lt_iff hs).2 fun j hj => (hg j hj).1
    have := h c hct
    rw [Finset.prod_eq_zero_iff] at this
    obtain ⟨j, hj, hfj⟩ := this
    have hle := hmono j (g j) c (Finset.le_sup' g hj)
    have := lt_of_le_of_ne (hf0 j (g j)) (Ne.symm (hg j hj).2)
    linarith

/-- A product over a finset of nonnegative numbers is positive only if every factor is. -/
theorem fb_prod_pos_factor {ι : Type*} {s : Finset ι} {f : ι → ℝ} (hf : ∀ j ∈ s, 0 ≤ f j)
    (hp : 0 < ∏ j ∈ s, f j) : ∀ j ∈ s, 0 < f j := by
  intro j hj
  by_contra hle
  push Not at hle
  rw [Finset.prod_eq_zero hj (le_antisymm hle (hf j hj))] at hp
  exact lt_irrefl _ hp

/-- **Positivity** (`n` bidders, atoms allowed). Every type `t ∈ (0, 1]` of every bidder wins
with positive probability. Otherwise some rival bids at least `t` almost surely; among the
bidders `l` doing so take one with the largest essential infimum `e` of bids: a type below `t`
of any bidder never bids above `e` (he would win with probability zero only if some bidder bid
above his bid almost surely), so this bidder bids exactly `e` at some type below `t`, which
forces another such bidder to bid above `e` almost surely, and that bidder's low types bid at
most `e`, a contradiction. -/
theorem fb_asymN_pos (h : AsymEqN α G T R) :
    ∀ i, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ c, R i t c → 0 < fbWinAsym G T i c := by
  classical
  have hG := fun j => (h.dist j).nonneg_G
  have hT := fun j => (h.dist j).nonneg_T
  intro i t ht c0 hc0
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  by_contra hnot
  have hW0 : fbWinAsym G T i c0 = 0 := le_antisymm (not_lt.1 hnot) (fbWinAsym_nonneg hG hT i c0)
  have hbelow : ∀ c' < t, ∏ j ∈ univ.erase i, G j c' = 0 := by
    intro c' hc'
    have h1 := h.best i t htI c0 hc0 c'
    rw [hW0, mul_zero] at h1
    have h2 := fbWinAsym_ge hG hT i c'
    have h3 : 0 ≤ ∏ j ∈ univ.erase i, G j c' := Finset.prod_nonneg fun j _ => hG j c'
    have : fbWinAsym G T i c' = 0 := by
      by_contra hne
      have := mul_pos (by linarith : 0 < t - c')
        (lt_of_le_of_ne (fbWinAsym_nonneg hG hT i c') (Ne.symm hne))
      linarith
    linarith
  obtain ⟨k, hk, hk0⟩ := fb_prod_zero_pigeon _ hG (fun j c c' hcc => (h.dist j).mono hcc) hbelow
  set J := (univ : Finset (Fin n)).filter (fun l => ∀ c' < t, G l c' = 0) with hJ
  have hkJ : k ∈ J := Finset.mem_filter.2 ⟨Finset.mem_univ _, hk0⟩
  set e : Fin n → ℝ := fun l => sSup {c | G l c = 0} with he
  have hZne : ∀ l ∈ J, ({c | G l c = 0} : Set ℝ).Nonempty := fun l hl =>
    ⟨t - 1, (Finset.mem_filter.1 hl).2 _ (by linarith)⟩
  have hZbdd : ∀ l, BddAbove ({c | G l c = 0} : Set ℝ) := fun l => by
    obtain ⟨b, hb⟩ := (h.dist l).exists_pos
    refine ⟨b, fun c hc => ?_⟩
    by_contra hcb
    have := (h.dist l).mono (not_le.1 hcb).le
    rw [show G l c = 0 from hc] at this
    linarith
  have hZle : ∀ l c, G l c = 0 → c ≤ e l := fun l c hc => le_csSup (hZbdd l) hc
  have hGe : ∀ l ∈ J, G l (e l) = 0 := fun l hl => (h.dist l).left_cont fun c hc => by
    obtain ⟨c', hc', hcc'⟩ := exists_lt_of_lt_csSup (hZne l hl) hc
    exact le_antisymm (((h.dist l).mono hcc'.le).trans_eq hc') (hG l c)
  have hte : ∀ l ∈ J, t ≤ e l := fun l hl => by
    by_contra hlt
    push Not at hlt
    have := hZle l ((e l + t) / 2) ((Finset.mem_filter.1 hl).2 _ (by linarith))
    linarith
  obtain ⟨j, hjJ, hmax⟩ := J.exists_max_image e ⟨k, hkJ⟩
  -- a zero winning probability at `c` means some bidder bids above `c` almost surely
  have hzero : ∀ m c, fbWinAsym G T m c = 0 → t ≤ c → ∃ l ∈ J, G l c = 0 := by
    intro m c hWc htc
    by_contra hne
    push Not at hne
    have : ∀ l ∈ univ.erase m, 0 < G l c + T l c := by
      intro l _
      by_contra hle
      push Not at hle
      have hGl : G l c = 0 := le_antisymm (by linarith [hT l c]) (hG l c)
      refine hne l (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun c' hc' => ?_⟩) hGl
      exact le_antisymm (((h.dist l).mono (by linarith : c' ≤ c)).trans_eq hGl) (hG l c')
    have := fbWinAsym_pos hG hT m c this
    linarith
  -- no type below `t` bids above `e j`
  have hKF : ∀ m, ∀ y ∈ Ioo (0 : ℝ) t, ∀ c, R m y c → e j < c → False := by
    intro m y hy c hc hlt
    have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le.trans ht.2⟩
    have h1 := h.best m y hyI c hc y
    rw [sub_self, zero_mul] at h1
    have hyc : y < c := by linarith [hy.2, hte j hjJ]
    have hWc : fbWinAsym G T m c = 0 := by
      by_contra hne
      have := mul_neg_of_neg_of_pos (by linarith : y - c < 0)
        (lt_of_le_of_ne (fbWinAsym_nonneg hG hT m c) (Ne.symm hne))
      linarith
    obtain ⟨l, hlJ, hGl⟩ := hzero m c hWc (by linarith [hte j hjJ])
    have := hZle l c hGl
    have := hmax l hlJ
    linarith
  by_cases hex : ∃ y ∈ Ioo (0 : ℝ) t, R j y (e j)
  · obtain ⟨y, hy, hRy⟩ := hex
    have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le.trans ht.2⟩
    have h1 := h.best j y hyI (e j) hRy y
    rw [sub_self, zero_mul] at h1
    have hye : y < e j := lt_of_lt_of_le hy.2 (hte j hjJ)
    have hWe : fbWinAsym G T j (e j) = 0 := by
      by_contra hne
      have := mul_neg_of_neg_of_pos (by linarith : y - e j < 0)
        (lt_of_le_of_ne (fbWinAsym_nonneg hG hT j (e j)) (Ne.symm hne))
      linarith
    -- some bidder `l` bids above `e j` almost surely; its low types bid at most `e j`
    have hpos' : ¬ ∀ l ∈ univ.erase j, 0 < G l (e j) + T l (e j) := fun hall => by
      have := fbWinAsym_pos hG hT j (e j) hall
      linarith
    push Not at hpos'
    obtain ⟨l, _, hl⟩ := hpos'
    have := (h.dist l).below_ge (e j) t ht.1.le ht.2 fun z hz c'' hc'' =>
      not_lt.1 fun hlt => hKF l z hz c'' hc'' hlt
    linarith [Real.rpow_pos_of_pos ht.1 α]
  · push Not at hex
    have := (h.dist j).below_ge_lt (e j) t ht.1.le ht.2 fun z hz c'' hc'' =>
      lt_of_le_of_ne (not_lt.1 fun hlt => hKF j z hz c'' hc'' hlt)
        fun e' => hex z hz (e' ▸ hc'')
    rw [hGe j hjJ] at this
    linarith [Real.rpow_pos_of_pos ht.1 α]

/-- Every type `t ∈ (0, 1]` of every bidder bids at most his valuation. -/
theorem fb_asymN_le (h : AsymEqN α G T R) :
    ∀ i, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ c, R i t c → c ≤ t := by
  intro i t ht c hc
  have h1 := h.best i t ⟨ht.1.le, ht.2⟩ c hc t
  rw [sub_self, zero_mul] at h1
  by_contra hlt
  push Not at hlt
  have := mul_neg_of_neg_of_pos (by linarith : t - c < 0) (fb_asymN_pos h i t ht c hc)
  linarith

/-- **No atoms** (`n` bidders). No bidder's bid distribution has an atom. If bidder `j` had an
atom at `c`, an atom type `x₀ > c` wins with positive probability (`fb_asymN_pos`); no other
bidder has an atom at `c` (else `x₀` overbids); every other bidder `k` leaves a gap just below
`c` (as in the two-bidder case, with the product of the remaining bidders' distributions as a
common factor), so `x₀` can lower his bid without lowering his probability of winning. -/
theorem fb_asymN_noatom (h : AsymEqN α G T R) : ∀ j c, T j c = 0 := by
  classical
  have hG := fun j => (h.dist j).nonneg_G
  have hT := fun j => (h.dist j).nonneg_T
  intro j c
  by_contra hne
  obtain ⟨x0, hx0, hx0c, hRx0⟩ := (h.dist j).witness c hne
  have hx0I : x0 ∈ Icc (0 : ℝ) 1 := ⟨hx0.1.le, hx0.2⟩
  have hτ : 0 < T j c := lt_of_le_of_ne (hT j c) (Ne.symm hne)
  have hown := h.best j x0 hx0I c hRx0
  have hw : 0 < fbWinAsym G T j c := fb_asymN_pos h j x0 hx0 c hRx0
  have hcx0 : c < x0 := lt_of_le_of_ne (fb_asymN_le h j x0 hx0 c hRx0) (Ne.symm hx0c)
  -- (1) no other bidder has an atom at `c`
  have hNA1 : ∀ k ∈ univ.erase j, T k c = 0 := by
    by_contra hex
    push Not at hex
    obtain ⟨k, hk, hTk⟩ := hex
    have hpos := lt_of_lt_of_le hw (fbWinAsym_le hG hT j c)
    exact fb_overbid (W := fun d => fbWinAsym G T j d) hcx0 hw.le
      (fbWinAsym_lt hG hT j c ⟨k, hk, lt_of_le_of_ne (hT k c) (Ne.symm hTk)⟩ hpos)
      (fun ε hε => h.jump j (by linarith)) hown
  have hweq := fbWinAsym_eq (G := G) (T := T) j c hNA1
  have hGpos : ∀ l ∈ univ.erase j, 0 < G l c :=
    fb_prod_pos_factor (fun l _ => hG l c) (hweq ▸ hw)
  -- (2) every other bidder leaves a gap just below `c`
  have hNA2 : ∀ k, ∃ g > 0, k ≠ j → G k (c - g) = G k c := by
    intro k
    by_cases hkj : k = j
    · exact ⟨1, one_pos, fun h' => absurd hkj h'⟩
    refine (fun hgap => ?_ : (∃ g > 0, G k (c - g) = G k c) → _) ?_
    · obtain ⟨g, hg, hgk⟩ := hgap
      exact ⟨g, hg, fun _ => hgk⟩
    have hjk : j ∈ univ.erase k := Finset.mem_erase.2 ⟨Ne.symm hkj, Finset.mem_univ _⟩
    set P := ∏ l ∈ (univ.erase k).erase j, G l c with hP
    have hPpos : 0 < P := Finset.prod_pos fun l hl => by
      have := Finset.mem_erase.1 hl
      exact hGpos l (Finset.mem_erase.2 ⟨this.1, Finset.mem_univ _⟩)
    set M := ∏ l ∈ univ.erase k, G l c with hM
    have hMeq : M = G j c * P := by
      rw [hM, hP]; exact (Finset.mul_prod_erase _ (fun l => G l c) hjk).symm
    have hAeq : ∏ l ∈ univ.erase k, (G l c + T l c) = M + T j c * P := by
      rw [← Finset.mul_prod_erase _ (fun l => G l c + T l c) hjk, hMeq, hP]
      have : ∏ l ∈ (univ.erase k).erase j, (G l c + T l c) = ∏ l ∈ (univ.erase k).erase j, G l c :=
        Finset.prod_congr rfl fun l hl => by
          rw [hNA1 l (Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hl).1, Finset.mem_univ _⟩),
            add_zero]
      rw [this]
      ring
    have hjump : ∀ d, c < d → M + T j c * P ≤ fbWinAsym G T k d := fun d hd => by
      rw [← hAeq]; exact h.jump k hd
    have hbel : ∀ d, d < c → fbWinAsym G T k d ≤ M := fun d hd => h.below k hd
    have hτP : 0 < T j c * P := mul_pos hτ hPpos
    by_cases hα' : ∃ y0 ∈ Ioc (0 : ℝ) 1, c < y0 ∧ ∃ c0, R k y0 c0 ∧ c0 < c
    · obtain ⟨y0, hy0, hcy0, c0, hRc0, hc0c⟩ := hα'
      have hy0I : y0 ∈ Icc (0 : ℝ) 1 := ⟨hy0.1.le, hy0.2⟩
      have hown0 := h.best k y0 hy0I c0 hRc0
      have hW0 := fb_asymN_pos h k y0 hy0 c0 hRc0
      have hMpos : 0 < M := lt_of_lt_of_le hW0 (hbel c0 hc0c)
      have hbound : ∀ y ∈ Ioc (0 : ℝ) 1, c < y → ∀ c'', R k y c'' → c'' < c →
          (y - c) * (T j c * P) ≤ (c - c'') * M := by
        intro y hy hcy c'' hc'' hc''c
        by_contra hlt
        push Not at hlt
        have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
        have hWc'' := hbel c'' hc''c
        have hW''0 := fbWinAsym_nonneg hG hT k c''
        set ε := ((y - c) * (T j c * P) - (c - c'') * M) / (2 * (M + T j c * P)) with hε
        have hKτ : 0 < M + T j c * P := by linarith
        have hε0 : 0 < ε := by rw [hε]; apply div_pos <;> linarith
        have hεy : ε < y - c := by
          rw [hε, div_lt_iff₀ (by linarith)]
          nlinarith
        have h1 := h.best k y hyI c'' hc'' (c + ε)
        have h2 := hjump (c + ε) (by linarith)
        have h3 : (y - (c + ε)) * (M + T j c * P) ≤ (y - c'') * M := by
          calc (y - (c + ε)) * (M + T j c * P)
              ≤ (y - (c + ε)) * fbWinAsym G T k (c + ε) :=
                mul_le_mul_of_nonneg_left h2 (by linarith)
            _ ≤ (y - c'') * fbWinAsym G T k c'' := h1
            _ ≤ (y - c'') * M := mul_le_mul_of_nonneg_left hWc'' (by linarith)
        have h4 : ε * (2 * (M + T j c * P)) = (y - c) * (T j c * P) - (c - c'') * M := by
          rw [hε]; field_simp
        nlinarith
      set g := (y0 - c) * (T j c * P) / M with hg
      have hg0 : 0 < g := by rw [hg]; exact div_pos (mul_pos (by linarith) hτP) hMpos
      have hc0g : c0 ≤ c - g := by
        have := hbound y0 hy0 hcy0 c0 hRc0 hc0c
        have : g ≤ c - c0 := by
          rw [hg, div_le_iff₀ hMpos]
          nlinarith
        linarith
      have hgap : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ c'', R k x c'' → ¬(c - g / 2 ≤ c'' ∧ c'' < c) := by
        intro x hx c'' hc'' ⟨h1, h2⟩
        have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
        rcases lt_or_ge x y0 with hxy | hxy
        · have hle : c'' ≤ c0 := by
            by_contra hlt
            push Not at hlt
            have hm := h.mono k hlt.le
            have e1 := hown0 c''
            have e2 := h.best k x hxI c'' hc'' c0
            have hle' : (y0 - x) * fbWinAsym G T k c'' ≤ (y0 - x) * fbWinAsym G T k c0 := by
              nlinarith
            have heq' : fbWinAsym G T k c'' = fbWinAsym G T k c0 :=
              le_antisymm (le_of_mul_le_mul_left hle' (by linarith)) hm
            rw [heq'] at e2
            have : c'' * fbWinAsym G T k c0 ≤ c0 * fbWinAsym G T k c0 := by nlinarith
            have := le_of_mul_le_mul_right this hW0
            linarith
          linarith
        · have hcx : c < x := lt_of_lt_of_le hcy0 hxy
          have hb := hbound x hx hcx c'' hc'' h2
          have : g ≤ c - c'' := by
            rw [hg, div_le_iff₀ hMpos]
            nlinarith
          linarith
      exact ⟨g / 2, by linarith, (h.dist k).gap (c - g / 2) c (by linarith) hgap⟩
    · push Not at hα'
      exfalso
      rcases le_or_gt c 0 with hc0 | hc0
      · have hG0 : G k c = 0 := (h.dist k).zero_of_ge c fun x hx c' hc' =>
          hα' x hx (by linarith [hx.1]) c' hc'
        have := hGpos k (Finset.mem_erase.2 ⟨hkj, Finset.mem_univ _⟩)
        linarith
      have hc1 : c < 1 := lt_of_lt_of_le hcx0 hx0.2
      have hlow : ∀ c' < c, ∏ l ∈ univ.erase k, G l c' = 0 := by
        intro c' hc'
        by_contra hne'
        have hpos : 0 < ∏ l ∈ univ.erase k, G l c' :=
          lt_of_le_of_ne (Finset.prod_nonneg fun l _ => hG l c') (Ne.symm hne')
        set hh := min (1 - c) ((c - c') * (∏ l ∈ univ.erase k, G l c') / 2) with hhdef
        have hh0 : 0 < hh := lt_min (by linarith) (by have := sub_pos.2 hc'; positivity)
        have hmin := min_le_left (1 - c) ((c - c') * (∏ l ∈ univ.erase k, G l c') / 2)
        set y := c + hh with hy
        have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        obtain ⟨c'', hc''⟩ := h.uses k y hyI
        have hcc'' : c ≤ c'' := hα' y ⟨by linarith, hyI.2⟩ (by linarith) c'' hc''
        have h1 := h.best k y hyI c'' hc'' c'
        have hW1 : fbWinAsym G T k c'' ≤ 1 :=
          (fbWinAsym_le hG hT k c'').trans (Finset.prod_le_one₀
            (fun l _ => add_nonneg (hG l c'') (hT l c'')) fun l _ => (h.dist l).le_one c'')
        have hW0 := fbWinAsym_nonneg hG hT k c''
        have h2 : (y - c'') * fbWinAsym G T k c'' ≤ hh := by
          rcases le_or_gt (y - c'') 0 with hneg | hpos'
          · have := mul_nonpos_of_nonpos_of_nonneg hneg hW0
            linarith
          · have : (y - c'') * fbWinAsym G T k c'' ≤ (y - c'') * 1 :=
              mul_le_mul_of_nonneg_left hW1 hpos'.le
            linarith
        have h3 : (c - c') * ∏ l ∈ univ.erase k, G l c' ≤ (y - c') * fbWinAsym G T k c' := by
          have := fbWinAsym_ge hG hT k c'
          nlinarith
        have h4 : hh ≤ (c - c') * (∏ l ∈ univ.erase k, G l c') / 2 := min_le_right _ _
        have : 0 < (c - c') * ∏ l ∈ univ.erase k, G l c' := mul_pos (by linarith) hpos
        linarith
      obtain ⟨l, hl, hl0⟩ := fb_prod_zero_pigeon _ hG (fun j c c' hcc => (h.dist j).mono hcc)
        hlow
      have hGl : G l c = 0 := (h.dist l).left_cont hl0
      by_cases hlj : l = j
      · subst hlj
        have := (h.dist l).below_ge_lt c c hc0.le hc1.le fun z hz c''' hc''' =>
          lt_of_le_of_lt (fb_asymN_le h l z ⟨hz.1, hz.2.le.trans hc1.le⟩ c''' hc''') hz.2
        rw [hGl] at this
        linarith [Real.rpow_pos_of_pos hc0 α]
      · have := hGpos l (Finset.mem_erase.2 ⟨hlj, Finset.mem_univ _⟩)
        linarith
  -- (3) bidder `j`'s atom types lower their bid into the common gap
  choose g hg0 hgk using hNA2
  obtain ⟨k0, _, hk0⟩ := (univ : Finset (Fin n)).exists_min_image g ⟨j, Finset.mem_univ _⟩
  set δ := g k0 with hδ
  have hδ0 : 0 < δ := hg0 k0
  have hflat : ∀ k ∈ univ.erase j, G k (c - δ) = G k c := by
    intro k hk
    have hkj := (Finset.mem_erase.1 hk).1
    have h1 := (h.dist k).mono (show c - g k ≤ c - δ by linarith [hk0 k (Finset.mem_univ _)])
    have h2 := (h.dist k).mono (show c - δ ≤ c by linarith)
    rw [hgk k hkj] at h1
    linarith
  have hWlow : fbWinAsym G T j c ≤ fbWinAsym G T j (c - δ) := by
    rw [hweq]
    refine le_trans (le_of_eq (Finset.prod_congr rfl fun k hk => (hflat k hk).symm)) ?_
    exact fbWinAsym_ge hG hT j (c - δ)
  have hdev := hown (c - δ)
  have : (x0 - c) * fbWinAsym G T j c < (x0 - (c - δ)) * fbWinAsym G T j c := by nlinarith
  have : (x0 - (c - δ)) * fbWinAsym G T j c ≤ (x0 - (c - δ)) * fbWinAsym G T j (c - δ) :=
    mul_le_mul_of_nonneg_left hWlow (by linarith)
  linarith

/-! ### Each bidder against the product of his rivals' distributions -/

/-- Without atoms bidder `i`'s type `t` maximises `(t − d) ∏_{j ≠ i} G_j(d)`. -/
theorem fb_asymN_best (h : AsymEqN α G T R) (hT0 : ∀ j c, T j c = 0) :
    ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, R i t c → ∀ d,
      (t - d) * ∏ j ∈ univ.erase i, G j d ≤ (t - c) * ∏ j ∈ univ.erase i, G j c := by
  intro i t ht c hc d
  have := h.best i t ht c hc d
  rwa [fbWinAsym_eq i d fun j _ => hT0 j d, fbWinAsym_eq i c fun j _ => hT0 j c] at this

/-- The product of the rivals' distributions is nondecreasing. -/
theorem fb_asymN_Hmono (h : AsymEqN α G T R) (i : Fin n) {c c' : ℝ} (hcc : c ≤ c') :
    ∏ j ∈ univ.erase i, G j c ≤ ∏ j ∈ univ.erase i, G j c' :=
  Finset.prod_le_prod₀ (fun j _ => (h.dist j).nonneg_G c) fun j _ => (h.dist j).mono hcc

/-- Every type in `(0, 1]` beats all rivals with positive probability. -/
theorem fb_asymN_Hpos (h : AsymEqN α G T R) (hT0 : ∀ j c, T j c = 0) :
    ∀ i, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ c, R i t c → 0 < ∏ j ∈ univ.erase i, G j c := by
  intro i t ht c hc
  have := fb_asymN_pos h i t ht c hc
  rwa [fbWinAsym_eq i c fun j _ => hT0 j c] at this

/-- Revealed preference for bidder `i` against `H = ∏_{j ≠ i} G_j`. -/
theorem fb_asymN_mono (h : AsymEqN α G T R) (hT0 : ∀ j c, T j c = 0) (i : Fin n) :
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, x < t → ∀ c c', R i x c → R i t c' →
      ∏ j ∈ univ.erase i, G j c ≤ ∏ j ∈ univ.erase i, G j c' := by
  intro x hx t ht hxt c c' hc hc'
  have h1 := fb_asymN_best h hT0 i t ht c' hc' c
  have h2 := fb_asymN_best h hT0 i x hx c hc c'
  have : (t - x) * ∏ j ∈ univ.erase i, G j c ≤ (t - x) * ∏ j ∈ univ.erase i, G j c' := by
    nlinarith
  exact le_of_mul_le_mul_left this (by linarith)

/-- No flat at a positive level for bidder `i` (it would be an atom). -/
theorem fb_asymN_flat (hα : 0 < α) (h : AsymEqN α G T R) (hT0 : ∀ j c, T j c = 0)
    (i : Fin n) :
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, x < t → ∀ c c', R i x c → R i t c' →
      ∏ j ∈ univ.erase i, G j c = ∏ j ∈ univ.erase i, G j c' →
      0 < ∏ j ∈ univ.erase i, G j c' → False := by
  intro x hx t ht hxt c c' hc hc' hq hpos
  set x' := (2 * x + t) / 3 with hx'
  set t' := (x + 2 * t) / 3 with ht'
  have hz : ∀ z ∈ Icc x' t', ∀ c'', R i z c'' → c'' = c := by
    intro z hz c'' hc''
    have hzI : z ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hz.1, hx.1], by linarith [hz.2, ht.2]⟩
    have hxz : x < z := by linarith [hz.1]
    have hzt : z < t := by linarith [hz.2]
    have hq'' : ∏ j ∈ univ.erase i, G j c'' = ∏ j ∈ univ.erase i, G j c' :=
      le_antisymm (fb_asymN_mono h hT0 i z hzI t ht hzt c'' c' hc'' hc')
        (hq ▸ fb_asymN_mono h hT0 i x hx z hzI hxz c c'' hc hc'')
    have h1 := fb_asymN_best h hT0 i z hzI c'' hc'' c
    have h2 := fb_asymN_best h hT0 i x hx c hc c''
    rw [hq'', ← hq] at h1 h2
    have hRc : 0 < ∏ j ∈ univ.erase i, G j c := by rwa [hq]
    have e1 : c'' * ∏ j ∈ univ.erase i, G j c ≤ c * ∏ j ∈ univ.erase i, G j c := by nlinarith
    have e2 : c * ∏ j ∈ univ.erase i, G j c ≤ c'' * ∏ j ∈ univ.erase i, G j c := by nlinarith
    exact le_antisymm (le_of_mul_le_mul_right e1 hRc) (le_of_mul_le_mul_right e2 hRc)
  have hge := (h.dist i).tie_ge c x' t' (by linarith [hx.1]) (by linarith) (by linarith [ht.2]) hz
  rw [hT0] at hge
  have := Real.rpow_lt_rpow (by linarith [hx.1] : (0 : ℝ) ≤ x') (by linarith : x' < t') hα
  linarith

/-- Strict ordering of bidder `i`'s bids: a lower type bids strictly less. -/
theorem fb_asymN_order (hα : 0 < α) (h : AsymEqN α G T R) (hT0 : ∀ j c, T j c = 0)
    (i : Fin n) :
    ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1, x < t → ∀ c c', R i x c' → R i t c → c' < c := by
  intro t ht x hx hxt c c' hc' hc
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have hlt := lt_of_le_of_ne (fb_asymN_mono h hT0 i x hx t htI hxt c' c hc' hc)
    fun e => fb_asymN_flat hα h hT0 i x hx t htI hxt c' c hc' hc e
      (fb_asymN_Hpos h hT0 i t ht c hc)
  by_contra hge
  exact absurd (fb_asymN_Hmono h i (not_lt.1 hge)) (not_le.2 hlt)

/-- **Own rank**: at every bid `c` of bidder `i`'s type `t ∈ (0, 1]`, `G_i(c) = t^α`. -/
theorem fb_asymN_rank (hα : 0 < α) (h : AsymEqN α G T R) (hT0 : ∀ j c, T j c = 0)
    (i : Fin n) : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ c, R i t c → G i c = t ^ α := by
  intro t ht c hc
  refine (h.dist i).rank c t ⟨ht.1.le, ht.2⟩ fun x hx hxt c' hc' => ?_
  have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
  constructor
  · intro hlt
    by_contra hge
    have hgt : t < x := lt_of_le_of_ne (not_lt.1 hge) (Ne.symm hxt)
    exact lt_asymm hlt (fb_asymN_order hα h hT0 i x hx t ⟨ht.1.le, ht.2⟩ hgt c' c hc hc')
  · intro hlt
    exact fb_asymN_order hα h hT0 i t ht x hxI hlt c c' hc' hc

/-- Every type `t ∈ (0, 1]` bids strictly below his valuation. -/
theorem fb_asymN_lt (h : AsymEqN α G T R) (hT0 : ∀ j c, T j c = 0) :
    ∀ i, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ c, R i t c → c < t := by
  intro i t ht c hc
  rcases eq_or_lt_of_le (fb_asymN_le h i t ht c hc) with e | hlt
  · exfalso
    have hq := fb_asymN_Hpos h hT0 i t ht c hc
    have hcont : Continuous fun d => ∏ j ∈ univ.erase i, G j d :=
      continuous_finsetProd _ fun j _ => (h.dist j).continuous_of_noatom (hT0 j)
    obtain ⟨δ, hδ, hd⟩ := Metric.continuous_iff.1 hcont c ((∏ j ∈ univ.erase i, G j c) / 2)
      (by linarith)
    have hc' := hd (c - δ / 2) (by rw [Real.dist_eq]; rw [abs_of_neg (by linarith)]; linarith)
    rw [Real.dist_eq, abs_lt] at hc'
    have h2 := fb_asymN_best h hT0 i t ⟨ht.1.le, ht.2⟩ c hc (c - δ / 2)
    rw [e, sub_self, zero_mul] at h2
    have : 0 < (t - (t - δ / 2)) * ∏ j ∈ univ.erase i, G j (t - δ / 2) :=
      mul_pos (by linarith) (by rw [← e]; linarith)
    linarith
  · exact hlt

/-! ### The pairwise comparison -/

/-- For `k ≠ i`, the product over bidder `i`'s rivals splits off bidder `k`; the remaining factor
`∏_{j ∉ {i, k}}` is common to bidders `i` and `k`. -/
theorem fb_prod_split {i k : Fin n} (hik : i ≠ k) (f : Fin n → ℝ) :
    ∏ j ∈ univ.erase i, f j = f k * ∏ j ∈ (univ.erase i).erase k, f j :=
  (Finset.mul_prod_erase _ f (Finset.mem_erase.2 ⟨Ne.symm hik, Finset.mem_univ _⟩)).symm

/-- **Comparison of two bidders.** If bidder `i`'s type `x` bids `s`, bidder `k`'s type `y ≤ x`
bids `c' > s`, then `G_i(s) G_k(c') ≤ G_i(c') G_k(s)`: revealed preference of both types, the
common factor `∏_{j ∉ {i, k}} G_j` cancelling. -/
theorem fb_asymN_cmp (h : AsymEqN α G T R) (hT0 : ∀ j c, T j c = 0) {i k : Fin n}
    (hik : i ≠ k) {x y s c' : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (hy : y ∈ Ioc (0 : ℝ) 1)
    (hRx : R i x s) (hRy : R k y c') (hsc : s < c') (hyx : y ≤ x) :
    G i s * G k c' ≤ G i c' * G k s := by
  have hG := fun j => (h.dist j).nonneg_G
  set Q : ℝ → ℝ := fun c => ∏ j ∈ (univ.erase i).erase k, G j c with hQ
  have hHi : ∀ c, ∏ j ∈ univ.erase i, G j c = G k c * Q c := fun c =>
    fb_prod_split hik fun j => G j c
  have hHk : ∀ c, ∏ j ∈ univ.erase k, G j c = G i c * Q c := fun c => by
    rw [fb_prod_split (Ne.symm hik) fun j => G j c, Finset.erase_right_comm]
  have hQ0 : ∀ c, 0 ≤ Q c := fun c => Finset.prod_nonneg fun j _ => hG j c
  have e1 := fb_asymN_best h hT0 i x ⟨hx.1.le, hx.2⟩ s hRx c'
  have e2 := fb_asymN_best h hT0 k y ⟨hy.1.le, hy.2⟩ c' hRy s
  rw [hHi, hHi] at e1
  rw [hHk, hHk] at e2
  have hpos := fb_asymN_Hpos h hT0 i x hx s hRx
  rw [hHi] at hpos
  have hQs : 0 < Q s := by
    rcases eq_or_lt_of_le (hQ0 s) with e | hlt
    · rw [← e, mul_zero] at hpos; exact absurd hpos (lt_irrefl 0)
    · exact hlt
  have hQc' : Q s ≤ Q c' := Finset.prod_le_prod₀ (fun j _ => hG j s)
    fun j _ => (h.dist j).mono hsc.le
  have hyc := fb_asymN_lt h hT0 k y hy c' hRy
  have hxc : c' < x := lt_of_lt_of_le hyc hyx
  -- multiply the two revealed-preference inequalities
  have hprod : ((x - c') * G k c' * Q c') * ((y - s) * G i s * Q s) ≤
      ((x - s) * G k s * Q s) * ((y - c') * G i c' * Q c') := by
    apply mul_le_mul (by linarith) (by linarith)
    · have := hG i s; have := hQ0 s
      have : 0 ≤ y - s := by linarith
      positivity
    · have := hG k s; have := hQ0 s
      have : 0 ≤ x - s := by linarith
      positivity
  have hP : (x - s) * (y - c') ≤ (x - c') * (y - s) := by nlinarith
  have hBD : 0 ≤ G k s * G i c' * (Q s * Q c') := by
    have := hG k s; have := hG i c'; have := hQ0 s; have := hQ0 c'
    positivity
  have hPQ : 0 < (x - c') * (y - s) * (Q s * Q c') :=
    mul_pos (mul_pos (by linarith) (by linarith)) (mul_pos hQs (lt_of_lt_of_le hQs hQc'))
  have : G k c' * G i s * ((x - c') * (y - s) * (Q s * Q c')) ≤
      G k s * G i c' * ((x - c') * (y - s) * (Q s * Q c')) := by
    have e3 : ((x - c') * G k c' * Q c') * ((y - s) * G i s * Q s) =
        G k c' * G i s * ((x - c') * (y - s) * (Q s * Q c')) := by ring
    have e4 : ((x - s) * G k s * Q s) * ((y - c') * G i c' * Q c') =
        G k s * G i c' * (Q s * Q c') * ((x - s) * (y - c')) := by ring
    have e5 : G k s * G i c' * (Q s * Q c') * ((x - s) * (y - c')) ≤
        G k s * G i c' * (Q s * Q c') * ((x - c') * (y - s)) :=
      mul_le_mul_of_nonneg_left hP hBD
    nlinarith
  have := le_of_mul_le_mul_right this hPQ
  linarith

/-- If bidder `k` does not bid in `(s, u)`, then `G_k` is constant on `[s, (s + u)/2]`. -/
theorem fb_asymN_flatk (h : AsymEqN α G T R) (hT0 : ∀ j c, T j c = 0) (k : Fin n) {s u : ℝ}
    (hsu : s < u) (hno : ∀ y ∈ Ioc (0 : ℝ) 1, ∀ c'', R k y c'' → ¬(s < c'' ∧ c'' < u)) :
    G k ((s + u) / 2) = G k s := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) ((h.dist k).mono (by linarith))
  obtain ⟨δ, hδ, hle⟩ := (h.dist k).right_lim s ε hε
  rw [hT0, add_zero] at hle
  set s' := s + min δ ((u - s) / 4) with hs'
  have hm1 := min_le_left δ ((u - s) / 4)
  have hm2 := min_le_right δ ((u - s) / 4)
  have hm0 : 0 < min δ ((u - s) / 4) := lt_min hδ (by linarith)
  have hgap := (h.dist k).gap s' ((s + u) / 2) (by linarith) fun y hy c'' hc'' hmem =>
    hno y hy c'' hc'' ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  rw [← hgap]
  exact ((h.dist k).mono (by linarith : s' ≤ s + δ)).trans hle

/-- **Propagation** (`n` bidders). For two bidders `i ≠ k`, if `G_k(c₀) > 0` and `η ≥ c₀` is a
bid above which both bid with probability one (`G_i(η) = G_k(η) = 1`), then
`G_i(c₀) ≤ G_k(c₀)`. Otherwise the ratio `r = G_i/G_k` exceeds `1` at `c₀`; let `s` be the last
bid in `[c₀, η]` with `r ≥ r(c₀)`, and `t` the type of bidder `i` with `G_i(s) = t^α`, above
bidder `k`'s types bidding just above `s`. If bidder `k` does not bid just above `s`, `G_k` is
flat there. Otherwise, if `t` bids at most `s`, the comparison of `t` with bidder `k`'s bids
just above `s` gives `r(c') ≥ r(s)`; if `t` bids above `s`, `G_i` is flat just above `s` and the
comparison of bidder `i`'s types just below `t` with any bid of bidder `k` just above `s` shows
`G_k(c') ≤ G_k(s)`. Either way some `c' > s` has `r(c') ≥ r(s)`. -/
theorem fb_asymN_prop (hα : 0 < α) (h : AsymEqN α G T R) (hT0 : ∀ j c, T j c = 0)
    {b : ℝ → ℝ} {i k : Fin n} (hb : ∀ t ∈ Icc (0 : ℝ) 1, R i t (b t)) (hik : i ≠ k)
    {c₀ η : ℝ} (hk0 : 0 < G k c₀) (hc₀η : c₀ ≤ η) (hiη : G i η = 1) (hkη : G k η = 1) :
    G i c₀ ≤ G k c₀ := by
  have Di := h.dist i
  have Dk := h.dist k
  by_contra hlt
  push Not at hlt
  have hkpos : ∀ c, c₀ ≤ c → 0 < G k c := fun c hc => lt_of_lt_of_le hk0 (Dk.mono hc)
  set r : ℝ → ℝ := fun c => G i c / G k c with hr
  have hrc : ContinuousOn r (Icc c₀ η) :=
    (Di.continuous_of_noatom (hT0 i)).continuousOn.div
      (Dk.continuous_of_noatom (hT0 k)).continuousOn fun c hc => (hkpos c hc.1).ne'
  have hr0 : 1 < r c₀ := by
    simp only [hr]
    rw [one_lt_div hk0]
    exact hlt
  have hrη : r η = 1 := by simp only [hr]; rw [hiη, hkη, div_one]
  set S := Icc c₀ η ∩ r ⁻¹' Ici (r c₀) with hS
  have hSc : IsClosed S := hrc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSne : S.Nonempty := ⟨c₀, ⟨le_rfl, hc₀η⟩, by change r c₀ ≤ r c₀; exact le_rfl⟩
  have hSbdd : BddAbove S := ⟨η, fun c hc => hc.1.2⟩
  set s := sSup S with hsdef
  have hsS : s ∈ S := hSc.csSup_mem hSne hSbdd
  have hrs : r c₀ ≤ r s := hsS.2
  have hsη : s < η := by
    rcases eq_or_lt_of_le hsS.1.2 with e | e
    · have := hrs; rw [e, hrη] at this; linarith
    · exact e
  have hks := hkpos s hsS.1.1
  have hGs : G k s < G i s := by
    have : 1 < G i s / G k s := lt_of_lt_of_le hr0 hrs
    rwa [one_lt_div hks] at this
  -- it suffices to find `c' ∈ (s, η]` with `G_i(s) G_k(c') ≤ G_i(c') G_k(s)`
  suffices hfind : ∃ c', s < c' ∧ c' ≤ η ∧ G i s * G k c' ≤ G i c' * G k s by
    obtain ⟨c', hsc', hc'η, hineq⟩ := hfind
    have hc'S : c' ∈ S := by
      refine ⟨⟨by linarith [hsS.1.1], hc'η⟩, ?_⟩
      change r c₀ ≤ r c'
      refine hrs.trans ?_
      simp only [hr]
      rw [div_le_div_iff₀ hks (hkpos c' (by linarith [hsS.1.1]))]
      linarith
    have := le_csSup hSbdd hc'S
    linarith
  -- continuity of `G_k` at `s`
  obtain ⟨δ₀, hδ₀, hcont⟩ := Metric.continuous_iff.1 (Dk.continuous_of_noatom (hT0 k)) s
    (G i s - G k s) (by linarith)
  set u₀ := s + min (δ₀ / 2) (η - s) with hu₀
  have hm1 := min_le_left (δ₀ / 2) (η - s)
  have hm2 := min_le_right (δ₀ / 2) (η - s)
  have hm0 : 0 < min (δ₀ / 2) (η - s) := lt_min (by linarith) (by linarith)
  have hsu₀ : s < u₀ := by linarith
  have hu₀η : u₀ ≤ η := by linarith
  have hGk_lt : ∀ c, s < c → c ≤ u₀ → G k c < G i s := by
    intro c hc1 hc2
    have := hcont c (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
    rw [Real.dist_eq, abs_lt] at this
    linarith
  -- the type `t` of bidder `i` at `s`
  set A := {x | x ∈ Ioc (0 : ℝ) 1 ∧ b x < s} with hA
  have hAne : A.Nonempty := by
    by_contra hne
    have hz : G i s = 0 := Di.zero_of_ge s fun x hx c' hc' => by
      by_contra hlt'
      push Not at hlt'
      have hx2 : x / 2 ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have := fb_asymN_order hα h hT0 i x hx (x / 2) ⟨hx2.1.le, hx2.2⟩ (by linarith [hx.1])
        c' (b (x / 2)) (hb _ ⟨hx2.1.le, hx2.2⟩) hc'
      exact hne ⟨x / 2, hx2, by linarith⟩
    linarith
  have hAbdd : BddAbove A := ⟨1, fun x hx => hx.1.2⟩
  set t := sSup A with htdef
  obtain ⟨a₀, ha₀⟩ := hAne
  have ht0 : 0 < t := lt_of_lt_of_le ha₀.1.1 (le_csSup hAbdd ha₀)
  have ht1 : t ≤ 1 := csSup_le ⟨a₀, ha₀⟩ fun x hx => hx.1.2
  have htI : t ∈ Ioc (0 : ℝ) 1 := ⟨ht0, ht1⟩
  have htI' : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht1⟩
  have hF1 : ∀ x ∈ Ioc (0 : ℝ) 1, x < t → ∀ c', R i x c' → c' < s := by
    intro x hx hxt c' hc'
    obtain ⟨a, ha, hxa⟩ := exists_lt_of_lt_csSup ⟨a₀, ha₀⟩ hxt
    have := fb_asymN_order hα h hT0 i a ha.1 x ⟨hx.1.le, hx.2⟩ hxa (b a) c' hc'
      (hb a ⟨ha.1.1.le, ha.1.2⟩)
    linarith [ha.2]
  have hF2 : ∀ x ∈ Ioc (0 : ℝ) 1, t < x → ∀ c', R i x c' → s < c' := by
    intro x hx htx c' hc'
    set x' := (t + x) / 2 with hx'
    have hx'I : x' ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith [hx.2]⟩
    have hx'A : ¬ b x' < s := fun hlt' => by
      have := le_csSup hAbdd ⟨hx'I, hlt'⟩
      linarith
    have := fb_asymN_order hα h hT0 i x hx x' ⟨hx'I.1.le, hx'I.2⟩ (by linarith) c' (b x')
      (hb x' ⟨hx'I.1.le, hx'I.2⟩) hc'
    linarith [not_lt.1 hx'A]
  have hGis : G i s = t ^ α := Di.rank s t htI' fun x hx hxt c' hc' => by
    rcases lt_or_gt_of_ne hxt with hlt' | hgt
    · exact ⟨fun _ => hlt', fun _ => hF1 x hx hlt' c' hc'⟩
    · exact ⟨fun h' => absurd h' (not_lt.2 (hF2 x hx hgt c' hc').le), fun h' => by linarith⟩
  have hGit : G i (b t) = t ^ α := fb_asymN_rank hα h hT0 i t htI (b t) (hb t htI')
  -- bidder `k`'s types bidding just above `s` are below `t`
  have hylt : ∀ y ∈ Ioc (0 : ℝ) 1, ∀ c'', R k y c'' → s < c'' → c'' ≤ u₀ → y < t := by
    intro y hy c'' hc'' h1 h2
    have e := fb_asymN_rank hα h hT0 k y hy c'' hc''
    have := hGk_lt c'' h1 h2
    rw [e, hGis] at this
    by_contra hge
    exact absurd (Real.rpow_le_rpow htI'.1 (not_lt.1 hge) hα.le) (not_le.2 this)
  rcases le_or_gt (b t) s with hbt | hbt
  · -- `t` bids at most `s`
    by_cases hex : ∃ y ∈ Ioc (0 : ℝ) 1, ∃ c'', R k y c'' ∧ s < c'' ∧ c'' < u₀
    · obtain ⟨y, hy, c'', hc'', h1, h2⟩ := hex
      have hyt := hylt y hy c'' hc'' h1 h2.le
      have hc := fb_asymN_cmp h hT0 hik htI hy (hb t htI') hc'' (by linarith) hyt.le
      rw [hGit, ← hGis] at hc
      have hmono := Dk.mono hbt
      refine ⟨c'', h1, by linarith, ?_⟩
      have := Di.nonneg_G c''
      nlinarith
    · push Not at hex
      refine ⟨(s + u₀) / 2, by linarith, by linarith, ?_⟩
      rw [fb_asymN_flatk h hT0 k hsu₀ fun y hy c'' hc'' hm => by
        linarith [hex y hy c'' hc'' hm.1, hm.2]]
      have := Di.mono (show s ≤ (s + u₀) / 2 by linarith)
      nlinarith
  · -- `t` bids above `s`: `G_i` is flat just above `s`
    set u := min u₀ (b t) with hu
    have hsu : s < u := lt_min hsu₀ hbt
    have hu1 := min_le_left u₀ (b t)
    have hu2 := min_le_right u₀ (b t)
    have hGi_flat : ∀ c, s < c → c ≤ u → G i c = t ^ α := by
      intro c hc1 hc2
      refine Di.rank c t htI' fun x hx hxt c' hc' => ?_
      rcases lt_or_gt_of_ne hxt with hlt' | hgt
      · exact ⟨fun _ => hlt', fun _ => by linarith [hF1 x hx hlt' c' hc']⟩
      · have := fb_asymN_order hα h hT0 i x hx t htI' hgt c' (b t) (hb t htI') hc'
        exact ⟨fun h' => by linarith, fun h' => by linarith⟩
    by_cases hex : ∃ y ∈ Ioc (0 : ℝ) 1, ∃ c'', R k y c'' ∧ s < c'' ∧ c'' < u
    · obtain ⟨y, hy, c'', hc'', h1, h2⟩ := hex
      have hyt := hylt y hy c'' hc'' h1 (by linarith)
      -- `G_k(c'') ≤ G_k(s)`, from bidder `i`'s types just below `t`
      have hle : G k c'' ≤ G k s := by
        by_contra hgt
        push Not at hgt
        have hGc0 : 0 < G k c'' := lt_of_lt_of_le hks hgt.le
        have hlim : Tendsto (fun x : ℝ => x ^ α * G k c'') (𝓝[<] t) (𝓝 (t ^ α * G k c'')) :=
          (((Real.continuousAt_rpow_const t α (Or.inl ht0.ne')).tendsto).mul_const _).mono_left
            nhdsWithin_le_nhds
        have hev1 : ∀ᶠ x in 𝓝[<] t, t ^ α * G k s < x ^ α * G k c'' :=
          hlim.eventually_const_lt (by
            have := Real.rpow_pos_of_pos ht0 α
            nlinarith)
        have hev2 : ∀ᶠ x in 𝓝[<] t, x ∈ Ioo y t := Ioo_mem_nhdsLT hyt
        obtain ⟨x, hx1, hx2⟩ := (hev1.and hev2).exists
        have hxI : x ∈ Ioc (0 : ℝ) 1 := ⟨lt_trans hy.1 hx2.1, hx2.2.le.trans ht1⟩
        have hbx := hF1 x hxI hx2.2 (b x) (hb x ⟨hxI.1.le, hxI.2⟩)
        have hc := fb_asymN_cmp h hT0 hik hxI hy (hb x ⟨hxI.1.le, hxI.2⟩) hc''
          (by linarith) hx2.1.le
        rw [fb_asymN_rank hα h hT0 i x hxI (b x) (hb x ⟨hxI.1.le, hxI.2⟩),
          hGi_flat c'' h1 h2.le] at hc
        have hmono := Dk.mono hbx.le
        have := Real.rpow_pos_of_pos ht0 α
        nlinarith
      refine ⟨c'', h1, by linarith, ?_⟩
      rw [hGi_flat c'' h1 h2.le, ← hGis]
      have := Di.nonneg_G s
      nlinarith
    · push Not at hex
      refine ⟨(s + u) / 2, by linarith, by linarith, ?_⟩
      rw [fb_asymN_flatk h hT0 k hsu fun y hy c'' hc'' hm => by
        linarith [hex y hy c'' hc'' hm.1, hm.2]]
      have := Di.mono (show s ≤ (s + u) / 2 by linarith)
      nlinarith

/-- Above his top bid every bidder bids below with probability one. -/
theorem fb_asymN_top (hα : 0 < α) (h : AsymEqN α G T R) (hT0 : ∀ j c, T j c = 0) {b : ℝ → ℝ}
    {i : Fin n} (hb : ∀ t ∈ Icc (0 : ℝ) 1, R i t (b t)) {c : ℝ} (hc : b 1 ≤ c) : G i c = 1 := by
  have h1 : G i (b 1) = 1 := by
    rw [fb_asymN_rank hα h hT0 i 1 ⟨one_pos, le_rfl⟩ (b 1) (hb 1 ⟨zero_le_one, le_rfl⟩),
      Real.one_rpow]
  have := (h.dist i).le_one c
  rw [hT0, add_zero] at this
  exact le_antisymm this (h1 ▸ (h.dist i).mono hc)

/-- If bidder `k` bids below `c` with probability zero, so does every other bidder `i`: a type
of `i` bidding below `c` would win with probability zero. -/
theorem fb_asymN_zero (h : AsymEqN α G T R) (hT0 : ∀ j c, T j c = 0) {i k : Fin n}
    (hik : i ≠ k) {c : ℝ} (hk : G k c = 0) : G i c = 0 := by
  by_contra hne
  have hpos : 0 < G i c := lt_of_le_of_ne ((h.dist i).nonneg_G c) (Ne.symm hne)
  have hex : ¬ ∀ x ∈ Ioc (0 : ℝ) 1, ∀ c', R i x c' → c ≤ c' := fun hall => by
    rw [(h.dist i).zero_of_ge c hall] at hpos
    exact lt_irrefl 0 hpos
  push Not at hex
  obtain ⟨x, hx, c', hc', hlt⟩ := hex
  have := fb_prod_pos_factor (fun j _ => (h.dist j).nonneg_G c') (fb_asymN_Hpos h hT0 i x hx c' hc')
    k (Finset.mem_erase.2 ⟨Ne.symm hik, Finset.mem_univ _⟩)
  have := (h.dist k).mono hlt.le
  linarith

/-- **All bid distributions coincide** (`n` bidders): `G_i = G_k` for all bidders. -/
theorem fb_asymN_equal (hα : 0 < α) (h : AsymEqN α G T R) (hT0 : ∀ j c, T j c = 0)
    {b : Fin n → ℝ → ℝ} (hb : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, R l t (b l t)) (i k : Fin n) :
    G i = G k := by
  by_cases hik : i = k
  · rw [hik]
  funext c
  set η := max (b i 1) (b k 1) with hη
  have hiη : ∀ c', η ≤ c' → G i c' = 1 := fun c' hc' =>
    fb_asymN_top hα h hT0 (hb i) ((le_max_left _ _).trans hc')
  have hkη : ∀ c', η ≤ c' → G k c' = 1 := fun c' hc' =>
    fb_asymN_top hα h hT0 (hb k) ((le_max_right _ _).trans hc')
  rcases le_or_gt η c with hc | hc
  · rw [hiη c hc, hkη c hc]
  rcases eq_or_lt_of_le ((h.dist k).nonneg_G c) with hk0 | hkpos
  · rw [← hk0, fb_asymN_zero h hT0 hik hk0.symm]
  rcases eq_or_lt_of_le ((h.dist i).nonneg_G c) with hi0 | hipos
  · rw [← hi0, fb_asymN_zero h hT0 (Ne.symm hik) hi0.symm]
  exact le_antisymm
    (fb_asymN_prop hα h hT0 (hb i) hik hkpos hc.le (hiη η le_rfl) (hkη η le_rfl))
    (fb_asymN_prop hα h hT0 (hb k) (Ne.symm hik) hipos hc.le (hkη η le_rfl) (hiη η le_rfl))

/-- **Uniqueness core, asymmetric `n`-bidder auction** (no regularity assumed). In every
equilibrium of the `n`-bidder auction (`n ≥ 2`) with `F(t) = t^α` and random tie-breaking
(`AsymEqN`, possibly different and mixed strategies), every type `t ∈ (0, 1]` of every bidder
bids only `(n − 1)αt/((n − 1)α + 1)`, and type `0` only bids `≤ 0`. No atoms
(`fb_asymN_noatom`, using positivity `fb_asymN_pos`), the pairwise comparison
(`fb_asymN_prop`) makes all bid distributions equal (`fb_asymN_equal`); each bidder then faces
`G^{n−1}` with `G` his own distribution, and the symmetric argument `fb_unique_core_rel`
applies. -/
theorem fb_asymN_core (hα : 0 < α) (hn : 2 ≤ n) (h : AsymEqN α G T R) (i : Fin n) :
    (∀ t ∈ Ioc (0 : ℝ) 1, ∀ c, R i t c → c = fbBidN α n * t) ∧ (∀ c, R i 0 c → c ≤ 0) := by
  have hT0 := fb_asymN_noatom h
  have hsel : ∀ l t, ∃ c, t ∈ Icc (0 : ℝ) 1 → R l t c := fun l t => by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · obtain ⟨c, hc⟩ := h.uses l t ht
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h' => absurd h' ht⟩
  choose b hb using hsel
  have hEq := fb_asymN_equal hα h hT0 (b := b) (fun l t ht => hb l t ht)
  have hcard : (univ.erase i).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hH : ∀ d, ∏ j ∈ univ.erase i, G j d = G i d ^ (n - 1) := fun d => by
    rw [Finset.prod_congr rfl fun j _ => congrFun (hEq j i) d, Finset.prod_const, hcard]
  exact fb_unique_core_rel hα (m := n - 1) (by omega) (h.dist i) (h.uses i)
    fun t ht c hc d => by
      have e : ∀ x, fbWinN (n - 1) (G i x) (T i x) = G i x ^ (n - 1) := fun x => by
        rw [hT0, fbWinN_zero]
      have := fb_asymN_best h hT0 i t ht c hc d
      rw [e, e]
      rwa [hH, hH] at this

/-! ### Exercise 11.10: asymmetric equilibria with `n` bidders -/

/-- **Exercise 11.10** (`n` bidders, possibly different strategies). The expected payoff of
bidder `i` of valuation `t` bidding `d` when bidder `j` uses the bid function `b j`, valuations
i.i.d. `F(t) = t^α`, ties broken uniformly at random (`fbWinAsym`). -/
noncomputable def fbPayAsym {n : ℕ} (α : ℝ) (b : Fin n → ℝ → ℝ) (i : Fin n) (t d : ℝ) : ℝ :=
  (t - d) * fbWinAsym (fun j => fbBelow α (b j)) (fun j => fbTie α (b j)) i d

/-- The mixed-strategy version of `fbPayAsym`: bidder `j` uses the Markov kernel `κ j`. -/
noncomputable def fbPayAsymK {n : ℕ} (α : ℝ) (κ : Fin n → Kernel ℝ ℝ) (i : Fin n) (t d : ℝ) :
    ℝ :=
  (t - d) * fbWinAsym (fun j => fbBelowK α (κ j)) (fun j => fbTieK α (κ j)) i d

/-- **Definition.** A (possibly asymmetric) pure-strategy Bayesian equilibrium of an `n`-player
game with a continuum of types: player `i` uses `b i`, and every type `t ∈ T` of every player
maximises `U b i t` at his own action. -/
def IsTAsymBayesEq {n : ℕ} (U : (Fin n → ℝ → ℝ) → Fin n → ℝ → ℝ → ℝ) (T : Set ℝ)
    (b : Fin n → ℝ → ℝ) : Prop :=
  ∀ i, ∀ t ∈ T, ∀ d, U b i t d ≤ U b i t (b i t)

/-- **Definition.** A (possibly asymmetric) mixed-strategy Bayesian equilibrium: player `i`
uses the kernel `κ i`, and for every type `t ∈ T` almost every action of `κ i t` maximises
`U κ i t`. -/
def IsTAsymMixedEq {n : ℕ} (U : (Fin n → Kernel ℝ ℝ) → Fin n → ℝ → ℝ → ℝ) (T : Set ℝ)
    (κ : Fin n → Kernel ℝ ℝ) : Prop :=
  ∀ i, ∀ t ∈ T, ∀ᵐ c ∂(κ i t), ∀ d, U κ i t d ≤ U κ i t c

/-- With identical rivals, `fbWinAsym` is the symmetric winning probability `fbWinN`: grouping
the tied sets by size, `∑_k C(n − 1, k) L^{n−1−k} T^k/(k + 1)`. -/
theorem fbWinAsym_const {G T : Fin n → ℝ → ℝ} {G₀ T₀ : ℝ → ℝ} (hG : ∀ j, G j = G₀)
    (hT : ∀ j, T j = T₀) (i : Fin n) (c : ℝ) :
    fbWinAsym G T i c = fbWinN (n - 1) (G₀ c) (T₀ c) := by
  have hcard : (univ.erase i).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  unfold fbWinAsym fbWinN
  have e : ∀ S ∈ (univ.erase i).powerset,
      (∏ j ∈ S, T j c) * (∏ j ∈ univ.erase i \ S, G j c) / (S.card + 1) =
        (fun k : ℕ => T₀ c ^ k * G₀ c ^ (n - 1 - k) / (k + 1)) S.card := by
    intro S hS
    simp only [hG, hT, Finset.prod_const]
    rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.1 hS), hcard]
  rw [Finset.sum_congr rfl e, Finset.sum_powerset_apply_card
    (fun k : ℕ => T₀ c ^ k * G₀ c ^ (n - 1 - k) / (k + 1)) (x := univ.erase i), hcard]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [nsmul_eq_mul]
  ring

/-- With identical strategies the asymmetric payoff is the symmetric random-tie payoff
`fbPayNR`. -/
theorem fbPayAsym_const (α : ℝ) {b : Fin n → ℝ → ℝ} {b₀ : ℝ → ℝ} (hb : ∀ j, b j = b₀)
    (i : Fin n) (t d : ℝ) : fbPayAsym α b i t d = fbPayNR α n b₀ t d := by
  unfold fbPayAsym fbPayNR
  rw [fbWinAsym_const (G₀ := fbBelow α b₀) (T₀ := fbTie α b₀) (fun j => by rw [hb j])
    (fun j => by rw [hb j]) i d]

/-- **Exercise 11.10** (Tirole, p. 435), `n` bidders, asymmetric equilibria. With `n ≥ 2`
bidders, `F(t) = t^α` and random tie-breaking, every (possibly asymmetric) pure-strategy
Bayesian equilibrium `b` with measurable bid functions (no monotonicity, continuity or
differentiability assumed) is symmetric and linear: `b i t = (n − 1)αt/((n − 1)α + 1)` for every
bidder `i` and every type `t ∈ (0, 1]`, and `b i 0 ≤ 0`. -/
theorem exercise_11_10_asym {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 2 ≤ n) {b : Fin n → ℝ → ℝ}
    (hb : ∀ i, Measurable (b i)) (heq : IsTAsymBayesEq (fbPayAsym α) (Icc 0 1) b) :
    ∀ i, (∀ t ∈ Ioc (0 : ℝ) 1, b i t = fbBidN α n * t) ∧ b i 0 ≤ 0 := by
  have h : AsymEqN α (fun j => fbBelow α (b j)) (fun j => fbTie α (b j))
      (fun j x c => b j x = c) :=
    ⟨fun j => bidDist_pure hα (hb j), fun j t _ => ⟨b j t, rfl⟩, fun j t ht c hc d => by
      subst hc
      exact heq j t ht d⟩
  intro i
  obtain ⟨h1, h0⟩ := fb_asymN_core hα hn h i
  exact ⟨fun t ht => h1 t ht _ rfl, h0 _ rfl⟩

/-- **Exercise 11.10**, `n` bidders: the asymmetric hypotheses are met; every bidder using the
linear bid is an equilibrium in the sense of `IsTAsymBayesEq`. -/
theorem exercise_11_10_asym_instance {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 2 ≤ n) :
    IsTAsymBayesEq (fbPayAsym α) (Icc 0 1) (fun (_ : Fin n) t => fbBidN α n * t) := by
  intro i t ht d
  rw [fbPayAsym_const α (fun _ => rfl), fbPayAsym_const α (fun _ => rfl)]
  exact exercise_11_10_random_ties hα hn t ht d

/-- **Exercise 11.10** (Tirole, p. 435), `n` bidders, asymmetric mixed strategies. In every
(possibly asymmetric) mixed-strategy Bayesian equilibrium `κ` of the `n`-bidder auction with
`F(t) = t^α` and random tie-breaking, every bidder's type `t ∈ (0, 1]` bids the linear bid
`(n − 1)αt/((n − 1)α + 1)` with probability one, and type `0` bids `≤ 0` almost surely. -/
theorem exercise_11_10_mixed_asym {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 2 ≤ n)
    (κ : Fin n → Kernel ℝ ℝ) [hκ : ∀ i, IsMarkovKernel (κ i)]
    (heq : IsTAsymMixedEq (fbPayAsymK α) (Icc 0 1) κ) :
    ∀ i, (∀ t ∈ Ioc (0 : ℝ) 1, κ i t = Measure.dirac (fbBidN α n * t)) ∧
      ∀ᵐ c ∂(κ i 0), c ≤ 0 := by
  set R : Fin n → BidRel := fun j x c => ∀ d, fbPayAsymK α κ j x d ≤ fbPayAsymK α κ j x c
  have h : AsymEqN α (fun j => fbBelowK α (κ j)) (fun j => fbTieK α (κ j)) R :=
    ⟨fun j => bidDist_kernel hα (κ j) fun x hx => heq j x ⟨hx.1.le, hx.2⟩,
      fun j t ht => (heq j t ht).exists, fun j t _ c hc d => hc d⟩
  intro i
  obtain ⟨h1, h0⟩ := fb_asymN_core hα hn h i
  exact ⟨fun t ht => fb_eq_dirac ((heq i t ⟨ht.1.le, ht.2⟩).mono fun c hc => h1 t ht c hc),
    (heq i 0 ⟨le_rfl, zero_le_one⟩).mono fun c hc => h0 c hc⟩

end TIO.GameTheoryManual

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Perfect Bayesian equilibrium: definition, Games 5 and 6, the reputation game

Tirole, §11.5 introduction and §11.5.1 (pp. 436-440), Figures 11.10-11.11, equations
(11.1)-(11.4) and footnotes 20-23. Exercise 11.12 and §11.5.2 are in `PerfectBayesianTwo`.

* **Tirole's PBE conditions** on an MWG extensive form: `tStratOpt G μ` is `a*(μ)` (behaviour
  profiles sequentially rational given `μ`), `tBayesBeliefs G F` is `μ^Bay(a)` (belief systems
  given by Bayes' rule whenever possible); a PBE (`IsTPBE`) satisfies (11.1) and (11.2)
  (`eq_11_1`, `eq_11_2`), the fixed-point condition (P)+(B) (`claim_11_5_fixedPoint`). The
  Remark's "very weak" PBE is exactly MWG's weak PBE, Definition 9.C.3 (`isTPBE_iff_isWeakPBE`);
  every sequential equilibrium (Kreps-Wilson, MWG Definition 9.C.4) is one
  (`remark_11_5_sequential`), and its strategies are subgame perfect (MWG Proposition 9.C.2,
  `remark_11_5_spne`).
* **Game 5** (Figure 11.10) is built as an MWG extensive form with three players
  (`game5Tree`). Bayes' rule examples of the parable (`claim_11_5_a`), the Kreps-Wilson
  consistency computation of footnote 21 (`footnote_11_21`, printed value corrected,
  `footnote_11_21_printed_false`), player 3's dominant strategy (`claim_11_5_b`) and the unique
  PBE `(M₁, L₂, L₃)` with `μ₂ = 1`, `μ₃` arbitrary (`claim_11_5_c_game5`).
* **Game 6** (Figure 11.11) is MWG's two-entry-strategy entry game `entryTwo` with Tirole's
  payoffs (`game6`); its unique PBE is `(M₁, L₂)` with `μ₂ = 1` (`claim_11_5_c`).
* **The two-period reputation game** (§11.5.1, `RepParams`, `IsRepPBE`): a separating PBE exists
  iff (11.3) (`eq_11_3`); a pooling PBE requires (11.4) (`eq_11_4`) and exists iff (11.4) and
  (11.3) fails weakly (`eq_11_4_iff`, `claim_11_5_d`); with equality in (11.4) there is a
  continuum of pooling equilibria (`claim_11_5_e`); when (11.3) and (11.4) both fail the hybrid
  equilibrium is the unique PBE (`claim_11_5_f`, `claim_11_5_f_exists`); the beliefs of the
  taxonomy (`repPBE_separating_beliefs`, `repPBE_pooling_beliefs`, `repPBE_hybrid_beliefs`).
Departures (see the corrections file): footnote 21's printed `μ₃ = 1/3` is not the Bayes value
`2/3`; the reputation game is modelled directly (types, period-1 action, period-2 exit) with
the crazy type committed to preying; "if (11.3) is violated" in the pooling claim is weakened
to `δ(M₁ − D₁) ≥ D₁ − P₁`; Kreps-Wilson's genericity theorem (footnote 22) is not formalised.
-/

namespace TIO.GameTheoryManual

open MWG.NoncooperativeGames MWG.NoncooperativeGames.ExtensiveForm MWG.DynamicGames

/-! ### Tirole's definition (11.1)-(11.2) on an MWG extensive form -/

variable {I A H : Type*} [DecidableEq A] [Fintype A] [DecidableEq I] [DecidableEq H]

/-- **(11.1)'s `a*(μ)`** (Tirole, p. 437). The game theorist's answer: the behaviour profiles
that are optimal (sequentially rational) at every information set given the beliefs `μ`. -/
def tStratOpt (G : ExtensiveForm I A H) (μ : List A → ℝ) : Set (I → H → A → ℝ) :=
  {F | IsBehaviorProfile G F ∧ SeqRational G F μ}

/-- **(11.2)'s `μ^Bay(a)`** (Tirole, p. 437). The statistician's answer: the systems of beliefs
compatible with the profile `F` by Bayes' rule (on every information set reached with
positive probability). -/
def tBayesBeliefs (G : ExtensiveForm I A H) (F : I → H → A → ℝ) : Set (List A → ℝ) :=
  {μ | IsBeliefSystem G μ ∧ BayesConsistent G F μ}

/-- **Perfect Bayesian equilibrium** (Tirole, p. 438, (11.1)-(11.2)): strategies optimal given
the beliefs, `a ∈ a*(μ)`, and beliefs obtained by Bayes' rule from the strategies,
`μ ∈ μ^Bay(a)`. -/
def IsTPBE (G : ExtensiveForm I A H) (F : I → H → A → ℝ) (μ : List A → ℝ) : Prop :=
  F ∈ tStratOpt G μ ∧ μ ∈ tBayesBeliefs G F

/-- **Equation (11.1)** (Tirole, p. 438). In a PBE `(a, μ)` the strategies are optimal given
beliefs that are Bayes-compatible with them: `a ∈ a*(μ^Bay(a))`. -/
theorem eq_11_1 {G : ExtensiveForm I A H} {F : I → H → A → ℝ} {μ : List A → ℝ}
    (h : IsTPBE G F μ) : ∃ ν ∈ tBayesBeliefs G F, F ∈ tStratOpt G ν :=
  ⟨μ, h.2, h.1⟩

/-- **Equation (11.2)** (Tirole, p. 438). In a PBE `(a, μ)` the beliefs are Bayes-compatible
with strategies optimal given them: `μ ∈ μ^Bay(a*(μ))`. -/
theorem eq_11_2 {G : ExtensiveForm I A H} {F : I → H → A → ℝ} {μ : List A → ℝ}
    (h : IsTPBE G F μ) : ∃ F' ∈ tStratOpt G μ, μ ∈ tBayesBeliefs G F' :=
  ⟨F, h.1, h.2⟩

/-- **Fixed point** (Tirole, p. 438: "(P) strategies are optimal given beliefs; (B) beliefs are
obtained from strategies and observed actions using Bayes' rule"). `(a, μ)` is a PBE iff it is a
fixed point of the correspondence `(a, μ) ↦ a*(μ) × μ^Bay(a)`. -/
theorem claim_11_5_fixedPoint (G : ExtensiveForm I A H) (F : I → H → A → ℝ)
    (μ : List A → ℝ) :
    IsTPBE G F μ ↔ (F, μ) ∈ {p : (I → H → A → ℝ) × (List A → ℝ) |
      p.1 ∈ tStratOpt G μ ∧ p.2 ∈ tBayesBeliefs G F} :=
  Iff.rfl

/-- **Remark** (Tirole, p. 438): the "very weak" PBE, in which beliefs on information sets
reached with positive probability follow Bayes' rule, is MWG's weak perfect Bayesian
equilibrium (Definition 9.C.3). -/
theorem isTPBE_iff_isWeakPBE (G : ExtensiveForm I A H) (F : I → H → A → ℝ)
    (μ : List A → ℝ) : IsTPBE G F μ ↔ IsWeakPBE G F μ := by
  unfold IsTPBE tStratOpt tBayesBeliefs IsWeakPBE
  exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨a, c, b, d⟩, fun ⟨a, c, b, d⟩ => ⟨⟨a, b⟩, c, d⟩⟩

/-- **Remark and p. 438** (Kreps and Wilson's sequential equilibrium, MWG Definition 9.C.4,
adds consistency off the equilibrium path): every sequential equilibrium is a PBE. -/
theorem remark_11_5_sequential {G : ExtensiveForm I A H} {F : I → H → A → ℝ}
    {μ : List A → ℝ} (h : IsSequentialEq G F μ) : IsTPBE G F μ :=
  (isTPBE_iff_isWeakPBE G F μ).2 (isWeakPBE_of_isSequentialEq G h)

/-- **p. 436** (PBE combines subgame perfection and Bayesian updating): with perfect recall the
strategies of a sequential equilibrium are subgame perfect (MWG Proposition 9.C.2). -/
theorem remark_11_5_spne {G : ExtensiveForm I A H} (hPR : G.PerfectRecall)
    {F : I → H → A → ℝ} {μ : List A → ℝ} (h : IsSequentialEq G F μ) : IsSPNE G F :=
  proposition_9_C_2 G hPR h

/-! ### Game 6 (Figure 11.11)

Game 6 is MWG's entry game with two entry strategies `entryTwo` (Figures 9.C.1, 9.C.3): player 1
(`0`) chooses `L₁ = 0` (ending the game), `M₁ = 1` or `R₁ = 2`; player 2 (`1`) observes only
that `L₁` was not chosen (information set `1 = {n₂, n₃} = {[1], [2]}`) and chooses
`L₂ = 0` or `R₂ = 1`. -/

/-- **Figure 11.11** (Tirole, p. 438). Game 6: `L₁ ↦ (2, 0)`, `(M₁, L₂) ↦ (3, 2)`,
`(M₁, R₂) ↦ (0, 1)`, `(R₁, L₂) ↦ (0, 1)`, `(R₁, R₂) ↦ (1, 0)`. -/
abbrev game6 : ExtensiveForm (Fin 2) (Fin 3) (Fin 2) :=
  entryTwo ![2, 0] ![![![3, 2], ![0, 1]], ![![0, 1], ![1, 0]]]

/-- **Figure 11.11** (Tirole, p. 438). The payoffs of Game 6 at its five terminal nodes. -/
theorem figure_11_11 :
    game6.payoff 0 [0] = 2 ∧ game6.payoff 1 [0] = 0 ∧
    game6.payoff 0 [0, 1] = 3 ∧ game6.payoff 1 [0, 1] = 2 ∧
    game6.payoff 0 [1, 1] = 0 ∧ game6.payoff 1 [1, 1] = 1 ∧
    game6.payoff 0 [0, 2] = 0 ∧ game6.payoff 1 [0, 2] = 1 ∧
    game6.payoff 0 [1, 2] = 1 ∧ game6.payoff 1 [1, 2] = 0 := by
  simp [game6, entryTwo, entryTwoPay]

/-- **Claim** (Tirole, p. 438). In Game 6 player 2 has a dominant strategy `L₂`: it is strictly
better at both nodes of his information set (`2 > 1` at `n₂`, `1 > 0` at `n₃`). -/
theorem claim_11_5_c_dominant :
    game6.payoff 1 [1, 1] < game6.payoff 1 [0, 1] ∧
      game6.payoff 1 [1, 2] < game6.payoff 1 [0, 2] := by
  simp [game6, entryTwo, entryTwoPay]

/-- **Claim** (Tirole, p. 438). The unique PBE of Game 6 is `(M₁, L₂)` with belief `μ₂ = 1` on
`n₂`: it is a PBE, and in every PBE (pure or mixed) player 1 plays `M₁` and player 2 plays `L₂`
for sure, with `μ₂ = 1`. (Through `isTPBE_iff_isWeakPBE` this is a statement about MWG's weak
PBE of `entryTwo`.) -/
theorem claim_11_5_c :
    IsTPBE game6 (pureMoves ![1, 0]) leftBelief ∧
    ∀ F μ, IsTPBE game6 F μ → F 0 0 1 = 1 ∧ F 0 0 0 = 0 ∧ F 0 0 2 = 0 ∧ F 1 1 0 = 1 ∧
      F 1 1 1 = 0 ∧ μ [1] = 1 ∧ μ [2] = 0 := by
  constructor
  · rw [isTPBE_iff_isWeakPBE]
    have hb : IsBehaviorProfile game6 (pureMoves (I := Fin 2) ![1, 0]) :=
      isBehaviorProfile_pureMoves fun k => by
        fin_cases k <;> simp [game6, entryTwo]
    refine entryTwo_weakPBE_of _ _ hb (by simp [leftBelief]) (by simp [leftBelief])
      (by simp [leftBelief]) (by simp [leftBelief]) ?_ ?_ ?_ ?_
    · simp [pureMoves, dirac, leftBelief]
    · simp [pureMoves, dirac, leftBelief]
    · intro v hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl <;> norm_num [pureMoves, dirac]
    · intro _
      simp [pureMoves, dirac, leftBelief]
  · intro F μ h
    rw [isTPBE_iff_isWeakPBE] at h
    obtain ⟨hp, hs, hq, hqs, hμs, hμ1, hμ2, hIf, _, hE, hB⟩ := entryTwo_weakPBE_facts _ _ h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hIf hE
    have hq1 : F 1 1 1 = 0 := by nlinarith [hq 0, hq 1]
    have hq0 : F 1 1 0 = 1 := by linarith
    have hM := hE _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    rw [hq0, hq1] at hM
    norm_num at hM
    have hp1 : F 0 0 1 = 1 := by nlinarith [hp 0, hp 1, hp 2]
    have hp0 : F 0 0 0 = 0 := by nlinarith [hp 0, hp 1, hp 2]
    have hp2 : F 0 0 2 = 0 := by nlinarith [hp 0, hp 1, hp 2]
    obtain ⟨hb1, hb2⟩ := hB (by rw [hp1, hp2]; norm_num)
    rw [hp1, hp2] at hb1 hb2
    norm_num at hb1 hb2
    exact ⟨hp1, hp0, hp2, hq0, hq1, hb1, hb2⟩

/-! ### Game 5 (Figure 11.10)

Players `Fin 3` (`0`, `1`, `2` are Tirole's players 1, 2, 3), actions `Fin 3`. Player 1
chooses `L₁ = 0`, `M₁ = 1`, `R₁ = 2` at the root (information set `0`); player 2 chooses
`L₂ = 0` or `R₂ = 1` at `{n₂, n₃} = {[1], [2]}` (information set `1`); player 3 chooses
`L₃ = 0` or `R₃ = 1` at `{n₄, n₅} = {[1, 1], [0, 2]}` (information set `2`), where
`n₄ = (M₁, R₂)` and `n₅ = (R₁, L₂)`. Histories list the latest move first. -/

/-- The terminal payoffs of Game 5, `(u₁, u₂, u₃)`. -/
def g5Pay (i : Fin 3) (z : List (Fin 3)) : ℝ :=
  if z = [0] then ![2, 0, 0] i else if z = [0, 1] then ![3, 2, 0] i
  else if z = [1, 2] then ![1, 0, 0] i else if z = [0, 1, 1] then ![0, 1, 3] i
  else if z = [1, 1, 1] then ![1, 4, 0] i else if z = [0, 0, 2] then ![0, 1, 1] i
  else if z = [1, 0, 2] then ![0, 1, 0] i else 0

/-- The information set of a node of Game 5. -/
def g5Info (x : List (Fin 3)) : Fin 3 :=
  if x = [1] ∨ x = [2] then 1 else if x = [1, 1] ∨ x = [0, 2] then 2 else 0

/-- **Figure 11.10** (Tirole, p. 437). Game 5 as an MWG extensive form. -/
def game5Tree : ExtensiveForm (Fin 3) (Fin 3) (Fin 3) where
  nodes := {[], [0], [1], [2], [0, 1], [1, 1], [0, 2], [1, 2], [0, 1, 1], [1, 1, 1],
    [0, 0, 2], [1, 0, 2]}
  nil_mem := by decide
  tail_mem := by decide
  info := g5Info
  avail k := if k = 0 then Finset.univ else {0, 1}
  avail_spec := by decide
  info_surj := by decide
  player k := some k
  natureProb _ _ := 0
  nature_nonneg := fun _ hk => absurd hk (by simp)
  nature_zero := fun _ hk => absurd hk (by simp)
  nature_sum := fun _ hk => absurd hk (by simp)
  payoff := g5Pay

/-- **Figure 11.10** (Tirole, p. 437). The payoffs of Game 5; e.g. `(M₁, L₂, R₃)`
(the terminal node after `(M₁, L₂)`) gives `3, 2, 0`. -/
theorem figure_11_10 :
    (∀ i, game5Tree.payoff i [0] = ![2, 0, 0] i) ∧
    (∀ i, game5Tree.payoff i [0, 1] = ![3, 2, 0] i) ∧
    (∀ i, game5Tree.payoff i [1, 2] = ![1, 0, 0] i) ∧
    (∀ i, game5Tree.payoff i [0, 1, 1] = ![0, 1, 3] i) ∧
    (∀ i, game5Tree.payoff i [1, 1, 1] = ![1, 4, 0] i) ∧
    (∀ i, game5Tree.payoff i [0, 0, 2] = ![0, 1, 1] i) ∧
    (∀ i, game5Tree.payoff i [1, 0, 2] = ![0, 1, 0] i) := by
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_,
    fun _ => ?_⟩ <;> simp [game5Tree, g5Pay]

theorem game5_assemble (F : Fin 3 → Fin 3 → Fin 3 → ℝ) (k : Fin 3) :
    game5Tree.assemble F k = F k k := game5Tree.assemble_of_some F rfl

theorem game5_infoSet : game5Tree.infoSet 0 = {[]} ∧ game5Tree.infoSet 1 = {[1], [2]} ∧
    game5Tree.infoSet 2 = {[1, 1], [0, 2]} := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- Continuation payoffs in Game 5. -/
theorem game5_cont (f : Fin 3 → Fin 3 → ℝ) (i : Fin 3) :
    cont game5Tree f [1, 1] i = f 2 0 * ![0, 1, 3] i + f 2 1 * ![1, 4, 0] i ∧
    cont game5Tree f [0, 2] i = f 2 0 * ![0, 1, 1] i + f 2 1 * ![0, 1, 0] i ∧
    cont game5Tree f [1] i =
      f 1 0 * ![3, 2, 0] i + f 1 1 * (f 2 0 * ![0, 1, 3] i + f 2 1 * ![1, 4, 0] i) ∧
    cont game5Tree f [2] i =
      f 1 0 * (f 2 0 * ![0, 1, 1] i + f 2 1 * ![0, 1, 0] i) + f 1 1 * ![1, 0, 0] i ∧
    cont game5Tree f [] i = f 0 0 * ![2, 0, 0] i +
      f 0 1 * (f 1 0 * ![3, 2, 0] i + f 1 1 * (f 2 0 * ![0, 1, 3] i + f 2 1 * ![1, 4, 0] i)) +
      f 0 2 * (f 1 0 * (f 2 0 * ![0, 1, 1] i + f 2 1 * ![0, 1, 0] i) + f 1 1 * ![1, 0, 0] i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [cont_unfold, game5Tree, g5Pay, g5Info, Fin.sum_univ_three]

/-- Reach probabilities in Game 5. -/
theorem game5_reach (f : Fin 3 → Fin 3 → ℝ) :
    game5Tree.reach f [1] = f 0 1 ∧ game5Tree.reach f [2] = f 0 2 ∧
    game5Tree.reach f [1, 1] = f 0 1 * f 1 1 ∧ game5Tree.reach f [0, 2] = f 0 2 * f 1 0 ∧
    probInfo game5Tree f 1 = f 0 1 + f 0 2 ∧
    probInfo game5Tree f 2 = f 0 1 * f 1 1 + f 0 2 * f 1 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [game5Tree, g5Info]
  · simp [game5Tree, g5Info]
  · simp [game5Tree, g5Info]
  · simp [game5Tree, g5Info]
  · unfold probInfo; rw [game5_infoSet.2.1]; simp [game5Tree, g5Info]
  · unfold probInfo; rw [game5_infoSet.2.2]; simp [game5Tree, g5Info]

/-- Expected payoffs at the three information sets of Game 5 given beliefs `μ`. -/
theorem game5_condPayoff (f : Fin 3 → Fin 3 → ℝ) (μ : List (Fin 3) → ℝ) (i : Fin 3) :
    condPayoff game5Tree f μ 0 i = μ [] * cont game5Tree f [] i ∧
    condPayoff game5Tree f μ 1 i =
      μ [1] * cont game5Tree f [1] i + μ [2] * cont game5Tree f [2] i ∧
    condPayoff game5Tree f μ 2 i =
      μ [1, 1] * cont game5Tree f [1, 1] i + μ [0, 2] * cont game5Tree f [0, 2] i := by
  obtain ⟨h0, h1, h2⟩ := game5_infoSet
  refine ⟨?_, ?_, ?_⟩ <;> unfold condPayoff
  · rw [h0]; simp
  · rw [h1]; simp
  · rw [h2]; simp

/-- The behaviour strategies of a Game 5 profile at the three information sets. -/
theorem game5_beh {i : Fin 3} {g : Fin 3 → Fin 3 → ℝ}
    (hg : game5Tree.IsBehaviorStrategy i g) :
    (∀ a, 0 ≤ g i a) ∧ (i = 0 → g i 0 + g i 1 + g i 2 = 1) ∧ (i ≠ 0 → g i 0 + g i 1 = 1) := by
  obtain ⟨h0, -, h2⟩ := hg i rfl
  refine ⟨h0, fun hi => ?_, fun hi => ?_⟩
  · subst hi; simpa [game5Tree, Fin.sum_univ_three] using h2
  · simpa [game5Tree, hi] using h2

/-- A behaviour strategy playing `a` for sure at its own information set. -/
theorem game5_dirac_beh (i : Fin 3) {a : Fin 3} (ha : a ∈ game5Tree.avail i) :
    game5Tree.IsBehaviorStrategy i (fun _ => dirac a) := by
  intro k hk
  have hki : k = i := by simpa [game5Tree] using hk
  subst hki
  refine ⟨fun b => by beta_reduce; unfold dirac; split_ifs <;> norm_num, fun b hb => ?_, ?_⟩
  · have : b ≠ a := fun h => hb (h ▸ ha)
    simp [dirac, this]
  · simp only [dirac]
    rw [Finset.sum_ite_eq']
    simp [ha]

/-- **Claim** (Tirole, p. 437, the statistician's examples). (i) If player 1 plays each action
with probability `1/3`, Bayes' rule gives `μ₂ = 1/2`; (ii) if moreover player 2 plays `R₂`,
it gives `μ₃ = 1` (all weight on `n₄`); (iii) if player 1 plays `L₁` for sure, player 2's
information set has probability zero and Bayes' rule restricts nothing beyond the root: every
`μ₂` is compatible. -/
theorem claim_11_5_a (F : Fin 3 → Fin 3 → Fin 3 → ℝ) (μ : List (Fin 3) → ℝ) :
    (BayesConsistent game5Tree F μ → F 0 0 1 = 1 / 3 → F 0 0 2 = 1 / 3 → μ [1] = 1 / 2) ∧
    (BayesConsistent game5Tree F μ → F 0 0 1 = 1 / 3 → F 0 0 2 = 1 / 3 → F 1 1 0 = 0 →
      F 1 1 1 = 1 → μ [1, 1] = 1) ∧
    (F 0 0 1 = 0 → F 0 0 2 = 0 →
      (probInfo game5Tree (game5Tree.assemble F) 1 = 0 ∧
        (BayesConsistent game5Tree F μ ↔ μ [] = 1))) := by
  have hr := game5_reach (game5Tree.assemble F)
  simp only [game5_assemble] at hr
  obtain ⟨r1, r2, r11, r02, p1, p2⟩ := hr
  obtain ⟨i0, i1, i2⟩ := game5_infoSet
  have p0 : probInfo game5Tree (game5Tree.assemble F) 0 = 1 := by
    unfold probInfo; rw [i0]; simp
  refine ⟨fun hB h1 h2 => ?_, fun hB h1 h2 h3 h4 => ?_, fun h1 h2 => ⟨?_, ?_⟩⟩
  · have := hB 1 (by rw [p1, h1, h2]; norm_num) [1] (by rw [i1]; simp)
    rw [this, r1, p1, h1, h2]; norm_num
  · have := hB 2 (by rw [p2, h1, h2, h3, h4]; norm_num) [1, 1] (by rw [i2]; simp)
    rw [this, r11, p2, h1, h2, h3, h4]; norm_num
  · rw [p1, h1, h2]; norm_num
  · constructor
    · intro hB
      have := hB 0 (by rw [p0]; norm_num) [] (by rw [i0]; simp)
      rw [this, p0]; simp
    · intro h0 k hk x hx
      fin_cases k
      · simp only [Fin.zero_eta] at hx ⊢
        rw [i0] at hx
        simp only [Finset.mem_singleton] at hx
        subst hx; rw [p0, h0]; simp
      · simp only [Fin.mk_one] at hk; rw [p1, h1, h2] at hk; norm_num at hk
      · simp only [Fin.reduceFinMk] at hk; rw [p2, h1, h2] at hk; norm_num at hk

/-- **Footnote 21** (Tirole, p. 437): Kreps-Wilson consistency ties `μ₃` to `μ₂`. For a totally
mixed profile in which player 2 plays `L₂` with probability `β`, Bayes' rule gives
`μ₃ = μ₂(1 − β) / (μ₂(1 − β) + (1 − μ₂)β)` with `μ₂ = Pr(n₂ | {n₂, n₃})`; with `μ₂ = 1/2`
and `β = 1/3` this is `μ₃ = 2/3` (MWG's `bayesBelief`). -/
theorem footnote_11_21 (f : Fin 3 → Fin 3 → ℝ) (h1 : 0 < f 0 1) (h2 : 0 < f 0 2)
    (hβ0 : 0 < f 1 0) (hβ1 : f 1 1 = 1 - f 1 0) (hβ : f 1 0 < 1) :
    bayesBelief game5Tree f [1, 1] =
        bayesBelief game5Tree f [1] * (1 - f 1 0) /
          (bayesBelief game5Tree f [1] * (1 - f 1 0) +
            (1 - bayesBelief game5Tree f [1]) * f 1 0) ∧
      (f 0 1 = f 0 2 → f 1 0 = 1 / 3 →
        bayesBelief game5Tree f [1] = 1 / 2 ∧ bayesBelief game5Tree f [1, 1] = 2 / 3) := by
  obtain ⟨r1, -, r11, -, p1, p2⟩ := game5_reach f
  have hi1 : game5Tree.info [1] = 1 := rfl
  have hi11 : game5Tree.info [1, 1] = 2 := rfl
  have hb1 : bayesBelief game5Tree f [1] = f 0 1 / (f 0 1 + f 0 2) := by
    unfold bayesBelief; rw [hi1, r1, p1]
  have hb11 : bayesBelief game5Tree f [1, 1] =
      f 0 1 * f 1 1 / (f 0 1 * f 1 1 + f 0 2 * f 1 0) := by
    unfold bayesBelief; rw [hi11, r11, p2]
  have hs : 0 < f 0 1 + f 0 2 := by linarith
  have hb : 0 < 1 - f 1 0 := by linarith
  have hd : f 0 1 * (1 - f 1 0) + f 0 2 * f 1 0 ≠ 0 := by
    have := mul_pos h1 hb
    have := mul_pos h2 hβ0
    linarith
  refine ⟨?_, fun he hβ3 => ?_⟩
  · rw [hb11, hb1, hβ1]
    have hc : 1 - f 0 1 / (f 0 1 + f 0 2) = f 0 2 / (f 0 1 + f 0 2) := by
      field_simp; ring
    rw [hc, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_div_div_cancel_right₀
      hs.ne']
  · rw [hb1, hb11, he, hβ1, hβ3]
    constructor
    · field_simp; ring
    · field_simp; ring

/-- **Footnote 21, as printed** (Tirole, p. 437: "if `μ₂ = 1/2` and player 2 plays `L₂` with
probability `1/3`, then `μ₃ = 1/3`"). The printed value is not the Bayes value: with
`μ₂ = 1/2` the consistent `μ₃` equals `1/3` exactly when player 2 plays `L₂` with probability
`2/3`. -/
theorem footnote_11_21_printed_false (f : Fin 3 → Fin 3 → ℝ) (h1 : 0 < f 0 1)
    (he : f 0 1 = f 0 2) (hβ1 : f 1 1 = 1 - f 1 0) :
    (f 1 0 = 1 / 3 → bayesBelief game5Tree f [1, 1] ≠ 1 / 3) ∧
      (bayesBelief game5Tree f [1, 1] = 1 / 3 ↔ f 1 0 = 2 / 3) := by
  obtain ⟨-, -, r11, -, -, p2⟩ := game5_reach f
  have hi11 : game5Tree.info [1, 1] = 2 := rfl
  have hb11 : bayesBelief game5Tree f [1, 1] = (1 - f 1 0) := by
    unfold bayesBelief; rw [hi11, r11, p2, he, hβ1]
    rw [show f 0 2 * (1 - f 1 0) + f 0 2 * f 1 0 = f 0 2 by ring]
    have : f 0 2 ≠ 0 := by rw [← he]; exact h1.ne'
    field_simp
  rw [hb11]
  constructor
  · intro h; rw [h]; norm_num
  · constructor <;> intro h <;> linarith

/-- The beliefs of the PBE of Game 5: `μ₂ = 1` and `μ₃ = m` on `n₄`. -/
def g5Belief (m : ℝ) (x : List (Fin 3)) : ℝ :=
  if x = [2] then 0 else if x = [1, 1] then m else if x = [0, 2] then 1 - m else 1

/-- **Claim** (Tirole, p. 438). In Game 5 player 3 has a dominant strategy `L₃` (`3 > 0` at
`n₄`, `1 > 0` at `n₅`); hence in every PBE player 3 plays `L₃` for sure, whatever `μ₃`. -/
theorem claim_11_5_b :
    (game5Tree.payoff 2 [1, 1, 1] < game5Tree.payoff 2 [0, 1, 1] ∧
      game5Tree.payoff 2 [1, 0, 2] < game5Tree.payoff 2 [0, 0, 2]) ∧
    ∀ F μ, IsTPBE game5Tree F μ → F 2 2 0 = 1 := by
  refine ⟨by simp [game5Tree, g5Pay], fun F μ h => ?_⟩
  rw [isTPBE_iff_isWeakPBE] at h
  obtain ⟨hF, hμ, hSR, -⟩ := h
  obtain ⟨-, -, i2⟩ := game5_infoSet
  have hμ2 : μ [1, 1] + μ [0, 2] = 1 := by simpa [i2] using hμ.2 2
  have hn4 := (hμ.1 [1, 1] (by unfold IsDecision; simp [game5Tree])).1
  have hn5 := (hμ.1 [0, 2] (by unfold IsDecision; simp [game5Tree])).1
  obtain ⟨hg0, -, hg2⟩ := game5_beh (hF 2)
  have hsum := hg2 (by decide)
  have hd := hSR 2 2 rfl (fun _ => dirac 0) (game5_dirac_beh 2 (by simp [game5Tree]))
  simp only [(game5_condPayoff _ _ _).2.2, (game5_cont _ _).1, (game5_cont _ _).2.1,
    game5_assemble, Function.update_self, dirac] at hd
  norm_num at hd
  nlinarith [hg0 0, hg0 1]

/-- **Claim** (Tirole, p. 438). Game 5 is solved by dominance: its PBE are exactly
`a = (M₁, L₂, L₃)` with `μ₂ = 1` and any `μ₃ ∈ [0, 1]`. Every such assessment is a PBE, and in
every PBE (pure or mixed) the three players play `M₁`, `L₂`, `L₃` for sure and `μ₂ = 1`. -/
theorem claim_11_5_c_game5 :
    (∀ m, 0 ≤ m → m ≤ 1 → IsTPBE game5Tree (pureMoves ![1, 0, 0]) (g5Belief m)) ∧
    ∀ F μ, IsTPBE game5Tree F μ → F 0 0 1 = 1 ∧ F 1 1 0 = 1 ∧ F 2 2 0 = 1 ∧ μ [1] = 1 ∧
      μ [2] = 0 := by
  obtain ⟨i0, i1, i2⟩ := game5_infoSet
  have hdn : game5Tree.decisionNodes = {[], [1], [2], [1, 1], [0, 2]} := by decide
  constructor
  · intro m hm0 hm1
    rw [isTPBE_iff_isWeakPBE]
    have hb : IsBehaviorProfile game5Tree (pureMoves (I := Fin 3) ![1, 0, 0]) :=
      isBehaviorProfile_pureMoves fun k => by fin_cases k <;> simp [game5Tree]
    refine ⟨hb, ⟨fun x hx => ?_, fun k => ?_⟩, fun k i hi g hg => ?_, fun k hk x hx => ?_⟩
    · rw [← mem_decisionNodes, hdn] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [g5Belief] <;> constructor <;>
        linarith
    · fin_cases k
      · simp [i0, g5Belief]
      · simp [i1, g5Belief]
      · simp [i2, g5Belief]
    · have hik : k = i := Option.some.inj hi
      subst hik
      fin_cases k
      · obtain ⟨hg0, hg1, -⟩ := game5_beh (i := 0) hg
        have hs := hg1 rfl
        simp only [Fin.zero_eta, (game5_condPayoff _ _ _).1, (game5_cont _ _).2.2.2.2,
          game5_assemble, Function.update_self]
        simp [Function.update_of_ne, pureMoves, dirac, g5Belief]
        nlinarith [hg0 0, hg0 1, hg0 2]
      · obtain ⟨hg0, -, hg2⟩ := game5_beh (i := 1) hg
        have hs := hg2 (by decide)
        simp only [Fin.mk_one, (game5_condPayoff _ _ _).2.1, (game5_cont _ _).2.2.1,
          (game5_cont _ _).2.2.2.1, game5_assemble, Function.update_self]
        simp [Function.update_of_ne, pureMoves, dirac, g5Belief]
        nlinarith [hg0 0, hg0 1]
      · obtain ⟨hg0, -, hg2⟩ := game5_beh (i := 2) hg
        have hs := hg2 (by decide)
        simp only [Fin.reduceFinMk, (game5_condPayoff _ _ _).2.2, (game5_cont _ _).1,
          (game5_cont _ _).2.1, game5_assemble, Function.update_self]
        simp [pureMoves, dirac, g5Belief]
        nlinarith [hg0 0, hg0 1, mul_nonneg hm0 (hg0 1), mul_nonneg (sub_nonneg.2 hm1) (hg0 1)]
    · obtain ⟨r1, r2, r11, r02, p1, p2⟩ := game5_reach
        (game5Tree.assemble (pureMoves (I := Fin 3) ![1, 0, 0]))
      simp only [game5_assemble] at r1 r2 r11 r02 p1 p2
      fin_cases k
      · simp only [Fin.zero_eta] at hx ⊢
        rw [i0] at hx
        simp only [Finset.mem_singleton] at hx
        subst hx
        have p0 : probInfo game5Tree (game5Tree.assemble
            (pureMoves (I := Fin 3) ![1, 0, 0])) 0 = 1 := by
          unfold probInfo; rw [i0]; simp
        rw [p0]; simp [g5Belief]
      · simp only [Fin.mk_one] at hx hk ⊢
        rw [i1] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · rw [r1, p1]; simp [pureMoves, dirac, g5Belief]
        · rw [r2, p1]; simp [pureMoves, dirac, g5Belief]
      · simp only [Fin.reduceFinMk] at hk
        rw [p2] at hk
        simp [pureMoves, dirac] at hk
  · intro F μ h
    have hL3 := claim_11_5_b.2 F μ h
    rw [isTPBE_iff_isWeakPBE] at h
    obtain ⟨hF, hμ, hSR, hB⟩ := h
    have hμ1 : μ [1] + μ [2] = 1 := by simpa [i1] using hμ.2 1
    have hμ0 : μ [] = 1 := by simpa [i0] using hμ.2 0
    have hn2 := (hμ.1 [1] (by unfold IsDecision; simp [game5Tree])).1
    have hn3 := (hμ.1 [2] (by unfold IsDecision; simp [game5Tree])).1
    obtain ⟨hb0, -, hb2⟩ := game5_beh (hF 1)
    have hbs := hb2 (by decide)
    obtain ⟨hc0, -, hc2⟩ := game5_beh (hF 2)
    have hcs := hc2 (by decide)
    have hc1 : F 2 2 1 = 0 := by linarith
    -- player 2 plays L₂
    have hd := hSR 1 1 rfl (fun _ => dirac 0) (game5_dirac_beh 1 (by simp [game5Tree]))
    simp only [(game5_condPayoff _ _ _).2.1, (game5_cont _ _).2.2.1,
      (game5_cont _ _).2.2.2.1, game5_assemble, Function.update_self] at hd
    simp [Function.update_of_ne, dirac, hL3, hc1] at hd
    have hL2 : F 1 1 0 = 1 := by nlinarith [hb0 0, hb0 1]
    have hR2 : F 1 1 1 = 0 := by linarith
    -- player 1 plays M₁
    obtain ⟨ha0, ha1, -⟩ := game5_beh (hF 0)
    have has := ha1 rfl
    have hd1 := hSR 0 0 rfl (fun _ => dirac 1) (game5_dirac_beh 0 (by simp [game5Tree]))
    simp only [(game5_condPayoff _ _ _).1, (game5_cont _ _).2.2.2.2, game5_assemble,
      Function.update_self] at hd1
    simp [Function.update_of_ne, dirac, hL3, hc1, hL2, hR2, hμ0] at hd1
    have hM1 : F 0 0 1 = 1 := by nlinarith [ha0 0, ha0 1, ha0 2]
    have hR1 : F 0 0 2 = 0 := by nlinarith [ha0 0, ha0 1, ha0 2]
    -- Bayes' rule at player 2's information set
    obtain ⟨r1, -, -, -, p1, -⟩ := game5_reach (game5Tree.assemble F)
    simp only [game5_assemble] at r1 p1
    have hpos : 0 < probInfo game5Tree (game5Tree.assemble F) 1 := by
      rw [p1, hM1, hR1]; norm_num
    have hb := hB 1 hpos [1] (by rw [i1]; simp)
    rw [r1, p1, hM1, hR1] at hb
    norm_num at hb
    exact ⟨hM1, hL2, hL3, hb, by linarith⟩

/-! ### §11.5.1 A two-period reputation game (pp. 439-440)

Firm 1 is sane (prior `p₁`) or crazy; the crazy type always preys. In period 1 the sane type
preys with probability `σ`; after observing predation (resp. accommodation) firm 2 exits with
probability `x_P` (resp. `x_A`), with posterior `μ_P = μ(sane | prey)` (resp.
`μ_A = μ(sane | accommodate)`). Staying gives the entrant `D₂` against the sane type and `P₂`
against the crazy type; exiting gives `0`. The sane type gets `P₁` or `D₁` in period 1 and,
discounted by `δ`, `M₁` if firm 2 exits and `D₁` if it stays. -/

/-- **§11.5.1** (Tirole, p. 439). Parameters of the reputation game:
`D₂ > 0 > P₂`, `D₁ > P₁`, `M₁ > D₁`, `δ > 0`, prior `p₁ ∈ (0, 1)` that firm 1 is sane. -/
structure RepParams where
  /-- Sane incumbent's duopoly profit (accommodating). -/
  D1 : ℝ
  /-- Sane incumbent's profit when preying. -/
  P1 : ℝ
  /-- Incumbent's monopoly profit. -/
  M1 : ℝ
  /-- Entrant's profit against an accommodating incumbent. -/
  D2 : ℝ
  /-- Entrant's profit against a preying incumbent. -/
  P2 : ℝ
  /-- Discount factor between the periods. -/
  δ : ℝ
  /-- Prior probability that the incumbent is sane. -/
  p1 : ℝ
  hD2 : 0 < D2
  hP2 : P2 < 0
  hD1 : P1 < D1
  hM1 : D1 < M1
  hδ : 0 < δ
  hp0 : 0 < p1
  hp1 : p1 < 1

/-- A concrete reputation game: `D₁ = 1`, `P₁ = 0`, `M₁ = 2`, `D₂ = 1`, `P₂ = −1`,
`δ = 1/2`, `p₁ = 1/2`. -/
noncomputable def repExample : RepParams where
  D1 := 1
  P1 := 0
  M1 := 2
  D2 := 1
  P2 := -1
  δ := 1 / 2
  p1 := 1 / 2
  hD2 := by norm_num
  hP2 := by norm_num
  hD1 := by norm_num
  hM1 := by norm_num
  hδ := by norm_num
  hp0 := by norm_num
  hp1 := by norm_num

/-- The sane type's total payoff from preying when the entrant then exits with probability
`x`: `P₁ + δ(x M₁ + (1 − x) D₁)`. -/
def repPrey (R : RepParams) (x : ℝ) : ℝ := R.P1 + R.δ * (x * R.M1 + (1 - x) * R.D1)

/-- The sane type's total payoff from accommodating when the entrant then exits with
probability `x`. -/
def repAcc (R : RepParams) (x : ℝ) : ℝ := R.D1 + R.δ * (x * R.M1 + (1 - x) * R.D1)

/-- The entrant's second-period payoff from staying at belief `μ` that firm 1 is sane:
`μ D₂ + (1 − μ) P₂` (exiting gives `0`). -/
def repStay (R : RepParams) (μ : ℝ) : ℝ := μ * R.D2 + (1 - μ) * R.P2

/-- **Perfect Bayesian equilibrium of the reputation game** (Tirole, p. 439). The sane type's
mixing `σ` is optimal, firm 2's exit probabilities are optimal given its beliefs, and the
beliefs follow Bayes' rule: `μ_P (p₁σ + 1 − p₁) = p₁σ` (predation always has positive
probability) and `μ_A = 1` when accommodation has positive probability (`σ < 1`). -/
def IsRepPBE (R : RepParams) (σ xP xA μP μA : ℝ) : Prop :=
  σ ∈ Set.Icc 0 1 ∧ xP ∈ Set.Icc 0 1 ∧ xA ∈ Set.Icc 0 1 ∧ μP ∈ Set.Icc 0 1 ∧
    μA ∈ Set.Icc 0 1 ∧
    (0 < σ → repAcc R xA ≤ repPrey R xP) ∧ (σ < 1 → repPrey R xP ≤ repAcc R xA) ∧
    (0 < xP → repStay R μP ≤ 0) ∧ (xP < 1 → 0 ≤ repStay R μP) ∧
    (0 < xA → repStay R μA ≤ 0) ∧ (xA < 1 → 0 ≤ repStay R μA) ∧
    μP * (R.p1 * σ + (1 - R.p1)) = R.p1 * σ ∧ (σ < 1 → μA = 1)

/-- After accommodation is believed to come from the sane type, the entrant stays. -/
theorem repPBE_xA_zero {R : RepParams} {σ xP xA μP μA : ℝ} (h : IsRepPBE R σ xP xA μP μA)
    (hA : μA = 1) : xA = 0 := by
  obtain ⟨-, -, ⟨hxA0, -⟩, -, -, -, -, -, -, hA1, -, -, -⟩ := h
  by_contra hne
  have := hA1 (lt_of_le_of_ne hxA0 (Ne.symm hne))
  rw [hA, repStay] at this
  linarith [R.hD2]

/-- **Separating equilibrium** (Tirole, p. 439). In a separating PBE (the sane type
accommodates, `σ = 0`) the beliefs are `μ(sane | accommodate) = 1` and
`μ(crazy | prey) = 1`, and firm 2 stays after accommodation and exits after predation. -/
theorem repPBE_separating_beliefs {R : RepParams} {xP xA μP μA : ℝ}
    (h : IsRepPBE R 0 xP xA μP μA) : μP = 0 ∧ μA = 1 ∧ xP = 1 ∧ xA = 0 := by
  have hA : μA = 1 := h.2.2.2.2.2.2.2.2.2.2.2.2 (by norm_num)
  have hB := h.2.2.2.2.2.2.2.2.2.2.2.1
  have hP : μP = 0 := by
    have : μP * (1 - R.p1) = 0 := by simpa using hB
    rcases mul_eq_zero.1 this with h0 | h0
    · exact h0
    · linarith [R.hp1]
  refine ⟨hP, hA, ?_, repPBE_xA_zero h hA⟩
  obtain ⟨-, ⟨-, hxP1⟩, -, -, -, -, -, -, hP1, -, -, -, -⟩ := h
  by_contra hne
  have := hP1 (lt_of_le_of_ne hxP1 hne)
  rw [hP, repStay] at this
  linarith [R.hP2]

/-- **Equation (11.3)** (Tirole, p. 439). A separating PBE exists if and only if
`δ(M₁ − D₁) ≤ D₁ − P₁`: the sane type's `D₁(1 + δ)` from accommodating must beat the
`P₁ + δM₁` it would get by preying and being taken for crazy. -/
theorem eq_11_3 (R : RepParams) :
    (∃ xP xA μP μA, IsRepPBE R 0 xP xA μP μA) ↔ R.δ * (R.M1 - R.D1) ≤ R.D1 - R.P1 := by
  constructor
  · rintro ⟨xP, xA, μP, μA, h⟩
    obtain ⟨-, -, hxP, hxA⟩ := repPBE_separating_beliefs h
    have := h.2.2.2.2.2.2.1 (by norm_num)
    rw [hxP, hxA, repPrey, repAcc] at this
    linarith
  · intro h3
    refine ⟨1, 0, 0, 1, ⟨le_refl _, zero_le_one⟩, ⟨zero_le_one, le_refl _⟩,
      ⟨le_refl _, zero_le_one⟩, ⟨le_refl _, zero_le_one⟩, ⟨zero_le_one, le_refl _⟩,
      fun h => absurd h (lt_irrefl _), fun _ => ?_, fun _ => ?_, fun h => absurd h (lt_irrefl _),
      fun h => absurd h (lt_irrefl _), fun _ => ?_, by ring, fun _ => rfl⟩
    · simp only [repPrey, repAcc]; linarith
    · simp only [repStay]; linarith [R.hP2]
    · simp only [repStay]; linarith [R.hD2]

/-- **Pooling equilibrium** (Tirole, p. 439). In a pooling PBE (`σ = 1`) firm 2 does not
update after the equilibrium action: `μ(sane | prey) = p₁`. -/
theorem repPBE_pooling_beliefs {R : RepParams} {xP xA μP μA : ℝ}
    (h : IsRepPBE R 1 xP xA μP μA) : μP = R.p1 := by
  have hB := h.2.2.2.2.2.2.2.2.2.2.2.1
  simpa using hB

/-- **Equation (11.4)** (Tirole, p. 439). In a pooling PBE the sane type, who loses
`D₁ − P₁` in period 1, must induce exit with positive probability, so exit must be a best
response at the prior: `p₁D₂ + (1 − p₁)P₂ ≤ 0`. -/
theorem eq_11_4 {R : RepParams} {xP xA μP μA : ℝ} (h : IsRepPBE R 1 xP xA μP μA) :
    R.p1 * R.D2 + (1 - R.p1) * R.P2 ≤ 0 := by
  have hμ := repPBE_pooling_beliefs h
  obtain ⟨-, ⟨hxP0, -⟩, ⟨hxA0, -⟩, -, -, hS, -, hP0, -, -, -, -, -⟩ := h
  have h1 := hS (by norm_num)
  simp only [repAcc, repPrey] at h1
  have hpos : 0 < xP := by
    by_contra hn
    have hx : xP = 0 := le_antisymm (not_lt.1 hn) hxP0
    subst hx
    nlinarith [R.hD1, R.hM1, R.hδ, mul_nonneg R.hδ.le (mul_nonneg hxA0 (sub_pos.2 R.hM1).le)]
  have := hP0 hpos
  rw [hμ, repStay] at this
  exact this

/-- **Claim** (Tirole, p. 440). Conversely, if (11.4) holds and `δ(M₁ − D₁) ≥ D₁ − P₁`, both
types preying, `μ = p₁` after predation, `μ = 1` after accommodation, firm 2 exiting after
predation and staying after accommodation form a pooling PBE: the sane type gets
`P₁ + δM₁ ≥ D₁(1 + δ)`. (Tirole states it when (11.3) is violated, i.e. with `>`.) -/
theorem claim_11_5_d {R : RepParams} (h4 : R.p1 * R.D2 + (1 - R.p1) * R.P2 ≤ 0)
    (h3 : R.D1 - R.P1 ≤ R.δ * (R.M1 - R.D1)) : IsRepPBE R 1 1 0 R.p1 1 := by
  refine ⟨⟨zero_le_one, le_refl _⟩, ⟨zero_le_one, le_refl _⟩, ⟨le_refl _, zero_le_one⟩,
    ⟨R.hp0.le, R.hp1.le⟩, ⟨zero_le_one, le_refl _⟩, fun _ => ?_,
    fun h => absurd h (lt_irrefl _), fun _ => ?_, fun h => absurd h (lt_irrefl _),
    fun h => absurd h (lt_irrefl _), fun _ => ?_, by ring, fun _ => rfl⟩
  · simp only [repPrey, repAcc]; linarith
  · simp only [repStay]; linarith
  · simp only [repStay]; linarith [R.hD2]

/-- **Pooling equilibria** (Tirole, pp. 439-440). A pooling PBE exists iff (11.4) holds and
`δ(M₁ − D₁) ≥ D₁ − P₁` ((11.3) fails or holds with equality). -/
theorem eq_11_4_iff (R : RepParams) :
    (∃ xP xA μP μA, IsRepPBE R 1 xP xA μP μA) ↔
      R.p1 * R.D2 + (1 - R.p1) * R.P2 ≤ 0 ∧ R.D1 - R.P1 ≤ R.δ * (R.M1 - R.D1) := by
  constructor
  · rintro ⟨xP, xA, μP, μA, h⟩
    refine ⟨eq_11_4 h, ?_⟩
    obtain ⟨-, ⟨-, hxP1⟩, ⟨hxA0, -⟩, -, -, hS, -⟩ := h
    have h1 := hS (by norm_num)
    simp only [repAcc, repPrey] at h1
    nlinarith [R.hD1, R.hM1, R.hδ, mul_nonneg R.hδ.le (mul_nonneg hxA0 (sub_pos.2 R.hM1).le),
      mul_nonneg R.hδ.le (mul_nonneg (sub_nonneg.2 hxP1) (sub_pos.2 R.hM1).le)]
  · rintro ⟨h4, h3⟩
    exact ⟨1, 0, R.p1, 1, claim_11_5_d h4 h3⟩

/-- **Claim** (Tirole, p. 440). If (11.4) holds with equality (and (11.3) is violated), there is
a continuum of pooling equilibria: firm 2 is indifferent after predation, and any exit
probability `y ∈ [(D₁ − P₁)/(δ(M₁ − D₁)), 1]`, a nondegenerate interval, sustains pooling. -/
theorem claim_11_5_e {R : RepParams} (h4 : R.p1 * R.D2 + (1 - R.p1) * R.P2 = 0)
    (h3 : R.D1 - R.P1 < R.δ * (R.M1 - R.D1)) :
    (R.D1 - R.P1) / (R.δ * (R.M1 - R.D1)) < 1 ∧
      ∀ y, (R.D1 - R.P1) / (R.δ * (R.M1 - R.D1)) ≤ y → y ≤ 1 → IsRepPBE R 1 y 0 R.p1 1 := by
  have hk : 0 < R.δ * (R.M1 - R.D1) := mul_pos R.hδ (sub_pos.2 R.hM1)
  refine ⟨(div_lt_one hk).2 h3, fun y hy hy1 => ?_⟩
  have hy' : R.D1 - R.P1 ≤ y * (R.δ * (R.M1 - R.D1)) := (div_le_iff₀ hk).1 hy
  have hy0 : 0 ≤ y := le_trans (div_nonneg (sub_pos.2 R.hD1).le hk.le) hy
  refine ⟨⟨zero_le_one, le_refl _⟩, ⟨hy0, hy1⟩, ⟨le_refl _, zero_le_one⟩,
    ⟨R.hp0.le, R.hp1.le⟩, ⟨zero_le_one, le_refl _⟩, fun _ => ?_,
    fun h => absurd h (lt_irrefl _), fun _ => ?_, fun _ => ?_,
    fun h => absurd h (lt_irrefl _), fun _ => ?_, by ring, fun _ => rfl⟩
  · simp only [repPrey, repAcc]; nlinarith
  · simp only [repStay]; linarith
  · simp only [repStay]; linarith
  · simp only [repStay]; linarith [R.hD2]

/-- The belief `μ* = −P₂/(D₂ − P₂)` at which the entrant is indifferent after predation. -/
noncomputable def repMuStar (R : RepParams) : ℝ := -R.P2 / (R.D2 - R.P2)

/-- The exit probability `(D₁ − P₁)/(δ(M₁ − D₁))` making the sane type indifferent. -/
noncomputable def repExit (R : RepParams) : ℝ := (R.D1 - R.P1) / (R.δ * (R.M1 - R.D1))

/-- The sane type's predation probability `σ* = μ*(1 − p₁)/(p₁(1 − μ*))` giving posterior
`μ*` after predation. -/
noncomputable def repSigma (R : RepParams) : ℝ :=
  repMuStar R * (1 - R.p1) / (R.p1 * (1 - repMuStar R))

/-- **Hybrid equilibrium** (Tirole, p. 439). When the sane type randomises (`0 < σ < 1`),
`μ(sane | prey) ∈ (0, p₁)` and `μ(sane | accommodate) = 1`. -/
theorem repPBE_hybrid_beliefs {R : RepParams} {σ xP xA μP μA : ℝ}
    (h : IsRepPBE R σ xP xA μP μA) (h0 : 0 < σ) (h1 : σ < 1) :
    μA = 1 ∧ 0 < μP ∧ μP < R.p1 := by
  have hB := h.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨h.2.2.2.2.2.2.2.2.2.2.2.2 h1, ?_, ?_⟩
  · by_contra hn
    have hp := mul_pos R.hp0 h0
    have hd : 0 < R.p1 * σ + (1 - R.p1) := by linarith [R.hp1]
    have hμ : μP ≤ 0 := not_lt.1 hn
    nlinarith [mul_le_mul_of_nonneg_right hμ hd.le]
  · by_contra hn
    have hp := mul_pos R.hp0 h0
    have hd : 0 < R.p1 * σ + (1 - R.p1) := by linarith [R.hp1]
    have := mul_le_mul_of_nonneg_right (not_lt.1 hn) hd.le
    nlinarith [mul_pos R.hp0 (sub_pos.2 R.hp1), mul_pos (mul_pos R.hp0 (sub_pos.2 R.hp1))
      (sub_pos.2 h1)]

/-- **Claim** (Tirole, p. 440). If (11.3) and (11.4) are both violated, the unique PBE is the
hybrid one: the sane type preys with probability `σ* ∈ (0, 1)`, firm 2 exits after predation
with probability `(D₁ − P₁)/(δ(M₁ − D₁)) ∈ (0, 1)` (randomising, at belief `μ*`) and stays after
accommodation (belief `1`). -/
theorem claim_11_5_f {R : RepParams} (h3 : R.D1 - R.P1 < R.δ * (R.M1 - R.D1))
    (h4 : 0 < R.p1 * R.D2 + (1 - R.p1) * R.P2) {σ xP xA μP μA : ℝ}
    (h : IsRepPBE R σ xP xA μP μA) :
    σ = repSigma R ∧ xP = repExit R ∧ xA = 0 ∧ μP = repMuStar R ∧ μA = 1 ∧
      0 < σ ∧ σ < 1 ∧ 0 < xP ∧ xP < 1 := by
  have hk : 0 < R.δ * (R.M1 - R.D1) := mul_pos R.hδ (sub_pos.2 R.hM1)
  obtain ⟨hσ0, hσ1⟩ := h.1
  have hpos : 0 < σ := by
    by_contra hn
    have : σ = 0 := le_antisymm (not_lt.1 hn) hσ0
    subst this
    have := (eq_11_3 R).1 ⟨xP, xA, μP, μA, h⟩
    linarith
  have hlt : σ < 1 := by
    by_contra hn
    have : σ = 1 := le_antisymm hσ1 (not_lt.1 hn)
    subst this
    have := eq_11_4 h
    linarith
  obtain ⟨hA, -, -⟩ := repPBE_hybrid_beliefs h hpos hlt
  have hxA := repPBE_xA_zero h hA
  obtain ⟨-, ⟨hxP0, hxP1⟩, -, -, -, hS1, hS2, hP0, hP1, -, -, hB, -⟩ := h
  have he : repPrey R xP = repAcc R xA := le_antisymm (hS2 hlt) (hS1 hpos)
  rw [hxA, repPrey, repAcc] at he
  have hxP : xP * (R.δ * (R.M1 - R.D1)) = R.D1 - R.P1 := by linarith
  have hxPv : xP = repExit R := by
    unfold repExit; rw [← hxP, mul_div_cancel_right₀ _ hk.ne']
  have hxPpos : 0 < xP := by
    by_contra hn
    have : xP = 0 := le_antisymm (not_lt.1 hn) hxP0
    rw [this] at hxP; linarith [R.hD1]
  have hxPlt : xP < 1 := by
    by_contra hn
    have : xP = 1 := le_antisymm hxP1 (not_lt.1 hn)
    rw [this] at hxP; linarith
  have hst : repStay R μP = 0 := le_antisymm (hP0 hxPpos) (hP1 hxPlt)
  unfold repStay at hst
  have hDP : 0 < R.D2 - R.P2 := by linarith [R.hD2, R.hP2]
  have hμ : μP = repMuStar R := by
    unfold repMuStar; field_simp; linarith
  have hμlt : repMuStar R < 1 := by
    unfold repMuStar; rw [div_lt_one hDP]; linarith [R.hD2]
  have hσ : σ = repSigma R := by
    unfold repSigma
    rw [← hμ]
    have h1μ : 0 < 1 - μP := by rw [hμ]; linarith
    have hp := R.hp0
    field_simp
    linarith
  exact ⟨hσ, hxPv, hxA, hμ, hA, hpos, hlt, hxPpos, hxPlt⟩

/-- **Claim** (Tirole, p. 440), existence part. If (11.3) and (11.4) are both violated, the
hybrid assessment `(σ*, (D₁ − P₁)/(δ(M₁ − D₁)), 0, μ*, 1)` is a PBE. -/
theorem claim_11_5_f_exists {R : RepParams} (h3 : R.D1 - R.P1 < R.δ * (R.M1 - R.D1))
    (h4 : 0 < R.p1 * R.D2 + (1 - R.p1) * R.P2) :
    IsRepPBE R (repSigma R) (repExit R) 0 (repMuStar R) 1 := by
  have hk : 0 < R.δ * (R.M1 - R.D1) := mul_pos R.hδ (sub_pos.2 R.hM1)
  have hDP : 0 < R.D2 - R.P2 := by linarith [R.hD2, R.hP2]
  have hp := R.hp0
  have hp1 := R.hp1
  have hμ0 : 0 < repMuStar R := div_pos (by linarith [R.hP2]) hDP
  have hμp : repMuStar R < R.p1 := by
    unfold repMuStar; rw [div_lt_iff₀ hDP]; linarith
  have h1μ : 0 < 1 - repMuStar R := by linarith
  have hσ0 : 0 < repSigma R := by
    unfold repSigma; positivity
  have hσ1 : repSigma R < 1 := by
    unfold repSigma
    rw [div_lt_one (by positivity)]
    nlinarith
  have hx0 : 0 < repExit R := div_pos (sub_pos.2 R.hD1) hk
  have hx1 : repExit R < 1 := (div_lt_one hk).2 h3
  have hst : repStay R (repMuStar R) = 0 := by
    unfold repStay repMuStar; field_simp; ring
  have hind : repPrey R (repExit R) = repAcc R 0 := by
    have he : repExit R * (R.δ * (R.M1 - R.D1)) = R.D1 - R.P1 := div_mul_cancel₀ _ hk.ne'
    unfold repPrey repAcc
    linear_combination he
  refine ⟨⟨hσ0.le, hσ1.le⟩, ⟨hx0.le, hx1.le⟩, ⟨le_refl _, zero_le_one⟩,
    ⟨hμ0.le, by linarith⟩, ⟨zero_le_one, le_refl _⟩, fun _ => hind.ge, fun _ => hind.le,
    fun _ => hst.le, fun _ => hst.ge, fun h => absurd h (lt_irrefl _), fun _ => ?_, ?_,
    fun _ => rfl⟩
  · simp only [repStay]; linarith [R.hD2]
  · unfold repSigma
    field_simp
    ring

/-- A concrete reputation-game PBE: in `repExample` (where
`δ(M₁ − D₁) = 1/2 ≤ 1 = D₁ − P₁`) the separating assessment is a PBE. -/
theorem repExample_separating : IsRepPBE repExample 0 1 0 0 1 := by
  obtain ⟨xP, xA, μP, μA, h⟩ := (eq_11_3 repExample).2 (by norm_num [repExample])
  have hs := repPBE_separating_beliefs h
  obtain ⟨h1, h2, h3, h4⟩ := hs
  subst h1 h2 h3 h4
  exact h

end TIO.GameTheoryManual

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The chain store (Exercise 11.12) and sequential bargaining (§11.5.2)

Tirole, Exercise 11.12 with Figure 11.12 (p. 440) and its Answer (p. 456), and §11.5.2 with
equations (11.5)-(11.6) (pp. 440-441).

* **Chain store** (Figure 11.12: out gives the incumbent `3/4`; entry followed by predation
  `(−1, −1)`, by acquiescence `(0, 1)`). The tough incumbent (probability `x`) always preys.
  With `k` markets left and posterior `x` the soft incumbent's equilibrium payoffs are the set
  `csVals k x`, defined by backward induction over one-market stages (`CSStage`): the entrant's
  entry probability `e`, the soft type's predation probability `y`, the Bayes posterior `q`
  after predation, and continuation payoffs drawn from the equilibrium payoff sets at the
  posteriors after predation (`q`), acquiescence (`0`) and no entry (`x`). Continuations may
  depend on the history, not only on the posterior.
* **Exercise 11.12 (i)** (`exercise_11_12_i`): with complete information (`x = 0`) every entrant
  enters and the incumbent never preys, for every number of markets (Selten's paradox).
* **Exercise 11.12 (ii)** (`exercise_11_12_ii`): with `n` markets left, the entrant enters for
  sure if `x < 1/2^⌈n/2⌉` and stays out for sure if `x > 1/2^⌈n/2⌉`; the one-entrant case
  (`exercise_11_12_ii_one`, threshold `1/2`); the soft incumbent never preys at date `n − 1`,
  preys for sure when `x > 1/2^(⌈n/2⌉ − 1)` and otherwise randomises to bring the posterior to
  `1/2^(⌈n/2⌉ − 1)` (`answer_11_12_soft_prey`, `answer_11_12_soft_target`), with the Answer's
  computations at date `n − 2` (`answer_11_12_date_n_minus_2`).
* **Correction**: the Answer's "entrant 1 stays out if `x > 1/2^(n−1)`" holds only for
  `n = 2, 3`; for `n ≥ 4` the entrant enters in every equilibrium when
  `1/2^(n−1) < x < 1/2^⌈n/2⌉` (`answer_11_12_false`), e.g. `n = 4`, `x = 3/16`, where an
  equilibrium exists (`answer_11_12_counterexample`); for `n = 1` the formula gives `1` instead
  of `1/2` (`answer_11_12_false_one`).
* **Sequential bargaining** (§11.5.2, `BargParams`): second-period acceptance
  (`claim_11_5_g`), (11.5) (`eq_11_5`), monotonicity in the buyer's value (`claim_11_5_h`),
  the posterior after refusal is at most `1/2` (`claim_11_5_i`), the second offer is `b̲`
  (`claim_11_5_j`), the first-period acceptance rules and `b̃ = δ_b b̲ + (1 − δ_b) b̄`
  (`claim_11_5_k`), the seller's choice between `b̲` and `b̃` (`eq_11_6`); the equilibrium
  outcome is unique when `b̲ ≠ (b̃ + δ_s b̲)/2` (`claim_11_5_l`), a PBE exists
  (`claim_11_5_l_exists`), but off-path beliefs and second offers are not unique
  (`claim_11_5_l_not_unique`), and at equality both first offers are equilibria
  (`claim_11_5_l_tie`).
Departures (see the corrections file): the chain-store equilibrium is characterised through
the posterior (the book's "posterior beliefs `x_i` at the beginning of date `i`") with the
tough type committed to preying and the belief after acquiescence `0`; in the bargaining game
the buyer's ties are broken towards acceptance (Tirole's "buys if and only if `p₂ ≤ b`" and
(11.5) with `≥`) and the seller uses pure strategies; "unique PBE" holds for the outcome, not
for off-path beliefs.
-/

namespace TIO.GameTheoryManual

/-! ### Exercise 11.12: the chain store (Figure 11.12) -/

/-- The entrant's expected payoff from entering when the incumbent preys with total probability
`x + (1 − x)y` (`−1` against predation, `1` against acquiescence; staying out gives `0`). -/
def csGain (x y : ℝ) : ℝ := 1 - 2 * (x + (1 - x) * y)

/-- **Exercise 11.12, one market** (Tirole, pp. 440, 456). Equilibrium conditions in a market
with prior `x` that the incumbent is tough, given the sets `W p` of the soft incumbent's
equilibrium payoffs in the remaining markets at posterior `p`: entry probability `e`, the soft
type's predation probability `y`, Bayes' rule `q(x + (1 − x)y) = x` for the posterior `q` after
predation, continuation payoffs `wP ∈ W q` (after predation), `wA ∈ W 0` (after acquiescence,
which reveals the soft type) and `wO ∈ W x` (after no entry), and optimality of `e` and `y`. -/
structure CSStage (W : ℝ → Set ℝ) (x : ℝ) where
  /-- Entry probability. -/
  e : ℝ
  /-- The soft incumbent's predation probability. -/
  y : ℝ
  /-- Posterior after predation. -/
  q : ℝ
  /-- Continuation payoff after predation. -/
  wP : ℝ
  /-- Continuation payoff after acquiescence. -/
  wA : ℝ
  /-- Continuation payoff after no entry. -/
  wO : ℝ
  he : e ∈ Set.Icc (0 : ℝ) 1
  hy : y ∈ Set.Icc (0 : ℝ) 1
  hq : q ∈ Set.Icc (0 : ℝ) 1
  bayes : q * (x + (1 - x) * y) = x
  memP : wP ∈ W q
  memA : wA ∈ W 0
  memO : wO ∈ W x
  entPos : 0 < e → 0 ≤ csGain x y
  entLt : e < 1 → csGain x y ≤ 0
  softPos : 0 < y → wA ≤ -1 + wP
  softLt : y < 1 → -1 + wP ≤ wA

/-- The soft incumbent's payoff in a stage: after entry `y(−1 + wP) + (1 − y)wA`, after no entry
`3/4 + wO`. -/
noncomputable def CSStage.value {W : ℝ → Set ℝ} {x : ℝ} (s : CSStage W x) : ℝ :=
  s.e * (s.y * (-1 + s.wP) + (1 - s.y) * s.wA) + (1 - s.e) * (3 / 4 + s.wO)

/-- **Exercise 11.12** (Tirole, p. 440). The soft incumbent's equilibrium payoffs with `k`
markets left and posterior `x`: `{0}` when no market is left, otherwise the values of the
stage equilibria whose continuations are equilibrium payoffs with `k − 1` markets left. -/
def csVals : ℕ → ℝ → Set ℝ
  | 0 => fun _ => {0}
  | k + 1 => fun x => {v | ∃ s : CSStage (csVals k) x, s.value = v}

theorem csVals_zero (x : ℝ) : csVals 0 x = {0} := rfl

theorem mem_csVals_succ {k : ℕ} {x v : ℝ} :
    v ∈ csVals (k + 1) x ↔ ∃ s : CSStage (csVals k) x, s.value = v := Iff.rfl

/-- **Exercise 11.12 (i)** (Tirole, p. 440; Answer, p. 456): Selten's chain-store paradox. With
complete information (the incumbent is soft, `x = 0`), whatever the number `k + 1` of markets
left, in every equilibrium of the current market the entrant enters for sure and the incumbent
acquiesces for sure, and the incumbent's payoff is `0`; such an equilibrium exists. -/
theorem exercise_11_12_i (k : ℕ) :
    csVals k 0 = {0} ∧ ∀ s : CSStage (csVals k) 0, s.e = 1 ∧ s.y = 0 ∧ s.value = 0 := by
  have hstage : ∀ k, csVals k 0 = {0} →
      ∀ s : CSStage (csVals k) 0, s.e = 1 ∧ s.y = 0 ∧ s.value = 0 := by
    intro k hk s
    have hA : s.wA = 0 := by simpa [hk] using s.memA
    have hy : s.y = 0 := by
      by_contra hne
      have hpos : 0 < s.y := lt_of_le_of_ne s.hy.1 (Ne.symm hne)
      have hb := s.bayes
      have hq : s.q = 0 := by
        have : s.q * s.y = 0 := by simpa using hb
        rcases mul_eq_zero.1 this with h | h
        · exact h
        · exact absurd h hne
      have hP : s.wP = 0 := by
        have := s.memP
        rw [hq, hk] at this
        simpa using this
      have := s.softPos hpos
      rw [hA, hP] at this
      norm_num at this
    have he : s.e = 1 := by
      by_contra hne
      have := s.entLt (lt_of_le_of_ne s.he.2 hne)
      rw [csGain, hy] at this
      norm_num at this
    refine ⟨he, hy, ?_⟩
    simp only [CSStage.value, he, hy, hA]
    ring
  have hset : ∀ k, csVals k 0 = {0} := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      ext v
      rw [mem_csVals_succ, Set.mem_singleton_iff]
      constructor
      · rintro ⟨s, rfl⟩
        exact (hstage k ih s).2.2
      · rintro rfl
        have h0 : (0 : ℝ) ∈ csVals k 0 := by rw [ih]; rfl
        refine ⟨⟨1, 0, 0, 0, 0, 0, ⟨zero_le_one, le_refl _⟩, ⟨le_refl _, zero_le_one⟩,
          ⟨le_refl _, zero_le_one⟩, by ring, h0, h0, h0, fun _ => ?_,
          fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _), fun _ => ?_⟩, ?_⟩
        · norm_num [csGain]
        · norm_num
        · simp [CSStage.value]
  exact ⟨hset k, hstage k (hset k)⟩

/-- Zero is an equilibrium payoff of the soft incumbent once it is known to be soft. -/
theorem zero_mem_csVals (k : ℕ) : (0 : ℝ) ∈ csVals k 0 := by
  rw [(exercise_11_12_i k).1]; rfl

/-- The bounds on the soft incumbent's equilibrium payoffs proved by induction on the number
`k` of markets left: `0 ≤ v ≤ 3k/4`; if `x < 1/2^j` then `v ≤ (3/4)max(0, k − 2j)`; if
`j ≥ 1` and `x > 1/2^j` then `v ≥ (3/4)(k − 2j + 2)`. -/
def CSBounds (k : ℕ) : Prop :=
  ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ csVals k x,
    0 ≤ v ∧ v ≤ 3 / 4 * k ∧ (∀ j : ℕ, x * 2 ^ j < 1 → v ≤ 3 / 4 * max 0 ((k : ℝ) - 2 * j)) ∧
      (∀ j : ℕ, 1 ≤ j → 1 < x * 2 ^ j → 3 / 4 * ((k : ℝ) - 2 * j + 2) ≤ v)

theorem csBounds_zero : CSBounds 0 := by
  intro x _ v hv
  rw [csVals_zero, Set.mem_singleton_iff] at hv
  subst hv
  refine ⟨le_refl _, by norm_num, fun j _ => ?_, fun j hj _ => ?_⟩
  · have : max (0 : ℝ) ((0 : ℕ) - 2 * (j : ℝ)) = 0 := by
      apply max_eq_left; push_cast
      have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); linarith
    rw [this]; norm_num
  · have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    push_cast; nlinarith

/-- After acquiescence the soft incumbent's continuation payoff is `0`. -/
theorem csStage_wA {k : ℕ} (hk : CSBounds k) {x : ℝ} (s : CSStage (csVals k) x) : s.wA = 0 := by
  obtain ⟨h0, -, hC, -⟩ := hk 0 ⟨le_refl _, zero_le_one⟩ s.wA s.memA
  have := hC k (by norm_num)
  have hm : max (0 : ℝ) ((k : ℝ) - 2 * k) = 0 := by
    apply max_eq_left; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  rw [hm] at this
  linarith

theorem two_pow_ge_one (j : ℕ) : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)

theorem mul_two_pow_mono {x : ℝ} (hx : 0 ≤ x) {i j : ℕ} (h : i ≤ j) :
    x * 2 ^ i ≤ x * 2 ^ j :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) hx

/-- **Entry below the threshold** (Answer 11.12). With `k + 1` markets left and `h + 1 =
⌈(k + 1)/2⌉`, if `x < 1/2^(h+1)` the entrant's gain from entry is positive in every
equilibrium. -/
theorem csStage_gain_pos {k h : ℕ} (hk : CSBounds k) (hh : (k + 2) / 2 = h + 1) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (s : CSStage (csVals k) x) (hlt : x * 2 ^ (h + 1) < 1) :
    0 < csGain x s.y := by
  have hA := csStage_wA hk s
  have hy0 := s.hy.1
  have hx0 := hx.1
  have hpr : 0 ≤ x + (1 - x) * s.y := by nlinarith [hx.2]
  have h2 : (2 : ℝ) ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ]; ring
  have h1h := two_pow_ge_one h
  unfold csGain
  rcases eq_or_lt_of_le hy0 with hy | hy
  · rw [← hy]
    nlinarith
  · have hP := s.softPos hy
    rw [hA] at hP
    have hq : 1 ≤ s.q * 2 ^ h := by
      by_contra hn
      obtain ⟨-, -, hC, -⟩ := hk s.q s.hq s.wP s.memP
      have := hC h (not_le.1 hn)
      have hkr : (k : ℝ) - 2 * h ≤ 1 := by
        have : k ≤ 2 * h + 1 := by omega
        have : (k : ℝ) ≤ 2 * h + 1 := by exact_mod_cast this
        linarith
      have : max (0 : ℝ) ((k : ℝ) - 2 * h) ≤ 1 := max_le (by norm_num) hkr
      nlinarith
    have hb := s.bayes
    nlinarith [mul_le_mul_of_nonneg_left hq hpr]

/-- **No entry above the threshold** (Answer 11.12). With `k + 1` markets left and
`h + 1 = ⌈(k + 1)/2⌉`, if `x > 1/2^(h+1)` the entrant's gain from entry is negative in every
equilibrium. -/
theorem csStage_gain_neg {k h : ℕ} (hk : CSBounds k) (hh : (k + 2) / 2 = h + 1) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (s : CSStage (csVals k) x) (hgt : 1 < x * 2 ^ (h + 1)) :
    csGain x s.y < 0 := by
  have hA := csStage_wA hk s
  have hy0 := s.hy.1
  have hy1 := s.hy.2
  have hx0 := hx.1
  have hx1 := hx.2
  have h2 : (2 : ℝ) ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ]; ring
  have h1h := two_pow_ge_one h
  unfold csGain
  by_contra hn
  have hpr : x + (1 - x) * s.y ≤ 1 / 2 := by linarith [not_lt.1 hn]
  have hb := s.bayes
  have hq0 := s.hq.1
  have hqx : 2 * x ≤ s.q := by nlinarith [mul_le_mul_of_nonneg_left hpr hq0]
  rcases Nat.eq_zero_or_pos h with h0 | hpos
  · subst h0
    have : (1 : ℝ) / 2 < x := by norm_num at hgt; linarith
    nlinarith [mul_nonneg (sub_nonneg.2 hx1) hy0]
  · have hq : 1 < s.q * 2 ^ h := by nlinarith
    obtain ⟨-, -, -, hD⟩ := hk s.q s.hq s.wP s.memP
    have hw := hD h hpos hq
    have hkr : (0 : ℝ) ≤ (k : ℝ) - 2 * h := by
      have : 2 * h ≤ k := by omega
      have : (2 * h : ℝ) ≤ k := by exact_mod_cast this
      linarith
    have hy : s.y = 1 := by
      by_contra hne
      have := s.softLt (lt_of_le_of_ne hy1 hne)
      rw [hA] at this
      nlinarith
    rw [hy] at hpr
    linarith

/-- The stage payoff after entry is nonnegative, zero unless the soft type preys for sure, and
when it preys for sure the posterior is unchanged. -/
theorem csStage_entryVal {k : ℕ} (hk : CSBounds k) {x : ℝ} (s : CSStage (csVals k) x) :
    0 ≤ s.y * (-1 + s.wP) + (1 - s.y) * s.wA ∧
      (s.y < 1 → s.y * (-1 + s.wP) + (1 - s.y) * s.wA = 0) ∧
      (s.y = 1 → s.q = x ∧ 1 ≤ s.wP) := by
  have hA := csStage_wA hk s
  rw [hA]
  have hy0 := s.hy.1
  refine ⟨?_, fun hy => ?_, fun hy => ?_⟩
  · rcases eq_or_lt_of_le hy0 with h | h
    · rw [← h]; ring_nf; rfl
    · have := s.softPos h; rw [hA] at this; nlinarith
  · have h2 := s.softLt hy
    rw [hA] at h2
    rcases eq_or_lt_of_le hy0 with h | h
    · rw [← h]; ring
    · have := s.softPos h; rw [hA] at this
      have : s.wP = 1 := by linarith
      rw [this]; ring
  · have hb := s.bayes
    rw [hy] at hb
    have hP := s.softPos (by rw [hy]; norm_num)
    rw [hA] at hP
    exact ⟨by linarith, by linarith⟩

/-- The induction step for the payoff bounds. -/
theorem csBounds_succ {k : ℕ} (hk : CSBounds k) : CSBounds (k + 1) := by
  obtain ⟨h, hh⟩ : ∃ h, (k + 2) / 2 = h + 1 := ⟨k / 2, by omega⟩
  intro x hx v hv
  obtain ⟨s, rfl⟩ := hv
  obtain ⟨hev0, hevlt, hev1⟩ := csStage_entryVal hk s
  obtain ⟨hO0, hO1, hOC, hOD⟩ := hk x hx s.wO s.memO
  have he0 := s.he.1
  have he1 := s.he.2
  have hy1 := s.hy.2
  set ev := s.y * (-1 + s.wP) + (1 - s.y) * s.wA with hev
  have hval : s.value = s.e * ev + (1 - s.e) * (3 / 4 + s.wO) := rfl
  have hkc : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by push_cast; ring
  -- the payoff after entry when the soft type preys for sure
  have hevP : s.y = 1 → ev = -1 + s.wP := by
    intro hy; rw [hev, hy]; ring
  have hentry : x * 2 ^ (h + 1) < 1 → s.e = 1 := by
    intro hlt
    by_contra hne
    have := s.entLt (lt_of_le_of_ne he1 hne)
    linarith [csStage_gain_pos hk hh hx s hlt]
  have hout : 1 < x * 2 ^ (h + 1) → s.e = 0 := by
    intro hgt
    by_contra hne
    have := s.entPos (lt_of_le_of_ne he0 (Ne.symm hne))
    linarith [csStage_gain_neg hk hh hx s hgt]
  refine ⟨?_, ?_, fun j hj => ?_, fun j hj1 hj => ?_⟩
  · rw [hval]; nlinarith [mul_nonneg he0 hev0, mul_nonneg (sub_nonneg.2 he1) hO0]
  · rw [hval, hkc]
    have hevb : ev ≤ 3 / 4 * (k + 1) := by
      rcases eq_or_lt_of_le hy1 with hy | hy
      · obtain ⟨hq, -⟩ := hev1 hy
        have := (hk s.q s.hq s.wP s.memP).2.1
        rw [hevP hy]; linarith
      · rw [hevlt hy]; positivity
    nlinarith [mul_le_mul_of_nonneg_left hevb he0,
      mul_le_mul_of_nonneg_left (by linarith : 3 / 4 + s.wO ≤ 3 / 4 * ((k : ℝ) + 1))
        (sub_nonneg.2 he1)]
  · rw [hval, hkc]
    by_cases hjh : h + 1 ≤ j
    · have hlt : x * 2 ^ (h + 1) < 1 := lt_of_le_of_lt (mul_two_pow_mono hx.1 hjh) hj
      rw [hentry hlt]
      have hev0' : ev ≤ 0 := by
        rcases eq_or_lt_of_le hy1 with hy | hy
        · exfalso
          obtain ⟨hq, hw⟩ := hev1 hy
          obtain ⟨-, -, hC, -⟩ := hk s.q s.hq s.wP s.memP
          have hqx : s.q * 2 ^ h < 1 := by
            rw [hq]; exact lt_of_le_of_lt (mul_two_pow_mono hx.1 (by omega)) hj
          have := hC h hqx
          have hkr : (k : ℝ) - 2 * h ≤ 1 := by
            have : k ≤ 2 * h + 1 := by omega
            have : (k : ℝ) ≤ 2 * h + 1 := by exact_mod_cast this
            linarith
          have : max (0 : ℝ) ((k : ℝ) - 2 * h) ≤ 1 := max_le (by norm_num) hkr
          nlinarith
        · rw [hevlt hy]
      have := le_max_left (0 : ℝ) ((k : ℝ) + 1 - 2 * j)
      nlinarith
    · have hjk : 2 * j ≤ k := by omega
      have hjr : (2 * j : ℝ) ≤ k := by exact_mod_cast hjk
      have hm : max (0 : ℝ) ((k : ℝ) + 1 - 2 * j) = (k : ℝ) + 1 - 2 * j :=
        max_eq_right (by linarith)
      have hm' : max (0 : ℝ) ((k : ℝ) - 2 * j) = (k : ℝ) - 2 * j := max_eq_right (by linarith)
      have hO := hOC j hj
      rw [hm'] at hO
      have hevb : ev ≤ 3 / 4 * ((k : ℝ) + 1 - 2 * j) := by
        rcases eq_or_lt_of_le hy1 with hy | hy
        · obtain ⟨hq, -⟩ := hev1 hy
          obtain ⟨-, -, hC, -⟩ := hk s.q s.hq s.wP s.memP
          have := hC j (by rw [hq]; exact hj)
          rw [hm'] at this
          rw [hevP hy]; linarith
        · rw [hevlt hy]; nlinarith
      rw [hm]
      nlinarith [mul_le_mul_of_nonneg_left hevb he0,
        mul_le_mul_of_nonneg_left (by linarith : 3 / 4 + s.wO ≤ 3 / 4 * ((k : ℝ) + 1 - 2 * j))
          (sub_nonneg.2 he1)]
  · rw [hval, hkc]
    by_cases hjk : 2 * j ≤ k + 2
    · have hjh : j ≤ h + 1 := by omega
      have hgt : 1 < x * 2 ^ (h + 1) := lt_of_lt_of_le hj (mul_two_pow_mono hx.1 hjh)
      rw [hout hgt]
      have := hOD j hj1 hj
      linarith
    · have hjr : ((k : ℝ) + 3) ≤ 2 * j := by exact_mod_cast (by omega : k + 3 ≤ 2 * j)
      nlinarith [mul_nonneg he0 hev0, mul_nonneg (sub_nonneg.2 he1) hO0]

/-- The payoff bounds hold for every number of markets. -/
theorem csBounds (k : ℕ) : CSBounds k := by
  induction k with
  | zero => exact csBounds_zero
  | succ k ih => exact csBounds_succ ih

/-- **Exercise 11.12 (ii)** (Tirole, p. 440; Answer, p. 456). With `k + 1` markets left and
posterior `x` that the incumbent is tough, in every equilibrium the entrant enters for sure if
`x < 1/2^⌈(k+1)/2⌉` and stays out for sure if `x > 1/2^⌈(k+1)/2⌉` (`⌈(k+1)/2⌉ = (k+2)/2`). In
particular entrant 1 of an `n`-market chain store (`k + 1 = n`) is kept out iff
`x > 1/2^⌈n/2⌉` (up to the threshold itself). -/
theorem exercise_11_12_ii (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (s : CSStage (csVals k) x) :
    (x * 2 ^ ((k + 2) / 2) < 1 → s.e = 1) ∧ (1 < x * 2 ^ ((k + 2) / 2) → s.e = 0) := by
  obtain ⟨h, hh⟩ : ∃ h, (k + 2) / 2 = h + 1 := ⟨k / 2, by omega⟩
  rw [hh]
  refine ⟨fun hlt => ?_, fun hgt => ?_⟩
  · by_contra hne
    have := s.entLt (lt_of_le_of_ne s.he.2 hne)
    linarith [csStage_gain_pos (csBounds k) hh hx s hlt]
  · by_contra hne
    have := s.entPos (lt_of_le_of_ne s.he.1 (Ne.symm hne))
    linarith [csStage_gain_neg (csBounds k) hh hx s hgt]

/-- **Answer 11.12 (ii), late dates** (Tirole, p. 456). With one or two markets left the soft
incumbent never preys: one period of deterrence is worth at most `3/4 < 1`. -/
theorem answer_11_12_soft_acquiesce {k : ℕ} (hk : k ≤ 1) {x : ℝ} (s : CSStage (csVals k) x) :
    s.y = 0 := by
  have hA := csStage_wA (csBounds k) s
  have hP := (csBounds k s.q s.hq s.wP s.memP).2.1
  have hk' : (k : ℝ) ≤ 1 := by exact_mod_cast hk
  by_contra hne
  have := s.softPos (lt_of_le_of_ne s.hy.1 (Ne.symm hne))
  rw [hA] at this
  linarith

/-- **Exercise 11.12 (ii), one entrant** (Tirole, p. 440; Answer, p. 456). With a single
market the soft incumbent acquiesces; the entrant stays out if `x > 1/2`, enters if `x < 1/2`
and is indifferent if `x = 1/2`. -/
theorem exercise_11_12_ii_one {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (s : CSStage (csVals 0) x) :
    s.y = 0 ∧ (x < 1 / 2 → s.e = 1) ∧ (1 / 2 < x → s.e = 0) ∧ (x = 1 / 2 → csGain x s.y = 0) := by
  have hy := answer_11_12_soft_acquiesce (le_of_lt Nat.zero_lt_one) s
  obtain ⟨h1, h2⟩ := exercise_11_12_ii 0 hx s
  refine ⟨hy, fun h => h1 (by norm_num; linarith), fun h => h2 (by norm_num; linarith),
    fun h => ?_⟩
  rw [hy, csGain, h]; norm_num

/-- **Answer 11.12 (ii)** (Tirole, p. 456: "if `x_{n−2} > 1/2`, the incumbent preys with
probability 1"). With `k + 1` markets left, `(k + 2)/2 = h + 1` and `h ≥ 1`, if
`x > 1/2^h` the soft incumbent preys for sure in every equilibrium. -/
theorem answer_11_12_soft_prey {k h : ℕ} (hh : (k + 2) / 2 = h + 1) (h1 : 1 ≤ h) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (s : CSStage (csVals k) x) (hgt : 1 < x * 2 ^ h) :
    s.y = 1 := by
  have hk := csBounds k
  have hA := csStage_wA hk s
  have hb := s.bayes
  have hy0 := s.hy.1
  have hy1 := s.hy.2
  have hq0 := s.hq.1
  have hpr : x + (1 - x) * s.y ≤ 1 := by nlinarith [hx.2]
  have hqx : x ≤ s.q := by nlinarith [mul_le_mul_of_nonneg_left hpr hq0]
  have hq : 1 < s.q * 2 ^ h := lt_of_lt_of_le hgt
    (mul_le_mul_of_nonneg_right hqx (by positivity))
  have hw := (hk s.q s.hq s.wP s.memP).2.2.2 h h1 hq
  have hkr : (0 : ℝ) ≤ (k : ℝ) - 2 * h := by
    have : 2 * h ≤ k := by omega
    have : (2 * h : ℝ) ≤ k := by exact_mod_cast this
    linarith
  by_contra hne
  have := s.softLt (lt_of_le_of_ne hy1 hne)
  rw [hA] at this
  nlinarith

/-- **Answer 11.12 (ii)** (Tirole, p. 456: "if `x_{n−2} < 1/2`, the soft incumbent must
randomize between preying and acquiescing, so that `x_{n−1} = 1/2`"). With `k + 1` markets
left, `(k + 2)/2 = h + 1`, `h ≥ 1` and `0 < x < 1/2^h`, in every equilibrium the posterior
after predation is exactly `1/2^h`. -/
theorem answer_11_12_soft_target {k h : ℕ} (hh : (k + 2) / 2 = h + 1) (h1 : 1 ≤ h) {x : ℝ}
    (hx0 : 0 < x) (s : CSStage (csVals k) x)
    (hlt : x * 2 ^ h < 1) : s.q * 2 ^ h = 1 ∧ 0 < s.y ∧ s.y < 1 := by
  have hk := csBounds k
  have hA := csStage_wA hk s
  have hb := s.bayes
  have hy0 := s.hy.1
  have hy1 := s.hy.2
  have hq0 := s.hq.1
  have hq1 := s.hq.2
  have hkr : (0 : ℝ) ≤ (k : ℝ) - 2 * h := by
    have : 2 * h ≤ k := by omega
    have : (2 * h : ℝ) ≤ k := by exact_mod_cast this
    linarith
  have h2h : (2 : ℝ) ≤ 2 ^ h := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ h := pow_le_pow_right₀ (by norm_num) h1
  -- a posterior above `1/2^h` makes predation strictly profitable
  have hstrict : 1 < s.q * 2 ^ h → s.y = 1 := by
    intro hq
    have hw := (hk s.q s.hq s.wP s.memP).2.2.2 h h1 hq
    by_contra hne
    have := s.softLt (lt_of_le_of_ne hy1 hne)
    rw [hA] at this
    nlinarith
  have hypos : 0 < s.y := by
    by_contra hn
    have hy : s.y = 0 := le_antisymm (not_lt.1 hn) hy0
    rw [hy] at hb
    have hq : s.q = 1 := by
      have : (s.q - 1) * x = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
    have := hstrict (by rw [hq]; linarith)
    linarith
  have hge : 1 ≤ s.q * 2 ^ h := by
    by_contra hn
    have hP := s.softPos hypos
    rw [hA] at hP
    have hC := (hk s.q s.hq s.wP s.memP).2.2.1 h (not_le.1 hn)
    have hkr' : (k : ℝ) - 2 * h ≤ 1 := by
      have : k ≤ 2 * h + 1 := by omega
      have : (k : ℝ) ≤ 2 * h + 1 := by exact_mod_cast this
      linarith
    have : max (0 : ℝ) ((k : ℝ) - 2 * h) ≤ 1 := max_le (by norm_num) hkr'
    nlinarith
  have hylt : s.y < 1 := by
    by_contra hn
    have hy : s.y = 1 := le_antisymm hy1 (not_lt.1 hn)
    rw [hy] at hb
    have hqx : s.q = x := by linarith
    rw [hqx] at hge
    linarith
  refine ⟨le_antisymm (not_lt.1 fun hq => ?_) hge, hypos, hylt⟩
  have := hstrict hq
  linarith

/-- **Answer 11.12 (ii), the algebra at date `n − 2`** (Tirole, p. 456). Bayes' rule
`1/2 = (1 − x)y/((1 − x)y + x)` means `(1 − x)y = x`; and then the entrant's condition
`(−1)[x + (1 − x)y] + (1)[(1 − x)(1 − y)] ≥ 0` is `x ≤ 1/4`. -/
theorem answer_11_12_algebra {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hx1 : x < 1) :
    ((1 - x) * y / ((1 - x) * y + x) = 1 / 2 ↔ (1 - x) * y = x) ∧
      ((1 - x) * y = x →
        (0 ≤ (-1) * (x + (1 - x) * y) + 1 * ((1 - x) * (1 - y)) ↔ x ≤ 1 / 4)) := by
  have hd : 0 < (1 - x) * y + x := by nlinarith
  refine ⟨?_, fun h => ?_⟩
  · rw [div_eq_iff hd.ne']
    constructor <;> intro h <;> linarith
  · constructor <;> intro h' <;> nlinarith

/-- **Answer 11.12 (ii), date `n − 2`** (Tirole, p. 456). With three markets left: if
`x > 1/2` the soft incumbent preys for sure; if `0 < x < 1/2` it randomises, preying with
probability `x/(1 − x)` so that the posterior after predation is `1/2`; the entrant enters if
`x < 1/4`, stays out if `x > 1/4`, and is indifferent at `x = 1/4`. -/
theorem answer_11_12_date_n_minus_2 {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (s : CSStage (csVals 2) x) :
    (1 / 2 < x → s.y = 1) ∧ (0 < x → x < 1 / 2 → s.q = 1 / 2 ∧ s.y = x / (1 - x)) ∧
      (x < 1 / 4 → s.e = 1) ∧ (1 / 4 < x → s.e = 0) ∧ (x = 1 / 4 → csGain x s.y = 0) := by
  have hh : (2 + 2) / 2 = 1 + 1 := rfl
  obtain ⟨hE, hO⟩ := exercise_11_12_ii 2 hx s
  have htarget : 0 < x → x < 1 / 2 → s.q = 1 / 2 ∧ s.y = x / (1 - x) := by
    intro h0 h1
    obtain ⟨hq, -, -⟩ := answer_11_12_soft_target hh le_rfl h0 s (by norm_num; linarith)
    have hq' : s.q = 1 / 2 := by norm_num at hq; linarith
    refine ⟨hq', ?_⟩
    have hb := s.bayes
    rw [hq'] at hb
    rw [eq_div_iff (by linarith)]
    linarith
  refine ⟨fun h => answer_11_12_soft_prey hh le_rfl hx s (by norm_num; linarith), htarget,
    fun h => hE (by norm_num; linarith), fun h => hO (by norm_num; linarith), fun h => ?_⟩
  obtain ⟨-, hy⟩ := htarget (by rw [h]; norm_num) (by rw [h]; norm_num)
  rw [hy, h, csGain]
  norm_num

/-- **Figure 11.12** (Tirole, p. 440). The payoffs of one market: no entry gives the incumbent
`3/4` (the entrant `0`); entry and predation `(−1, −1)`; entry and acquiescence `(0, 1)`. The
entrant's gain from entry is `(−1)·Pr(predation) + 1·Pr(acquiescence)`, and the tough
incumbent (payoff `1/2` from preying) strictly prefers to prey in a single market. -/
theorem figure_11_12 (x y : ℝ) :
    csGain x y = (-1) * (x + (1 - x) * y) + 1 * ((1 - x) * (1 - y)) ∧ (0 : ℝ) < 1 / 2 := by
  refine ⟨?_, by norm_num⟩
  unfold csGain; ring

/-- Membership in `csVals (k + 1) x` from the data of a stage equilibrium. -/
theorem mem_csVals_of {k : ℕ} {x v : ℝ} (e y q wP wA wO : ℝ) (he : e ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hb : q * (x + (1 - x) * y) = x)
    (hP : wP ∈ csVals k q) (hA : wA ∈ csVals k 0) (hO : wO ∈ csVals k x)
    (h1 : 0 < e → 0 ≤ csGain x y) (h2 : e < 1 → csGain x y ≤ 0) (h3 : 0 < y → wA ≤ -1 + wP)
    (h4 : y < 1 → -1 + wP ≤ wA)
    (hv : e * (y * (-1 + wP) + (1 - y) * wA) + (1 - e) * (3 / 4 + wO) = v) :
    v ∈ csVals (k + 1) x :=
  ⟨⟨e, y, q, wP, wA, wO, he, hy, hq, hb, hP, hA, hO, h1, h2, h3, h4⟩, hv⟩

theorem cs_mem_1_1 : (3 / 4 : ℝ) ∈ csVals 1 1 :=
  mem_csVals_of 0 0 1 0 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl
    (fun h => by norm_num at h) (fun _ => by norm_num [csGain]) (fun h => by norm_num at h)
    (fun _ => by norm_num) (by norm_num)

theorem cs_mem_1_half : (3 / 4 : ℝ) ∈ csVals 1 (1 / 2) :=
  mem_csVals_of 0 0 1 0 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl
    (fun h => by norm_num at h) (fun _ => by norm_num [csGain]) (fun h => by norm_num at h)
    (fun _ => by norm_num) (by norm_num)

theorem cs_mem_1_c : (0 : ℝ) ∈ csVals 1 (3 / 16) :=
  mem_csVals_of 1 0 1 0 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl
    (fun _ => by norm_num [csGain]) (fun h => by norm_num at h) (fun h => by norm_num at h)
    (fun _ => by norm_num) (by norm_num)

/-- With two markets left and `x = 1/2` the entrant may mix so that the soft incumbent gets
`1` (entry with probability `1/3`). -/
theorem cs_mem_2_half_one : (1 : ℝ) ∈ csVals 2 (1 / 2) :=
  mem_csVals_of (1 / 3) 0 1 (3 / 4) 0 (3 / 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) cs_mem_1_1 (zero_mem_csVals 1) cs_mem_1_half
    (fun _ => by norm_num [csGain]) (fun _ => by norm_num [csGain]) (fun h => by norm_num at h)
    (fun _ => by norm_num) (by norm_num)

/-- With two markets left and `x = 1/2` the entrant may mix so that the soft incumbent gets
`1/4` (entry with probability `5/6`). -/
theorem cs_mem_2_half_quarter : (1 / 4 : ℝ) ∈ csVals 2 (1 / 2) :=
  mem_csVals_of (5 / 6) 0 1 (3 / 4) 0 (3 / 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) cs_mem_1_1 (zero_mem_csVals 1) cs_mem_1_half
    (fun _ => by norm_num [csGain]) (fun _ => by norm_num [csGain]) (fun h => by norm_num at h)
    (fun _ => by norm_num) (by norm_num)

theorem cs_mem_2_c : (0 : ℝ) ∈ csVals 2 (3 / 16) :=
  mem_csVals_of 1 0 1 (3 / 4) 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    cs_mem_1_1 (zero_mem_csVals 1) cs_mem_1_c
    (fun _ => by norm_num [csGain]) (fun h => by norm_num at h) (fun h => by norm_num at h)
    (fun _ => by norm_num) (by norm_num)

/-- With three markets left and `x = 1/2` the soft incumbent preys for sure (posterior stays
`1/2`, after which the next entrant mixes to give it `1`), the entrant stays out, and on the
path the next entrant mixes to give `1/4`: the soft incumbent's payoff is `3/4 + 1/4 = 1`.
The continuation after predation differs from the one after no entry at the same posterior. -/
theorem cs_mem_3_half : (1 : ℝ) ∈ csVals 3 (1 / 2) :=
  mem_csVals_of 0 1 (1 / 2) 1 0 (1 / 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) cs_mem_2_half_one (zero_mem_csVals 2) cs_mem_2_half_quarter
    (fun h => by norm_num at h) (fun _ => by norm_num [csGain]) (fun _ => by norm_num)
    (fun h => by norm_num at h) (by norm_num)

theorem cs_mem_3_c : (0 : ℝ) ∈ csVals 3 (3 / 16) :=
  mem_csVals_of 1 (3 / 13) (1 / 2) 1 0 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) cs_mem_2_half_one (zero_mem_csVals 2) cs_mem_2_c
    (fun _ => by norm_num [csGain]) (fun h => by norm_num at h) (fun _ => by norm_num)
    (fun _ => by norm_num) (by norm_num)

/-- An equilibrium of the first market of a four-market chain store with `x = 3/16`: entry, the
soft incumbent preying with probability `3/13` (posterior `1/2`). -/
noncomputable def csStage4 : CSStage (csVals 3) (3 / 16) where
  e := 1
  y := 3 / 13
  q := 1 / 2
  wP := 1
  wA := 0
  wO := 0
  he := by norm_num
  hy := by norm_num
  hq := by norm_num
  bayes := by norm_num
  memP := cs_mem_3_half
  memA := zero_mem_csVals 3
  memO := cs_mem_3_c
  entPos := fun _ => by norm_num [csGain]
  entLt := fun h => by norm_num at h
  softPos := fun _ => by norm_num
  softLt := fun _ => by norm_num

/-- **Answer 11.12, as printed, is false** (Tirole, p. 456: "More generally, entrant 1 stays out
if `x > 1/2^(n−1)` and enters if `x < 1/2^(n−1)`"). For every `n ≥ 4` the interval
`(1/2^(n−1), 1/2^⌈n/2⌉)` is nonempty and for every `x` in it entrant 1 of the `n`-market chain
store enters in every equilibrium. (One period of deterrence is worth `3/4 < 1`, the cost of
predation, so reputation is built only every other date and the true threshold is
`1/2^⌈n/2⌉`, `exercise_11_12_ii`.) -/
theorem answer_11_12_false (n : ℕ) (hn : 4 ≤ n) :
    (1 : ℝ) / 2 ^ (n - 1) < 1 / 2 ^ ((n + 1) / 2) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, 1 / 2 ^ (n - 1) < x → x < 1 / 2 ^ ((n + 1) / 2) →
        ∀ s : CSStage (csVals (n - 1)) x, s.e = 1 := by
  have hpos : ∀ m : ℕ, (0 : ℝ) < 2 ^ m := fun m => by positivity
  refine ⟨?_, fun x hx _ hlt s => ?_⟩
  · rw [div_lt_div_iff_of_pos_left one_pos (hpos _) (hpos _)]
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  · have hk : (n - 1 + 2) / 2 = (n + 1) / 2 := by omega
    have := (exercise_11_12_ii (n - 1) hx s).1
    rw [hk] at this
    apply this
    rw [lt_div_iff₀ (hpos _)] at hlt
    exact hlt

/-- **Answer 11.12, counterexample** (Tirole, p. 456). Four markets, `x = 3/16 > 1/8 =
1/2^(4−1)`: the printed rule says entrant 1 stays out, but an equilibrium exists
(`csStage4`) and in every equilibrium entrant 1 enters. -/
theorem answer_11_12_counterexample :
    (1 : ℝ) / 2 ^ (4 - 1) < 3 / 16 ∧ csStage4.e = 1 ∧
      ∀ s : CSStage (csVals 3) (3 / 16), s.e = 1 := by
  refine ⟨by norm_num, rfl, fun s => ?_⟩
  exact (exercise_11_12_ii 3 (by norm_num) s).1 (by norm_num)

/-- An equilibrium of the one-market chain store with `x = 3/4`: no entry. -/
def csStage1 : CSStage (csVals 0) (3 / 4) where
  e := 0
  y := 0
  q := 1
  wP := 0
  wA := 0
  wO := 0
  he := by norm_num
  hy := by norm_num
  hq := by norm_num
  bayes := by norm_num
  memP := rfl
  memA := rfl
  memO := rfl
  entPos := fun h => by norm_num at h
  entLt := fun _ => by norm_num [csGain]
  softPos := fun h => by norm_num at h
  softLt := fun _ => by norm_num

/-- **Answer 11.12, `n = 1`** (Tirole, p. 456). The general formula gives the threshold
`1/2^0 = 1`: with `x = 3/4 < 1` it says the entrant enters, but in every equilibrium it stays
out (the Answer's own one-entrant threshold `1/2` is right, `exercise_11_12_ii_one`). -/
theorem answer_11_12_false_one :
    (3 / 4 : ℝ) < 1 / 2 ^ (1 - 1) ∧ csStage1.e = 0 ∧ ∀ s : CSStage (csVals 0) (3 / 4), s.e = 0 := by
  refine ⟨by norm_num, rfl, fun s => ?_⟩
  exact (exercise_11_12_ii 0 (by norm_num) s).2 (by norm_num)

/-- **Answer 11.12** (Tirole, p. 456). The printed threshold `1/2^(n−1)` agrees with the true
one `1/2^⌈n/2⌉` exactly for `n = 2` and `n = 3`. -/
theorem answer_11_12_correct_n23 (n : ℕ) (hn : 1 ≤ n) :
    (n + 1) / 2 = n - 1 ↔ n = 2 ∨ n = 3 := by
  omega

/-- `if c then a else b = a` when `c` holds. -/
theorem pb_if_pos {c : Prop} [Decidable c] {α : Type*} {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

/-- `if c then a else b = b` when `c` fails. -/
theorem pb_if_neg {c : Prop} [Decidable c] {α : Type*} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

/-! ### §11.5.2 Sequential bargaining with incomplete information (pp. 440-441)

The seller offers `p₁`; if the buyer refuses, the seller offers `p₂(p₁)`; if that is refused
there is no trade. Utilities `(p₁, b − p₁)`, `(δ_s p₂, δ_b(b − p₂))`, `(δ_s s, 0)`. The buyer's
value is `b̲` or `b̄` with probability `1/2` each. The buyer follows Tirole's rules: in period 2
type `b` buys iff `p₂ ≤ b`; in period 1 it accepts iff (11.5) holds. -/

/-- **§11.5.2** (Tirole, p. 440). Bargaining parameters: `s < b̲ < b̄`, `b̲ > (b̄ + s)/2`,
discount factors `δ_s ∈ (0, 1]`, `δ_b ∈ (0, 1)`, and `b̲ > 0`. -/
structure BargParams where
  /-- Seller's value. -/
  s : ℝ
  /-- Low buyer value `b̲`. -/
  bl : ℝ
  /-- High buyer value `b̄`. -/
  bh : ℝ
  /-- Seller's discount factor. -/
  δs : ℝ
  /-- Buyer's discount factor. -/
  δb : ℝ
  hs : s < bl
  hb : bl < bh
  hhalf : (bh + s) / 2 < bl
  hbl : 0 < bl
  hδs0 : 0 < δs
  hδs1 : δs ≤ 1
  hδb0 : 0 < δb
  hδb1 : δb < 1

/-- A concrete bargaining game: `s = 0`, `b̲ = 2`, `b̄ = 3`, `δ_s = δ_b = 1/2`. -/
noncomputable def bargExample : BargParams where
  s := 0
  bl := 2
  bh := 3
  δs := 1 / 2
  δb := 1 / 2
  hs := by norm_num
  hb := by norm_num
  hhalf := by norm_num
  hbl := by norm_num
  hδs0 := by norm_num
  hδs1 := by norm_num
  hδb0 := by norm_num
  hδb1 := by norm_num

/-- `b̃ = δ_b b̲ + (1 − δ_b) b̄` (Tirole, p. 441). -/
noncomputable def BargParams.bt (B : BargParams) : ℝ := B.δb * B.bl + (1 - B.δb) * B.bh

/-- **(11.5)** The buyer of value `b` accepts `p₁` when the seller's second offer would be `r`:
`b − p₁ ≥ δ_b max(b − r, 0)`. -/
abbrev bAcc (B : BargParams) (r b p1 : ℝ) : Prop := B.δb * max (b - r) 0 ≤ b - p1

/-- The seller's second-period revenue (before discounting) from offer `r` when it believes the
buyer is `b̄` with probability `μ` (type `b` buys iff `r ≤ b`; otherwise the seller keeps the
good worth `s`). -/
noncomputable def secRev (B : BargParams) (μ r : ℝ) : ℝ :=
  μ * (if r ≤ B.bh then r else B.s) + (1 - μ) * (if r ≤ B.bl then r else B.s)

/-- The seller's expected payoff from the first offer `p₁` given the second-offer rule `p₂`. -/
noncomputable def bargU (B : BargParams) (p2 : ℝ → ℝ) (p1 : ℝ) : ℝ :=
  1 / 2 * (if bAcc B (p2 p1) B.bh p1 then p1
    else B.δs * (if p2 p1 ≤ B.bh then p2 p1 else B.s)) +
  1 / 2 * (if bAcc B (p2 p1) B.bl p1 then p1
    else B.δs * (if p2 p1 ≤ B.bl then p2 p1 else B.s))

/-- Bayes' rule for the seller's posterior `μ` on `b̄` after the first offer `p₁` is refused:
`1/2` if both types refuse, `1` if only `b̄` refuses, `0` if only `b̲` refuses, free in
`[0, 1]` if nobody refuses. -/
def BargBayes (B : BargParams) (p2 : ℝ → ℝ) (μ p1 : ℝ) : Prop :=
  μ ∈ Set.Icc (0 : ℝ) 1 ∧
    (¬ bAcc B (p2 p1) B.bh p1 → ¬ bAcc B (p2 p1) B.bl p1 → μ = 1 / 2) ∧
    (¬ bAcc B (p2 p1) B.bh p1 → bAcc B (p2 p1) B.bl p1 → μ = 1) ∧
    (bAcc B (p2 p1) B.bh p1 → ¬ bAcc B (p2 p1) B.bl p1 → μ = 0)

/-- **Perfect Bayesian equilibrium of the bargaining game** (Tirole, p. 441): after every first
offer the posterior follows Bayes' rule and the second offer is optimal given it, and the first
offer is optimal; the buyer follows Tirole's acceptance rules. -/
def IsBargPBE (B : BargParams) (p1 : ℝ) (p2 μ : ℝ → ℝ) : Prop :=
  (∀ q, BargBayes B p2 (μ q) q) ∧ (∀ q r, secRev B (μ q) r ≤ secRev B (μ q) (p2 q)) ∧
    ∀ q, bargU B p2 q ≤ bargU B p2 p1

/-- **Claim, step (1)** (Tirole, p. 441). In the second period type `b` buys iff `p₂ ≤ b`:
buying gives `b − p₂`, refusing `0`; the preference is strict unless `p₂ = b`. -/
theorem claim_11_5_g (b p2 : ℝ) : (0 ≤ b - p2 ↔ p2 ≤ b) ∧ (p2 < b → 0 < b - p2) ∧
    (b < p2 → b - p2 < 0) :=
  ⟨sub_nonneg, sub_pos.2, sub_neg.2⟩

/-- **Equation (11.5)** (Tirole, p. 441). If the buyer refuses `p₁` and the seller then offers
`r`, the buyer's (discounted) payoff from the second period is `δ_b max(b − r, 0)`; so type `b`
(weakly) prefers to accept `p₁` iff `b − p₁ ≥ δ_b max(b − r, 0)`. -/
theorem eq_11_5 (B : BargParams) (r b p1 : ℝ) :
    B.δb * (if r ≤ b then b - r else 0) = B.δb * max (b - r) 0 ∧
      (bAcc B r b p1 ↔ B.δb * max (b - r) 0 ≤ b - p1) := by
  refine ⟨?_, Iff.rfl⟩
  congr 1
  split_ifs with h
  · exact (max_eq_left (by linarith)).symm
  · exact (max_eq_right (by linarith)).symm

/-- **Claim** (Tirole, p. 441). If the buyer of type `b̲` accepts `p₁`, then a fortiori so does
type `b̄` (with the same continuation offer `r`). -/
theorem claim_11_5_h (B : BargParams) {r p1 : ℝ} (h : bAcc B r B.bl p1) : bAcc B r B.bh p1 := by
  unfold bAcc at *
  have hδ := B.hδb1
  have hδ0 := B.hδb0
  have hb := B.hb
  have hm : max (B.bh - r) 0 ≤ max (B.bl - r) 0 + (B.bh - B.bl) := by
    rcases le_total (B.bh - r) 0 with h1 | h1
    · rw [max_eq_right h1]; have := le_max_right (B.bl - r) 0; linarith
    · rw [max_eq_left h1]; have := le_max_left (B.bl - r) 0; linarith
  nlinarith [mul_le_mul_of_nonneg_left hm hδ0.le]

/-- **Claim, step (2)** (Tirole, p. 441). After a refusal that has positive probability, the
seller's posterior probability of `b̄` is at most `1/2`. (If nobody refuses the posterior is
not restricted by Bayes' rule.) -/
theorem claim_11_5_i (B : BargParams) {p2 : ℝ → ℝ} {μ q : ℝ} (hB : BargBayes B p2 μ q)
    (hr : ¬ bAcc B (p2 q) B.bh q ∨ ¬ bAcc B (p2 q) B.bl q) : μ ≤ 1 / 2 := by
  obtain ⟨-, h1, h2, h3⟩ := hB
  by_cases hh : bAcc B (p2 q) B.bh q
  · have hl : ¬ bAcc B (p2 q) B.bl q := hr.resolve_left (not_not.2 hh)
    rw [h3 hh hl]; norm_num
  · by_cases hl : bAcc B (p2 q) B.bl q
    · exact absurd (claim_11_5_h B hl) hh
    · rw [h1 hh hl]

/-- `secRev` at the price `b̲`: both types buy. -/
theorem secRev_bl (B : BargParams) (μ : ℝ) : secRev B μ B.bl = B.bl := by
  unfold secRev
  rw [pb_if_pos B.hb.le, pb_if_pos le_rfl]
  ring

/-- **Claim, step (3)** (Tirole, p. 441). With a single offer, if the seller's probability of
`b̄` is at most `1/2` (in particular the uniform prior: the assumption `b̲ > (b̄ + s)/2`), its
unique optimal price is `b̲`. -/
theorem claim_11_5_j (B : BargParams) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1 / 2) {r : ℝ}
    (hr : r ≠ B.bl) : secRev B μ r < secRev B μ B.bl := by
  rw [secRev_bl]
  unfold secRev
  have hs := B.hs
  have hb := B.hb
  have hh := B.hhalf
  rcases lt_or_gt_of_ne hr with h | h
  · rw [pb_if_pos (by linarith), pb_if_pos h.le]; linarith
  · rw [pb_if_neg (not_le.2 h)]
    by_cases h2 : r ≤ B.bh
    · rw [pb_if_pos h2]; nlinarith
    · rw [pb_if_neg h2]; linarith

/-- **Claim, step (4)** (Tirole, p. 441). Forecasting the second offer `b̲`, type `b̲` accepts
`p₁` iff `p₁ ≤ b̲` and type `b̄` accepts iff `b̄ − p₁ ≥ δ_b(b̄ − b̲)`, i.e.
`p₁ ≤ b̃ = δ_b b̲ + (1 − δ_b) b̄`. -/
theorem claim_11_5_k (B : BargParams) (p1 : ℝ) :
    (bAcc B B.bl B.bl p1 ↔ p1 ≤ B.bl) ∧ (bAcc B B.bl B.bh p1 ↔ p1 ≤ B.bt) := by
  unfold bAcc BargParams.bt
  have hb := B.hb
  rw [sub_self, max_self, mul_zero, max_eq_left (by linarith)]
  constructor <;> constructor <;> intro h <;> linarith

theorem bt_gt (B : BargParams) : B.bl < B.bt := by
  unfold BargParams.bt; nlinarith [B.hδb1, B.hb]

/-- The seller's first-period payoff when the second offer is `b̲` after every refused first
offer: `p₁` for `p₁ ≤ b̲`, `(p₁ + δ_s b̲)/2` for `b̲ < p₁ ≤ b̃`, `δ_s b̲` above `b̃`. -/
noncomputable def bargUstar (B : BargParams) (p1 : ℝ) : ℝ :=
  if p1 ≤ B.bl then p1 else if p1 ≤ B.bt then (p1 + B.δs * B.bl) / 2 else B.δs * B.bl

/-- **Equation (11.6)** (Tirole, p. 441). The seller's best first offer is `b̲` (accepted by
both types) or `b̃` (accepted by `b̄`, with `b̲` buying at `b̲` in period 2), according as `b̲`
is greater or less than `(b̃ + δ_s b̲)/2`: the maximal payoff is `max(b̲, (b̃ + δ_s b̲)/2)` and
it is attained exactly at those offers. -/
theorem eq_11_6 (B : BargParams) :
    bargUstar B B.bl = B.bl ∧ bargUstar B B.bt = (B.bt + B.δs * B.bl) / 2 ∧
      (∀ q, bargUstar B q ≤ max B.bl ((B.bt + B.δs * B.bl) / 2)) ∧
      ∀ q, (∀ r, bargUstar B r ≤ bargUstar B q) ↔
        (q = B.bl ∧ (B.bt + B.δs * B.bl) / 2 ≤ B.bl) ∨
          (q = B.bt ∧ B.bl ≤ (B.bt + B.δs * B.bl) / 2) := by
  have hbt := bt_gt B
  have hδ1 := B.hδs1
  have hδ0 := B.hδs0
  have hbl := B.hbl
  have hsl : B.δs * B.bl ≤ B.bl := by nlinarith
  have h1 : bargUstar B B.bl = B.bl := by unfold bargUstar; rw [pb_if_pos le_rfl]
  have h2 : bargUstar B B.bt = (B.bt + B.δs * B.bl) / 2 := by
    unfold bargUstar; rw [pb_if_neg (not_le.2 hbt), pb_if_pos le_rfl]
  have hle : ∀ q, bargUstar B q ≤ max B.bl ((B.bt + B.δs * B.bl) / 2) := by
    intro q
    unfold bargUstar
    split_ifs with ha hb
    · exact le_trans ha (le_max_left _ _)
    · exact le_trans (by linarith) (le_max_right _ _)
    · exact le_trans hsl (le_max_left _ _)
  -- strict below the maximum away from `b̲` and `b̃`
  have hlt : ∀ q, q ≠ B.bl → q ≠ B.bt → bargUstar B q < max B.bl ((B.bt + B.δs * B.bl) / 2) := by
    intro q hq1 hq2
    unfold bargUstar
    split_ifs with ha hb
    · exact lt_of_lt_of_le (lt_of_le_of_ne ha hq1) (le_max_left _ _)
    · exact lt_of_lt_of_le (by linarith [lt_of_le_of_ne hb hq2]) (le_max_right _ _)
    · exact lt_of_lt_of_le (by linarith : B.δs * B.bl < (B.bt + B.δs * B.bl) / 2)
        (le_max_right _ _)
  refine ⟨h1, h2, hle, fun q => ⟨fun hq => ?_, fun hq => ?_⟩⟩
  · have hm : max B.bl ((B.bt + B.δs * B.bl) / 2) ≤ bargUstar B q :=
      max_le (h1 ▸ hq B.bl) (h2 ▸ hq B.bt)
    by_cases hq1 : q = B.bl
    · left; refine ⟨hq1, ?_⟩; rw [hq1, h1] at hm; exact le_trans (le_max_right _ _) hm
    · by_cases hq2 : q = B.bt
      · right; refine ⟨hq2, ?_⟩; rw [hq2, h2] at hm; exact le_trans (le_max_left _ _) hm
      · exact absurd hm (not_le.2 (hlt q hq1 hq2))
  · intro r
    rcases hq with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · rw [h1]; exact le_trans (hle r) (max_le le_rfl h)
    · rw [h2]; exact le_trans (hle r) (max_le h le_rfl)

/-- In any PBE the second offer after any first offer is at least `b̲` (any lower price earns
less than `b̲`, which both types accept). -/
theorem bargPBE_p2_ge {B : BargParams} {p1 : ℝ} {p2 μ : ℝ → ℝ} (h : IsBargPBE B p1 p2 μ)
    (q : ℝ) : B.bl ≤ p2 q := by
  by_contra hn
  have hlt := not_le.1 hn
  have := h.2.1 q B.bl
  rw [secRev_bl] at this
  unfold secRev at this
  rw [pb_if_pos (by linarith [B.hb]), pb_if_pos hlt.le] at this
  linarith

/-- In any PBE, after a first offer above `b̲` the second offer is `b̲`. -/
theorem bargPBE_p2_eq {B : BargParams} {p1 : ℝ} {p2 μ : ℝ → ℝ} (h : IsBargPBE B p1 p2 μ)
    {q : ℝ} (hq : B.bl < q) : p2 q = B.bl := by
  have hnl : ¬ bAcc B (p2 q) B.bl q := by
    unfold bAcc
    intro ha
    have : 0 ≤ B.δb * max (B.bl - p2 q) 0 := mul_nonneg B.hδb0.le (le_max_right _ _)
    linarith
  have hμ := claim_11_5_i B (h.1 q) (Or.inr hnl)
  by_contra hne
  have := claim_11_5_j B (h.1 q).1.1 hμ hne
  linarith [h.2.1 q B.bl]

/-- In any PBE the seller's payoff from every first offer is `bargUstar`. -/
theorem bargPBE_U {B : BargParams} {p1 : ℝ} {p2 μ : ℝ → ℝ} (h : IsBargPBE B p1 p2 μ) (q : ℝ) :
    bargU B p2 q = bargUstar B q := by
  have hb := B.hb
  have hδ0 := B.hδb0
  have hδ1 := B.hδb1
  unfold bargU bargUstar
  by_cases hq : q ≤ B.bl
  · have hge := bargPBE_p2_ge h q
    have hl : bAcc B (p2 q) B.bl q := by
      unfold bAcc; rw [max_eq_right (by linarith)]; linarith
    have hh : bAcc B (p2 q) B.bh q := claim_11_5_h B hl
    rw [pb_if_pos hh, pb_if_pos hl, pb_if_pos hq]; ring
  · have hq' := not_le.1 hq
    have he := bargPBE_p2_eq h hq'
    rw [he, pb_if_neg hq]
    have hk := claim_11_5_k B q
    have hl : ¬ bAcc B B.bl B.bl q := by rw [hk.1]; exact hq
    by_cases ht : q ≤ B.bt
    · rw [pb_if_pos (hk.2.2 ht), pb_if_neg hl, pb_if_pos le_rfl, pb_if_pos ht]; ring
    · rw [pb_if_neg (by rw [hk.2]; exact ht), pb_if_neg hl, pb_if_pos hb.le, pb_if_pos le_rfl,
        pb_if_neg ht]
      ring

/-- **Claim** (Tirole, p. 441: "the game has a unique perfect Bayesian equilibrium"), precise
form. If `b̲ ≠ (b̃ + δ_s b̲)/2`, every PBE has the same first offer (`b̲` if
`b̲ > (b̃ + δ_s b̲)/2`, `b̃` otherwise), the same second offer `b̲` after every first offer
above `b̲`, and the same payoff from every first offer. -/
theorem claim_11_5_l {B : BargParams} (hne : B.bl ≠ (B.bt + B.δs * B.bl) / 2) {p1 : ℝ}
    {p2 μ : ℝ → ℝ} (h : IsBargPBE B p1 p2 μ) :
    p1 = (if (B.bt + B.δs * B.bl) / 2 < B.bl then B.bl else B.bt) ∧
      (∀ q, B.bl < q → p2 q = B.bl) ∧ ∀ q, bargU B p2 q = bargUstar B q := by
  have hU := bargPBE_U h
  have hopt : ∀ r, bargUstar B r ≤ bargUstar B p1 := fun r => by
    rw [← hU, ← hU]; exact h.2.2 r
  refine ⟨?_, fun q hq => bargPBE_p2_eq h hq, hU⟩
  rcases ((eq_11_6 B).2.2.2 p1).1 hopt with ⟨rfl, h1⟩ | ⟨rfl, h1⟩
  · rw [pb_if_pos (lt_of_le_of_ne h1 (Ne.symm hne))]
  · rw [pb_if_neg (not_lt.2 h1)]

/-- The posterior of the equilibrium constructed in `claim_11_5_l_exists`. -/
noncomputable def bargMu (B : BargParams) (q : ℝ) : ℝ := if B.bt < q then 1 / 2 else 0

/-- The equilibrium second offer `b̲` satisfies Bayes' rule with `bargMu` and is optimal. -/
theorem bargPBE_of {B : BargParams} {p1 : ℝ} (hp1 : ∀ r, bargUstar B r ≤ bargUstar B p1) :
    IsBargPBE B p1 (fun _ => B.bl) (bargMu B) := by
  have hk := claim_11_5_k B
  have hbt := bt_gt B
  have hU : ∀ q, bargU B (fun _ => B.bl) q = bargUstar B q := by
    intro q
    unfold bargU bargUstar
    simp only
    by_cases hq : q ≤ B.bl
    · rw [pb_if_pos ((hk q).2.2 (le_trans hq hbt.le)), pb_if_pos ((hk q).1.2 hq), pb_if_pos hq]
      ring
    · have hl : ¬ bAcc B B.bl B.bl q := by rw [(hk q).1]; exact hq
      rw [pb_if_neg hq]
      by_cases ht : q ≤ B.bt
      · rw [pb_if_pos ((hk q).2.2 ht), pb_if_neg hl, pb_if_pos le_rfl, pb_if_pos ht]; ring
      · rw [pb_if_neg (by rw [(hk q).2]; exact ht), pb_if_neg hl, pb_if_pos B.hb.le,
          pb_if_pos le_rfl, pb_if_neg ht]
        ring
  refine ⟨fun q => ⟨?_, fun hh hl => ?_, fun hh hl => ?_, fun hh hl => ?_⟩, fun q r => ?_,
    fun q => by rw [hU, hU]; exact hp1 q⟩
  · unfold bargMu; split_ifs <;> norm_num
  · simp only at hh hl
    rw [(hk q).2] at hh
    unfold bargMu; rw [pb_if_pos (not_le.1 hh)]
  · simp only at hh hl
    exact absurd ((hk q).2.2 (le_trans ((hk q).1.1 hl) hbt.le)) hh
  · simp only at hh hl
    unfold bargMu; rw [pb_if_neg (not_lt.2 ((hk q).2.1 hh))]
  · have hμ0 : 0 ≤ bargMu B q := by unfold bargMu; split_ifs <;> norm_num
    have hμ : bargMu B q ≤ 1 / 2 := by unfold bargMu; split_ifs <;> norm_num
    by_cases hr : r = B.bl
    · rw [hr]
    · exact (claim_11_5_j B hμ0 hμ hr).le

/-- **Claim** (Tirole, p. 441), existence. The assessment "first offer `b̲` if
`b̲ ≥ (b̃ + δ_s b̲)/2`, else `b̃`; second offer `b̲` after every first offer; posterior `1/2`
after a refused offer above `b̃` and `0` otherwise" is a PBE. -/
theorem claim_11_5_l_exists (B : BargParams) :
    IsBargPBE B (if (B.bt + B.δs * B.bl) / 2 ≤ B.bl then B.bl else B.bt) (fun _ => B.bl)
      (bargMu B) := by
  apply bargPBE_of
  have h6 := (eq_11_6 B).2.2.2
  split_ifs with h
  · exact (h6 _).2 (Or.inl ⟨rfl, h⟩)
  · exact (h6 _).2 (Or.inr ⟨rfl, (not_le.1 h).le⟩)

/-- **Claim** (Tirole, p. 441), the literal uniqueness is false: off the equilibrium path
(after a first offer `p₁ ≤ b̲`, which both types accept) Bayes' rule does not restrict the
posterior, and with posterior `1` the seller's second offer is `b̄`. So there are two PBE with
different second-offer rules (and beliefs) but the same outcome. -/
theorem claim_11_5_l_not_unique (B : BargParams) :
    ∃ p1 p2 μ p2' μ', IsBargPBE B p1 p2 μ ∧ IsBargPBE B p1 p2' μ' ∧ p2 B.bl ≠ p2' B.bl := by
  have hk := claim_11_5_k B
  have hbt := bt_gt B
  have hb := B.hb
  set p1 := if (B.bt + B.δs * B.bl) / 2 ≤ B.bl then B.bl else B.bt with hp1
  set p2' : ℝ → ℝ := fun q => if q ≤ B.bl then B.bh else B.bl with hp2'
  set μ' : ℝ → ℝ := fun q => if q ≤ B.bl then 1 else bargMu B q with hμ'
  have hE := claim_11_5_l_exists B
  refine ⟨p1, fun _ => B.bl, bargMu B, p2', μ', hE, ?_, by simp [hp2', hb.ne]⟩
  -- the second equilibrium agrees with the first above `b̲`
  have hacc : ∀ q, q ≤ B.bl → bAcc B (p2' q) B.bh q ∧ bAcc B (p2' q) B.bl q := by
    intro q hq
    simp only [hp2', pb_if_pos hq]
    unfold bAcc
    rw [sub_self, max_self, mul_zero, max_eq_right (by linarith)]
    constructor <;> linarith
  have hU : ∀ q, bargU B p2' q = bargU B (fun _ => B.bl) q := by
    intro q
    by_cases hq : q ≤ B.bl
    · obtain ⟨hh, hl⟩ := hacc q hq
      have hl' := (hk q).1.2 hq
      have hh' := (hk q).2.2 (le_trans hq hbt.le)
      unfold bargU
      rw [pb_if_pos hh, pb_if_pos hl]
      simp only
      rw [pb_if_pos hh', pb_if_pos hl']
    · unfold bargU
      simp only [hp2', pb_if_neg hq]
  obtain ⟨hB, hS, hO⟩ := hE
  refine ⟨fun q => ?_, fun q r => ?_, fun q => by rw [hU, hU]; exact hO q⟩
  · by_cases hq : q ≤ B.bl
    · obtain ⟨hh, hl⟩ := hacc q hq
      refine ⟨by simp only [hμ', pb_if_pos hq]; norm_num, fun h => absurd hh h,
        fun h => absurd hh h, fun _ h => absurd hl h⟩
    · have := hB q
      unfold BargBayes at this ⊢
      simp only [hp2', hμ', pb_if_neg hq] at this ⊢
      exact this
  · by_cases hq : q ≤ B.bl
    · simp only [hp2', hμ', pb_if_pos hq]
      unfold secRev
      rw [pb_if_pos le_rfl]
      simp only [sub_self, zero_mul, add_zero, one_mul]
      split_ifs with h1
      · exact h1
      · linarith [B.hs]
    · have := hS q r
      simp only [hp2', hμ', pb_if_neg hq] at this ⊢
      exact this

/-- **Claim** (Tirole, p. 441), the tie. If `b̲ = (b̃ + δ_s b̲)/2` the seller is indifferent and
both first offers `b̲` and `b̃` are PBE first offers. -/
theorem claim_11_5_l_tie {B : BargParams} (heq : B.bl = (B.bt + B.δs * B.bl) / 2) :
    IsBargPBE B B.bl (fun _ => B.bl) (bargMu B) ∧ IsBargPBE B B.bt (fun _ => B.bl) (bargMu B) := by
  have h6 := (eq_11_6 B).2.2.2
  exact ⟨bargPBE_of ((h6 _).2 (Or.inl ⟨rfl, heq.symm.le⟩)),
    bargPBE_of ((h6 _).2 (Or.inr ⟨rfl, heq.le⟩))⟩

/-- A bargaining game with the tie `b̲ = (b̃ + δ_s b̲)/2`: `s = 0`, `b̲ = 2`, `b̄ = 3`,
`δ_b = 1/2` (so `b̃ = 5/2`), `δ_s = 3/4`. -/
noncomputable def bargTie : BargParams where
  s := 0
  bl := 2
  bh := 3
  δs := 3 / 4
  δb := 1 / 2
  hs := by norm_num
  hb := by norm_num
  hhalf := by norm_num
  hbl := by norm_num
  hδs0 := by norm_num
  hδs1 := by norm_num
  hδb0 := by norm_num
  hδb1 := by norm_num

theorem bargTie_tie : bargTie.bl = (bargTie.bt + bargTie.δs * bargTie.bl) / 2 := by
  norm_num [bargTie, BargParams.bt]

/-- In `bargExample` (`b̃ = 5/2`, `(b̃ + δ_s b̲)/2 = 7/4 < 2 = b̲`) the seller's first offer in
every PBE is `b̲`, accepted by both types. -/
theorem bargExample_offer {p1 : ℝ} {p2 μ : ℝ → ℝ} (h : IsBargPBE bargExample p1 p2 μ) :
    p1 = 2 := by
  have hne : bargExample.bl ≠ (bargExample.bt + bargExample.δs * bargExample.bl) / 2 := by
    norm_num [bargExample, BargParams.bt]
  have := (claim_11_5_l hne h).1
  rw [this, pb_if_pos (by norm_num [bargExample, BargParams.bt])]
  rfl

end TIO.GameTheoryManual

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Warranty as a signal of quality (§11.5.3) and signal jamming (§11.5.4)

Tirole, §11.5.3-§11.5.4 with equations (11.7)-(11.14) and footnotes 24-27 (pp. 441-444).

* **Warranty** (`WarrParams`): the seller knows the probability `q` (Tirole's `Π`) that the
  product works, `q ∈ [Π̲, Π̄]`; a contract `c = (p, g)` (price, indemnity) gives the buyer
  `μ u(I₁ − p) + (1 − μ) u(I₂ − p + g)` at posterior mean `μ` (`warrEU`; it depends on the
  beliefs only through their mean, `warrEU_mean`) and the seller `p − (1 − q)g`. Complete
  information: a contract is Pareto optimal iff it insures fully, `g = g₀ = I₁ − I₂`
  (`claim_11_5_m`); under `g₀` the buyer does not care about `q` (`footnote_11_24`) and accepts
  iff `p ≤ p₀` (`claim_11_5_n`); `c₀ = (p₀, g₀)` is Pareto optimal for every `q`
  (`claim_11_5_o`) and a contract the seller prefers to `c₀` gives the buyer negative surplus
  (`claim_11_5_o_negative`). PBE (`IsWarrPBE`): (11.7)-(11.10) (`eq_11_7` .. `eq_11_10`), their
  contradiction (`claim_11_5_p`), so in every PBE every type offers `c₀` and it is accepted
  (`claim_11_5_p_pbe`, including `d(c₀) = 1`, which Tirole assumes).
* **Correction**: the printed supporting beliefs ("worst" seller `Π̲` after every `c ≠ c₀`) do
  not support pooling: an over-insurance contract `g > g₀` is accepted and profitable for
  better types (`claim_11_5_q_printed_false`, on `warrExample`). They do deter every
  `g ≤ g₀` (`footnote_11_25`). Beliefs `Π̲` for `g < g₀` and `Π̄` for `g > g₀` support the
  pooling PBE (`claim_11_5_q`); off-path beliefs are not unique (`claim_11_5_u_beliefs`).
* **Signal jamming** (`SJParams`, `IsSJEq`): firm 1 preys (`T`) with probability `y`, firm 2
  exits after observing `L` with probability `z`. S is an equilibrium action iff `c ≥ αg`
  (`eq_11_11`); T is an equilibrium action iff `c ≤ αg` and `αH + (1 − α)L ≤ 0` (`eq_11_12`;
  Tirole's strict version fails at the boundaries, `eq_11_12_printed_false`); mixed
  equilibrium (11.13)-(11.14) (`eq_11_13`, `claim_11_5_s`, `eq_11_14`); no pure equilibrium
  when (11.11) fails and (11.12) holds strictly (`claim_11_5_r`); existence for all parameters
  and uniqueness off the boundaries (`claim_11_5_t`, with the region results
  `claim_11_5_t_S`, `claim_11_5_t_T`, `claim_11_5_t_mixed`), non-uniqueness on them
  (`claim_11_5_t_not_unique_c`, `claim_11_5_t_not_unique_num`).
* **Footnote 27**: predation always has positive probability, but in a pooling equilibrium of
  the reputation game the belief after accommodation is not pinned down by Bayes' rule
  (`footnote_11_27_predation_leeway`); signal jamming: profit `L` always has positive
  probability (`footnote_11_27_sj`).
Departures (see the corrections file): Bayes consistency for a general prior over types is
imposed as "the posterior mean after an equilibrium contract lies between two types who offer
it, and equals the prior mean under pooling" (`WarrBayes`; every finite-support Bayes update
satisfies it, `warrBayes_of_weights`); `u` is assumed strictly increasing and types interior,
`0 < Π̲ ≤ Π̄ < 1` (at `Π = 1` the uniqueness fails, `warr_type_one`).
-/

namespace TIO.GameTheoryManual

/-! ### §11.5.3 Warranty as a signal of quality -/

/-- **§11.5.3** (Tirole, pp. 441-442). The warranty model: buyer's utility `u` strictly concave
and strictly increasing; gross values `I₁ > I₂` of a working and a defective product;
reservation utility `ū = u(I₁ − p₀)`; types `q ∈ [Π̲, Π̄]` with `0 < Π̲ ≤ Π̄ < 1` and prior
mean `mean`; Tirole's assumption `p₀ − (1 − Π̲)g₀ > 0`. -/
structure WarrParams where
  /-- The buyer's utility of money. -/
  u : ℝ → ℝ
  /-- Gross value of a working product. -/
  I1 : ℝ
  /-- Gross value of a defective product. -/
  I2 : ℝ
  /-- Reservation utility `ū`. -/
  ub : ℝ
  /-- The full-insurance price `p₀`. -/
  p0 : ℝ
  /-- Lowest type `Π̲`. -/
  Pl : ℝ
  /-- Highest type `Π̄`. -/
  Ph : ℝ
  /-- The prior mean of the type. -/
  mean : ℝ
  hconc : StrictConcaveOn ℝ Set.univ u
  hmono : StrictMono u
  hI : I2 < I1
  hp0 : u (I1 - p0) = ub
  hPl : 0 < Pl
  hPlh : Pl ≤ Ph
  hPh : Ph < 1
  hmean : mean ∈ Set.Icc Pl Ph
  hprof : 0 < p0 - (1 - Pl) * (I1 - I2)

/-- Full-insurance indemnity `g₀ = I₁ − I₂`. -/
def WarrParams.g0 (W : WarrParams) : ℝ := W.I1 - W.I2

/-- The full-insurance contract `c₀ = (p₀, g₀)`. -/
def WarrParams.c0 (W : WarrParams) : ℝ × ℝ := (W.p0, W.g0)

/-- The buyer's expected utility from contract `c = (p, g)` when the posterior mean of the
type is `μ`: `μ u(I₁ − p) + (1 − μ) u(I₂ − p + g)`. -/
def warrEU (W : WarrParams) (μ : ℝ) (c : ℝ × ℝ) : ℝ :=
  μ * W.u (W.I1 - c.1) + (1 - μ) * W.u (W.I2 - c.1 + c.2)

/-- The type-`q` seller's expected profit `p − (1 − q)g` from an accepted contract. -/
def warrProfit (q : ℝ) (c : ℝ × ℝ) : ℝ := c.1 - (1 - q) * c.2

/-- The type-`q` seller's payoff from offering `c` given the buyer's decision rule `d`. -/
def warrPayoff (d : ℝ × ℝ → Bool) (q : ℝ) (c : ℝ × ℝ) : ℝ :=
  if d c = true then warrProfit q c else 0

/-- **Bayes consistency** (Tirole, p. 442) for a general prior: posterior means lie in the
type interval; after an equilibrium contract the posterior mean lies between two types who
offer it (it is a weighted average of them, see `warrBayes_of_weights`); under pooling it is
the prior mean. -/
def WarrBayes (W : WarrParams) (cs : ℝ → ℝ × ℝ) (μ : ℝ × ℝ → ℝ) : Prop :=
  (∀ c, μ c ∈ Set.Icc W.Pl W.Ph) ∧
    (∀ q ∈ Set.Icc W.Pl W.Ph, ∃ a ∈ Set.Icc W.Pl W.Ph, ∃ b ∈ Set.Icc W.Pl W.Ph,
      cs a = cs q ∧ cs b = cs q ∧ a ≤ μ (cs q) ∧ μ (cs q) ≤ b) ∧
    ∀ c, (∀ q ∈ Set.Icc W.Pl W.Ph, cs q = c) → μ c = W.mean

/-- **Perfect Bayesian equilibrium of the warranty game** (Tirole, p. 442): `c(Π)` maximises
type `Π`'s expected profit given `d(·)`; `μ(c)` is consistent with `c(·)`; `d(c)` maximises
the buyer's expected utility given `μ(c)`. -/
def IsWarrPBE (W : WarrParams) (cs : ℝ → ℝ × ℝ) (d : ℝ × ℝ → Bool) (μ : ℝ × ℝ → ℝ) : Prop :=
  (∀ q ∈ Set.Icc W.Pl W.Ph, ∀ c, warrPayoff d q c ≤ warrPayoff d q (cs q)) ∧
    WarrBayes W cs μ ∧ (∀ c, d c = true → W.ub ≤ warrEU W (μ c) c) ∧
    ∀ c, d c = false → warrEU W (μ c) c ≤ W.ub

/-- **Model** (Tirole, p. 442). The buyer's expected utility under a (finite-support) belief
over types depends on the belief only through its mean: averaging `warrEU` over types with
weights `w` gives `warrEU` at the mean type. -/
theorem warrEU_mean {ι : Type*} (s : Finset ι) (w t : ι → ℝ) (hw : ∑ i ∈ s, w i = 1)
    (W : WarrParams) (c : ℝ × ℝ) :
    ∑ i ∈ s, w i * warrEU W (t i) c = warrEU W (∑ i ∈ s, w i * t i) c := by
  unfold warrEU
  set A := W.u (W.I1 - c.1)
  set B := W.u (W.I2 - c.1 + c.2)
  have h : ∀ i, w i * (t i * A + (1 - t i) * B) = w i * t i * (A - B) + w i * B := by
    intro i; ring
  simp only [h]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hw]
  ring

/-- **Bayes' rule as a weighted average** (Tirole, p. 442). A posterior mean `∑ wᵢ tᵢ`
(weights `wᵢ ≥ 0` summing to `1`) of types `tᵢ` that all lie in a set `S` lies between two
elements of `S`: this is the condition imposed in `WarrBayes`. -/
theorem warrBayes_of_weights {ι : Type*} (s : Finset ι) (w t : ι → ℝ) (S : Set ℝ)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw : ∑ i ∈ s, w i = 1) (ht : ∀ i ∈ s, t i ∈ S) :
    ∃ a ∈ S, ∃ b ∈ S, a ≤ ∑ i ∈ s, w i * t i ∧ ∑ i ∈ s, w i * t i ≤ b := by
  have hne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hw
    exact zero_ne_one hw
  obtain ⟨i, hi, hmin⟩ := s.exists_min_image t hne
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image t hne
  refine ⟨t i, ht i hi, t j, ht j hj, ?_, ?_⟩
  · calc t i = ∑ k ∈ s, w k * t i := by rw [← Finset.sum_mul, hw, one_mul]
      _ ≤ ∑ k ∈ s, w k * t k :=
        Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hmin k hk) (hw0 k hk)
  · calc ∑ k ∈ s, w k * t k ≤ ∑ k ∈ s, w k * t j :=
        Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hmax k hk) (hw0 k hk)
      _ = t j := by rw [← Finset.sum_mul, hw, one_mul]

/-- `g₀ > 0`. -/
theorem warr_g0_pos (W : WarrParams) : 0 < W.g0 := by
  simp only [WarrParams.g0]; linarith [W.hI]

/-- The certainty equivalent identity:
`μ(I₁ − p) + (1 − μ)(I₂ − p + g) = I₁ − p − (1 − μ)(g₀ − g)`. -/
theorem warr_cert (W : WarrParams) (μ : ℝ) (c : ℝ × ℝ) :
    μ * (W.I1 - c.1) + (1 - μ) * (W.I2 - c.1 + c.2) =
      W.I1 - c.1 - (1 - μ) * (W.g0 - c.2) := by
  simp only [WarrParams.g0]; ring

/-- Jensen's inequality for the buyer's expected utility. -/
theorem warr_jensen (W : WarrParams) {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) (c : ℝ × ℝ) :
    warrEU W μ c ≤ W.u (W.I1 - c.1 - (1 - μ) * (W.g0 - c.2)) := by
  rw [← warr_cert]
  have := W.hconc.concaveOn.2 (Set.mem_univ (W.I1 - c.1)) (Set.mem_univ (W.I2 - c.1 + c.2))
    h0 (sub_nonneg.2 h1) (by ring)
  simp only [smul_eq_mul] at this
  exact this

/-- Strict Jensen's inequality for the buyer's expected utility when `g ≠ g₀` and
`μ ∈ (0, 1)`. -/
theorem warr_jensen_strict (W : WarrParams) {μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1) {c : ℝ × ℝ}
    (hg : c.2 ≠ W.g0) : warrEU W μ c < W.u (W.I1 - c.1 - (1 - μ) * (W.g0 - c.2)) := by
  rw [← warr_cert]
  have hne : W.I1 - c.1 ≠ W.I2 - c.1 + c.2 := by
    intro h; apply hg; simp only [WarrParams.g0]; linarith
  have := W.hconc.2 (Set.mem_univ (W.I1 - c.1)) (Set.mem_univ (W.I2 - c.1 + c.2)) hne
    h0 (sub_pos.2 h1) (by ring)
  simp only [smul_eq_mul] at this
  exact this

/-- If a buyer with posterior mean `μ ∈ [0, 1]` accepts `c`, then `p − p₀ ≤ (1 − μ)(g − g₀)`. -/
theorem warr_accept_bound (W : WarrParams) {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) {c : ℝ × ℝ}
    (h : W.ub ≤ warrEU W μ c) : c.1 - W.p0 ≤ (1 - μ) * (c.2 - W.g0) := by
  have hj := warr_jensen W h0 h1 c
  have hu : W.u (W.I1 - W.p0) ≤ W.u (W.I1 - c.1 - (1 - μ) * (W.g0 - c.2)) := by
    rw [W.hp0]; linarith
  have := W.hmono.le_iff_le.1 hu
  have e : (1 - μ) * (W.g0 - c.2) = -((1 - μ) * (c.2 - W.g0)) := by ring
  linarith

/-- Strict version of `warr_accept_bound` when `g ≠ g₀`, `μ ∈ (0, 1)`. -/
theorem warr_accept_bound_strict (W : WarrParams) {μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1)
    {c : ℝ × ℝ} (hg : c.2 ≠ W.g0) (h : W.ub ≤ warrEU W μ c) :
    c.1 - W.p0 < (1 - μ) * (c.2 - W.g0) := by
  have hj := warr_jensen_strict W h0 h1 hg
  have hu : W.u (W.I1 - W.p0) < W.u (W.I1 - c.1 - (1 - μ) * (W.g0 - c.2)) := by
    rw [W.hp0]; linarith
  have := W.hmono.lt_iff_lt.1 hu
  have e : (1 - μ) * (W.g0 - c.2) = -((1 - μ) * (c.2 - W.g0)) := by ring
  linarith

/-- **Footnote 24** (Tirole, p. 442). Under full insurance `g₀` the buyer's utility is
`u(I₁ − p)` in both states, whatever his beliefs `μ` about the type. -/
theorem footnote_11_24 (W : WarrParams) (μ p : ℝ) : warrEU W μ (p, W.g0) = W.u (W.I1 - p) := by
  have e : W.I2 - p + W.g0 = W.I1 - p := by simp only [WarrParams.g0]; ring
  simp only [warrEU, e]
  ring

/-- **Claim, point (2)** (Tirole, p. 442). With indemnity `g₀` the buyer accepts exactly the
prices `p ≤ p₀`, whatever his beliefs; `u(I₁ − p₀) = u(I₂ − p₀ + g₀) = ū`; under `c₀` the buyer
obtains zero surplus for every belief. -/
theorem claim_11_5_n (W : WarrParams) (μ p : ℝ) :
    (W.ub ≤ warrEU W μ (p, W.g0) ↔ p ≤ W.p0) ∧
      W.u (W.I1 - W.p0) = W.u (W.I2 - W.p0 + W.g0) ∧ W.u (W.I2 - W.p0 + W.g0) = W.ub ∧
      warrEU W μ W.c0 = W.ub := by
  have e : W.I2 - W.p0 + W.g0 = W.I1 - W.p0 := by simp only [WarrParams.g0]; ring
  refine ⟨?_, by rw [e], by rw [e, W.hp0], ?_⟩
  · rw [footnote_11_24, ← W.hp0, W.hmono.le_iff_le]
    constructor <;> intro h <;> linarith
  · rw [WarrParams.c0, footnote_11_24, W.hp0]

/-- Pareto optimality under complete information (type `q` known): no contract makes both
parties weakly better off and one strictly. -/
def WarrParetoOpt (W : WarrParams) (q : ℝ) (c : ℝ × ℝ) : Prop :=
  ¬ ∃ c' : ℝ × ℝ, warrEU W q c ≤ warrEU W q c' ∧ warrProfit q c ≤ warrProfit q c' ∧
    (warrEU W q c < warrEU W q c' ∨ warrProfit q c < warrProfit q c')

/-- **Claim, point (1)** (Tirole, p. 442). Under complete information (`q ∈ (0, 1)` known) a
contract is Pareto optimal iff it insures the buyer completely: `g = g₀ = I₁ − I₂`. -/
theorem claim_11_5_m (W : WarrParams) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (c : ℝ × ℝ) :
    WarrParetoOpt W q c ↔ c.2 = W.g0 := by
  constructor
  · intro hP
    by_contra hg
    apply hP
    refine ⟨(c.1 + (1 - q) * (W.g0 - c.2), W.g0), ?_, ?_, Or.inl ?_⟩
    · have := warr_jensen_strict W hq.1 hq.2 hg
      rw [footnote_11_24]
      have e : W.I1 - (c.1 + (1 - q) * (W.g0 - c.2)) = W.I1 - c.1 - (1 - q) * (W.g0 - c.2) := by
        ring
      rw [e]; exact this.le
    · simp only [warrProfit]; ring_nf; rfl
    · have := warr_jensen_strict W hq.1 hq.2 hg
      rw [footnote_11_24]
      have e : W.I1 - (c.1 + (1 - q) * (W.g0 - c.2)) = W.I1 - c.1 - (1 - q) * (W.g0 - c.2) := by
        ring
      rw [e]; exact this
  · intro hg
    rintro ⟨c', hU, hV, hor⟩
    have hc : c = (c.1, W.g0) := Prod.ext rfl hg
    have hj := warr_jensen W hq.1.le hq.2.le c'
    rw [hc, footnote_11_24] at hU hor
    rw [hc] at hV
    simp only [warrProfit] at hV hor
    have e : (1 - q) * (W.g0 - c'.2) = (1 - q) * W.g0 - (1 - q) * c'.2 := by ring
    rcases hor with h | h
    · have := W.hmono.lt_iff_lt.1 (lt_of_lt_of_le h hj)
      linarith
    · have := W.hmono.le_iff_le.1 (le_trans hU hj)
      linarith

/-- **Claim, point (3)** (Tirole, p. 442). The full-insurance contract `c₀` is Pareto optimal
for every type `q ∈ (0, 1)`. -/
theorem claim_11_5_o (W : WarrParams) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    WarrParetoOpt W q W.c0 :=
  (claim_11_5_m W hq W.c0).2 rfl

/-- **Claim, point (3)** (Tirole, p. 442): "a rational buyer should be suspicious". At any
posterior mean `μ ∈ (0, 1)`, a contract `c ≠ c₀` that the seller (at `μ`) weakly prefers to
`c₀` gives the buyer strictly negative surplus. -/
theorem claim_11_5_o_negative (W : WarrParams) {μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1)
    {c : ℝ × ℝ} (hc : c ≠ W.c0) (h8 : warrProfit μ W.c0 ≤ warrProfit μ c) :
    warrEU W μ c < W.ub := by
  simp only [warrProfit, WarrParams.c0] at h8
  by_contra hn
  have hacc : W.ub ≤ warrEU W μ c := not_lt.1 hn
  by_cases hg : c.2 = W.g0
  · have hp : c.1 ≠ W.p0 := fun hp => hc (Prod.ext hp hg)
    have hb := warr_accept_bound W h0.le h1.le hacc
    rw [hg, sub_self, mul_zero] at hb
    rw [hg] at h8
    exact hp (by linarith)
  · have hb := warr_accept_bound_strict W h0 h1 hg hacc
    have e : (1 - μ) * (c.2 - W.g0) = (1 - μ) * c.2 - (1 - μ) * W.g0 := by ring
    linarith

/-- In every PBE each type's equilibrium contract is accepted and earns at least the profit of
`c₀`: offers `(p₀ − ε, g₀)` are accepted whatever the beliefs. -/
theorem warrPBE_accept {W : WarrParams} {cs : ℝ → ℝ × ℝ} {d : ℝ × ℝ → Bool}
    {μ : ℝ × ℝ → ℝ} (h : IsWarrPBE W cs d μ) {q : ℝ} (hq : q ∈ Set.Icc W.Pl W.Ph) :
    d (cs q) = true ∧ warrProfit q W.c0 ≤ warrProfit q (cs q) := by
  obtain ⟨hS, -, -, hB0⟩ := h
  have hg0 := warr_g0_pos W
  have hpos : 0 < warrProfit q W.c0 := by
    simp only [warrProfit, WarrParams.c0]
    have := W.hprof
    have : (1 - q) * W.g0 ≤ (1 - W.Pl) * W.g0 :=
      mul_le_mul_of_nonneg_right (by linarith [hq.1]) hg0.le
    simp only [WarrParams.g0] at *
    linarith
  have hge : warrProfit q W.c0 ≤ warrPayoff d q (cs q) := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have hd : d (W.p0 - ε, W.g0) = true := by
      by_contra hn
      have h1 := hB0 _ (Bool.eq_false_iff.2 hn)
      rw [footnote_11_24] at h1
      have : W.u (W.I1 - W.p0) < W.u (W.I1 - (W.p0 - ε)) := W.hmono (by linarith)
      linarith [W.hp0]
    have := hS q hq (W.p0 - ε, W.g0)
    have hp : warrPayoff d q (W.p0 - ε, W.g0) = W.p0 - ε - (1 - q) * W.g0 := by
      simp [warrPayoff, hd, warrProfit]
    simp only [warrProfit, WarrParams.c0]
    linarith
  have hd : d (cs q) = true := by
    by_contra hn
    have : warrPayoff d q (cs q) = 0 := by simp [warrPayoff, hn]
    linarith
  refine ⟨hd, ?_⟩
  simpa [warrPayoff, hd] using hge

/-- **Equation (11.7)** (Tirole, p. 442). In a PBE the contract `c = (p, g)` offered by type
`Π` gives it at least the profit of `c₀`: `p − (1 − Π)g ≥ p₀ − (1 − Π)g₀`. -/
theorem eq_11_7 {W : WarrParams} {cs : ℝ → ℝ × ℝ} {d : ℝ × ℝ → Bool} {μ : ℝ × ℝ → ℝ}
    (h : IsWarrPBE W cs d μ) {q : ℝ} (hq : q ∈ Set.Icc W.Pl W.Ph) :
    W.p0 - (1 - q) * W.g0 ≤ (cs q).1 - (1 - q) * (cs q).2 :=
  (warrPBE_accept h hq).2

/-- **Equation (11.8)** (Tirole, p. 442). Averaging (11.7) over the types offering `c`:
`p − [1 − μ(c)]g ≥ p₀ − [1 − μ(c)]g₀`. -/
theorem eq_11_8 {W : WarrParams} {cs : ℝ → ℝ × ℝ} {d : ℝ × ℝ → Bool} {μ : ℝ × ℝ → ℝ}
    (h : IsWarrPBE W cs d μ) {q : ℝ} (hq : q ∈ Set.Icc W.Pl W.Ph) :
    W.p0 - (1 - μ (cs q)) * W.g0 ≤ (cs q).1 - (1 - μ (cs q)) * (cs q).2 := by
  obtain ⟨a, ha, b, hb, hca, hcb, hab1, hab2⟩ := h.2.1.2.1 q hq
  have h7a := eq_11_7 h ha
  have h7b := eq_11_7 h hb
  rw [hca] at h7a
  rw [hcb] at h7b
  rcases le_total W.g0 (cs q).2 with hg | hg
  · nlinarith [mul_nonneg (sub_nonneg.2 hab1) (sub_nonneg.2 hg)]
  · nlinarith [mul_nonneg (sub_nonneg.2 hab2) (sub_nonneg.2 hg)]

/-- **Equation (11.9)** (Tirole, p. 442). An accepted contract gives the buyer nonnegative
surplus: `μ(c)u(I₁ − p) + [1 − μ(c)]u(I₂ − p + g) ≥ ū = u(I₁ − p₀)`. -/
theorem eq_11_9 {W : WarrParams} {cs : ℝ → ℝ × ℝ} {d : ℝ × ℝ → Bool} {μ : ℝ × ℝ → ℝ}
    (h : IsWarrPBE W cs d μ) {c : ℝ × ℝ} (hd : d c = true) :
    W.u (W.I1 - W.p0) ≤ warrEU W (μ c) c := by
  rw [W.hp0]; exact h.2.2.1 c hd

/-- **Equation (11.10)** (Tirole, p. 442). From (11.9) by Jensen's inequality (strict
concavity): `μ(I₁ − p) + (1 − μ)(I₂ − p + g) > I₁ − p₀`, when `g ≠ g₀` and `μ ∈ (0, 1)`. -/
theorem eq_11_10 (W : WarrParams) {μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1) {c : ℝ × ℝ}
    (hg : c.2 ≠ W.g0) (h9 : W.u (W.I1 - W.p0) ≤ warrEU W μ c) :
    W.I1 - W.p0 < μ * (W.I1 - c.1) + (1 - μ) * (W.I2 - c.1 + c.2) := by
  rw [W.hp0] at h9
  have := warr_accept_bound_strict W h0 h1 hg h9
  rw [warr_cert]
  have e : (1 - μ) * (W.g0 - c.2) = -((1 - μ) * (c.2 - W.g0)) := by ring
  linarith

/-- **Claim** (Tirole, p. 442). (11.8) and (11.10) are contradictory (using `g₀ = I₁ − I₂`):
no contract `c ≠ c₀` satisfies (11.8) and (11.9) at a posterior mean `μ ∈ (0, 1)`. (When
`g = g₀`, (11.10) is not available; then (11.8)-(11.9) force `p = p₀`.) -/
theorem claim_11_5_p (W : WarrParams) {μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1) {c : ℝ × ℝ}
    (hc : c ≠ W.c0) (h8 : W.p0 - (1 - μ) * W.g0 ≤ c.1 - (1 - μ) * c.2)
    (h9 : W.ub ≤ warrEU W μ c) : False := by
  have := claim_11_5_o_negative W h0 h1 hc (by simpa [warrProfit, WarrParams.c0] using h8)
  linarith

/-- **Claim** (Tirole, p. 442). In every PBE every type offers `c₀` and the buyer accepts it
(`d(c₀) = 1`, which Tirole takes as given, is derived). -/
theorem claim_11_5_p_pbe {W : WarrParams} {cs : ℝ → ℝ × ℝ} {d : ℝ × ℝ → Bool}
    {μ : ℝ × ℝ → ℝ} (h : IsWarrPBE W cs d μ) :
    (∀ q ∈ Set.Icc W.Pl W.Ph, cs q = W.c0) ∧ d W.c0 = true := by
  have hall : ∀ q ∈ Set.Icc W.Pl W.Ph, cs q = W.c0 := by
    intro q hq
    by_contra hc
    have hm := h.2.1.1 (cs q)
    have h0 : 0 < μ (cs q) := lt_of_lt_of_le W.hPl hm.1
    have h1 : μ (cs q) < 1 := lt_of_le_of_lt hm.2 W.hPh
    exact claim_11_5_p W h0 h1 hc (eq_11_8 h hq) (h.2.2.1 _ (warrPBE_accept h hq).1)
  refine ⟨hall, ?_⟩
  have hq : W.Pl ∈ Set.Icc W.Pl W.Ph := ⟨le_refl _, W.hPlh⟩
  have := (warrPBE_accept h hq).1
  rwa [hall W.Pl hq] at this

/-- Corrected supporting beliefs: the prior mean after `c₀`, the worst type `Π̲` after an
under-insurance contract `g < g₀`, the best type `Π̄` after an over-insurance contract
`g > g₀`, and `b` after `(p, g₀)`, `p ≠ p₀`. -/
noncomputable def warrBeliefs (W : WarrParams) (b : ℝ) (c : ℝ × ℝ) : ℝ :=
  if c = W.c0 then W.mean else if c.2 < W.g0 then W.Pl else if W.g0 < c.2 then W.Ph else b

/-- Tirole's printed supporting beliefs: the prior mean after `c₀` and the "worst" seller
`Π̲` after every other contract. -/
noncomputable def warrWorst (W : WarrParams) (c : ℝ × ℝ) : ℝ :=
  if c = W.c0 then W.mean else W.Pl

/-- The buyer's decision rule: accept iff the expected utility at the belief is at least `ū`. -/
noncomputable def warrDecide (W : WarrParams) (μ : ℝ × ℝ → ℝ) (c : ℝ × ℝ) : Bool :=
  decide (W.ub ≤ warrEU W (μ c) c)

theorem warrBeliefs_mem (W : WarrParams) {b : ℝ} (hb : b ∈ Set.Icc W.Pl W.Ph) (c : ℝ × ℝ) :
    warrBeliefs W b c ∈ Set.Icc W.Pl W.Ph := by
  unfold warrBeliefs
  split_ifs
  · exact W.hmean
  · exact ⟨le_refl _, W.hPlh⟩
  · exact ⟨W.hPlh, le_refl _⟩
  · exact hb

theorem warrBeliefs_sign (W : WarrParams) (b : ℝ) {q : ℝ} (hq : q ∈ Set.Icc W.Pl W.Ph)
    (c : ℝ × ℝ) : (q - warrBeliefs W b c) * (c.2 - W.g0) ≤ 0 := by
  unfold warrBeliefs
  split_ifs with h1 h2 h3
  · rw [h1]; simp [WarrParams.c0]
  · exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hq.1]) (by linarith)
  · exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hq.2]) (by linarith)
  · have : c.2 = W.g0 := le_antisymm (not_lt.1 h3) (not_lt.1 h2)
    rw [this]; simp

/-- The buyer's rule `warrDecide` is optimal given any beliefs. -/
theorem warrDecide_opt (W : WarrParams) (μ : ℝ × ℝ → ℝ) :
    (∀ c, warrDecide W μ c = true → W.ub ≤ warrEU W (μ c) c) ∧
      ∀ c, warrDecide W μ c = false → warrEU W (μ c) c ≤ W.ub := by
  refine ⟨fun c h => ?_, fun c h => ?_⟩
  · simpa [warrDecide] using h
  · simp only [warrDecide, decide_eq_false_iff_not, not_le] at h
    exact h.le

theorem warrDecide_c0 (W : WarrParams) (μ : ℝ × ℝ → ℝ) : warrDecide W μ W.c0 = true := by
  simp only [warrDecide, decide_eq_true_eq]
  rw [(claim_11_5_n W (μ W.c0) W.p0).2.2.2]

/-- **Claim** (Tirole, pp. 442-443), corrected. Pooling on `c₀` with the beliefs
`warrBeliefs` (`Π̲` after `g < g₀`, `Π̄` after `g > g₀`, any `b ∈ [Π̲, Π̄]` after `(p, g₀)`)
and the buyer accepting iff his expected utility is at least `ū` is a PBE. -/
theorem claim_11_5_q (W : WarrParams) {b : ℝ} (hb : b ∈ Set.Icc W.Pl W.Ph) :
    IsWarrPBE W (fun _ => W.c0) (warrDecide W (warrBeliefs W b)) (warrBeliefs W b) := by
  refine ⟨fun q hq c => ?_, ⟨warrBeliefs_mem W hb, fun q _ => ?_, fun c hc => ?_⟩,
    warrDecide_opt W _⟩
  · have hg0 := warr_g0_pos W
    have hpos : 0 < warrProfit q W.c0 := by
      simp only [warrProfit, WarrParams.c0]
      have := W.hprof
      have : (1 - q) * W.g0 ≤ (1 - W.Pl) * W.g0 :=
        mul_le_mul_of_nonneg_right (by linarith [hq.1]) hg0.le
      simp only [WarrParams.g0] at *
      linarith
    simp only [warrPayoff, warrDecide_c0, ↓reduceIte]
    by_cases hd : warrDecide W (warrBeliefs W b) c = true
    · simp only [hd, ↓reduceIte]
      have hacc := (warrDecide_opt W _).1 c hd
      have hm := warrBeliefs_mem W hb c
      have hbd := warr_accept_bound W (le_trans W.hPl.le hm.1) (le_trans hm.2 W.hPh.le) hacc
      have hs := warrBeliefs_sign W b hq c
      simp only [warrProfit, WarrParams.c0]
      nlinarith
    · simp only [hd]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hpos.le
  · exact ⟨W.Pl, ⟨le_refl _, W.hPlh⟩, W.Ph, ⟨W.hPlh, le_refl _⟩, rfl, rfl,
      by simpa [warrBeliefs] using W.hmean.1, by simpa [warrBeliefs] using W.hmean.2⟩
  · have h0 := hc W.Pl ⟨le_refl _, W.hPlh⟩
    rw [← h0]
    simp [warrBeliefs]

/-- **Footnote 25 / Claim** (Tirole, p. 443), the part that is true. With the "worst" belief
`Π̲`, an accepted contract `c ≠ c₀` with `g ≤ g₀` gives every type `q ≥ Π̲` strictly less
profit than `c₀`. -/
theorem footnote_11_25 (W : WarrParams) {q : ℝ} (hq : W.Pl ≤ q) {c : ℝ × ℝ} (hc : c ≠ W.c0)
    (hg : c.2 ≤ W.g0) (hacc : W.ub ≤ warrEU W W.Pl c) : warrProfit q c < warrProfit q W.c0 := by
  simp only [warrProfit, WarrParams.c0]
  have h1 : W.Pl < 1 := lt_of_le_of_lt W.hPlh W.hPh
  rcases lt_or_eq_of_le hg with hlt | heq
  · have hb := warr_accept_bound_strict W W.hPl h1 hlt.ne hacc
    nlinarith [mul_nonneg (sub_nonneg.2 hq) (sub_nonneg.2 hlt.le)]
  · have hp : c.1 ≠ W.p0 := fun hp => hc (Prod.ext hp heq)
    have hb := warr_accept_bound W W.hPl.le h1.le hacc
    rw [heq, sub_self, mul_zero] at hb
    rw [heq]
    have : c.1 < W.p0 := lt_of_le_of_ne (by linarith) hp
    linarith

/-- A concrete warranty model: `u(x) = −e^{−x}`, `I₁ = 2`, `I₂ = 1`, `p₀ = 2`, `ū = −1`,
types in `[1/2, 4/5]` with prior mean `13/20`. -/
noncomputable def warrExample : WarrParams where
  u := fun x => -Real.exp (-x)
  I1 := 2
  I2 := 1
  ub := -1
  p0 := 2
  Pl := 1 / 2
  Ph := 4 / 5
  mean := 13 / 20
  hconc := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
    have := strictConvexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ (-y))
      (fun h => hxy (neg_inj.1 h)) ha hb hab
    simp only [smul_eq_mul] at this ⊢
    have e : a * -x + b * -y = -(a * x + b * y) := by ring
    rw [e] at this
    linarith
  hmono := fun x y h => by
    simp only [neg_lt_neg_iff]
    exact Real.exp_lt_exp.2 (by linarith)
  hI := by norm_num
  hp0 := by norm_num
  hPl := by norm_num
  hPlh := by norm_num
  hPh := by norm_num
  hmean := by norm_num
  hprof := by norm_num

/-- **Claim** (Tirole, pp. 442-443) as printed is false. In `warrExample`, with the printed
beliefs (the "worst" seller `Π̲` after every `c ≠ c₀`) pooling on `c₀` is not a PBE: the
over-insurance contract `(2 + log(4/3), 2)` (`g = 2 > g₀ = 1`) is accepted at belief `Π̲`
and gives type `Π̄ = 4/5` profit `8/5 + log(4/3) > 9/5`, the profit of `c₀`. -/
theorem claim_11_5_q_printed_false :
    ¬ IsWarrPBE warrExample (fun _ => warrExample.c0)
      (warrDecide warrExample (warrWorst warrExample)) (warrWorst warrExample) := by
  intro h
  set c : ℝ × ℝ := (2 + Real.log (4 / 3), 2) with hcdef
  have hcne : c ≠ warrExample.c0 := by
    intro hc
    have := congrArg Prod.snd hc
    norm_num [hcdef, WarrParams.c0, WarrParams.g0, warrExample] at this
  have hlog : (1 : ℝ) / 5 < Real.log (4 / 3) := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
    norm_num at this ⊢
    linarith
  have he1 : Real.exp (-1) < 1 / 2 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
      linarith
    rw [Real.exp_neg]
    rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  have hacc : warrDecide warrExample (warrWorst warrExample) c = true := by
    simp only [warrDecide, decide_eq_true_eq, warrWorst, hcne, ↓reduceIte, warrEU]
    simp only [warrExample, hcdef]
    have ea : -(2 - (2 + Real.log (4 / 3))) = Real.log (4 / 3) := by ring
    have eb : -(1 - (2 + Real.log (4 / 3)) + 2) = Real.log (4 / 3) + -1 := by ring
    rw [ea, eb, Real.exp_add, Real.exp_log (by norm_num)]
    nlinarith
  have := h.1 (4 / 5) ⟨by simp [warrExample]; norm_num, by simp [warrExample]⟩ c
  simp only [warrPayoff, hacc, warrDecide_c0, ↓reduceIte, warrProfit] at this
  simp only [hcdef, WarrParams.c0, WarrParams.g0, warrExample] at this
  linarith

/-- At type `Π = 1` the uniqueness argument fails: `(p₀, g)` gives the seller the same profit
and the buyer (believing `Π = 1`) the same utility as `c₀`, for every `g`. Hence the interior
assumption `Π̄ < 1`. -/
theorem warr_type_one (W : WarrParams) (g : ℝ) :
    warrProfit 1 (W.p0, g) = warrProfit 1 W.c0 ∧ warrEU W 1 (W.p0, g) = W.ub := by
  refine ⟨by simp [warrProfit, WarrParams.c0], ?_⟩
  simp [warrEU, W.hp0]

/-- **Claim** (Tirole, p. 444) for the warranty game: a PBE exists and every PBE has the same
outcome (every type offers `c₀`, which is accepted). -/
theorem claim_11_5_u (W : WarrParams) :
    (∃ cs d μ, IsWarrPBE W cs d μ) ∧
      ∀ cs d μ, IsWarrPBE W cs d μ → (∀ q ∈ Set.Icc W.Pl W.Ph, cs q = W.c0) ∧ d W.c0 = true :=
  ⟨⟨_, _, _, claim_11_5_q W W.hmean⟩, fun _ _ _ h => claim_11_5_p_pbe h⟩

/-- **Claim** (Tirole, p. 444), imprecise for the warranty game: the equilibrium is unique only
in its outcome. When `Π̲ < Π̄` two PBEs differ in their off-path beliefs, after
`(p₀ + 1, g₀)`. -/
theorem claim_11_5_u_beliefs (W : WarrParams) (hlt : W.Pl < W.Ph) :
    IsWarrPBE W (fun _ => W.c0) (warrDecide W (warrBeliefs W W.Pl)) (warrBeliefs W W.Pl) ∧
      IsWarrPBE W (fun _ => W.c0) (warrDecide W (warrBeliefs W W.Ph)) (warrBeliefs W W.Ph) ∧
      warrBeliefs W W.Pl (W.p0 + 1, W.g0) ≠ warrBeliefs W W.Ph (W.p0 + 1, W.g0) := by
  refine ⟨claim_11_5_q W ⟨le_refl _, W.hPlh⟩, claim_11_5_q W ⟨W.hPlh, le_refl _⟩, ?_⟩
  have hne : (W.p0 + 1, W.g0) ≠ W.c0 := by
    intro h
    have := congrArg Prod.fst h
    simp [WarrParams.c0] at this
  simp only [warrBeliefs, hne, lt_irrefl, ↓reduceIte]
  exact hlt.ne

/-- `warrExample` has `Π̲ < Π̄`. -/
theorem warrExample_lt : warrExample.Pl < warrExample.Ph := by
  simp only [warrExample]; norm_num

/-! ### §11.5.4 Signal jamming -/

/-- **§11.5.4** (Tirole, p. 443). Signal-jamming parameters: firm 2's profit levels
`H > 0 > L`, prior `α ∈ (0, 1)` on `H`, predation cost `c > 0`, firm 1's discounted gain
from monopoly `g > c`. -/
structure SJParams where
  /-- Firm 2's high profit. -/
  H : ℝ
  /-- Firm 2's low profit. -/
  L : ℝ
  /-- Prior probability of `H`. -/
  α : ℝ
  /-- Cost of preying. -/
  c : ℝ
  /-- Firm 1's discounted second-period gain from monopoly. -/
  g : ℝ
  hH : 0 < H
  hL : L < 0
  hα0 : 0 < α
  hα1 : α < 1
  hc : 0 < c
  hcg : c < g

/-- Firm 1's payoff from `S` when firm 2 exits with probability `z` after observing `L`
(only the `L` type observes `L`): `(1 − α) z g` (first-period profit normalised to `0`). -/
def sjPayS (P : SJParams) (z : ℝ) : ℝ := (1 - P.α) * z * P.g

/-- Firm 1's payoff from `T`: both types observe `L`; `−c + z g`. -/
def sjPayT (P : SJParams) (z : ℝ) : ℝ := -P.c + z * P.g

/-- Firm 2's posterior `η` that it is of type `H` after observing `L` when firm 1 preys with
probability `y`: `αy/(αy + (1 − α))`. -/
noncomputable def sjPost (P : SJParams) (y : ℝ) : ℝ := P.α * y / (P.α * y + (1 - P.α))

/-- Firm 2's expected second-period profit from staying after observing `L`:
`ηH + (1 − η)L` (exiting gives `0`). -/
noncomputable def sjStayL (P : SJParams) (y : ℝ) : ℝ :=
  sjPost P y * P.H + (1 - sjPost P y) * P.L

/-- The numerator `αyH + (1 − α)L` of `sjStayL`. -/
def sjNum (P : SJParams) (y : ℝ) : ℝ := P.α * y * P.H + (1 - P.α) * P.L

/-- **Perfect Bayesian equilibrium of the signal-jamming game** (Tirole, pp. 443-444): firm 1
preys with probability `y`, firm 2 exits after `L` with probability `z`; each mixes only
between best responses; firm 2's belief after `L` is Bayes' `η` (profit `L` always has positive
probability); after `H` firm 2 stays (`sj_stays_after_H`). -/
def IsSJEq (P : SJParams) (y z : ℝ) : Prop :=
  y ∈ Set.Icc (0 : ℝ) 1 ∧ z ∈ Set.Icc (0 : ℝ) 1 ∧ (0 < y → sjPayS P z ≤ sjPayT P z) ∧
    (y < 1 → sjPayT P z ≤ sjPayS P z) ∧ (0 < z → sjStayL P y ≤ 0) ∧ (z < 1 → 0 ≤ sjStayL P y)

/-- **Model** (Tirole, p. 443). After observing `H` (probability `α(1 − y) > 0` when `y < 1`,
all of it from type `H`), firm 2's posterior on `H` is `1` and staying gives `H > 0`. -/
theorem sj_stays_after_H (P : SJParams) {y : ℝ} (hy : y < 1) :
    P.α * (1 - y) / (P.α * (1 - y)) = 1 ∧ 0 < P.H := by
  refine ⟨div_self (mul_pos P.hα0 (by linarith)).ne', P.hH⟩

theorem sj_den_pos (P : SJParams) {y : ℝ} (hy : 0 ≤ y) : 0 < P.α * y + (1 - P.α) := by
  have := mul_nonneg P.hα0.le hy
  linarith [P.hα1]

theorem sjStayL_eq (P : SJParams) {y : ℝ} (hy : 0 ≤ y) :
    sjStayL P y = sjNum P y / (P.α * y + (1 - P.α)) := by
  have hd := (sj_den_pos P hy).ne'
  unfold sjStayL sjPost sjNum
  field_simp
  ring

theorem sj_gain (P : SJParams) (z : ℝ) : sjPayT P z - sjPayS P z = P.α * z * P.g - P.c := by
  unfold sjPayT sjPayS; ring

/-- Equilibrium conditions in numerator form. -/
theorem sjEq_iff (P : SJParams) (y z : ℝ) :
    IsSJEq P y z ↔ y ∈ Set.Icc (0 : ℝ) 1 ∧ z ∈ Set.Icc (0 : ℝ) 1 ∧
      (0 < y → P.c ≤ P.α * z * P.g) ∧ (y < 1 → P.α * z * P.g ≤ P.c) ∧
      (0 < z → sjNum P y ≤ 0) ∧ (z < 1 → 0 ≤ sjNum P y) := by
  have hg := sj_gain P z
  constructor
  · rintro ⟨hy, hz, h1, h2, h3, h4⟩
    have hd := sj_den_pos P hy.1
    refine ⟨hy, hz, fun h => by linarith [h1 h], fun h => by linarith [h2 h], fun h => ?_,
      fun h => ?_⟩
    · have := h3 h
      rw [sjStayL_eq P hy.1, div_le_iff₀ hd, zero_mul] at this
      exact this
    · have := h4 h
      rw [sjStayL_eq P hy.1, le_div_iff₀ hd, zero_mul] at this
      exact this
  · rintro ⟨hy, hz, h1, h2, h3, h4⟩
    have hd := sj_den_pos P hy.1
    refine ⟨hy, hz, fun h => by linarith [h1 h], fun h => by linarith [h2 h], fun h => ?_,
      fun h => ?_⟩
    · rw [sjStayL_eq P hy.1, div_le_iff₀ hd, zero_mul]; exact h3 h
    · rw [sjStayL_eq P hy.1, le_div_iff₀ hd, zero_mul]; exact h4 h

theorem sjNum_zero (P : SJParams) : sjNum P 0 < 0 := by
  have : sjNum P 0 = (1 - P.α) * P.L := by unfold sjNum; ring
  rw [this]
  exact mul_neg_of_pos_of_neg (by linarith [P.hα1]) P.hL

theorem sjNum_one (P : SJParams) : sjNum P 1 = P.α * P.H + (1 - P.α) * P.L := by
  unfold sjNum; ring

theorem sjNum_le_one (P : SJParams) {y : ℝ} (hy : y ≤ 1) : sjNum P y ≤ sjNum P 1 := by
  unfold sjNum
  nlinarith [mul_pos P.hα0 P.hH]

theorem sj_agz_le (P : SJParams) {z : ℝ} (hz : z ≤ 1) : P.α * z * P.g ≤ P.α * P.g := by
  have hag : 0 ≤ P.α * P.g := mul_nonneg P.hα0.le (by linarith [P.hc, P.hcg])
  nlinarith

/-- In an equilibrium with `y = 0`, firm 2 exits after `L` for sure. -/
theorem eq_11_11_exit {P : SJParams} {z : ℝ} (h : IsSJEq P 0 z) : z = 1 := by
  obtain ⟨-, hz, -, -, -, h4⟩ := (sjEq_iff P 0 z).1 h
  by_contra hne
  have := h4 (lt_of_le_of_ne hz.2 hne)
  linarith [sjNum_zero P]

/-- **Equation (11.11)** (Tirole, p. 443). `S` is an equilibrium action iff `c ≥ αg`; then
`S` with the exit rule "exit iff first-period profit is `L`" (`z = 1`) is a PBE. -/
theorem eq_11_11 (P : SJParams) :
    ((∃ z, IsSJEq P 0 z) ↔ P.α * P.g ≤ P.c) ∧ (P.α * P.g ≤ P.c → IsSJEq P 0 1) := by
  have hconv : P.α * P.g ≤ P.c → IsSJEq P 0 1 := by
    intro h
    refine (sjEq_iff P 0 1).2 ⟨⟨le_refl _, zero_le_one⟩, ⟨zero_le_one, le_refl _⟩,
      fun h' => absurd h' (lt_irrefl _), fun _ => by linarith, fun _ => (sjNum_zero P).le,
      fun h' => absurd h' (lt_irrefl _)⟩
  refine ⟨⟨fun ⟨z, hz⟩ => ?_, fun h => ⟨1, hconv h⟩⟩, hconv⟩
  have h1 := eq_11_11_exit hz
  subst h1
  have := ((sjEq_iff P 0 1).1 hz).2.2.2.1 zero_lt_one
  linarith

/-- **Equation (11.12)** (Tirole, p. 443), precise. `T` is an equilibrium action iff
`c ≤ αg` and `αH + (1 − α)L ≤ 0`. -/
theorem eq_11_12 (P : SJParams) :
    (∃ z, IsSJEq P 1 z) ↔ P.c ≤ P.α * P.g ∧ P.α * P.H + (1 - P.α) * P.L ≤ 0 := by
  rw [← sjNum_one]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨-, hz01, h1, -, h3, h4⟩ := (sjEq_iff P 1 z).1 hz
    have hc1 := h1 zero_lt_one
    refine ⟨le_trans hc1 (sj_agz_le P hz01.2), ?_⟩
    by_contra hn
    have hz0 : z = 0 := by
      by_contra hne
      have := h3 (lt_of_le_of_ne hz01.1 (Ne.symm hne))
      linarith
    rw [hz0] at hc1
    linarith [P.hc]
  · rintro ⟨h1, h2⟩
    exact ⟨1, (sjEq_iff P 1 1).2 ⟨⟨zero_le_one, le_refl _⟩, ⟨zero_le_one, le_refl _⟩,
      fun _ => by linarith, fun h => absurd h (lt_irrefl _), fun _ => h2,
      fun h => absurd h (lt_irrefl _)⟩⟩

/-- **Equation (11.12)** (Tirole, p. 443): if (11.12) holds strictly, `T` is not an equilibrium
action. -/
theorem eq_11_12_satisfied (P : SJParams) (h : 0 < P.α * P.H + (1 - P.α) * P.L) (z : ℝ) :
    ¬ IsSJEq P 1 z := fun hz => by
  have := ((eq_11_12 P).1 ⟨z, hz⟩).2
  linarith

/-- **Equation (11.12)** (Tirole, p. 443): if (11.12) is violated, `T` is an equilibrium action
iff `c ≤ αg`. -/
theorem eq_11_12_violated (P : SJParams) (h : P.α * P.H + (1 - P.α) * P.L < 0) :
    (∃ z, IsSJEq P 1 z) ↔ P.c ≤ P.α * P.g := by
  rw [eq_11_12]
  exact ⟨fun h' => h'.1, fun h' => ⟨h', h.le⟩⟩

/-- A signal-jamming game with (11.12) holding with equality: `H = 1`, `L = −1`, `α = 1/2`,
`c = 1/4`, `g = 1`. -/
noncomputable def sjEx1 : SJParams where
  H := 1
  L := -1
  α := 1 / 2
  c := 1 / 4
  g := 1
  hH := by norm_num
  hL := by norm_num
  hα0 := by norm_num
  hα1 := by norm_num
  hc := by norm_num
  hcg := by norm_num

/-- A signal-jamming game with (11.11) holding with equality: `H = 1`, `L = −2`, `α = 1/2`,
`c = 1/2`, `g = 1`. -/
noncomputable def sjEx2 : SJParams where
  H := 1
  L := -2
  α := 1 / 2
  c := 1 / 2
  g := 1
  hH := by norm_num
  hL := by norm_num
  hα0 := by norm_num
  hα1 := by norm_num
  hc := by norm_num
  hcg := by norm_num

/-- **Equation (11.12)** (Tirole, p. 443): "`T` is an equilibrium action iff both 11.11 and
11.12 are violated" is false at the boundaries. In `sjEx1`, (11.12) holds (with equality) and
`T` is an equilibrium action; in `sjEx2`, (11.11) holds (with equality) and `T` is an
equilibrium action. -/
theorem eq_11_12_printed_false :
    IsSJEq sjEx1 1 1 ∧ 0 ≤ sjEx1.α * sjEx1.H + (1 - sjEx1.α) * sjEx1.L ∧
      IsSJEq sjEx2 1 1 ∧ sjEx2.α * sjEx2.g ≤ sjEx2.c := by
  refine ⟨(sjEq_iff _ 1 1).2 ⟨⟨zero_le_one, le_refl _⟩, ⟨zero_le_one, le_refl _⟩,
      fun _ => ?_, fun h => absurd h (lt_irrefl _), fun _ => ?_, fun h => absurd h (lt_irrefl _)⟩,
    ?_, (sjEq_iff _ 1 1).2 ⟨⟨zero_le_one, le_refl _⟩, ⟨zero_le_one, le_refl _⟩,
      fun _ => ?_, fun h => absurd h (lt_irrefl _), fun _ => ?_, fun h => absurd h (lt_irrefl _)⟩,
    ?_⟩ <;> simp [sjEx1, sjEx2, sjNum] <;> norm_num

/-- **Claim** (Tirole, p. 443), precise. When (11.11) is violated and (11.12) holds strictly,
there is no pure-strategy equilibrium: in every equilibrium both firms randomise. -/
theorem claim_11_5_r (P : SJParams) (h11 : P.c < P.α * P.g)
    (h12 : 0 < P.α * P.H + (1 - P.α) * P.L) {y z : ℝ} (h : IsSJEq P y z) :
    0 < y ∧ y < 1 ∧ 0 < z ∧ z < 1 := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    have := (eq_11_11 P).1.1 ⟨z, h⟩
    linarith
  have hy1 : y ≠ 1 := by
    rintro rfl
    exact eq_11_12_satisfied P h12 z h
  obtain ⟨hy, hz, h1, h2, -, -⟩ := (sjEq_iff P y z).1 h
  have hy0' : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
  have hy1' : y < 1 := lt_of_le_of_ne hy.2 hy1
  have hc := le_antisymm (h2 hy1') (h1 hy0')
  refine ⟨hy0', hy1', ?_, ?_⟩
  · by_contra hn
    have : z = 0 := le_antisymm (not_lt.1 hn) hz.1
    rw [this] at hc
    linarith [P.hc]
  · by_contra hn
    have : z = 1 := le_antisymm hz.2 (not_lt.1 hn)
    rw [this] at hc
    linarith

/-- **Claim** (Tirole, p. 443): the strict inequality is needed. In `sjEx1` (11.11) is violated
and (11.12) holds with equality, and `(T, exit)` is a pure-strategy equilibrium. -/
theorem claim_11_5_r_boundary :
    sjEx1.c < sjEx1.α * sjEx1.g ∧ sjEx1.α * sjEx1.H + (1 - sjEx1.α) * sjEx1.L = 0 ∧
      IsSJEq sjEx1 1 1 := by
  refine ⟨by simp [sjEx1]; norm_num, by simp [sjEx1]; norm_num, eq_11_12_printed_false.1⟩

/-- **Equation (11.13)** (Tirole, p. 444). If firm 1 randomises it is indifferent:
`c = αzg`. -/
theorem eq_11_13 {P : SJParams} {y z : ℝ} (h : IsSJEq P y z) (hy0 : 0 < y) (hy1 : y < 1) :
    P.c = P.α * z * P.g := by
  obtain ⟨-, -, h1, h2, -, -⟩ := (sjEq_iff P y z).1 h
  exact le_antisymm (h1 hy0) (h2 hy1)

/-- **Equation (11.13)** (Tirole, p. 444). Since (11.11) is violated, (11.13) defines a unique
`z = c/(αg) ∈ (0, 1)`. -/
theorem eq_11_13_unique {P : SJParams} (h11 : P.c < P.α * P.g) {y z : ℝ} (h : IsSJEq P y z)
    (hy0 : 0 < y) (hy1 : y < 1) :
    z = P.c / (P.α * P.g) ∧ 0 < z ∧ z < 1 := by
  have hc := eq_11_13 h hy0 hy1
  have hag : 0 < P.α * P.g := by linarith [P.hc]
  have hz : z = P.c / (P.α * P.g) := by
    rw [eq_div_iff hag.ne']; linear_combination -hc
  refine ⟨hz, ?_, ?_⟩
  · rw [hz]; exact div_pos P.hc hag
  · rw [hz, div_lt_one hag]; exact h11

/-- **Claim** (Tirole, p. 444). Bayes' rule: `Pr(L | H) = y`, `Pr(L | L) = 1`, so
`η (αy + (1 − α)) = αy`; and when firm 2 randomises it is indifferent: `ηH + (1 − η)L = 0`. -/
theorem claim_11_5_s (P : SJParams) {y z : ℝ} (hy : 0 ≤ y) :
    sjPost P y * (P.α * y + (1 - P.α)) = P.α * y ∧
      (IsSJEq P y z → 0 < z → z < 1 → sjPost P y * P.H + (1 - sjPost P y) * P.L = 0) := by
  refine ⟨?_, fun h hz0 hz1 => ?_⟩
  · unfold sjPost; field_simp [(sj_den_pos P hy).ne']
  · obtain ⟨-, -, -, -, h3, h4⟩ := h
    exact le_antisymm (h3 hz0) (h4 hz1)

/-- **Equation (11.14)** (Tirole, p. 444). Firm 2's indifference: `αyH + (1 − α)L = 0`. -/
theorem eq_11_14 {P : SJParams} {y z : ℝ} (h : IsSJEq P y z) (hz0 : 0 < z) (hz1 : z < 1) :
    P.α * y * P.H + (1 - P.α) * P.L = 0 := by
  obtain ⟨-, -, -, -, h3, h4⟩ := (sjEq_iff P y z).1 h
  exact le_antisymm (h3 hz0) (h4 hz1)

/-- The solution `y* = −(1 − α)L/(αH)` of (11.14). -/
noncomputable def sjYstar (P : SJParams) : ℝ := -(1 - P.α) * P.L / (P.α * P.H)

/-- **Equation (11.14)** (Tirole, p. 444). Because (11.12) holds, (11.14) defines a unique
`y = y* ∈ (0, 1]`. -/
theorem eq_11_14_unique (P : SJParams) (h12 : 0 ≤ P.α * P.H + (1 - P.α) * P.L) :
    (∀ y, P.α * y * P.H + (1 - P.α) * P.L = 0 ↔ y = sjYstar P) ∧
      0 < sjYstar P ∧ sjYstar P ≤ 1 := by
  have hah : 0 < P.α * P.H := mul_pos P.hα0 P.hH
  have hnum : 0 < -(1 - P.α) * P.L := by
    have := mul_neg_of_pos_of_neg (by linarith [P.hα1] : 0 < 1 - P.α) P.hL
    linarith
  refine ⟨fun y => ?_, div_pos hnum hah, ?_⟩
  · unfold sjYstar
    rw [eq_div_iff hah.ne']
    constructor
    · intro h; linear_combination h
    · intro h; linear_combination h
  · unfold sjYstar
    rw [div_le_one hah]
    linarith

/-- **Claim** (Tirole, p. 444), region `c > αg`: the unique equilibrium is `S` with exit after
`L`. -/
theorem claim_11_5_t_S (P : SJParams) (h11 : P.α * P.g < P.c) (y z : ℝ) :
    IsSJEq P y z ↔ y = 0 ∧ z = 1 := by
  constructor
  · intro h
    obtain ⟨hy, hz, h1, -, -, -⟩ := (sjEq_iff P y z).1 h
    have hy0 : y = 0 := by
      by_contra hne
      have := h1 (lt_of_le_of_ne hy.1 (Ne.symm hne))
      linarith [sj_agz_le P hz.2]
    subst hy0
    exact ⟨rfl, eq_11_11_exit h⟩
  · rintro ⟨rfl, rfl⟩
    exact (eq_11_11 P).2 h11.le

/-- **Claim** (Tirole, p. 444), region `c < αg`, `αH + (1 − α)L < 0`: the unique equilibrium
is `T` with exit after `L`. -/
theorem claim_11_5_t_T (P : SJParams) (h11 : P.c < P.α * P.g)
    (h12 : P.α * P.H + (1 - P.α) * P.L < 0) (y z : ℝ) : IsSJEq P y z ↔ y = 1 ∧ z = 1 := by
  rw [← sjNum_one] at h12
  constructor
  · intro h
    obtain ⟨hy, hz, -, h2, -, h4⟩ := (sjEq_iff P y z).1 h
    have hz1 : z = 1 := by
      by_contra hne
      have := h4 (lt_of_le_of_ne hz.2 hne)
      linarith [sjNum_le_one P hy.2]
    subst hz1
    refine ⟨?_, rfl⟩
    by_contra hne
    have := h2 (lt_of_le_of_ne hy.2 hne)
    linarith
  · rintro ⟨rfl, rfl⟩
    exact (sjEq_iff P 1 1).2 ⟨⟨zero_le_one, le_refl _⟩, ⟨zero_le_one, le_refl _⟩,
      fun _ => by linarith, fun h => absurd h (lt_irrefl _), fun _ => h12.le,
      fun h => absurd h (lt_irrefl _)⟩

/-- **Claim** (Tirole, p. 444): the mixed equilibrium `(y*, c/(αg))` exists when (11.11) is
violated and (11.12) holds. -/
theorem claim_11_5_t_mixed_exists (P : SJParams) (h11 : P.c < P.α * P.g)
    (h12 : 0 ≤ P.α * P.H + (1 - P.α) * P.L) :
    IsSJEq P (sjYstar P) (P.c / (P.α * P.g)) := by
  obtain ⟨hiff, hy0, hy1⟩ := eq_11_14_unique P h12
  have hag : 0 < P.α * P.g := by linarith [P.hc]
  have hz0 : 0 < P.c / (P.α * P.g) := div_pos P.hc hag
  have hz1 : P.c / (P.α * P.g) < 1 := by rw [div_lt_one hag]; exact h11
  have hnum : sjNum P (sjYstar P) = 0 := (hiff _).2 rfl
  have hcz : P.α * (P.c / (P.α * P.g)) * P.g = P.c := by
    rw [show P.α * (P.c / (P.α * P.g)) * P.g = P.c * ((P.α * P.g) / (P.α * P.g)) by ring,
      div_self hag.ne', mul_one]
  refine (sjEq_iff P _ _).2 ⟨⟨hy0.le, hy1⟩, ⟨hz0.le, hz1.le⟩, fun _ => hcz.ge,
    fun _ => hcz.le, fun _ => hnum.le, fun _ => hnum.ge⟩

/-- **Claim** (Tirole, p. 444), region `c < αg`, `αH + (1 − α)L > 0`: the unique equilibrium is
the mixed one, `y = y*`, `z = c/(αg)`. -/
theorem claim_11_5_t_mixed (P : SJParams) (h11 : P.c < P.α * P.g)
    (h12 : 0 < P.α * P.H + (1 - P.α) * P.L) (y z : ℝ) :
    IsSJEq P y z ↔ y = sjYstar P ∧ z = P.c / (P.α * P.g) := by
  constructor
  · intro h
    obtain ⟨hy0, hy1, hz0, hz1⟩ := claim_11_5_r P h11 h12 h
    exact ⟨((eq_11_14_unique P h12.le).1 y).1 (eq_11_14 h hz0 hz1),
      (eq_11_13_unique h11 h hy0 hy1).1⟩
  · rintro ⟨rfl, rfl⟩
    exact claim_11_5_t_mixed_exists P h11 h12.le

/-- **Claim** (Tirole, p. 444): an equilibrium exists for all parameters (`S` if `c ≥ αg`;
otherwise `T` if `αH + (1 − α)L ≤ 0`, the mixed equilibrium if not). -/
theorem sj_exists (P : SJParams) : ∃ y z, IsSJEq P y z := by
  by_cases h11 : P.α * P.g ≤ P.c
  · exact ⟨0, 1, (eq_11_11 P).2 h11⟩
  · have h11 := not_le.1 h11
    by_cases h12 : P.α * P.H + (1 - P.α) * P.L ≤ 0
    · obtain ⟨z, hz⟩ := (eq_11_12 P).2 ⟨h11.le, h12⟩
      exact ⟨1, z, hz⟩
    · have h12 := not_le.1 h12
      exact ⟨_, _, claim_11_5_t_mixed_exists P h11 h12.le⟩

/-- **Claim** (Tirole, p. 444), precise: "there exists a unique equilibrium in this game". It
holds away from the boundaries `c = αg` and `αH + (1 − α)L = 0`. -/
theorem claim_11_5_t (P : SJParams) (h11 : P.c ≠ P.α * P.g)
    (h12 : P.α * P.H + (1 - P.α) * P.L ≠ 0) : ∃! yz : ℝ × ℝ, IsSJEq P yz.1 yz.2 := by
  rcases lt_or_gt_of_ne h11 with h11 | h11
  · rcases lt_or_gt_of_ne h12 with h12 | h12
    · refine ⟨(1, 1), (claim_11_5_t_T P h11 h12 1 1).2 ⟨rfl, rfl⟩, fun yz h => ?_⟩
      obtain ⟨e1, e2⟩ := (claim_11_5_t_T P h11 h12 yz.1 yz.2).1 h
      exact Prod.ext e1 e2
    · refine ⟨(sjYstar P, P.c / (P.α * P.g)),
        (claim_11_5_t_mixed P h11 h12 _ _).2 ⟨rfl, rfl⟩, fun yz h => ?_⟩
      obtain ⟨e1, e2⟩ := (claim_11_5_t_mixed P h11 h12 yz.1 yz.2).1 h
      exact Prod.ext e1 e2
  · refine ⟨(0, 1), (claim_11_5_t_S P h11 0 1).2 ⟨rfl, rfl⟩, fun yz h => ?_⟩
    obtain ⟨e1, e2⟩ := (claim_11_5_t_S P h11 yz.1 yz.2).1 h
    exact Prod.ext e1 e2

/-- **Claim** (Tirole, p. 444): uniqueness fails at `c = αg`: `S` (with exit) and an
equilibrium with predation probability `y > 0` (with exit) both exist. -/
theorem claim_11_5_t_not_unique_c (P : SJParams) (h11 : P.c = P.α * P.g) :
    IsSJEq P 0 1 ∧ ∃ y, 0 < y ∧ IsSJEq P y 1 := by
  refine ⟨(eq_11_11 P).2 h11.ge, ?_⟩
  by_cases h12 : P.α * P.H + (1 - P.α) * P.L ≤ 0
  · rw [← sjNum_one] at h12
    exact ⟨1, zero_lt_one, (sjEq_iff P 1 1).2 ⟨⟨zero_le_one, le_refl _⟩,
      ⟨zero_le_one, le_refl _⟩, fun _ => by linarith, fun h => absurd h (lt_irrefl _),
      fun _ => h12, fun h => absurd h (lt_irrefl _)⟩⟩
  · have h12 := not_le.1 h12
    obtain ⟨hiff, hy0, hy1⟩ := eq_11_14_unique P h12.le
    have hnum : sjNum P (sjYstar P) = 0 := (hiff _).2 rfl
    exact ⟨sjYstar P, hy0, (sjEq_iff P _ 1).2 ⟨⟨hy0.le, hy1⟩, ⟨zero_le_one, le_refl _⟩,
      fun _ => by linarith, fun _ => by linarith, fun _ => hnum.le,
      fun h => absurd h (lt_irrefl _)⟩⟩

/-- **Claim** (Tirole, p. 444): uniqueness fails when `αH + (1 − α)L = 0` (and `c < αg`): `T`
with every exit probability `z ∈ [c/(αg), 1]` is an equilibrium (a continuum). -/
theorem claim_11_5_t_not_unique_num (P : SJParams) (h11 : P.c < P.α * P.g)
    (h12 : P.α * P.H + (1 - P.α) * P.L = 0) {z : ℝ}
    (hz : z ∈ Set.Icc (P.c / (P.α * P.g)) 1) : IsSJEq P 1 z := by
  have hag : 0 < P.α * P.g := by linarith [P.hc]
  rw [← sjNum_one] at h12
  have hz0 : 0 ≤ z := le_trans (div_pos P.hc hag).le hz.1
  have hcz : P.c ≤ P.α * z * P.g := by
    have := hz.1
    rw [div_le_iff₀ hag] at this
    linarith
  exact (sjEq_iff P 1 z).2 ⟨⟨zero_le_one, le_refl _⟩, ⟨hz0, hz.2⟩, fun _ => hcz,
    fun h => absurd h (lt_irrefl _), fun _ => h12.le, fun _ => h12.ge⟩

/-- `sjEx1` satisfies the hypotheses of `claim_11_5_t_not_unique_num`, and `c/(αg) = 1/2 < 1`. -/
theorem sjEx1_boundary : sjEx1.c < sjEx1.α * sjEx1.g ∧
    sjEx1.α * sjEx1.H + (1 - sjEx1.α) * sjEx1.L = 0 ∧ sjEx1.c / (sjEx1.α * sjEx1.g) < 1 := by
  simp [sjEx1]; norm_num

/-! ### Footnote 27 -/

/-- **Footnote 27** (Tirole, p. 444), signal jamming: whatever firm 1 does, profit `L` has
probability `αy + (1 − α) ≥ 1 − α > 0`, so Bayes' rule always applies after `L`. -/
theorem footnote_11_27_sj (P : SJParams) {y : ℝ} (hy : 0 ≤ y) :
    1 - P.α ≤ P.α * y + (1 - P.α) ∧ 0 < P.α * y + (1 - P.α) :=
  ⟨by nlinarith [P.hα0], sj_den_pos P hy⟩

/-- **Footnote 27** (Tirole, p. 444), warranty: the Pareto-optimal contract under complete
information, `c₀`, is the same for all types. -/
theorem footnote_11_27_warranty (W : WarrParams) :
    ∀ q ∈ Set.Icc W.Pl W.Ph, WarrParetoOpt W q W.c0 := fun _ hq =>
  claim_11_5_o W ⟨lt_of_lt_of_le W.hPl hq.1, lt_of_le_of_lt hq.2 W.hPh⟩

/-- **Footnote 27** (Tirole, p. 444), predation game: since the crazy type always preys,
predation has probability `p₁σ + (1 − p₁) > 0`. -/
theorem footnote_11_27_predation (R : RepParams) {σ : ℝ} (hσ : 0 ≤ σ) :
    0 < R.p1 * σ + (1 - R.p1) := by
  have := mul_nonneg R.hp0.le hσ
  linarith [R.hp1]

/-- A reputation game with a pooling equilibrium: `D₁ = 1`, `P₁ = 0`, `M₁ = 3`, `D₂ = 1`,
`P₂ = −1`, `δ = 1`, `p₁ = 1/2`. -/
noncomputable def repPool : RepParams where
  D1 := 1
  P1 := 0
  M1 := 3
  D2 := 1
  P2 := -1
  δ := 1
  p1 := 1 / 2
  hD2 := by norm_num
  hP2 := by norm_num
  hD1 := by norm_num
  hM1 := by norm_num
  hδ := by norm_num
  hp0 := by norm_num
  hp1 := by norm_num

/-- **Footnote 27** (Tirole, p. 444), imprecise for the predation game. In a pooling
equilibrium accommodation has probability `0`, and Bayes' rule does not pin down the belief
after it: in `repPool` every `μ_A ∈ [1/2, 1]` gives a pooling PBE (Tirole's "accommodating
always signals sane", `μ_A = 1`, comes from the crazy type's commitment, not from Bayes'
rule). -/
theorem footnote_11_27_predation_leeway {μA : ℝ} (hμ : μA ∈ Set.Icc (1 / 2 : ℝ) 1) :
    IsRepPBE repPool 1 1 0 (1 / 2) μA := by
  refine ⟨⟨zero_le_one, le_refl _⟩, ⟨zero_le_one, le_refl _⟩, ⟨le_refl _, zero_le_one⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by linarith [hμ.1], hμ.2⟩, fun _ => ?_,
    fun h => absurd h (lt_irrefl _), fun _ => ?_, fun h => absurd h (lt_irrefl _),
    fun h => absurd h (lt_irrefl _), fun _ => ?_, ?_, fun h => absurd h (lt_irrefl _)⟩
  · simp only [repAcc, repPrey, repPool]; norm_num
  · simp only [repStay, repPool]; norm_num
  · simp only [repStay, repPool]; linarith [hμ.1]
  · simp only [repPool]; norm_num

end TIO.GameTheoryManual

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Existence of equilibrium and refinements in the signalling game

Tirole, §11.6.1 (pp. 444-446) and §11.6.2-§11.6.2.1 (pp. 446-448), equations (11.15)-(11.17)
and footnotes 28-30.

* **Existence** (§11.6.1): Debreu's theorem in Tirole's form (`claim_11_6_a`, MWG Proposition
  8.D.3; nonempty action sets are needed, `claim_11_6_a_needs_nonempty`); finite games: the
  mixed payoff is linear in a player's own strategy and continuous, and a mixed equilibrium
  exists (`claim_11_6_b`, MWG Proposition 8.D.2); Bayesian equilibrium through the game of
  `∑_i |T_i|` incarnations (`claim_11_6_c`, with `claim_11_4_a`); Kuhn's backward induction
  (`claim_11_6_d`, MWG Proposition 9.B.2); "trembling hand" perfect ⊂ sequential ⊂ PBE and
  existence of both (`claim_11_6_thp_sequential_pbe`, `claim_11_6_pbe_exists`, MWG Appendix 9.B).
* **Trembles** (§11.6.1.3): totally mixed strategies `Ã_i⁰` (`tTotallyMixed`), the
  constrained problem (11.15) (`IsEq1115`, `eq_11_15`: MWG's perturbed games), `ε`-perfect
  equilibria (`IsEpsPerfect`), their existence for given trembles (`claim_11_6_e`, which needs
  `∑_{a_i} ε(a_i) ≤ 1`, `claim_11_6_e_needs_sum`), Tirole's "trembling hand" perfect equilibrium
  as a limit (`IsTTHP`), which is a Nash equilibrium and exists (`claim_11_6_f`), and coincides
  with MWG's Definition 8.F.1 (`isTTHP_iff_isTHP`). Remarks 1-2: the agents' normal form is MWG's
  extensive-form THP (`remark_11_6_1`), which is a PBE (`remark_11_6_2`).
* **Game 1** (`claim_11_6_g`): in every perturbed equilibrium of its normal form player 2 puts
  the minimum weight on every strategy other than `a₂³ = (ℓ, r)` (`claim_11_6_g_tremble`), and
  `(R, a₂³)` is its unique trembling-hand perfect equilibrium (`claim_11_6_g`,
  `claim_11_6_g_tirole`).
* **The signalling game** (§11.6.2.1, `TSigGame`: finite types, arbitrary message and response
  types, so that a continuum of messages is allowed): best responses `BR(p̃₁, a₁)` and
  `BR(I, a₁)` (`TSigGame.BR`, `TSigGame.BRon`, `isBeliefOn_iff_mass`), Tirole's PBE (P₁), (P₂),
  (B) (`TSigGame.IsSigPBE`), bridged to MWG's PBE of Chapter 13, Appendix A
  (`isSigPBE_iff_mwg`); a PBE with mixed (finitely supported) sender strategies
  (`TSigGame.IsSigHybridPBE`, `isSigHybridPBE_of_pure`); off the path Bayes' rule imposes nothing
  (`claim_11_6_offpath`), on the path it pins beliefs down (`claim_11_6_onpath`). Remark 3: in the
  signalling game every PBE assessment is Kreps-Wilson consistent (`remark_11_6_3`).
* **Refinements**: Definition 1, weak dominance (11.16) (`TSigGame.WeakDomBy`; MWG's strict
  (13.AA.1) implies it, `eq_11_16`, not conversely, `eq_11_16_not_strict`); the reasonable
  restriction on beliefs (`sig_reasonable_iff`, impossible when `J = T₁`,
  `claim_11_6_reasonable_empty`); the stronger restriction on best responses
  (`TSigGame.WeakDomByBR`, `claim_11_6_stronger`); equilibrium dominance (11.16')
  (`TSigGame.EqWeakDom`, `eq_11_16_prime`, `eq_11_16_prime_of_mwg`); a weakly dominated action is
  equilibrium weakly dominated (`claim_11_6_h`, `claim_11_6_h_strict`); the Cho-Kreps condition
  (11.17) and the intuitive criterion (`TSigGame.CKCond`, `TSigGame.FailsIC`), bridged to MWG's
  (13.AA.4) (`eq_11_17`); its version for hybrid PBE (`TSigGame.FailsICHybrid`,
  `failsICHybrid_pure_iff`), with the hybrid equilibrium payoff well defined
  (`TSigGame.IsSigHybridPBE.exists_eqPay`).

Departures (see the corrections file): Debreu's theorem needs nonempty action sets; for given
trembles (11.15) needs `∑ ε(a_i) ≤ 1` (we assume `< 1`, as MWG); the stronger restriction
(Definition 1 on best responses) does not always enlarge the set of weakly dominated actions
(`claim_11_6_stronger_printed_false`), and a weakly dominated action need not be equilibrium
weakly dominated (`claim_11_6_h_printed_false`) because the strict inequality can be lost; the
printed intuitive criterion must require `T₁ − J ≠ ∅`, otherwise (11.17) is vacuous and the
unique PBE of a trivial game fails it (`claim_11_6_ic_printed_false`); "weakly dominated for all
types in `J`" in the criterion is read as Definition 2. The signalling game's PBE is bridged to
MWG's signalling-game PBE (pure strategies), not to MWG's extensive-form weak PBE; Remark 3's
consistency is stated on the signalling game directly. Dasgupta-Maskin, Kreps-Wilson's generic
coincidence, Cho-Sobel (footnote 30) and Kohlberg-Mertens existence are cited only (OPEN).
-/

namespace TIO.GameTheoryManual

open MWG.SimultaneousMoveGames MWG.NoncooperativeGames MWG.NoncooperativeGames.ExtensiveForm
  MWG.DynamicGames MWG.AdverseSelection Function Filter Topology

/-! ### §11.6.1 Existence of equilibrium -/

/-- **Theorem** (Tirole, §11.6.1, p. 444; a special case of Debreu 1952). If every `A_i` is a
(nonempty) compact and convex subset of a Euclidean space and every `Π^i` is continuous in `a`
and quasi-concave in `a_i`, there is a Nash equilibrium `a*`: `Π^i(a*) ≥ Π^i(a_i, a*_{−i})` for
all `i` and `a_i ∈ A_i`. This is MWG's Proposition 8.D.3. -/
theorem claim_11_6_a {I : Type*} [Finite I] [DecidableEq I] {M : I → ℕ}
    {payoff : I → ((i : I) → Fin (M i) → ℝ) → ℝ} {A : (i : I) → Set (Fin (M i) → ℝ)}
    (hne : ∀ i, (A i).Nonempty) (hconv : ∀ i, Convex ℝ (A i)) (hcpt : ∀ i, IsCompact (A i))
    (hcont : ∀ i, ContinuousOn (payoff i) (Set.pi Set.univ A))
    (hqc : ∀ i, ∀ a ∈ Set.pi Set.univ A,
      QuasiconcaveOn ℝ (A i) fun x => payoff i (update a i x)) :
    ∃ aStar ∈ Set.pi Set.univ A, ∀ i, ∀ x ∈ A i, payoff i (update aStar i x) ≤ payoff i aStar :=
  proposition_8_D_3 hne hconv hcpt hcont hqc

/-- **Correction to the Theorem** (Tirole, p. 444). The empty set is compact and convex, but if
some `A_{i₀}` is empty there is no action vector at all, so nonemptiness must be assumed. -/
theorem claim_11_6_a_needs_nonempty {I : Type*} [DecidableEq I] {M : I → ℕ}
    (payoff : I → ((i : I) → Fin (M i) → ℝ) → ℝ) {A : (i : I) → Set (Fin (M i) → ℝ)} (i₀ : I)
    (h : A i₀ = ∅) :
    Convex ℝ (A i₀) ∧ IsCompact (A i₀) ∧
      ¬ ∃ aStar ∈ Set.pi Set.univ A, ∀ i, ∀ x ∈ A i,
        payoff i (update aStar i x) ≤ payoff i aStar := by
  refine ⟨h ▸ convex_empty, h ▸ isCompact_empty, fun ⟨a, ha, _⟩ => ?_⟩
  have := ha i₀ (Set.mem_univ _)
  rw [h] at this
  exact this

/-- **Claim** (Tirole, §11.6.1, p. 444; Nash 1950). In a game with finitely many (nonempty) pure
strategies the set `Ã_i` of mixed strategies is compact and convex, `Π^i` (an expectation) is
linear in player `i`'s own mixed strategy and continuous in the profile, and a mixed-strategy
equilibrium exists (MWG Proposition 8.D.2). Matching pennies has no pure equilibrium
(`claim_11_2_f`). -/
theorem claim_11_6_b {I : Type*} [Fintype I] [DecidableEq I] {S : I → Type*}
    [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)] (N : NormalForm I S) :
    (∀ i, IsCompact (mixedExtension (S i)) ∧ Convex ℝ (mixedExtension (S i))) ∧
      (∀ i, Continuous fun σ : (j : I) → S j → ℝ => N.mixedPayoff σ i) ∧
      (∀ (σ : (j : I) → S j → ℝ) (i : I) (x y : S i → ℝ) (u v : ℝ),
        N.mixedPayoff (update σ i (u • x + v • y)) i =
          u * N.mixedPayoff (update σ i x) i + v * N.mixedPayoff (update σ i y) i) ∧
      ∃ σ, IsMixedNash N σ := by
  refine ⟨fun i => ⟨isCompact_mixedExtension _, convex_mixedExtension _⟩,
    fun i => continuous_mixedPayoff N i, fun σ i x y u v => ?_, proposition_8_D_2 N⟩
  simp only [mixedPayoff_update, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-- **Claim** (Tirole, §11.6.1.1, p. 445). The Bayesian game is transformed into a game between
the `∑_i |T_i|` incarnations `(i, t_i)` of the players, each maximising its own (conditional)
expected payoff. This game is finite, so it has a mixed-strategy equilibrium (in which every
type mixes independently), and its pure equilibria are exactly the Bayesian equilibria of the
original game (`claim_11_4_a`); MWG's mixed Bayesian Nash equilibrium also exists. -/
theorem claim_11_6_c {I : Type*} {S Θ : I → Type*} [Fintype I] [DecidableEq I]
    [∀ i, Fintype (Θ i)] [∀ i, DecidableEq (Θ i)] [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    (G : BayesianGame I S Θ) (hG : G.IsPrior) :
    (∃ σ, IsMixedNash (bayesAgentForm G) σ) ∧
      (∀ s : (i : I) → Θ i → S i,
        IsNashEquilibrium (bayesAgentForm G) (fun p => s p.1 p.2) ↔ G.IsBNE s) ∧
      ∃ σ, IsMixedNash G.toNormalForm σ :=
  ⟨proposition_8_D_2 (bayesAgentForm G), fun s => (claim_11_4_a G hG s).symm,
    G.exists_mixed_BNE⟩

/-- **Claim** (Tirole, §11.6.1.2, p. 445). For games of perfect information Kuhn's algorithm
(backward induction) constructs a (pure) perfect equilibrium: MWG Proposition 9.B.2. -/
theorem claim_11_6_d {I A H : Type*} [DecidableEq A] [Fintype A] [DecidableEq I]
    (G : ExtensiveForm I A H) (hPI : G.PerfectInformation) :
    ∃ s : (i : I) → G.PureStrategy i, IsSPNE G (pureB G s) :=
  (proposition_9_B_2 G hPI).1

/-- **Claim** (Tirole, §11.6.1.3, p. 445). A "trembling hand" perfect equilibrium (in the
agents' normal form, MWG Appendix 9.B) is a sequential equilibrium (Kreps-Wilson), which is a
PBE: "trembling hand" perfect ⊂ sequential ⊂ perfect Bayesian (perfect recall, nature with full
support). -/
theorem claim_11_6_thp_sequential_pbe {I A H : Type*} [DecidableEq A] [Fintype A]
    [DecidableEq I] [DecidableEq H] [Fintype H] (G : ExtensiveForm I A H)
    (hPR : G.PerfectRecall) (hN : NatureFullSupport G) {F : I → H → A → ℝ}
    (hF : IsEFTHP G F) : ∃ μ, IsSequentialEq G F μ ∧ IsTPBE G F μ := by
  obtain ⟨μ, hμ⟩ := isSequentialEq_of_isEFTHP G hPR hN hF
  exact ⟨μ, hμ, remark_11_5_sequential hμ⟩

/-- **Claim** (Tirole, §11.6.1.3, p. 445). Existence of a PBE and of a sequential equilibrium
"as by-products" of the existence of a "trembling hand" perfect equilibrium (finite games with
perfect recall, nature with full support). -/
theorem claim_11_6_pbe_exists {I A H : Type*} [DecidableEq A] [Fintype A] [DecidableEq I]
    [DecidableEq H] [Fintype H] (G : ExtensiveForm I A H) (hPR : G.PerfectRecall)
    (hN : NatureFullSupport G) : ∃ F μ, IsEFTHP G F ∧ IsSequentialEq G F μ ∧ IsTPBE G F μ := by
  obtain ⟨F, hF⟩ := exists_isEFTHP G
  obtain ⟨μ, hμ, hP⟩ := claim_11_6_thp_sequential_pbe G hPR hN hF
  exact ⟨F, μ, hF, hμ, hP⟩

/-! ### §11.6.1.3 Trembles: (11.15), `ε`-perfect and "trembling hand" perfect equilibrium -/

/-- **Definition** (Tirole, §11.6.1.3, p. 445). The totally mixed strategies
`Ã_i⁰ = {σ_i ∈ ℝ^{|A_i|} : ∑_{a_i} σ_i(a_i) = 1, σ_i(a_i) > 0 for all a_i}` (printed with
`σ_1` for `σ_i`). -/
def tTotallyMixed (B : Type*) [Fintype B] : Set (B → ℝ) :=
  {σ | ∑ a, σ a = 1 ∧ ∀ a, 0 < σ a}

/-- Tirole's `Ã_i⁰` is MWG's set of totally mixed strategies (Section 8.F). -/
theorem mem_tTotallyMixed_iff {B : Type*} [Fintype B] (σ : B → ℝ) :
    σ ∈ tTotallyMixed B ↔ IsTotallyMixed σ :=
  ⟨fun h => ⟨⟨fun a => (h.2 a).le, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩

variable {I : Type*} {S : I → Type*} [Fintype I] [DecidableEq I] [∀ i, Fintype (S i)]
  [∀ i, DecidableEq (S i)]

/-- **(11.15)** (Tirole, p. 445). Given the minimum trembles `ε(a_i)`, `σ_i` solves player `i`'s
problem `max_{σ_i} Π^i(σ_i, σ_{−i})` subject to `σ_i(a_i) ≥ ε(a_i)` for all `a_i` (over mixed
strategies; the constraint set is MWG's `Δ_ε(S_i)`). -/
def IsEq1115 (N : NormalForm I S) (e : (i : I) → S i → ℝ) (σ : (i : I) → S i → ℝ) (i : I) :
    Prop :=
  σ i ∈ perturbedSet e i ∧
    ∀ τ ∈ perturbedSet e i, N.mixedPayoff (update σ i τ) i ≤ N.mixedPayoff σ i

/-- **Definition** (Tirole, p. 445). An `ε`-perfect equilibrium: a profile of totally mixed
strategies such that, for some trembles `0 < ε(a_i) < ε`, every `σ_i` solves (11.15). -/
def IsEpsPerfect (N : NormalForm I S) (ε : ℝ) (σ : (i : I) → S i → ℝ) : Prop :=
  (∀ i, σ i ∈ tTotallyMixed (S i)) ∧ ∃ e : (i : I) → S i → ℝ,
    (∀ i a, 0 < e i a ∧ e i a < ε) ∧ ∀ i, IsEq1115 N e σ i

/-- **Definition** (Tirole, p. 445). A "trembling hand" perfect equilibrium: a limit of
`ε`-perfect equilibria as `ε` tends to zero. -/
def IsTTHP (N : NormalForm I S) (σ : (i : I) → S i → ℝ) : Prop :=
  ∃ (εs : ℕ → ℝ) (σs : ℕ → (i : I) → S i → ℝ), Tendsto εs atTop (𝓝 0) ∧
    (∀ k, IsEpsPerfect N (εs k) (σs k)) ∧ Tendsto σs atTop (𝓝 σ)

omit [∀ i, DecidableEq (S i)] in
/-- **(11.15)** (Tirole, p. 445): "an `ε`-perfect equilibrium is a Nash equilibrium of a
constrained game". A profile solves (11.15) for every player iff it is a Nash equilibrium of
MWG's perturbed game `Γ_ε`. -/
theorem eq_11_15 (N : NormalForm I S) (e : (i : I) → S i → ℝ) (σ : (i : I) → S i → ℝ) :
    (∀ i, IsEq1115 N e σ i) ↔ IsPerturbedNash N e σ :=
  ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩

omit [∀ i, DecidableEq (S i)] in
/-- **Claim** (Tirole, p. 445). For given trembles `{ε(a_i)}` with `0 < ε(a_i) < ε` (and
`∑_{a_i} ε(a_i) < 1`, needed for the constraint set to be nonempty), an `ε`-perfect equilibrium
exists, by Debreu's theorem: the constrained strategy sets are compact convex subsets of the
simplices. -/
theorem claim_11_6_e [∀ i, Nonempty (S i)] (N : NormalForm I S) {ε : ℝ}
    {e : (i : I) → S i → ℝ} (he : ∀ i a, 0 < e i a ∧ e i a < ε)
    (hsum : ∀ i, ∑ a, e i a < 1) :
    ∃ σ, IsEpsPerfect N ε σ ∧ ∀ i, IsEq1115 N e σ i := by
  have hP : IsPerturbation e := by
    refine ⟨fun i a => ⟨(he i a).1, ?_⟩, hsum⟩
    exact (Finset.single_le_sum (fun b _ => (he i b).1.le) (Finset.mem_univ a)).trans_lt
      (hsum i)
  obtain ⟨σ, hσ⟩ := exists_perturbedNash N hP
  have h15 := (eq_11_15 N e σ).2 hσ
  exact ⟨σ, ⟨fun i => (mem_tTotallyMixed_iff _).2 (isTotallyMixed_of_perturbedNash hP hσ i),
    e, he, h15⟩, h15⟩

omit [Fintype I] [DecidableEq I] [∀ i, DecidableEq (S i)] in
/-- **Correction to (11.15)** (Tirole, p. 445). If `∑_{a_i} ε(a_i) > 1` for some player no mixed
strategy satisfies the constraints, so (11.15) has no solution. -/
theorem claim_11_6_e_needs_sum {e : (i : I) → S i → ℝ} {i : I} (h : 1 < ∑ a, e i a) :
    perturbedSet e i = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun τ hτ => ?_
  have : ∑ a, e i a ≤ ∑ a, τ a := Finset.sum_le_sum fun a _ => hτ.1 a
  linarith [hτ.2]

omit [∀ i, DecidableEq (S i)] in
/-- **Claim** (Tirole, p. 445): "because the profit functions `Π^i` are continuous, any limit is
a Nash equilibrium (from condition 11.15)". -/
theorem claim_11_6_f_nash (N : NormalForm I S) {σ : (i : I) → S i → ℝ} (h : IsTTHP N σ) :
    IsMixedNash N σ := by
  obtain ⟨εs, σs, hε0, hεp, hlim⟩ := h
  choose hTM e he h15 using hεp
  have hmixk : ∀ k i, IsMixedStrategy (σs k i) := fun k i =>
    ((mem_tTotallyMixed_iff _).1 (hTM k i)).1
  have hσ : IsMixedProfile σ := by
    intro i
    have hcl : IsClosed (mixedExtension (S i)) := (isCompact_mixedExtension (S i)).isClosed
    exact hcl.mem_of_tendsto ((continuous_apply i).tendsto σ |>.comp hlim)
      (Eventually.of_forall fun k => hmixk k i)
  refine ⟨hσ, fun i τ hτ => ?_⟩
  -- the trembles vanish
  have he0 : ∀ a, Tendsto (fun k => e k i a) atTop (𝓝 0) := fun a =>
    squeeze_zero (fun k => (he k i a).1.le) (fun k => (he k i a).2.le) hε0
  set E : ℕ → ℝ := fun k => ∑ a, e k i a with hE
  have hE0 : Tendsto E atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (S i)) fun a _ => he0 a
    simpa using this
  have hE1 : ∀ k, E k ≤ 1 := fun k => by
    rw [← (hmixk k i).2]
    exact Finset.sum_le_sum fun a _ => ((h15 k i).1).1 a
  set τs : ℕ → S i → ℝ := fun k => (1 - E k) • τ + e k i with hτs
  have hτlim : Tendsto τs atTop (𝓝 τ) := by
    have h1 : Tendsto (fun k => (1 - E k) • τ) atTop (𝓝 ((1 - 0 : ℝ) • τ)) :=
      (tendsto_const_nhds.sub hE0).smul_const τ
    have h2 : Tendsto (fun k => e k i) atTop (𝓝 0) := tendsto_pi_nhds.2 he0
    simpa using h1.add h2
  have hτmem : ∀ k, τs k ∈ perturbedSet (e k) i := by
    intro k
    refine ⟨fun a => ?_, ?_⟩
    · simp only [hτs, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hτ.1 a, hE1 k]
    · simp only [hτs, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hτ.2, mul_one, hE]
      ring
  have hineq : ∀ k, N.mixedPayoff (update (σs k) i (τs k)) i ≤ N.mixedPayoff (σs k) i :=
    fun k => (h15 k i).2 _ (hτmem k)
  have hl1 := tendsto_mixedPayoff_update N i hlim hτlim
  have hl2 : Tendsto (fun k => N.mixedPayoff (σs k) i) atTop (𝓝 (N.mixedPayoff σ i)) :=
    ((continuous_mixedPayoff N i).tendsto σ).comp hlim
  exact le_of_tendsto_of_tendsto' hl1 hl2 hineq

omit [∀ i, DecidableEq (S i)] in
/-- **Bridge** (Tirole, p. 445; MWG Definition 8.F.1). Tirole's "trembling hand" perfect
equilibrium (a limit of `ε`-perfect equilibria) is MWG's normal-form trembling-hand perfect
Nash equilibrium. -/
theorem isTTHP_iff_isTHP (N : NormalForm I S) (σ : (i : I) → S i → ℝ) :
    IsTTHP N σ ↔ IsTHP N σ := by
  constructor
  · intro h
    have hNE := claim_11_6_f_nash N h
    obtain ⟨εs, σs, hε0, hεp, hlim⟩ := h
    choose hTM e he h15 using hεp
    set c : ℝ := ∑ i, (Fintype.card (S i) : ℝ) + 1 with hc
    have hcard : ∀ i, (Fintype.card (S i) : ℝ) < c := by
      intro i
      have : (Fintype.card (S i) : ℝ) ≤ ∑ j, (Fintype.card (S j) : ℝ) :=
        Finset.single_le_sum (f := fun j => (Fintype.card (S j) : ℝ))
          (fun j _ => Nat.cast_nonneg _) (Finset.mem_univ i)
      linarith
    have hcpos : 0 < c := by
      have : (0 : ℝ) ≤ ∑ i, (Fintype.card (S i) : ℝ) :=
        Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
      linarith
    have hev : ∀ᶠ k in atTop, εs k < 1 / c :=
      hε0.eventually (gt_mem_nhds (one_div_pos.2 hcpos))
    obtain ⟨K, hK⟩ := eventually_atTop.1 hev
    have hc1 : 1 / c ≤ 1 := by
      rw [div_le_one hcpos]
      have : (0 : ℝ) ≤ ∑ i, (Fintype.card (S i) : ℝ) :=
        Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
      linarith
    have hpert : ∀ k, IsPerturbation (e (k + K)) := by
      intro k
      have hk := hK (k + K) (Nat.le_add_left K k)
      refine ⟨fun i a => ⟨(he _ i a).1, by linarith [(he (k + K) i a).2]⟩, fun i => ?_⟩
      have h1 : ∑ a, e (k + K) i a ≤ ∑ _a : S i, εs (k + K) :=
        Finset.sum_le_sum fun a _ => (he _ i a).2.le
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
      have h2 : (Fintype.card (S i) : ℝ) * εs (k + K) ≤ (Fintype.card (S i) : ℝ) * (1 / c) :=
        mul_le_mul_of_nonneg_left hk.le (Nat.cast_nonneg _)
      have h3 : (Fintype.card (S i) : ℝ) * (1 / c) < 1 := by
        rw [mul_one_div, div_lt_one hcpos]
        exact hcard i
      linarith
    refine ⟨hNE, fun k => e (k + K), fun k => σs (k + K), hpert, fun i a => ?_,
      fun k => (eq_11_15 N _ _).1 (h15 (k + K)), (tendsto_add_atTop_iff_nat K).2 hlim⟩
    exact squeeze_zero (fun k => (he (k + K) i a).1.le) (fun k => (he (k + K) i a).2.le)
      ((tendsto_add_atTop_iff_nat K).2 hε0)
  · rintro ⟨-, ε, σs, hε, hε0, hσs, hlim⟩
    set εs : ℕ → ℝ := fun k => ∑ i, ∑ a, ε k i a + 1 / ((k : ℝ) + 1) with hεs
    refine ⟨εs, σs, ?_, fun k => ⟨fun i => (mem_tTotallyMixed_iff _).2
      (isTotallyMixed_of_perturbedNash (hε k) (hσs k) i), ε k, fun i a => ⟨(hε k).1 i a |>.1,
        ?_⟩, (eq_11_15 N _ _).2 (hσs k)⟩, hlim⟩
    · have h1 : Tendsto (fun k => ∑ i, ∑ a, ε k i a) atTop (𝓝 0) := by
        have := tendsto_finsetSum (Finset.univ : Finset I) fun i _ =>
          tendsto_finsetSum (Finset.univ : Finset (S i)) fun a _ => hε0 i a
        simpa using this
      simpa only [add_zero] using h1.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · have h1 : ε k i a ≤ ∑ a', ε k i a' :=
        Finset.single_le_sum (fun b _ => ((hε k).1 i b).1.le) (Finset.mem_univ a)
      have h2 : ∑ a', ε k i a' ≤ ∑ j, ∑ a', ε k j a' :=
        Finset.single_le_sum (f := fun j => ∑ a', ε k j a')
          (fun j _ => Finset.sum_nonneg fun b _ => ((hε k).1 j b).1.le) (Finset.mem_univ i)
      have h3 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      simp only [hεs]
      linarith

omit [∀ i, DecidableEq (S i)] in
/-- **Claim** (Tirole, p. 445). Because strategy spaces are compact a "trembling hand" perfect
equilibrium exists (a convergent subsequence of `ε`-perfect equilibria), and any such limit is
a Nash equilibrium (MWG Exercise 8.F.3, Selten 1975). -/
theorem claim_11_6_f [∀ i, Nonempty (S i)] (N : NormalForm I S) :
    (∃ σ, IsTTHP N σ) ∧ ∀ σ, IsTTHP N σ → IsMixedNash N σ := by
  obtain ⟨σ, hσ⟩ := exercise_8_F_3 N
  exact ⟨⟨σ, (isTTHP_iff_isTHP N σ).2 hσ⟩, fun σ h => claim_11_6_f_nash N h⟩

/-- **Remark 1** (Tirole, p. 445). In the agents' normal form every information set is a
distinct player with the payoff of the player it incarnates, and trembles at different
information sets are independent; the resulting "trembling hand" perfect equilibrium is MWG's
extensive-form trembling-hand perfect equilibrium (Definition 9.BB.1), which exists. -/
theorem remark_11_6_1 {I A H : Type*} [DecidableEq A] [Fintype A] [DecidableEq H]
    [Fintype H] (G : ExtensiveForm I A H) : ∃ F, IsEFTHP G F :=
  exists_isEFTHP G

/-- **Remark 2** (Tirole, pp. 445-446). A "trembling hand" perfect equilibrium is not only a
Nash equilibrium but also a PBE (perfect recall, nature with full support). -/
theorem remark_11_6_2 {I A H : Type*} [DecidableEq A] [Fintype A] [DecidableEq I]
    [DecidableEq H] [Fintype H] (G : ExtensiveForm I A H) (hPR : G.PerfectRecall)
    (hN : NatureFullSupport G) {F : I → H → A → ℝ} (hF : IsEFTHP G F) : ∃ μ, IsTPBE G F μ := by
  obtain ⟨μ, -, hP⟩ := claim_11_6_thp_sequential_pbe G hPR hN hF
  exact ⟨μ, hP⟩

/-! ### Game 1 (Remark 2, p. 446) -/

/-- A weakly dominated pure strategy is weakly dominated as a mixed strategy (in the sense used
by MWG's Proposition 8.F.2). -/
theorem mixedWeaklyDominated_pureMixed {N : NormalForm I S} {i : I} {s' s : S i}
    (h : WeaklyDominates N i s' s) : MixedWeaklyDominated N i (pureMixed s) := by
  refine ⟨pureMixed s', isMixedStrategy_pureMixed s', (mixedWeaklyDominates_iff_pure N i _ _).2
    ⟨fun r => ?_, ?_⟩⟩
  · rw [mixedPayoff_pureProfile_update, mixedPayoff_pureProfile_update]
    exact h.1 r
  · obtain ⟨r, hr⟩ := h.2
    exact ⟨r, by rw [mixedPayoff_pureProfile_update, mixedPayoff_pureProfile_update]; exact hr⟩

/-- **Claim** (Tirole, p. 446): "if player 1 is forced to play `R` with probability at least
`ε(R) > 0`, player 2 necessarily puts as much weight as he can on `r` following `R`". In every
perturbed equilibrium of the normal form of Game 1, player 2 plays each strategy other than
`a₂³ = (ℓ, r)` with its minimal probability. -/
theorem claim_11_6_g_tremble {e : (i : Fin 2) → S2 2 4 i → ℝ}
    {σ : (i : Fin 2) → S2 2 4 i → ℝ} (he : IsPerturbation e) (h : IsPerturbedNash game1 e σ) :
    σ 1 (0 : Fin 4) = e 1 (0 : Fin 4) ∧ σ 1 (1 : Fin 4) = e 1 (1 : Fin 4) ∧
      σ 1 (3 : Fin 4) = e 1 (3 : Fin 4) := by
  have hTM := isTotallyMixed_of_perturbedNash he h 0
  have hL : 0 < σ 0 (0 : Fin 2) := hTM.2 (0 : Fin 2)
  have hR : 0 < σ 0 (1 : Fin 2) := hTM.2 (1 : Fin 2)
  have hcol : ∀ b : Fin 4, game1.mixedPayoff (update σ 1 (pureMixed b)) 1 =
      σ 0 (0 : Fin 2) * g1U₂ 0 b + σ 0 (1 : Fin 2) * g1U₂ 1 b := fun b => by
    rw [bimatrix_mixedPayoff_col]
    exact Fin.sum_univ_two _
  have key : ∀ b : Fin 4, σ 0 (0 : Fin 2) * g1U₂ 0 b + σ 0 (1 : Fin 2) * g1U₂ 1 b <
      σ 0 (0 : Fin 2) * g1U₂ 0 2 + σ 0 (1 : Fin 2) * g1U₂ 1 2 → σ 1 b = e 1 b := fun b hb =>
    perturbedNash_eq_of_not_best h 1 (b := (2 : Fin 4)) (by rw [hcol, hcol]; exact hb)
  rw [figure_11_3_game1.2] at key
  refine ⟨key 0 ?_, key 1 ?_, key 3 ?_⟩ <;> simp <;> linarith

/-- **Claim** (Tirole, p. 446): "on the normal form of game 1, Selten's construction yields only
the unique perfect equilibrium". The unique (normal-form) trembling-hand perfect equilibrium of
Game 1 is `(R, a₂³) = (R, (ℓ, r))`; the noncredible threat `(L, a₂¹)` is not. -/
theorem claim_11_6_g (σ : (i : Fin 2) → S2 2 4 i → ℝ) :
    IsTHP game1 σ ↔ σ = mp (pureMixed (1 : Fin 2)) (pureMixed (2 : Fin 4)) := by
  have key : ∀ σ : (i : Fin 2) → S2 2 4 i → ℝ, IsTHP game1 σ →
      σ = mp (pureMixed (1 : Fin 2)) (pureMixed (2 : Fin 4)) := by
    intro σ h
    obtain ⟨hd0, hd1, hd3, -⟩ := claim_11_2_a
    have h0 := proposition_8_F_2_pure game1 h 1 (0 : Fin 4) (mixedWeaklyDominated_pureMixed hd0)
    have h1 := proposition_8_F_2_pure game1 h 1 (1 : Fin 4) (mixedWeaklyDominated_pureMixed hd1)
    have h3 := proposition_8_F_2_pure game1 h 1 (3 : Fin 4) (mixedWeaklyDominated_pureMixed
      ⟨fun r => (hd3 r).le, ⟨pp 0 0, hd3 _⟩⟩)
    have hs1 := (h.1.1 1).2
    have hs0 := (h.1.1 0).2
    change σ 1 (0 : Fin 4) = 0 at h0
    change σ 1 (1 : Fin 4) = 0 at h1
    change σ 1 (3 : Fin 4) = 0 at h3
    replace hs1 : σ 1 (0 : Fin 4) + σ 1 (1 : Fin 4) + σ 1 (2 : Fin 4) + σ 1 (3 : Fin 4) = 1 :=
      (Fin.sum_univ_four _).symm.trans hs1
    replace hs0 : σ 0 (0 : Fin 2) + σ 0 (1 : Fin 2) = 1 := (Fin.sum_univ_two _).symm.trans hs0
    have h2 : σ 1 (2 : Fin 4) = 1 := by linarith
    have hdev := h.1.2 0 (pureMixed (1 : Fin 2)) (isMixedStrategy_pureMixed _)
    rw [bimatrix_mixedPayoff_row, (bimatrix_mixedPayoff g1U₁ g1U₂ σ).1,
      figure_11_3_game1.1] at hdev
    simp only [Fin.sum_univ_two, Fin.sum_univ_four] at hdev
    simp [h0, h1, h2, h3] at hdev
    have hL0 : σ 0 (0 : Fin 2) = 0 := by linarith [(h.1.1 0).1 (0 : Fin 2)]
    have hR1 : σ 0 (1 : Fin 2) = 1 := by linarith
    funext i a
    fin_cases i
    · fin_cases a
      · change σ 0 (0 : Fin 2) = pureMixed (1 : Fin 2) 0
        rw [hL0]; simp [pureMixed]
      · change σ 0 (1 : Fin 2) = pureMixed (1 : Fin 2) 1
        rw [hR1]; simp [pureMixed]
    · fin_cases a
      · change σ 1 (0 : Fin 4) = pureMixed (2 : Fin 4) 0
        rw [h0]; simp [pureMixed]
      · change σ 1 (1 : Fin 4) = pureMixed (2 : Fin 4) 1
        rw [h1]; simp [pureMixed]
      · change σ 1 (2 : Fin 4) = pureMixed (2 : Fin 4) 2
        rw [h2]; simp [pureMixed]
      · change σ 1 (3 : Fin 4) = pureMixed (2 : Fin 4) 3
        rw [h3]; simp [pureMixed]
  refine ⟨key σ, fun hσ => ?_⟩
  have : ∀ i, Nonempty (S2 2 4 i) := fun i => ⟨⟨0, by fin_cases i <;> simp⟩⟩
  obtain ⟨τ, hτ⟩ := exercise_8_F_3 game1
  rw [hσ, ← key τ hτ]
  exact hτ

/-- **Claim** (Tirole, p. 446), in Tirole's form: the unique limit of `ε`-perfect equilibria of
the normal form of Game 1 is `(R, a₂³)`. -/
theorem claim_11_6_g_tirole (σ : (i : Fin 2) → S2 2 4 i → ℝ) :
    IsTTHP game1 σ ↔ σ = mp (pureMixed (1 : Fin 2)) (pureMixed (2 : Fin 4)) :=
  (isTTHP_iff_isTHP game1 σ).trans (claim_11_6_g σ)

/-! ### §11.6.2.1 The signalling game -/

/-- **Model** (Tirole, §11.6.2.1, p. 447). The signalling game: player 1 (the leader, or sender)
knows his own type `t₁ ∈ T₁` and chooses `a₁ ∈ A₁`; player 2 (the follower, or receiver), whose
type is common knowledge, observes `a₁` and chooses `a₂ ∈ A₂`; payoffs are `Π^i(a₁, a₂, t₁)`.
The prior `p₁(t₁)` is passed separately. `T₁` is finite; `A₁` and `A₂` are arbitrary types (a
continuum of education levels and wage demands is allowed). -/
structure TSigGame (T A₁ A₂ : Type*) where
  /-- The sender's payoff `Π¹(a₁, a₂, t₁)`. -/
  pay1 : A₁ → A₂ → T → ℝ
  /-- The receiver's payoff `Π²(a₁, a₂, t₁)`. -/
  pay2 : A₁ → A₂ → T → ℝ

variable {T A₁ A₂ : Type*}

/-- Tirole's signalling game as an MWG signalling game (Chapter 13, Appendix A) with a single
responder (`J = Unit`). -/
def TSigGame.toMWG (G : TSigGame T A₁ A₂) : SignalingGame T A₁ Unit (fun _ => A₂) where
  u1 a s t := G.pay1 a (s ()) t
  u _ a s t := G.pay2 a (s ()) t

/-- **Definition 1, (11.16)** (Tirole, p. 447). `a₁` is weakly dominated by `a₁'` for type `t₁`:
`Π¹(a₁, a₂, t₁) ≤ Π¹(a₁', a₂', t₁)` for all `a₂, a₂' ∈ A₂`, with at least one strict inequality
for some `(a₂, a₂')`. -/
def TSigGame.WeakDomBy (G : TSigGame T A₁ A₂) (a a' : A₁) (t : T) : Prop :=
  (∀ a₂ a₂', G.pay1 a a₂ t ≤ G.pay1 a' a₂' t) ∧ ∃ a₂ a₂', G.pay1 a a₂ t < G.pay1 a' a₂' t

/-- **Definition 1** (Tirole, p. 447). `a₁` is weakly dominated for type `t₁` if it is weakly
dominated by some action `a₁'` for `t₁`. -/
def TSigGame.WeakDom (G : TSigGame T A₁ A₂) (a : A₁) (t : T) : Prop :=
  ∃ a', G.WeakDomBy a a' t

/-- **Definition** (Tirole, p. 447). `J = {t₁ ∈ T₁ | a₁ is weakly dominated for type t₁}`. -/
def TSigGame.domTypes (G : TSigGame T A₁ A₂) (a : A₁) : Set T :=
  {t | G.WeakDom a t}

/-- The equilibrium payoff `Π^{1*}(t₁) = Π¹(a₁*(t₁), a₂*(a₁*(t₁)), t₁)` of type `t₁`. -/
def TSigGame.eqPay (G : TSigGame T A₁ A₂) (aS : T → A₁) (sS : A₁ → A₂) (t : T) : ℝ :=
  G.pay1 (aS t) (sS (aS t)) t

variable [Fintype T]

/-- The receiver's expected payoff `∑_{t₁} p̃₁(t₁)Π²(a₁, a₂, t₁)` under the belief `p̃₁`. -/
def TSigGame.expPay2 (G : TSigGame T A₁ A₂) (μ : T → ℝ) (a : A₁) (a₂ : A₂) : ℝ :=
  ∑ t, μ t * G.pay2 a a₂ t

/-- **Definition** (Tirole, p. 447).
`BR(p̃₁, a₁) = argmax_{a₂ ∈ A₂} ∑_{t₁ ∈ T₁} p̃₁(t₁)Π²(a₁, a₂, t₁)`. -/
def TSigGame.BR (G : TSigGame T A₁ A₂) (μ : T → ℝ) (a : A₁) : Set A₂ :=
  {a₂ | ∀ b, G.expPay2 μ a b ≤ G.expPay2 μ a a₂}

/-- **Definition** (Tirole, p. 448). `BR(I, a₁) = ⋃_{p̃₁ : p̃₁(I) = 1} BR(p̃₁, a₁)`: player 2's best
responses when his beliefs put all the weight on `I` (`isBeliefOn_iff_mass`). -/
def TSigGame.BRon (G : TSigGame T A₁ A₂) (K : Set T) (a : A₁) : Set A₂ :=
  {a₂ | ∃ μ, SignalingGame.IsBeliefOn K μ ∧ a₂ ∈ G.BR μ a}

open Classical in
/-- **p. 448.** A belief puts all the weight on `I` (`p̃₁(I) = 1`) iff it is concentrated on `I`
(MWG's `IsBeliefOn`). -/
theorem isBeliefOn_iff_mass (K : Set T) (μ : T → ℝ) :
    SignalingGame.IsBeliefOn K μ ↔
      (∀ t, 0 ≤ μ t) ∧ ∑ t, μ t = 1 ∧ ∑ t ∈ Finset.univ.filter (· ∈ K), μ t = 1 := by
  constructor
  · rintro ⟨h0, h1, hs⟩
    refine ⟨h0, h1, ?_⟩
    rw [← h1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs with ht
    · rfl
    · exact (le_antisymm (not_lt.1 fun hp => ht (hs t hp)) (h0 t)).symm
  · rintro ⟨h0, h1, hK⟩
    refine ⟨h0, h1, fun t ht => ?_⟩
    by_contra hn
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ K) μ
    rw [h1, hK] at hsplit
    have hz : ∑ x ∈ Finset.univ.filter (fun x => ¬ x ∈ K), μ x = 0 := by linarith
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => h0 x)).1 hz t (by simp [hn])
    linarith

/-- The responder's Nash condition in MWG's response game is Tirole's best response. -/
theorem toMWG_nash_iff (G : TSigGame T A₁ A₂) (a : A₁) (μ : T → ℝ) (s : (j : Unit) → A₂) :
    IsNashEquilibrium (G.toMWG.responseGame a μ) s ↔ s () ∈ G.BR μ a := by
  constructor
  · intro h b
    simpa [SignalingGame.responseGame, TSigGame.toMWG, TSigGame.expPay2] using h () b
  · intro h j b
    cases j
    simpa [SignalingGame.responseGame, TSigGame.toMWG, TSigGame.expPay2] using h b

/-- **Bridge** (Tirole, p. 448; MWG p. 469). `BR(I, a₁)` is MWG's set `S*(I, a₁)` of equilibrium
responses to beliefs concentrated on `I`. -/
theorem mem_eqResponses_iff (G : TSigGame T A₁ A₂) (K : Set T) (a : A₁)
    (s : (j : Unit) → A₂) : s ∈ G.toMWG.eqResponses K a ↔ s () ∈ G.BRon K a := by
  constructor
  · rintro ⟨μ, hμ, hN⟩
    exact ⟨μ, hμ, (toMWG_nash_iff G a μ s).1 hN⟩
  · rintro ⟨μ, hμ, hN⟩
    exact ⟨μ, hμ, (toMWG_nash_iff G a μ s).2 hN⟩

open Classical in
/-- **(B)** (Tirole, p. 447). The posterior `ν = p̃₁(· | a₁)` is derived from the prior `p₁` and
the sender's strategy `a₁*(·)` by Bayes' rule "when applicable", i.e. when some type plays `a₁`. -/
def sigBayesAt (p : T → ℝ) (aS : T → A₁) (a : A₁) (ν : T → ℝ) : Prop :=
  (∃ t', aS t' = a) → ∀ t,
    ν t * ∑ t' ∈ Finset.univ.filter (fun t' => aS t' = a), p t' = if aS t = a then p t else 0

/-- **Definition** (Tirole, p. 447). A perfect Bayesian equilibrium of the signalling game:
strategies `a₁*(t₁)`, `a₂*(a₁)` and posterior beliefs `p̃₁(t₁ | a₁)` with
(P₁) `a₂*(a₁) ∈ argmax_{a₂} ∑_{t₁} p̃₁(t₁ | a₁)Π²(a₁, a₂, t₁)`,
(P₂) `a₁*(t₁) ∈ argmax_{a₁} Π¹(a₁, a₂*(a₁), t₁)`, and
(B) the posteriors are probability distributions derived by Bayes' rule when applicable.
Pure strategies; mixed sender strategies are in `TSigGame.IsSigHybridPBE`. -/
def TSigGame.IsSigPBE (G : TSigGame T A₁ A₂) (p : T → ℝ) (aS : T → A₁) (sS : A₁ → A₂)
    (μ : A₁ → T → ℝ) : Prop :=
  (∀ a, sS a ∈ G.BR (μ a) a) ∧ (∀ t a, G.pay1 a (sS a) t ≤ G.pay1 (aS t) (sS (aS t)) t) ∧
    (∀ a, SignalingGame.IsBeliefOn Set.univ (μ a)) ∧ ∀ a, sigBayesAt p aS a (μ a)

/-- **Bridge** (Tirole, p. 447; MWG Chapter 13, Appendix A, p. 468). Tirole's PBE of the
signalling game is MWG's (pure strategy) perfect Bayesian equilibrium of the signalling game. -/
theorem isSigPBE_iff_mwg (G : TSigGame T A₁ A₂) (p : T → ℝ) (aS : T → A₁) (sS : A₁ → A₂)
    (μ : A₁ → T → ℝ) : G.IsSigPBE p aS sS μ ↔ G.toMWG.IsPBE p aS (fun a _ => sS a) μ := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h2, fun a θ ha => h4 a ha θ,
      fun a => ⟨h3 a, (toMWG_nash_iff G a (μ a) _).2 (h1 a)⟩⟩
  · rintro ⟨h2, h4, h13⟩
    exact ⟨fun a => (toMWG_nash_iff G a (μ a) _).1 (h13 a).2, h2, fun a => (h13 a).1,
      fun a ha θ => h4 a θ ha⟩

/-- In a PBE, the response to every action is a potential best reaction: `a₂*(a₁) ∈ BR(T₁, a₁)`. -/
theorem TSigGame.IsSigPBE.mem_BRon {G : TSigGame T A₁ A₂} {p : T → ℝ} {aS : T → A₁}
    {sS : A₁ → A₂} {μ : A₁ → T → ℝ} (h : G.IsSigPBE p aS sS μ) (a : A₁) :
    sS a ∈ G.BRon Set.univ a :=
  ⟨μ a, h.2.2.1 a, h.1 a⟩

/-- **Claim** (Tirole, p. 447): "if `a₁` is not part of player 1's optimal strategy for some
type, observing `a₁` is a zero-probability event and Bayes' rule does not pin down posterior
beliefs. Any posterior beliefs are then admissible." -/
theorem claim_11_6_offpath (p : T → ℝ) (aS : T → A₁) {a : A₁} (hoff : ∀ t, aS t ≠ a)
    (ν : T → ℝ) : sigBayesAt p aS a ν :=
  fun ⟨t', ht'⟩ => absurd ht' (hoff t')

open Classical in
/-- **Claim** (Tirole, p. 447). On the equilibrium path (and with a positive prior) Bayes' rule
determines the posterior: `p̃₁(t₁ | a₁) = p₁(t₁)/∑_{t₁' : a₁*(t₁') = a₁} p₁(t₁')` if
`a₁*(t₁) = a₁`, and `0` otherwise. -/
theorem claim_11_6_onpath {p : T → ℝ} (hp : ∀ t, 0 < p t) {aS : T → A₁} {a : A₁}
    (ha : ∃ t', aS t' = a) {ν : T → ℝ} (h : sigBayesAt p aS a ν) (t : T) :
    ν t = (if aS t = a then p t else 0) /
      ∑ t' ∈ Finset.univ.filter (fun t' => aS t' = a), p t' := by
  obtain ⟨t', ht'⟩ := ha
  have hpos : 0 < ∑ t' ∈ Finset.univ.filter (fun t' => aS t' = a), p t' :=
    Finset.sum_pos (fun x _ => hp x) ⟨t', by simp [ht']⟩
  rw [eq_div_iff hpos.ne']
  exact h ⟨t', ht'⟩ t

/-- **Definition** (Tirole, p. 447: "this notation allows a mixed strategy"). A PBE in which the
sender may mix over finitely many messages (`σ(t₁)(a₁)` is the probability that type `t₁` sends
`a₁`) and the receiver plays a pure strategy: every message sent with positive probability is
optimal, and the posteriors satisfy Bayes' rule
`p̃₁(t₁ | a₁)∑_{t₁'} p₁(t₁')σ(t₁')(a₁) = p₁(t₁)σ(t₁)(a₁)` (vacuous when `a₁` is not sent). -/
def TSigGame.IsSigHybridPBE (G : TSigGame T A₁ A₂) (p : T → ℝ) (σ : T → A₁ → ℝ)
    (sS : A₁ → A₂) (μ : A₁ → T → ℝ) : Prop :=
  (∀ t a, 0 ≤ σ t a) ∧ (∃ M : Finset A₁, ∀ t, (∀ a ∉ M, σ t a = 0) ∧ ∑ a ∈ M, σ t a = 1) ∧
    (∀ a, sS a ∈ G.BR (μ a) a) ∧
    (∀ t a, 0 < σ t a → ∀ a', G.pay1 a' (sS a') t ≤ G.pay1 a (sS a) t) ∧
    (∀ a, SignalingGame.IsBeliefOn Set.univ (μ a)) ∧
    ∀ a t, μ a t * ∑ t', p t' * σ t' a = p t * σ t a

open Classical in
/-- A pure-strategy PBE is a PBE with (degenerate) mixed sender strategies. -/
theorem isSigHybridPBE_of_pure {G : TSigGame T A₁ A₂} {p : T → ℝ} {aS : T → A₁}
    {sS : A₁ → A₂} {μ : A₁ → T → ℝ} (h : G.IsSigPBE p aS sS μ) :
    G.IsSigHybridPBE p (fun t a => if aS t = a then 1 else 0) sS μ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun t a => by beta_reduce; split_ifs <;> norm_num,
    ⟨Finset.univ.image aS, fun t => ⟨fun a ha => ?_, ?_⟩⟩, h1, fun t a ha a' => ?_, h3,
    fun a t => ?_⟩
  · have : aS t ≠ a := fun he => ha (he ▸ Finset.mem_image_of_mem aS (Finset.mem_univ t))
    simp [this]
  · rw [Finset.sum_ite_eq]
    simp
  · have : aS t = a := by
      by_contra hne
      simp [hne] at ha
    subst this
    exact h2 t a'
  · by_cases ha : ∃ t', aS t' = a
    · have hs : ∑ t', p t' * (if aS t' = a then (1 : ℝ) else 0) =
          ∑ t' ∈ Finset.univ.filter (fun t' => aS t' = a), p t' := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun t' _ => ?_
        split_ifs <;> simp
      rw [hs, h4 a ha t]
      by_cases hc : aS t = a <;> simp [hc]
    · push Not at ha
      simp [ha]

/-! ### Remark 3: consistency has no bite in the signalling game -/

open Classical in
/-- **Remark 3** (Tirole, p. 446; Kreps-Wilson consistency, MWG Definition 9.C.4(ii), on the
signalling game with finitely many messages). The assessment (sender strategy `a₁*`, beliefs
`p̃₁`) is the limit of totally mixed sender strategies whose Bayes posteriors converge to the
beliefs. -/
def IsSigConsistent [Fintype A₁] (p : T → ℝ) (aS : T → A₁)
    (μ : A₁ → T → ℝ) : Prop :=
  ∃ σs : ℕ → T → A₁ → ℝ, (∀ n t a, 0 < σs n t a) ∧ (∀ n t, ∑ a, σs n t a = 1) ∧
    (∀ t a, Tendsto (fun n => σs n t a) atTop (𝓝 (if aS t = a then 1 else 0))) ∧
    ∀ a t, Tendsto (fun n => p t * σs n t a / ∑ t', p t' * σs n t' a) atTop (𝓝 (μ a t))

open Classical in
/-- **Remark 3** (Tirole, p. 446): "it is easy to see that in the signaling game studied in
subsection 11.6.2.1 this consistency criterion has no bite". With a positive prior, every PBE
assessment of a signalling game with finitely many messages is consistent: off the path the
trembles `δ(p̃₁(t₁ | a₁) + δ)/p₁(t₁)` (normalised) generate exactly the chosen posterior in the
limit, on the path Bayes' rule already holds. -/
theorem remark_11_6_3 [Fintype A₁] {G : TSigGame T A₁ A₂} {p : T → ℝ}
    {aS : T → A₁} {sS : A₁ → A₂} {μ : A₁ → T → ℝ} (hp : ∀ t, 0 < p t)
    (h : G.IsSigPBE p aS sS μ) : IsSigConsistent p aS μ := by
  obtain ⟨-, -, hμ, hB⟩ := h
  set v : ℝ → T → A₁ → ℝ := fun δ t a => if aS t = a then 1 else δ * (μ a t + δ) / p t
    with hvdef
  set Z : ℝ → T → ℝ := fun δ t => ∑ a, v δ t a with hZdef
  set σ : ℝ → T → A₁ → ℝ := fun δ t a => v δ t a / Z δ t with hσdef
  set δs : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hδsdef
  have hδpos : ∀ n, 0 < δs n := fun n => by positivity
  have hδ0 : Tendsto δs atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hv0 : ∀ t a, v 0 t a = if aS t = a then 1 else 0 := fun t a => by
    simp only [hvdef]
    split_ifs <;> simp
  have hZ0 : ∀ t, Z 0 t = 1 := fun t => by
    simp only [hZdef, hv0]
    rw [Finset.sum_ite_eq]
    simp
  have hvpos : ∀ δ, 0 < δ → ∀ t a, 0 < v δ t a := by
    intro δ hδ t a
    simp only [hvdef]
    split_ifs
    · exact one_pos
    · exact div_pos (mul_pos hδ (by linarith [(hμ a).1 t])) (hp t)
  have hZpos : ∀ δ, 0 < δ → ∀ t, 0 < Z δ t := fun δ hδ t =>
    Finset.sum_pos (fun a _ => hvpos δ hδ t a) ⟨aS t, Finset.mem_univ _⟩
  have hvc : ∀ t a, Continuous fun δ => v δ t a := by
    intro t a
    simp only [hvdef]
    split_ifs
    · exact continuous_const
    · fun_prop
  have hZt : ∀ t, Tendsto (fun n => Z (δs n) t) atTop (𝓝 1) := fun t => by
    have := ((continuous_finsetSum Finset.univ fun a _ => hvc t a).tendsto 0).comp hδ0
    rw [← hZ0 t]
    exact this
  have hσt : ∀ t a, Tendsto (fun n => σ (δs n) t a) atTop (𝓝 (if aS t = a then 1 else 0)) := by
    intro t a
    have h1 : Tendsto (fun n => v (δs n) t a) atTop (𝓝 (v 0 t a)) :=
      ((hvc t a).tendsto 0).comp hδ0
    have := h1.div (hZt t) one_ne_zero
    rw [hv0, div_one] at this
    exact this
  refine ⟨fun n => σ (δs n), fun n t a => div_pos (hvpos _ (hδpos n) t a)
    (hZpos _ (hδpos n) t), fun n t => ?_, hσt, fun a t => ?_⟩
  · simp only [hσdef]
    rw [← Finset.sum_div, div_self (hZpos _ (hδpos n) t).ne']
  · by_cases ha : ∃ t', aS t' = a
    · -- on the path: Bayes' rule
      have hnum : Tendsto (fun n => p t * σ (δs n) t a) atTop
          (𝓝 (p t * if aS t = a then 1 else 0)) := tendsto_const_nhds.mul (hσt t a)
      have hden : Tendsto (fun n => ∑ t', p t' * σ (δs n) t' a) atTop
          (𝓝 (∑ t', p t' * if aS t' = a then 1 else 0)) :=
        tendsto_finsetSum _ fun t' _ => tendsto_const_nhds.mul (hσt t' a)
      have hs : ∑ t', p t' * (if aS t' = a then (1 : ℝ) else 0) =
          ∑ t' ∈ Finset.univ.filter (fun t' => aS t' = a), p t' := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun t' _ => ?_
        split_ifs <;> simp
      obtain ⟨t₀, ht₀⟩ := ha
      have hpos : 0 < ∑ t' ∈ Finset.univ.filter (fun t' => aS t' = a), p t' :=
        Finset.sum_pos (fun x _ => hp x) ⟨t₀, by simp [ht₀]⟩
      have hlim := hnum.div hden (by rw [hs]; exact hpos.ne')
      have hval : (p t * if aS t = a then 1 else 0) / ∑ t', p t' * (if aS t' = a then 1 else 0)
          = μ a t := by
        rw [hs, eq_comm, eq_div_iff hpos.ne', hB a ⟨t₀, ht₀⟩ t]
        split_ifs <;> simp
      rw [hval] at hlim
      exact hlim
    · -- off the path: the trembles reproduce `μ(· | a)`
      push Not at ha
      set g : ℝ → T → ℝ := fun δ t' => (μ a t' + δ) / Z δ t' with hgdef
      have hterm : ∀ n t', p t' * σ (δs n) t' a = δs n * g (δs n) t' := by
        intro n t'
        have h1 := (hp t').ne'
        have h2 := (hZpos _ (hδpos n) t').ne'
        simp only [hσdef, hvdef, hgdef, ha t', ↓reduceIte]
        field_simp
      have heq : ∀ n, p t * σ (δs n) t a / ∑ t', p t' * σ (δs n) t' a =
          g (δs n) t / ∑ t', g (δs n) t' := by
        intro n
        rw [Finset.sum_congr rfl fun t' _ => hterm n t', hterm n t, ← Finset.mul_sum,
          mul_div_mul_left _ _ (hδpos n).ne']
      have hgt : ∀ t', Tendsto (fun n => g (δs n) t') atTop (𝓝 (μ a t')) := by
        intro t'
        have := ((tendsto_const_nhds (x := μ a t')).add hδ0).div (hZt t') one_ne_zero
        rw [add_zero, div_one] at this
        exact this
      have hlim := (hgt t).div (tendsto_finsetSum _ fun t' _ => hgt t')
        (by rw [(hμ a).2.1]; exact one_ne_zero)
      rw [(hμ a).2.1, div_one] at hlim
      exact hlim.congr fun n => (heq n).symm

/-! ### Elimination of weakly dominated strategies (Definition 1) -/

omit [Fintype T] in
/-- **Definition 1, (11.16)** (Tirole, p. 447), bridged to MWG (13.AA.1) (p. 468): MWG's strict
dominance for type `t₁` (every payoff from `a₁'` exceeds every payoff from `a₁`) is (11.16) with
all inequalities strict. -/
theorem eq_11_16_strict (G : TSigGame T A₁ A₂) (a : A₁) (t : T) :
    G.toMWG.DominatedFor (fun _ => Set.univ) a t ↔
      ∃ a', ∀ a₂ a₂', G.pay1 a a₂ t < G.pay1 a' a₂' t := by
  constructor
  · rintro ⟨a', h⟩
    exact ⟨a', fun a₂ a₂' => h (fun _ => a₂) trivial (fun _ => a₂') trivial⟩
  · rintro ⟨a', h⟩
    exact ⟨a', fun s _ s' _ => h (s ()) (s' ())⟩

omit [Fintype T] in
/-- **Definition 1, (11.16)** (Tirole, p. 447). An action strictly dominated for `t₁` in MWG's
sense (13.AA.1) is weakly dominated for `t₁` in Tirole's sense. -/
theorem eq_11_16 [Nonempty A₂] {G : TSigGame T A₁ A₂} {a : A₁} {t : T}
    (h : G.toMWG.DominatedFor (fun _ => Set.univ) a t) : G.WeakDom a t := by
  obtain ⟨a', ha'⟩ := (eq_11_16_strict G a t).1 h
  obtain ⟨b⟩ := ‹Nonempty A₂›
  exact ⟨a', fun a₂ a₂' => (ha' a₂ a₂').le, b, b, ha' b b⟩

/-- A one-type, two-message, two-response signalling game used for counterexamples: the
sender's payoff is `1` at `(true, true)` and `0` otherwise; the receiver strictly prefers the
response `false`. -/
def exSig : TSigGame Unit Bool Bool where
  pay1 a b _ := if a = true ∧ b = true then 1 else 0
  pay2 _ b _ := if b = true then 0 else 1

/-- In `exSig` the only potential best reaction is `false`. -/
theorem exSig_mem_BRon {K : Set Unit} {a b : Bool} (h : b ∈ exSig.BRon K a) : b = false := by
  obtain ⟨μ, ⟨-, h1, -⟩, hb⟩ := h
  have hμ : μ () = 1 := by simpa using h1
  have := hb false
  cases b
  · rfl
  · norm_num [TSigGame.expPay2, exSig, hμ] at this

/-- In `exSig`, `false` is a best reaction to every message. -/
theorem exSig_false_mem_BRon (a : Bool) : false ∈ exSig.BRon Set.univ a :=
  ⟨fun _ => 1, ⟨fun _ => zero_le_one, by simp, fun _ _ => trivial⟩,
    fun b => by cases b <;> simp [TSigGame.expPay2, exSig]⟩

/-- **Definition 1** (Tirole, p. 447) is weaker than MWG's (13.AA.1): in `exSig` the message
`false` is weakly dominated by `true` (`0 ≤ Π¹(true, a₂')`, strictly for `a₂' = true`) but not
strictly dominated. -/
theorem eq_11_16_not_strict :
    exSig.WeakDomBy false true () ∧
      ¬ exSig.toMWG.DominatedFor (fun _ => Set.univ) false () := by
  refine ⟨⟨fun a₂ a₂' => ?_, false, true, by simp [exSig]⟩, ?_⟩
  · cases a₂ <;> cases a₂' <;> simp [exSig]
  · rw [eq_11_16_strict]
    rintro ⟨a', h⟩
    have := h false false
    cases a' <;> simp [exSig] at this

open Classical in
/-- **p. 447.** For a probability belief, the "reasonable" restriction
`∑_{t₁ ∈ J} p̃₁(t₁ | a₁) = 0` says exactly that the belief has support in `T₁ − J`. -/
theorem sig_reasonable_iff {μ : T → ℝ} (hμ : ∀ t, 0 ≤ μ t) (J : Set T) :
    ∑ t ∈ Finset.univ.filter (· ∈ J), μ t = 0 ↔ ∀ t, 0 < μ t → t ∉ J := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun t _ => hμ t]
  constructor
  · intro h t ht hJ
    have := h t (by simp [hJ])
    linarith
  · intro h t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    exact le_antisymm (not_lt.1 fun hp => h t hp ht) (hμ t)

open Classical in
/-- **p. 448** ("`T₁ − J` may be empty"). If `a₁` is weakly dominated for every type, no
probability belief satisfies the reasonable restriction. -/
theorem claim_11_6_reasonable_empty (G : TSigGame T A₁ A₂) (a : A₁)
    (hJ : G.domTypes a = Set.univ) :
    ¬ ∃ μ : T → ℝ, SignalingGame.IsBeliefOn Set.univ μ ∧
      ∑ t ∈ Finset.univ.filter (· ∈ G.domTypes a), μ t = 0 := by
  rintro ⟨μ, ⟨-, h1, -⟩, h0⟩
  simp only [hJ, Set.mem_univ] at h0
  rw [Finset.filter_true_of_mem fun _ _ => trivial] at h0
  linarith

/-- **Definition** (Tirole, p. 448). The stronger restriction: Definition 1 with "for all `a₂`
and `a₂'` in `A₂`" replaced by "for all `a₂ ∈ BR(T₁, a₁)` and `a₂' ∈ BR(T₁, a₁')`" (the strict
inequality also for such a pair). -/
def TSigGame.WeakDomByBR (G : TSigGame T A₁ A₂) (a a' : A₁) (t : T) : Prop :=
  (∀ a₂ ∈ G.BRon Set.univ a, ∀ a₂' ∈ G.BRon Set.univ a', G.pay1 a a₂ t ≤ G.pay1 a' a₂' t) ∧
    ∃ a₂ ∈ G.BRon Set.univ a, ∃ a₂' ∈ G.BRon Set.univ a', G.pay1 a a₂ t < G.pay1 a' a₂' t

/-- **Claim** (Tirole, p. 448), precise form of "this increases the number of weakly dominated
strategies": the weak inequalities of Definition 1 survive the restriction to best responses,
and an action dominated with all inequalities strict stays dominated when both best-response
sets are nonempty. -/
theorem claim_11_6_stronger (G : TSigGame T A₁ A₂) (a a' : A₁) (t : T) :
    (G.WeakDomBy a a' t → ∀ a₂ ∈ G.BRon Set.univ a, ∀ a₂' ∈ G.BRon Set.univ a',
      G.pay1 a a₂ t ≤ G.pay1 a' a₂' t) ∧
    ((∀ a₂ a₂', G.pay1 a a₂ t < G.pay1 a' a₂' t) → (G.BRon Set.univ a).Nonempty →
      (G.BRon Set.univ a').Nonempty → G.WeakDomByBR a a' t) := by
  refine ⟨fun h a₂ _ a₂' _ => h.1 a₂ a₂', fun h ⟨b, hb⟩ ⟨b', hb'⟩ => ⟨fun a₂ _ a₂' _ =>
    (h a₂ a₂').le, b, hb, b', hb', h b b'⟩⟩

/-- **Correction** (Tirole, p. 448). With the strict inequality of Definition 1 the restriction to
best responses need not enlarge the set of weakly dominated actions: in `exSig`, `false` is
weakly dominated (by `true`) but is not weakly dominated in the restricted sense by any action,
because the only best reaction is `false` and `Π¹(·, false) = 0`. -/
theorem claim_11_6_stronger_printed_false :
    exSig.WeakDomBy false true () ∧ ∀ a', ¬ exSig.WeakDomByBR false a' () := by
  refine ⟨eq_11_16_not_strict.1, fun a' h => ?_⟩
  obtain ⟨-, a₂, ha₂, a₂', ha₂', hlt⟩ := h
  rw [exSig_mem_BRon ha₂, exSig_mem_BRon ha₂'] at hlt
  cases a' <;> simp [exSig] at hlt

/-! ### Elimination of equilibrium weakly dominated strategies (Definition 2) -/

/-- **Definition 2, (11.16')** (Tirole, p. 448). `a₁` is equilibrium weakly dominated for type
`t₁` (given the proposed equilibrium payoffs `Π^{1*}`) if `Π¹(a₁, a₂, t₁) ≤ Π^{1*}(t₁)` for all
`a₂ ∈ BR(T₁, a₁)`, with at least one strict inequality. -/
def TSigGame.EqWeakDom (G : TSigGame T A₁ A₂) (uS : T → ℝ) (a : A₁) (t : T) : Prop :=
  (∀ a₂ ∈ G.BRon Set.univ a, G.pay1 a a₂ t ≤ uS t) ∧
    ∃ a₂ ∈ G.BRon Set.univ a, G.pay1 a a₂ t < uS t

/-- **(11.16')** (Tirole, p. 448), bridged to MWG (13.AA.3) (p. 471): MWG's equilibrium
dominance is (11.16') with all inequalities strict. -/
theorem eq_11_16_prime (G : TSigGame T A₁ A₂) (uS : T → ℝ) (a : A₁) (t : T) :
    G.toMWG.EqDominated uS a t ↔ ∀ a₂ ∈ G.BRon Set.univ a, G.pay1 a a₂ t < uS t := by
  constructor
  · intro h a₂ ha
    exact h (fun _ => a₂) ((mem_eqResponses_iff G _ a _).2 ha)
  · intro h s hs
    exact h (s ()) ((mem_eqResponses_iff G _ a s).1 hs)

/-- **(11.16')** (Tirole, p. 448). MWG's (strict) equilibrium dominance implies Tirole's when
`BR(T₁, a₁)` is nonempty (always the case in a PBE, `TSigGame.IsSigPBE.mem_BRon`). -/
theorem eq_11_16_prime_of_mwg {G : TSigGame T A₁ A₂} {uS : T → ℝ} {a : A₁} {t : T}
    (h : G.toMWG.EqDominated uS a t) (hne : (G.BRon Set.univ a).Nonempty) :
    G.EqWeakDom uS a t := by
  have h' := (eq_11_16_prime G uS a t).1 h
  obtain ⟨b, hb⟩ := hne
  exact ⟨fun a₂ ha => (h' a₂ ha).le, b, hb, h' b hb⟩

/-- **Claim** (Tirole, p. 448): "a weakly dominated strategy is automatically an equilibrium
weakly dominated strategy" — the weak inequalities. In a PBE, if `a₁` is weakly dominated by
`a₁'` for `t₁`, then `Π¹(a₁, a₂, t₁) ≤ Π¹(a₁', a₂*(a₁'), t₁) ≤ Π^{1*}(t₁)` for every `a₂`. -/
theorem claim_11_6_h {G : TSigGame T A₁ A₂} {p : T → ℝ} {aS : T → A₁} {sS : A₁ → A₂}
    {μ : A₁ → T → ℝ} (h : G.IsSigPBE p aS sS μ) {a a' : A₁} {t : T}
    (hd : G.WeakDomBy a a' t) (a₂ : A₂) : G.pay1 a a₂ t ≤ G.eqPay aS sS t :=
  (hd.1 a₂ (sS a')).trans (h.2.1 t a')

/-- **Claim** (Tirole, p. 448), with strict dominance: in a PBE an action dominated for `t₁` with
all inequalities strict is equilibrium weakly dominated for `t₁` (through MWG's
`eqDominated_of_dominated`, p. 471). -/
theorem claim_11_6_h_strict {G : TSigGame T A₁ A₂} {p : T → ℝ} {aS : T → A₁} {sS : A₁ → A₂}
    {μ : A₁ → T → ℝ} (h : G.IsSigPBE p aS sS μ) {a a' : A₁} {t : T}
    (hd : ∀ a₂ a₂', G.pay1 a a₂ t < G.pay1 a' a₂' t) : G.EqWeakDom (G.eqPay aS sS) a t := by
  have hmwg := (isSigPBE_iff_mwg G p aS sS μ).1 h
  have hdom : G.toMWG.DominatedFor (G.toMWG.eqResponses Set.univ) a t :=
    ⟨a', fun s _ s' _ => hd (s ()) (s' ())⟩
  exact eq_11_16_prime_of_mwg (SignalingGame.eqDominated_of_dominated hmwg hdom)
    ⟨sS a, h.mem_BRon a⟩

/-- **Correction** (Tirole, p. 448). A weakly dominated action need not be equilibrium weakly
dominated: in `exSig` with the PBE "send `true`, respond `false`" (equilibrium payoff `0`), the
off-path message `false` is weakly dominated (Definition 1) but `Π¹(false, a₂) = 0` for the only
best reaction `a₂ = false`, so no strict inequality in (11.16') holds. -/
theorem claim_11_6_h_printed_false :
    exSig.IsSigPBE (fun _ => 1) (fun _ => true) (fun _ => false) (fun _ _ => 1) ∧
      (∀ t, (fun _ : Unit => true) t ≠ false) ∧ exSig.WeakDom false () ∧
      ¬ exSig.EqWeakDom (exSig.eqPay (fun _ => true) (fun _ => false)) false () := by
  refine ⟨⟨fun a b => ?_, fun t a => ?_, fun a => ⟨fun _ => zero_le_one, by simp,
    fun _ _ => trivial⟩, fun a _ t => ?_⟩, fun _ h => by simp at h,
    ⟨true, eq_11_16_not_strict.1⟩, ?_⟩
  · cases b <;> simp [TSigGame.expPay2, exSig]
  · simp [exSig]
  · cases a <;> simp
  · rintro ⟨-, a₂, ha₂, hlt⟩
    rw [exSig_mem_BRon ha₂] at hlt
    simp [exSig, TSigGame.eqPay] at hlt

/-! ### The intuitive criterion: (11.17) -/

/-- **(11.17)** (Tirole, p. 448; Cho and Kreps 1987). For all `a₂ ∈ BR(T₁ − J, a₁)` there is a
type `t₁ ∈ T₁ − J` with `Π¹(a₁, a₂, t₁) > Π^{1*}(t₁)`. -/
def TSigGame.CKCond (G : TSigGame T A₁ A₂) (uS : T → ℝ) (a : A₁) (J : Set T) : Prop :=
  ∀ a₂ ∈ G.BRon Jᶜ a, ∃ t ∉ J, uS t < G.pay1 a a₂ t

/-- **The intuitive criterion as printed** (Tirole, p. 448). The PBE with equilibrium payoffs
`Π^{1*}` and sender strategy `a₁*` fails it if there are an off-the-equilibrium-path action `a₁`
and a set `J` of types for all of which `a₁` is equilibrium weakly dominated, such that (11.17)
holds. -/
def TSigGame.FailsICPrinted (G : TSigGame T A₁ A₂) (uS : T → ℝ) (aS : T → A₁) : Prop :=
  ∃ a, (∀ t, aS t ≠ a) ∧ ∃ J : Set T, (∀ t ∈ J, G.EqWeakDom uS a t) ∧ G.CKCond uS a J

/-- **The intuitive criterion, corrected** (Tirole, p. 448; Cho and Kreps 1987): as printed, but
with `T₁ − J` nonempty. -/
def TSigGame.FailsIC (G : TSigGame T A₁ A₂) (uS : T → ℝ) (aS : T → A₁) : Prop :=
  ∃ a, (∀ t, aS t ≠ a) ∧ ∃ J : Set T, (∃ t, t ∉ J) ∧ (∀ t ∈ J, G.EqWeakDom uS a t) ∧
    G.CKCond uS a J

/-- **The intuitive criterion for hybrid PBE** (Tirole, p. 450, footnote 35: "duplicate the
reasoning used above"). A PBE with (mixed) sender strategy `σ` and equilibrium payoffs `uS`
fails the criterion if there are an action `a₁` sent by no type (`σ(t₁)(a₁) = 0`) and a set `J`
with `T₁ − J ≠ ∅`, `a₁` equilibrium weakly dominated for every type in `J`, and (11.17). For a
pure strategy this is `TSigGame.FailsIC` (`failsICHybrid_pure_iff`). -/
def TSigGame.FailsICHybrid (G : TSigGame T A₁ A₂) (uS : T → ℝ) (σ : T → A₁ → ℝ) :
    Prop :=
  ∃ a, (∀ t, σ t a = 0) ∧ ∃ J : Set T, (∃ t, t ∉ J) ∧ (∀ t ∈ J, G.EqWeakDom uS a t) ∧
    G.CKCond uS a J

/-- In a hybrid PBE each type's equilibrium payoff `Π^{1*}(t₁)` is well defined: it is the
payoff of every action the type sends with positive probability. -/
theorem TSigGame.IsSigHybridPBE.exists_eqPay {G : TSigGame T A₁ A₂} {p : T → ℝ}
    {σ : T → A₁ → ℝ} {sS : A₁ → A₂} {μ : A₁ → T → ℝ}
    (h : G.IsSigHybridPBE p σ sS μ) :
    ∃ uS : T → ℝ, ∀ t a, 0 < σ t a → uS t = G.pay1 a (sS a) t := by
  obtain ⟨h0, ⟨M, hM⟩, -, hopt, -, -⟩ := h
  have hex : ∀ t, ∃ a, 0 < σ t a := by
    intro t
    by_contra hno
    push Not at hno
    have := Finset.sum_nonpos fun a (_ : a ∈ M) => hno a
    linarith [(hM t).2]
  choose m hm using hex
  exact ⟨fun t => G.pay1 (m t) (sS (m t)) t, fun t a ha =>
    le_antisymm (hopt t a ha (m t)) (hopt t (m t) (hm t) a)⟩

open Classical in
/-- For a pure sender strategy the hybrid criterion is `TSigGame.FailsIC`. -/
theorem failsICHybrid_pure_iff (G : TSigGame T A₁ A₂) (uS : T → ℝ) (aS : T → A₁) :
    G.FailsICHybrid uS (fun t a => if aS t = a then 1 else 0) ↔ G.FailsIC uS aS := by
  unfold TSigGame.FailsICHybrid TSigGame.FailsIC
  have e : ∀ a, (∀ t, (if aS t = a then (1 : ℝ) else 0) = 0) ↔ ∀ t, aS t ≠ a :=
    fun a => forall_congr' fun t => by split_ifs with h <;> simp [h]
  simp only [e]

/-- **(11.17) when `T₁ − J = ∅`** (Tirole, p. 448). No belief is concentrated on the empty set,
so `BR(∅, a₁) = ∅` and (11.17) holds vacuously. -/
theorem eq_11_17_vacuous (G : TSigGame T A₁ A₂) (uS : T → ℝ) (a : A₁) :
    G.CKCond uS a Set.univ := by
  rintro a₂ ⟨μ, ⟨h0, h1, hs⟩, -⟩
  exfalso
  have : ∃ t, 0 < μ t := by
    by_contra hno
    push Not at hno
    have := Finset.sum_nonpos fun t (_ : t ∈ Finset.univ) => hno t
    linarith
  obtain ⟨t, ht⟩ := this
  exact hs t ht (Set.mem_univ t)

/-- A one-type game with two messages and one response: `true` gives `0`, `false` gives `−1`. -/
def exTriv : TSigGame Unit Bool Unit where
  pay1 a _ _ := if a = true then 0 else -1
  pay2 _ _ _ := 0

/-- In `exTriv` every response is a best reaction to beliefs on any nonempty set of types. -/
theorem exTriv_mem_BRon {K : Set Unit} (hK : () ∈ K) (a : Bool) : () ∈ exTriv.BRon K a :=
  ⟨fun _ => 1, ⟨fun _ => zero_le_one, by simp, fun t _ => by cases t; exact hK⟩,
    fun _ => by simp [TSigGame.expPay2, exTriv]⟩

/-- **Correction** (Tirole, p. 448). As printed (with `J = T₁` allowed) the intuitive criterion
eliminates every PBE of the trivial game `exTriv` (the unique equilibrium message `true`; the
off-path `false` is equilibrium dominated for the only type and (11.17) is vacuous), contradicting
the existence of an equilibrium satisfying it; with `T₁ − J ≠ ∅` the PBE passes. -/
theorem claim_11_6_ic_printed_false :
    (∀ p aS sS μ, exTriv.IsSigPBE p aS sS μ → exTriv.FailsICPrinted (exTriv.eqPay aS sS) aS) ∧
      exTriv.IsSigPBE (fun _ => 1) (fun _ => true) (fun _ => ()) (fun _ _ => 1) ∧
      ¬ exTriv.FailsIC (exTriv.eqPay (fun _ => true) (fun _ => ())) (fun _ => true) := by
  refine ⟨fun p aS sS μ h => ?_, ⟨fun a b => by simp [TSigGame.expPay2, exTriv],
    fun t a => ?_, fun a => ⟨fun _ => zero_le_one, by simp, fun _ _ => trivial⟩,
    fun a _ t => ?_⟩, ?_⟩
  · have hA : ∀ t, aS t = true := by
      intro t
      have := h.2.1 t true
      cases hc : aS t
      · norm_num [exTriv, hc] at this
      · rfl
    refine ⟨false, fun t => by simp [hA t], Set.univ, fun t _ => ⟨fun a₂ _ => ?_,
      (), exTriv_mem_BRon (Set.mem_univ _) false, ?_⟩, eq_11_17_vacuous _ _ _⟩
    · simp [exTriv, TSigGame.eqPay, hA t]
    · simp [exTriv, TSigGame.eqPay, hA t]
  · cases a <;> simp [exTriv]
  · cases a <;> simp
  · rintro ⟨a, hoff, J, ⟨t, ht⟩, -, hck⟩
    cases a
    · have hmem : () ∈ Jᶜ := by cases t; exact ht
      obtain ⟨t', -, hlt⟩ := hck () (exTriv_mem_BRon hmem false)
      norm_num [exTriv, TSigGame.eqPay] at hlt
    · exact hoff () rfl

/-- **(11.17) and the intuitive criterion** (Tirole, p. 448), bridged to MWG (13.AA.4) (p. 471).
If a PBE violates MWG's intuitive criterion at an off-path action `a₁` with `Θ**(a₁) ≠ ∅`
(MWG's `typesNotEqDominated`), then it fails Tirole's (corrected) intuitive criterion with `J` the
set of types for which `a₁` is (strictly) equilibrium dominated. -/
theorem eq_11_17 {G : TSigGame T A₁ A₂} {p : T → ℝ} {aS : T → A₁} {sS : A₁ → A₂}
    {μ : A₁ → T → ℝ} (h : G.IsSigPBE p aS sS μ) {a : A₁} (hoff : ∀ t, aS t ≠ a)
    (hne : (G.toMWG.typesNotEqDominated (G.eqPay aS sS) a).Nonempty) {θ : T}
    (hv : ∀ s ∈ G.toMWG.eqResponses (G.toMWG.icTypes (G.eqPay aS sS) a) a,
      G.eqPay aS sS θ < G.toMWG.u1 a s θ) :
    G.FailsIC (G.eqPay aS sS) aS := by
  have hic : G.toMWG.icTypes (G.eqPay aS sS) a =
      G.toMWG.typesNotEqDominated (G.eqPay aS sS) a := by
    unfold SignalingGame.icTypes
    split_ifs
    rfl
  refine ⟨a, hoff, {t | G.toMWG.EqDominated (G.eqPay aS sS) a t}, ?_, fun t ht =>
    eq_11_16_prime_of_mwg ht ⟨sS a, h.mem_BRon a⟩, fun a₂ ha₂ => ?_⟩
  · obtain ⟨t, ht⟩ := hne
    exact ⟨t, ht⟩
  · have hmem : (fun _ => a₂ : (j : Unit) → A₂) ∈
        G.toMWG.eqResponses (G.toMWG.icTypes (G.eqPay aS sS) a) a := by
      rw [hic, mem_eqResponses_iff]
      exact ha₂
    refine ⟨θ, fun hθ => ?_, hv _ hmem⟩
    obtain ⟨ν, hν, hbr⟩ := ha₂
    have hall : (fun _ => a₂ : (j : Unit) → A₂) ∈ G.toMWG.eqResponses Set.univ a :=
      (mem_eqResponses_iff G _ a _).2 ⟨ν, ⟨hν.1, hν.2.1, fun _ _ => trivial⟩, hbr⟩
    exact lt_asymm (hv _ hmem) (hθ _ hall)

/-- A two-type signalling game in which a pooling PBE fails the intuitive criterion: types
`false = L`, `true = H` (prior `½`-`½`); the message `true` (a signal) costs `3` to `L` and `1`
to `H`; the receiver guesses the type (`a₂ = true` means "`H`"), earning `1` if right, and the
sender gets `2` when judged `H`. -/
def exCK : TSigGame Bool Bool Bool where
  pay1 m r t := (if r = true then 2 else 0) - (if m = true then (if t = true then 1 else 3) else 0)
  pay2 _ r t := if r = t then 1 else 0

/-- The beliefs of the pooling PBE of `exCK`: the prior after no signal, `L` after the signal. -/
noncomputable def exCKBelief (m t : Bool) : ℝ :=
  if m = true then (if t = true then 0 else 1) else 1 / 2

/-- In `exCK` the receiver's expected payoff from guessing `b` is the probability of `b`. -/
theorem exCK_expPay2 (μ : Bool → ℝ) (m b : Bool) : exCK.expPay2 μ m b = μ b := by
  cases b <;> simp [TSigGame.expPay2, exCK]

/-- The pooling PBE of `exCK`: both types send no signal, the receiver guesses `L` after both
messages (beliefs `exCKBelief`). -/
theorem exCK_isSigPBE :
    exCK.IsSigPBE (fun _ => 1 / 2) (fun _ => false) (fun _ => false) exCKBelief := by
  refine ⟨fun a b => ?_, fun t a => ?_, fun a => ⟨fun t => ?_, ?_, fun _ _ => trivial⟩,
    fun a ha t => ?_⟩
  · rw [exCK_expPay2, exCK_expPay2]
    cases a <;> cases b <;> norm_num [exCKBelief]
  · cases a <;> cases t <;> norm_num [exCK]
  · cases a <;> cases t <;> norm_num [exCKBelief]
  · cases a <;> norm_num [exCKBelief, Fintype.sum_bool]
  · obtain ⟨t', ht'⟩ := ha
    cases a
    · simp [exCKBelief]
    · simp at ht'

/-- **(11.17)** (Tirole, p. 448), an instance of `eq_11_17`: the signal is equilibrium dominated
for `L` (it costs `3 > 2`) but not for `H`; with beliefs concentrated on `H` the receiver guesses
`H` and `H` gains (`1 > 0`). So the pooling PBE of `exCK` violates MWG's intuitive criterion
(13.AA.4) and fails Tirole's (corrected) intuitive criterion. -/
theorem eq_11_17_example :
    exCK.IsSigPBE (fun _ => 1 / 2) (fun _ => false) (fun _ => false) exCKBelief ∧
      exCK.FailsIC (exCK.eqPay (fun _ => false) (fun _ => false)) (fun _ => false) := by
  refine ⟨exCK_isSigPBE, eq_11_17 exCK_isSigPBE (a := true) (fun _ h => by simp at h)
    (θ := true) ?_ ?_⟩
  · -- `H` is not equilibrium dominated at the signal
    refine ⟨true, fun hd => ?_⟩
    have hmem : (fun _ => true : (j : Unit) → Bool) ∈ exCK.toMWG.eqResponses Set.univ true := by
      rw [mem_eqResponses_iff]
      refine ⟨fun t => if t = true then 1 else 0, ⟨fun t => ?_, by simp,
        fun _ _ => trivial⟩, fun b => ?_⟩
      · beta_reduce
        split_ifs <;> norm_num
      · rw [exCK_expPay2, exCK_expPay2]
        cases b <;> simp
    have := hd _ hmem
    norm_num [exCK, TSigGame.eqPay, TSigGame.toMWG] at this
  · -- with beliefs on `Θ**`, the receiver guesses `H` and `H` gains
    intro s hs
    have hL : exCK.toMWG.EqDominated (exCK.eqPay (fun _ => false) (fun _ => false)) true false :=
      fun s' _ => by
        cases h : s' () <;> norm_num [exCK, TSigGame.eqPay, TSigGame.toMWG, h]
    have hne : (exCK.toMWG.typesNotEqDominated
        (exCK.eqPay (fun _ => false) (fun _ => false)) true).Nonempty := by
      refine ⟨true, fun hd => ?_⟩
      have := hd (fun _ => true) ((mem_eqResponses_iff _ _ _ _).2 ⟨fun t => if t = true then 1
        else 0, ⟨fun t => by beta_reduce; split_ifs <;> norm_num, by simp,
          fun _ _ => trivial⟩, fun b => by rw [exCK_expPay2, exCK_expPay2]; cases b <;> simp⟩)
      norm_num [exCK, TSigGame.eqPay, TSigGame.toMWG] at this
    have hic : exCK.toMWG.icTypes (exCK.eqPay (fun _ => false) (fun _ => false)) true =
        exCK.toMWG.typesNotEqDominated (exCK.eqPay (fun _ => false) (fun _ => false)) true := by
      unfold SignalingGame.icTypes
      split_ifs
      rfl
    rw [hic, mem_eqResponses_iff] at hs
    obtain ⟨ν, ⟨h0, h1, hsupp⟩, hbr⟩ := hs
    have hν0 : ν false = 0 :=
      le_antisymm (not_lt.1 fun hp => hsupp false hp hL) (h0 false)
    have hν1 : ν true = 1 := by
      rw [Fintype.sum_bool, hν0] at h1
      linarith
    have hb := hbr true
    rw [exCK_expPay2, exCK_expPay2, hν1] at hb
    cases h : s ()
    · rw [h, hν0] at hb
      norm_num at hb
    · norm_num [exCK, TSigGame.eqPay, TSigGame.toMWG, h]

/-- The PBE of `exSig` (send `true`, respond `false`) as a PBE with degenerate mixed sender
strategies: `TSigGame.IsSigHybridPBE` has an instance. -/
theorem exSig_isSigHybridPBE :
    exSig.IsSigHybridPBE (fun _ => 1) (fun _ a => if true = a then 1 else 0) (fun _ => false)
      (fun _ _ => 1) := by
  convert isSigHybridPBE_of_pure claim_11_6_h_printed_false.1 using 2
  funext a
  congr

/-- **Remark 3** (Tirole, p. 446), an instance: the PBE assessment of `exSig` is consistent. -/
theorem exSig_isSigConsistent :
    IsSigConsistent (A₁ := Bool) (fun _ : Unit => 1) (fun _ => true) (fun _ _ => 1) :=
  remark_11_6_3 (fun _ => one_pos) claim_11_6_h_printed_false.1

end TIO.GameTheoryManual

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Example 1: Spence's education signalling game

Tirole, §11.6.2.2, Example 1 (pp. 448-450), Figure 11.13 and footnotes 31-35, as an instance
of the signalling game `TSigGame` of `ExistenceRefinements`.

* **Model** (`spence`): types `L < H` (`false`, `true`), prior `p₁(L) = α`, actions
  `a₁ = (e, w)` with `e ≥ 0` (`NNReal × ℝ`), responses yes/no; `Π¹ = w − e/t₁` if employed
  (`−e/t₁` if refused). The firm accepts only if `w ≤ E(t₁ | a₁)` (`claim_11_6_k_BR`), always
  for `w < L`, never for `w > H` (`claim_11_6_k`); indifference curves of slope `1/t₁`
  (`claim_11_6_j`, `figure_11_13`). PBE construction from beliefs `η` (`spence_isSigPBE_of`).
* **Separating PBE**: `e(L) = 0`, `w(L) = L` (`claim_11_6_l`); incentive constraints
  (`claim_11_6_m_IC`), `e(H) ∈ [s, r]` (`claim_11_6_m`, `spS_spR`) and conversely
  (`claim_11_6_m_converse`, `spSep_isSigPBE`).
* **Pooling PBE**: `(e, w)` pools iff `w ≤ M` and `w − e/L ≥ L` (`claim_11_6_o_iff`); with
  `w = M`, `e ∈ [0, v]`, `0 < v < s` (`claim_11_6_o`).
* **Elimination of weakly dominated strategies** (`TSigGame.SurvivesDom`, `sigRespectsDom`,
  `TSigGame.WeakDomBR`): with Definition 1 read with best responses, exactly the least-cost
  separating outcome `e = s` survives (`claim_11_6_n`), but pooling outcomes are eliminated
  unless `H − s/H ≤ w − e/H` (`claim_11_6_p_BR`, `claim_11_6_p_BR_M`,
  `claim_11_6_p_printed_false`); read literally, separating outcomes survive iff `e ≤ LH`
  (`claim_11_6_n_literal`, `claim_11_6_n_printed_false`) and pooling outcomes iff
  `H − L ≤ w − e/H` (`claim_11_6_p_literal`, true when `H ≤ 2L`, `claim_11_6_p`; false in
  general, `claim_11_6_p_literal_false`).
* **Intuitive criterion**: every pooling PBE fails it (`claim_11_6_q`), and so does every hybrid
  PBE in which some action is sent by both types (`footnote_11_35`, criterion
  `TSigGame.FailsICHybrid`; a semi-separating instance is `footnote_11_35_instance` in
  `SignalingExamplesThree`); it selects the unique
  least-cost separating equilibrium (`claim_11_6_s`); footnotes 31 and 34 (`footnote_11_31`,
  `footnote_11_34`).
* **Bridge** to MWG Section 13.C (`spenceMWG`, `spenceMWG_valid`, `claim_11_6_m_mwg`,
  `claim_11_6_o_mwg`, `claim_11_6_n_mwg`).

Departures (see the corrections file): the refused worker's payoff `−e/t₁` is not stated by
Tirole; the two readings of Definition 1 give different answers (only the best-response
reading selects `e = s`, and under it the pooling set is reduced); Tirole's pooling wage `M`
is generalised to any `w ≤ M`.
-/

namespace TIO.GameTheoryManual

open MWG.AdverseSelection

/-! ### The model -/

/-- The productivity of type `t₁` (`false = L`, `true = H`). -/
def spTy (L H : ℝ) (t : Bool) : ℝ := if t then H else L

/-- The prior `p₁(L) = α`, `p₁(H) = 1 − α`. -/
def spPrior (α : ℝ) (t : Bool) : ℝ := if t then 1 - α else α

/-- The belief `p̃₁(L | a₁) = η`, `p̃₁(H | a₁) = 1 − η`. -/
def spBelief (η : ℝ) (t : Bool) : ℝ := if t then 1 - η else η

/-- **Example 1** (Tirole, §11.6.2.2, pp. 448-449; Spence 1974). The worker (player 1) chooses
`a₁ = (e, w)`: an education level `e ≥ 0` and a wage demand `w`; the firm (player 2) accepts
(`true` = yes) or refuses (`false` = no). The worker's payoff is `Π¹ = w − e/t₁` if employed and
`−e/t₁` (no wage, education sunk) if refused; the firm earns `t₁ − w` if it employs the worker
and `0` otherwise (the passive firm stands for competitive bidding). -/
noncomputable def spence (L H : ℝ) : TSigGame Bool (NNReal × ℝ) Bool where
  pay1 a b t := (if b then a.2 else 0) - (a.1 : ℝ) / spTy L H t
  pay2 a b t := if b then spTy L H t - a.2 else 0

/-- **Definition** (Tirole, p. 449). The prior mean productivity `M = αL + (1 − α)H`. -/
def spMean (L H α : ℝ) : ℝ := α * L + (1 - α) * H

/-- **Definition** (Tirole, p. 449). The education level `s` with `L = H − s/L`. -/
def spS (L H : ℝ) : ℝ := L * (H - L)

/-- **Definition** (Tirole, p. 449). The education level `r` with `L = H − r/H`. -/
def spR (L H : ℝ) : ℝ := H * (H - L)

/-- **Definition** (Tirole, p. 450). The largest pooling education level `v` with
`M − v/L = L`. -/
def spV (L H α : ℝ) : ℝ := L * (spMean L H α - L)

/-- The firm's response to a belief `η(a₁) = p̃₁(L | a₁)`: accept iff `w ≤ E(t₁ | a₁)`. -/
noncomputable def spResp (L H : ℝ) (η : NNReal × ℝ → ℝ) (a : NNReal × ℝ) : Bool :=
  decide (a.2 ≤ η a * L + (1 - η a) * H)

theorem spence_pay1_true (L H : ℝ) (a : NNReal × ℝ) (t : Bool) :
    (spence L H).pay1 a true t = a.2 - (a.1 : ℝ) / spTy L H t := by
  simp [spence]

theorem spence_pay1_false (L H : ℝ) (a : NNReal × ℝ) (t : Bool) :
    (spence L H).pay1 a false t = -((a.1 : ℝ) / spTy L H t) := by
  simp [spence]

theorem spTy_pos {L H : ℝ} (hL : 0 < L) (hLH : L < H) (t : Bool) : 0 < spTy L H t := by
  cases t <;> simp [spTy] <;> linarith

/-- A refused worker earns at most `0`. -/
theorem spence_pay1_false_nonpos {L H : ℝ} (hL : 0 < L) (hLH : L < H) (a : NNReal × ℝ)
    (t : Bool) : (spence L H).pay1 a false t ≤ 0 := by
  rw [spence_pay1_false, neg_nonpos]
  exact div_nonneg a.1.coe_nonneg (spTy_pos hL hLH t).le

/-- The firm's expected payoff from accepting is `E(t₁ | a₁) − w`, from refusing `0`. -/
theorem spence_expPay2 (L H : ℝ) (μ : Bool → ℝ) (hμ : μ false + μ true = 1) (a : NNReal × ℝ)
    (b : Bool) :
    (spence L H).expPay2 μ a b = if b then μ false * L + μ true * H - a.2 else 0 := by
  cases b
  · simp [TSigGame.expPay2, spence]
  · simp only [TSigGame.expPay2, spence, Fintype.sum_bool, spTy, ite_true]
    simp only [Bool.false_eq_true, ite_false]
    linear_combination (-a.2) * hμ

/-- **Claim** (Tirole, p. 449): "the firm accepts the offer only if `w ≤ E(t₁ | a₁)`" (and
refuses only if `w ≥ E(t₁ | a₁)`). -/
theorem claim_11_6_k_BR (L H : ℝ) (μ : Bool → ℝ) (hμ : μ false + μ true = 1)
    (a : NNReal × ℝ) (b : Bool) :
    b ∈ (spence L H).BR μ a ↔
      (b = true → a.2 ≤ μ false * L + μ true * H) ∧
        (b = false → μ false * L + μ true * H ≤ a.2) := by
  simp only [TSigGame.BR, Set.mem_ofPred_eq, spence_expPay2 L H μ hμ]
  constructor
  · intro h
    refine ⟨fun hb => ?_, fun hb => ?_⟩
    · have := h false
      simp [hb] at this
      linarith
    · have := h true
      simp [hb] at this
      linarith
  · rintro ⟨h1, h2⟩ c
    cases b <;> cases c <;> simp at h1 h2 ⊢ <;> linarith

/-- A probability belief on `{L, H}` has mean in `[L, H]`. -/
theorem spence_mean_mem {L H : ℝ} (hLH : L < H) {μ : Bool → ℝ}
    (hμ : SignalingGame.IsBeliefOn Set.univ μ) :
    μ false + μ true = 1 ∧ L ≤ μ false * L + μ true * H ∧ μ false * L + μ true * H ≤ H := by
  obtain ⟨h0, h1, -⟩ := hμ
  rw [Fintype.sum_bool] at h1
  have h2 := mul_nonneg (h0 true) (sub_nonneg.2 hLH.le)
  have h3 := mul_nonneg (h0 false) (sub_nonneg.2 hLH.le)
  have e1 : μ false * L + μ true * H - L = μ true * (H - L) := by linear_combination L * h1
  have e2 : H - (μ false * L + μ true * H) = μ false * (H - L) := by
    linear_combination (-H) * h1
  refine ⟨by linarith, by linarith, by linarith⟩

/-- The belief concentrated on one type. -/
theorem spence_pointBelief (K : Set Bool) (t : Bool) (ht : t ∈ K) :
    SignalingGame.IsBeliefOn K (fun t' => if t' = t then 1 else 0) := by
  refine ⟨fun t' => by beta_reduce; split_ifs <;> norm_num, by cases t <;> simp, fun t' h => ?_⟩
  beta_reduce at h
  split_ifs at h with h'
  · exact h' ▸ ht
  · norm_num at h

/-- With the belief concentrated on `H` the firm accepts any `w ≤ H`. -/
theorem spence_true_mem_BRon_H {L H : ℝ} {K : Set Bool} (hK : true ∈ K) {a : NNReal × ℝ}
    (hw : a.2 ≤ H) : true ∈ (spence L H).BRon K a :=
  ⟨_, spence_pointBelief K true hK, (claim_11_6_k_BR L H _ (by simp) a true).2
    ⟨fun _ => by simpa using hw, fun h => absurd h (by simp)⟩⟩

/-- With the belief concentrated on `L` the firm refuses any `w ≥ L`. -/
theorem spence_false_mem_BRon_L {L H : ℝ} {K : Set Bool} (hK : false ∈ K) {a : NNReal × ℝ}
    (hw : L ≤ a.2) : false ∈ (spence L H).BRon K a :=
  ⟨_, spence_pointBelief K false hK, (claim_11_6_k_BR L H _ (by simp) a false).2
    ⟨fun h => absurd h (by simp), fun _ => by simpa using hw⟩⟩

/-- With the belief concentrated on `L` the firm accepts any `w ≤ L`. -/
theorem spence_true_mem_BRon_L {L H : ℝ} {K : Set Bool} (hK : false ∈ K) {a : NNReal × ℝ}
    (hw : a.2 ≤ L) : true ∈ (spence L H).BRon K a :=
  ⟨_, spence_pointBelief K false hK, (claim_11_6_k_BR L H _ (by simp) a true).2
    ⟨fun _ => by simpa using hw, fun h => absurd h (by simp)⟩⟩

/-- **Claim** (Tirole, p. 449): "any `w ≤ L` is always accepted for any level of education (in
particular, `0`), and any `w > H` is always refused": for every probability belief, accepting is
a best response when `w ≤ L` (the only one when `w < L`), and refusing is the only best response
when `w > H`. -/
theorem claim_11_6_k {L H : ℝ} (hLH : L < H) {μ : Bool → ℝ}
    (hμ : SignalingGame.IsBeliefOn Set.univ μ) (a : NNReal × ℝ) :
    (a.2 ≤ L → true ∈ (spence L H).BR μ a) ∧ (a.2 < L → ∀ b ∈ (spence L H).BR μ a, b = true) ∧
      (H < a.2 → ∀ b ∈ (spence L H).BR μ a, b = false) := by
  obtain ⟨h1, hL, hH⟩ := spence_mean_mem hLH hμ
  refine ⟨fun hw => (claim_11_6_k_BR L H μ h1 a true).2 ⟨fun _ => by linarith,
    fun h => absurd h (by simp)⟩, fun hw b hb => ?_, fun hw b hb => ?_⟩
  · have := (claim_11_6_k_BR L H μ h1 a b).1 hb
    cases b
    · have := this.2 rfl
      linarith
    · rfl
  · have := (claim_11_6_k_BR L H μ h1 a b).1 hb
    cases b
    · rfl
    · have := this.1 rfl
      linarith

/-- In `BR(T₁, a₁)` acceptance requires `w ≤ H` and refusal `w ≥ L`. -/
theorem spence_BRon_bounds {L H : ℝ} (hLH : L < H) {K : Set Bool} {a : NNReal × ℝ}
    {b : Bool} (hb : b ∈ (spence L H).BRon K a) :
    (b = true → a.2 ≤ H) ∧ (b = false → L ≤ a.2) := by
  obtain ⟨μ, hμ, hbr⟩ := hb
  have hμ' : SignalingGame.IsBeliefOn Set.univ μ := ⟨hμ.1, hμ.2.1, fun _ _ => trivial⟩
  obtain ⟨h1, hL, hH⟩ := spence_mean_mem hLH hμ'
  have := (claim_11_6_k_BR L H μ h1 a b).1 hbr
  exact ⟨fun h => by linarith [this.1 h], fun h => by linarith [this.2 h]⟩

/-- With beliefs concentrated on `H` (`I = {H}`), a wage `w < H` is accepted. -/
theorem spence_BRon_H_eq {L H : ℝ} (hLH : L < H) {a : NNReal × ℝ} (hw : a.2 < H) {b : Bool}
    (hb : b ∈ (spence L H).BRon {false}ᶜ a) : b = true := by
  obtain ⟨μ, hμ, hbr⟩ := hb
  have h0 : μ false = 0 :=
    le_antisymm (not_lt.1 fun hp => hμ.2.2 false hp rfl) (hμ.1 false)
  have hμ' : SignalingGame.IsBeliefOn Set.univ μ := ⟨hμ.1, hμ.2.1, fun _ _ => trivial⟩
  obtain ⟨h1, -, -⟩ := spence_mean_mem hLH hμ'
  have h1' : μ true = 1 := by linarith
  have := (claim_11_6_k_BR L H μ h1 a b).1 hbr
  cases b
  · have := this.2 rfl
    rw [h0, h1'] at this
    linarith
  · rfl

/-- In every `BR(T₁, a₁')` there is a response giving type `t₁` strictly less than `L` (when
`w' < L` the firm accepts and `w' − e'/t₁ < L`; otherwise the firm may refuse). -/
theorem spence_exists_BRon_lt {L H : ℝ} (hL : 0 < L) (hLH : L < H) (a : NNReal × ℝ)
    (t : Bool) : ∃ b ∈ (spence L H).BRon Set.univ a, (spence L H).pay1 a b t < L := by
  by_cases hw : a.2 < L
  · refine ⟨true, spence_true_mem_BRon_L (Set.mem_univ _) hw.le, ?_⟩
    rw [spence_pay1_true]
    have := div_nonneg a.1.coe_nonneg (spTy_pos hL hLH t).le
    linarith
  · refine ⟨false, spence_false_mem_BRon_L (Set.mem_univ _) (not_lt.1 hw), ?_⟩
    linarith [spence_pay1_false_nonpos hL hLH a t]

/-! ### Perfect Bayesian equilibria: general facts -/

variable {L H α : ℝ}

/-- In a PBE every wage `w < L` is accepted. -/
theorem spence_pbe_accept {aS : Bool → NNReal × ℝ} {sS : NNReal × ℝ → Bool}
    {μ : NNReal × ℝ → Bool → ℝ} (hLH : L < H) (h : (spence L H).IsSigPBE (spPrior α) aS sS μ)
    {a : NNReal × ℝ} (hw : a.2 < L) : sS a = true :=
  (claim_11_6_k hLH (h.2.2.1 a) a).2.1 hw _ (h.1 a)

/-- In a PBE every type gets at least `L`: it can demand any `w < L` with no education. -/
theorem spence_pbe_eqPay_ge {aS : Bool → NNReal × ℝ} {sS : NNReal × ℝ → Bool}
    {μ : NNReal × ℝ → Bool → ℝ} (hLH : L < H) (h : (spence L H).IsSigPBE (spPrior α) aS sS μ)
    (t : Bool) : L ≤ (spence L H).eqPay aS sS t := by
  by_contra hlt
  rw [not_le] at hlt
  set u := (spence L H).eqPay aS sS t
  have hw : ((0 : NNReal), (u + L) / 2).2 < L := by simp only; linarith
  have hdev := h.2.1 t ((0 : NNReal), (u + L) / 2)
  rw [spence_pbe_accept hLH h hw, spence_pay1_true] at hdev
  simp only [NNReal.coe_zero, zero_div, sub_zero] at hdev
  change (u + L) / 2 ≤ u at hdev
  linarith

/-- In a PBE every type's equilibrium action is accepted (refusal gives at most `0 < L`). -/
theorem spence_pbe_onpath_accept {aS : Bool → NNReal × ℝ} {sS : NNReal × ℝ → Bool}
    {μ : NNReal × ℝ → Bool → ℝ} (hL : 0 < L) (hLH : L < H)
    (h : (spence L H).IsSigPBE (spPrior α) aS sS μ) (t : Bool) : sS (aS t) = true := by
  have hge := spence_pbe_eqPay_ge hLH h t
  by_contra hne
  rw [Bool.not_eq_true] at hne
  have := spence_pay1_false_nonpos hL hLH (aS t) t
  simp only [TSigGame.eqPay, hne] at hge
  linarith

/-- In a PBE the equilibrium payoff of type `t₁` is `w(t₁) − e(t₁)/t₁`. -/
theorem spence_pbe_eqPay {aS : Bool → NNReal × ℝ} {sS : NNReal × ℝ → Bool}
    {μ : NNReal × ℝ → Bool → ℝ} (hL : 0 < L) (hLH : L < H)
    (h : (spence L H).IsSigPBE (spPrior α) aS sS μ) (t : Bool) :
    (spence L H).eqPay aS sS t = (aS t).2 - ((aS t).1 : ℝ) / spTy L H t := by
  rw [TSigGame.eqPay, spence_pbe_onpath_accept hL hLH h t, spence_pay1_true]

/-- With the belief concentrated on `H` the firm refuses any `w ≥ H`. -/
theorem spence_false_mem_BRon_H {L H : ℝ} {K : Set Bool} (hK : true ∈ K) {a : NNReal × ℝ}
    (hw : H ≤ a.2) : false ∈ (spence L H).BRon K a :=
  ⟨_, spence_pointBelief K true hK, (claim_11_6_k_BR L H _ (by simp) a false).2
    ⟨fun h => absurd h (by simp), fun _ => by simpa using hw⟩⟩

/-- The firm's response `spResp` to the belief `η` is a best response. -/
theorem spResp_mem_BR (L H : ℝ) (η : NNReal × ℝ → ℝ) (a : NNReal × ℝ) :
    spResp L H η a ∈ (spence L H).BR (spBelief (η a)) a := by
  rw [claim_11_6_k_BR L H _ (by simp [spBelief]) a]
  simp only [spBelief, Bool.false_eq_true, ite_false, ite_true]
  unfold spResp
  by_cases h : a.2 ≤ η a * L + (1 - η a) * H
  · simp [h]
  · simp only [h, decide_false, Bool.false_eq_true, false_implies, true_and]
    intro _
    linarith

/-- `spBelief η` is a probability belief when `η ∈ [0, 1]`. -/
theorem spBelief_isBelief {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    SignalingGame.IsBeliefOn Set.univ (spBelief η) :=
  ⟨fun t => by cases t <;> simp [spBelief] <;> linarith, by simp [spBelief],
    fun _ _ => trivial⟩

/-- Under the belief `η = 1` (type `L`) a type's payoff is at most `L`. -/
theorem spence_pay_resp_one {L H : ℝ} (hL : 0 < L) (hLH : L < H) {η : NNReal × ℝ → ℝ}
    {a : NNReal × ℝ} (hη : η a = 1) (t : Bool) :
    (spence L H).pay1 a (spResp L H η a) t ≤ L := by
  unfold spResp
  rw [hη]
  by_cases hw : a.2 ≤ 1 * L + (1 - 1) * H
  · simp only [hw, decide_true, spence_pay1_true]
    have := div_nonneg a.1.coe_nonneg (spTy_pos hL hLH t).le
    linarith
  · simp only [hw, decide_false]
    linarith [spence_pay1_false_nonpos hL hLH a t]

/-- Under the belief `η = 0` (type `H`) the firm accepts iff `w ≤ H`. -/
theorem spResp_zero {L H : ℝ} {η : NNReal × ℝ → ℝ} {a : NNReal × ℝ} (hη : η a = 0) :
    spResp L H η a = decide (a.2 ≤ H) := by
  simp [spResp, hη]

/-- **Construction of a PBE** (Tirole, p. 447, (P₁), (P₂), (B)) of Example 1 from beliefs
`η(a₁) ∈ [0, 1]`, the firm accepting iff `w ≤ E(t₁ | a₁)`. -/
theorem spence_isSigPBE_of {L H α : ℝ} {aS : Bool → NNReal × ℝ} {η : NNReal × ℝ → ℝ}
    (hη : ∀ a, 0 ≤ η a ∧ η a ≤ 1)
    (hP2 : ∀ t a, (spence L H).pay1 a (spResp L H η a) t ≤
      (spence L H).pay1 (aS t) (spResp L H η (aS t)) t)
    (hB : ∀ a, sigBayesAt (spPrior α) aS a (spBelief (η a))) :
    (spence L H).IsSigPBE (spPrior α) aS (spResp L H η) (fun a => spBelief (η a)) :=
  ⟨fun a => spResp_mem_BR L H η a, hP2, fun a => spBelief_isBelief (hη a).1 (hη a).2, hB⟩

/-- Bayes' rule in a separating profile (any signalling game with types `{L, H}`):
belief `L` after `L`'s action, `H` after `H`'s. -/
theorem spence_bayes_sep {A : Type*} {α : ℝ} {aS : Bool → A} (hne : aS false ≠ aS true)
    {η : A → ℝ} (hL : η (aS false) = 1) (hH : η (aS true) = 0) (a : A) :
    sigBayesAt (spPrior α) aS a (spBelief (η a)) := by
  rintro ⟨t', rfl⟩ t
  rw [Finset.sum_filter, Fintype.sum_bool]
  cases t' <;> cases t
  · simp [hL, spBelief, spPrior, Ne.symm hne]
  · simp [hL, spBelief, spPrior, Ne.symm hne]
  · simp [hH, spBelief, spPrior, hne]
  · simp [hH, spBelief, spPrior, hne]

/-- Bayes' rule in a pooling profile: the posterior is the prior. -/
theorem spence_bayes_pool {A : Type*} {α : ℝ} {x : A} {η : A → ℝ} (hx : η x = α)
    (a : A) : sigBayesAt (spPrior α) (fun _ => x) a (spBelief (η a)) := by
  rintro ⟨t', rfl⟩ t
  rw [Finset.sum_filter, Fintype.sum_bool]
  cases t <;> simp [hx, spBelief, spPrior]

/-- In a PBE of a separating profile (any signalling game with types `{L, H}`,
`0 < α < 1`) the firm believes `L` after `L`'s
action and `H` after `H`'s. -/
theorem spence_pbe_sep_beliefs {A A₂ : Type*} {G : TSigGame Bool A A₂} {α : ℝ}
    {aS : Bool → A} {sS : A → A₂} {μ : A → Bool → ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (h : G.IsSigPBE (spPrior α) aS sS μ) (hne : aS false ≠ aS true) :
    μ (aS false) false = 1 ∧ μ (aS false) true = 0 ∧ μ (aS true) true = 1 ∧
      μ (aS true) false = 0 := by
  have hBL := h.2.2.2 (aS false) ⟨false, rfl⟩
  have hBH := h.2.2.2 (aS true) ⟨true, rfl⟩
  have e1 := hBL false
  have e2 := hBL true
  have e3 := hBH true
  have e4 := hBH false
  simp only [Finset.sum_filter, Fintype.sum_bool, hne, hne.symm, ite_true, ite_false,
    spPrior, Bool.false_eq_true, add_zero, zero_add] at e1 e2 e3 e4
  have h1 : (1 : ℝ) - α ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (mul_eq_right₀ hα0.ne').1 e1
  · exact (mul_eq_zero.1 e2).resolve_right hα0.ne'
  · exact (mul_eq_right₀ h1).1 e3
  · exact (mul_eq_zero.1 e4).resolve_right h1

/-- In a PBE of a pooling profile the posterior after the pooling action is the prior. -/
theorem spence_pbe_pool_beliefs {A A₂ : Type*} {G : TSigGame Bool A A₂} {α : ℝ} {x : A}
    {sS : A → A₂} {μ : A → Bool → ℝ} (h : G.IsSigPBE (spPrior α) (fun _ => x) sS μ) :
    μ x false = α ∧ μ x true = 1 - α := by
  have hB := h.2.2.2 x ⟨false, rfl⟩
  have e1 := hB false
  have e2 := hB true
  simp only [Finset.sum_filter, Fintype.sum_bool, ite_true, spPrior, Bool.false_eq_true,
    ite_false] at e1 e2
  constructor <;> linarith

/-! ### Separating equilibria -/

/-- The separating profile: `L` chooses `(0, L)`, `H` chooses `(e, H)`. -/
noncomputable def spSep (L H : ℝ) (e : NNReal) (t : Bool) : NNReal × ℝ :=
  if t then (e, H) else (0, L)

/-- The separating beliefs (Tirole, p. 450): `η = 0` (type `H`) after `(e, H)`, `η = 1` (type
`L`) after every other action. -/
noncomputable def spSepη (H : ℝ) (e : NNReal) (a : NNReal × ℝ) : ℝ :=
  if a = (e, H) then 0 else 1

theorem spSep_ne {L H : ℝ} (hLH : L < H) (e : NNReal) : spSep L H e false ≠ spSep L H e true := by
  intro h
  have := congrArg Prod.snd h
  simp [spSep] at this
  linarith

/-- **Definition** (Tirole, p. 449). `L = H − s/L`, `L = H − r/H` and `0 < s < r`. -/
theorem spS_spR {L H : ℝ} (hL : 0 < L) (hLH : L < H) :
    L = H - spS L H / L ∧ L = H - spR L H / H ∧ 0 < spS L H ∧ spS L H < spR L H := by
  have hH : 0 < H := hL.trans hLH
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold spS; field_simp; ring
  · unfold spR; field_simp; ring
  · unfold spS; nlinarith
  · unfold spS spR; nlinarith

/-- **Claim** (Tirole, p. 449). In a separating PBE (with `0 < α < 1`) the low-productivity type
chooses `e(L) = 0` and receives the wage `L`: `a₁*(L) = (0, L)`. -/
theorem claim_11_6_l {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (hα0 : 0 < α) (hα1 : α < 1)
    {aS : Bool → NNReal × ℝ} {sS : NNReal × ℝ → Bool} {μ : NNReal × ℝ → Bool → ℝ}
    (h : (spence L H).IsSigPBE (spPrior α) aS sS μ) (hne : aS false ≠ aS true) :
    aS false = (0, L) := by
  obtain ⟨hb1, hb2, -, -⟩ := spence_pbe_sep_beliefs hα0 hα1 h hne
  have hacc := spence_pbe_onpath_accept hL hLH h false
  have hbr := (claim_11_6_k_BR L H _ (by rw [hb1, hb2]; norm_num) _ _).1
    (hacc ▸ h.1 (aS false))
  rw [hb1, hb2] at hbr
  have hw := hbr.1 rfl
  have hge := spence_pbe_eqPay_ge hLH h false
  rw [spence_pbe_eqPay hL hLH h] at hge
  simp only [spTy, Bool.false_eq_true, ite_false] at hge
  have he0 : ((aS false).1 : ℝ) / L ≤ 0 := by linarith
  have he : ((aS false).1 : ℝ) = 0 :=
    le_antisymm ((div_nonpos_iff.1 he0).elim (fun h => by linarith [h.2])
      (fun h => h.1)) (aS false).1.coe_nonneg
  rw [he, zero_div] at hge
  refine Prod.ext (NNReal.coe_eq_zero.1 he) ?_
  simp only
  linarith

/-- **Claim** (Tirole, p. 449). In a separating PBE type `H` is accepted at a wage `w(H) ≤ H`
and the incentive constraints `L ≥ w(H) − e(H)/L` and `w(H) − e(H)/H ≥ L` hold:
`L(w(H) − L) ≤ e(H) ≤ H(w(H) − L)`. -/
theorem claim_11_6_m_IC {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (hα0 : 0 < α) (hα1 : α < 1)
    {aS : Bool → NNReal × ℝ} {sS : NNReal × ℝ → Bool} {μ : NNReal × ℝ → Bool → ℝ}
    (h : (spence L H).IsSigPBE (spPrior α) aS sS μ) (hne : aS false ≠ aS true) :
    (aS true).2 ≤ H ∧ L * ((aS true).2 - L) ≤ (aS true).1 ∧
      ((aS true).1 : ℝ) ≤ H * ((aS true).2 - L) := by
  have hH : 0 < H := hL.trans hLH
  obtain ⟨-, -, hb3, hb4⟩ := spence_pbe_sep_beliefs hα0 hα1 h hne
  have hl := claim_11_6_l hL hLH hα0 hα1 h hne
  have haccH := spence_pbe_onpath_accept hL hLH h true
  have haccL := spence_pbe_onpath_accept hL hLH h false
  have hbr := (claim_11_6_k_BR L H _ (by rw [hb3, hb4]; norm_num) _ _).1
    (haccH ▸ h.1 (aS true))
  rw [hb3, hb4] at hbr
  have hw : (aS true).2 ≤ H := by have := hbr.1 rfl; linarith
  -- L does not mimic H
  have hICL := h.2.1 false (aS true)
  rw [haccH, haccL, spence_pay1_true, spence_pay1_true, hl] at hICL
  simp only [spTy, Bool.false_eq_true, ite_false, NNReal.coe_zero, zero_div, sub_zero] at hICL
  -- H does not mimic L
  have hICH := h.2.1 true (aS false)
  rw [haccH, haccL, spence_pay1_true, spence_pay1_true, hl] at hICH
  simp only [spTy, ite_true, NNReal.coe_zero, zero_div, sub_zero] at hICH
  refine ⟨hw, ?_, ?_⟩
  · have : (aS true).2 - L ≤ ((aS true).1 : ℝ) / L := by linarith
    rw [le_div_iff₀ hL] at this
    linarith
  · have : ((aS true).1 : ℝ) / H ≤ (aS true).2 - L := by linarith
    rw [div_le_iff₀ hH] at this
    linarith

/-- **Claim** (Tirole, p. 449): "a separating PBE has education level `e` in the interval
`[s, r]`" (when type `H` receives the wage `H`, as Tirole stipulates). -/
theorem claim_11_6_m {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (hα0 : 0 < α) (hα1 : α < 1)
    {aS : Bool → NNReal × ℝ} {sS : NNReal × ℝ → Bool} {μ : NNReal × ℝ → Bool → ℝ}
    (h : (spence L H).IsSigPBE (spPrior α) aS sS μ) (hne : aS false ≠ aS true)
    (hwH : (aS true).2 = H) : spS L H ≤ (aS true).1 ∧ ((aS true).1 : ℝ) ≤ spR L H := by
  obtain ⟨-, h1, h2⟩ := claim_11_6_m_IC hL hLH hα0 hα1 h hne
  rw [hwH] at h1 h2
  exact ⟨h1, h2⟩

/-- The separating profile with `s ≤ e ≤ r` and the separating beliefs is a PBE: the
incentive constraints hold on the path and every other action is believed to come from `L`. -/
theorem spSep_isSigPBE {L H α : ℝ} (hL : 0 < L) (hLH : L < H) {e : NNReal}
    (hs : spS L H ≤ e) (hr : (e : ℝ) ≤ spR L H) :
    (spence L H).IsSigPBE (spPrior α) (spSep L H e) (spResp L H (spSepη H e))
      (fun a => spBelief (spSepη H e a)) := by
  have hH : 0 < H := hL.trans hLH
  have hne := spSep_ne hLH e
  have hη0 : spSepη H e (spSep L H e true) = 0 := by simp [spSepη, spSep]
  have hη1 : spSepη H e (spSep L H e false) = 1 := by
    have hne' : ((0 : NNReal), L) ≠ (e, H) := by
      intro h
      have := congrArg Prod.snd h
      simp only at this
      linarith
    simp [spSepη, spSep, hne']
  have hUL : (spence L H).pay1 (spSep L H e false) (spResp L H (spSepη H e)
      (spSep L H e false)) false = L := by
    unfold spResp
    rw [hη1]
    simp [spSep, spence, spTy]
  have hUH : (spence L H).pay1 (spSep L H e true) (spResp L H (spSepη H e)
      (spSep L H e true)) true = H - e / H := by
    rw [spResp_zero hη0]
    simp [spSep, spence, spTy]
  have hUHL : L ≤ H - e / H := by
    have : (e : ℝ) / H ≤ H - L := by rw [div_le_iff₀ hH]; unfold spR at hr; linarith
    linarith
  refine spence_isSigPBE_of (fun a => ⟨by unfold spSepη; split_ifs <;> norm_num,
    by unfold spSepη; split_ifs <;> norm_num⟩) (fun t a => ?_) (spence_bayes_sep hne hη1 hη0)
  by_cases ha : a = (e, H)
  · subst ha
    have hη : spSepη H e (e, H) = 0 := by simp [spSepη]
    rw [spResp_zero hη]
    cases t
    · rw [hUL]
      simp only [le_refl, decide_true, spence_pay1_true, spTy, Bool.false_eq_true, ite_false]
      have : spS L H / L ≤ (e : ℝ) / L := div_le_div_of_nonneg_right hs hL.le
      have := (spS_spR hL hLH).1
      linarith
    · rw [hUH]
      simp [spence, spTy]
  · have hη : spSepη H e a = 1 := by simp [spSepη, ha]
    have := spence_pay_resp_one hL hLH hη t
    cases t
    · rw [hUL]; exact this
    · rw [hUH]; linarith

/-- **Claim** (Tirole, pp. 449-450): "conversely, any `e` in `[s, r]` is part of a PBE"; with
`η(e') = 1` for `e' ∉ {0, e}` "we have a continuum of separating equilibria". -/
theorem claim_11_6_m_converse {L H α : ℝ} (hL : 0 < L) (hLH : L < H) {e : NNReal}
    (hs : spS L H ≤ e) (hr : (e : ℝ) ≤ spR L H) :
    ∃ sS μ, (spence L H).IsSigPBE (spPrior α) (spSep L H e) sS μ :=
  ⟨_, _, spSep_isSigPBE hL hLH hs hr⟩

/-! ### Elimination of weakly dominated strategies (Definition 1) -/

/-- **Definition 1** (Tirole, pp. 447-448), read with best responses: `a₁` is weakly dominated
for `t₁` in the stronger sense of p. 448 (`TSigGame.WeakDomByBR`) by some action. -/
def TSigGame.WeakDomBR {T A₁ A₂ : Type*} [Fintype T] (G : TSigGame T A₁ A₂) (a : A₁) (t : T) :
    Prop :=
  ∃ a', G.WeakDomByBR a a' t

/-- **The restriction on beliefs** (Tirole, p. 447): off the equilibrium path, when the action is
not dominated (in the sense `D`) for every type, the posterior puts no weight on the types for
which it is dominated. -/
def sigRespectsDom {T A₁ : Type*} (D : A₁ → T → Prop) (aS : T → A₁) (μ : A₁ → T → ℝ) : Prop :=
  ∀ a, (∀ t, aS t ≠ a) → (∃ t, ¬ D a t) → ∀ t, D a t → μ a t = 0

/-- A sender strategy survives the elimination of dominated strategies (in the sense `D`) if it
is part of a PBE whose beliefs respect `D`. -/
def TSigGame.SurvivesDom {T A₁ A₂ : Type*} [Fintype T] (G : TSigGame T A₁ A₂)
    (D : A₁ → T → Prop) (p : T → ℝ) (aS : T → A₁) : Prop :=
  ∃ sS μ, G.IsSigPBE p aS sS μ ∧ sigRespectsDom D aS μ

/-- **Definition 1, literally** (all `a₂, a₂' ∈ {yes, no}`), in Example 1: `(e, w)` is weakly
dominated for `t₁` iff `w ≤ e/t₁` (refusal of any other demand gives `−e'/t₁ ≤ 0`, so the
dominated demand must give at most `0` even when accepted). -/
theorem spence_weakDom_iff {L H : ℝ} (hL : 0 < L) (hLH : L < H) (a : NNReal × ℝ) (t : Bool) :
    (spence L H).WeakDom a t ↔ a.2 ≤ (a.1 : ℝ) / spTy L H t := by
  have hty := spTy_pos hL hLH t
  constructor
  · rintro ⟨a', h1, -⟩
    have := h1 true false
    rw [spence_pay1_true, spence_pay1_false] at this
    have := div_nonneg a'.1.coe_nonneg hty.le
    linarith
  · intro hw
    refine ⟨((0 : NNReal), 1), fun b b' => ?_, false, true, ?_⟩
    · have h0 := div_nonneg a.1.coe_nonneg hty.le
      cases b <;> cases b' <;> simp [spence] <;> linarith
    · have h0 := div_nonneg a.1.coe_nonneg hty.le
      simp [spence]
      linarith

/-- **Definition 1 with best responses** (p. 448), in Example 1: if `(e, w)` with `w ≤ H` is
weakly dominated for `t₁`, then `w − e/t₁ < L` (every action has a best reaction giving `t₁` less
than `L`). -/
theorem spence_weakDomBR_bound {L H : ℝ} (hL : 0 < L) (hLH : L < H) {a : NNReal × ℝ} {t : Bool}
    (h : (spence L H).WeakDomBR a t) (hw : a.2 ≤ H) :
    (spence L H).pay1 a true t < L := by
  obtain ⟨a', h1, -⟩ := h
  obtain ⟨b, hb, hlt⟩ := spence_exists_BRon_lt hL hLH a' t
  exact (h1 true (spence_true_mem_BRon_H (Set.mem_univ _) hw) b hb).trans_lt hlt

/-- **Definition 1 with best responses** (p. 448), in Example 1: if `w − e/t₁ < L`, then `(e, w)`
is weakly dominated for `t₁` by `(0, w')` for a suitable `w' < L` (always accepted). -/
theorem spence_weakDomBR_of {L H : ℝ} (hL : 0 < L) (hLH : L < H) {a : NNReal × ℝ} {t : Bool}
    (h : (spence L H).pay1 a true t < L) : (spence L H).WeakDomBR a t := by
  set m := max ((spence L H).pay1 a true t) 0 with hm
  have hmL : m < L := max_lt h hL
  have hle : ∀ b, (spence L H).pay1 a b t ≤ m := fun b => by
    cases b
    · exact (spence_pay1_false_nonpos hL hLH a t).trans (le_max_right _ _)
    · exact le_max_left _ _
  set a' : NNReal × ℝ := ((0 : NNReal), (m + L) / 2) with ha'
  have hw' : a'.2 < L := by simp only [ha']; linarith
  have hpay' : ∀ b' ∈ (spence L H).BRon Set.univ a', (spence L H).pay1 a' b' t = (m + L) / 2 := by
    intro b' hb'
    cases b'
    · exact absurd ((spence_BRon_bounds hLH hb').2 rfl) (not_le.2 hw')
    · simp [spence, ha']
  obtain ⟨b, hb, -⟩ := spence_exists_BRon_lt hL hLH a t
  have hb' : true ∈ (spence L H).BRon Set.univ a' := spence_true_mem_BRon_L (Set.mem_univ _) hw'.le
  refine ⟨a', fun b₁ _ b₂ hb₂ => ?_, b, hb, true, hb', ?_⟩
  · rw [hpay' b₂ hb₂]
    linarith [hle b₁]
  · rw [hpay' true hb']
    linarith [hle b]

/-- Payoff algebra: if `w ≤ H` and `w − e/L ≤ L` then `w − e/H ≤ H − s/H`. -/
theorem spence_BR_bound_H {L H : ℝ} (hL : 0 < L) (hLH : L < H) {a : NNReal × ℝ}
    (h : (spence L H).pay1 a true false ≤ L) (hw : a.2 ≤ H) :
    (spence L H).pay1 a true true ≤ H - spS L H / H := by
  have hH : 0 < H := hL.trans hLH
  rw [spence_pay1_true] at h ⊢
  simp only [spTy, Bool.false_eq_true, ite_false, ite_true] at h ⊢
  have h1 : L * (a.2 - L) ≤ a.1 := by
    have : a.2 - L ≤ (a.1 : ℝ) / L := by linarith
    rwa [le_div_iff₀ hL, mul_comm] at this
  have h2 : H * a.2 - a.1 ≤ H * H - spS L H := by unfold spS; nlinarith
  have : (H * a.2 - a.1) / H ≤ (H * H - spS L H) / H := div_le_div_of_nonneg_right h2 hH.le
  rw [sub_div, sub_div, mul_div_cancel_left₀ _ hH.ne', mul_div_cancel_left₀ _ hH.ne'] at this
  exact this

/-- Payoff algebra: if `w ≤ H` and `w ≤ e/L` then `w − e/H ≤ H − L`. -/
theorem spence_lit_bound_H {L H : ℝ} (hL : 0 < L) (hLH : L < H) {a : NNReal × ℝ}
    (h : a.2 ≤ (a.1 : ℝ) / L) (hw : a.2 ≤ H) :
    (spence L H).pay1 a true true ≤ H - L := by
  have hH : 0 < H := hL.trans hLH
  rw [spence_pay1_true]
  simp only [spTy, ite_true]
  have h1 : L * a.2 ≤ a.1 := by rwa [le_div_iff₀ hL, mul_comm] at h
  have h2 : H * a.2 - a.1 ≤ H * (H - L) := by nlinarith
  have : (H * a.2 - a.1) / H ≤ H * (H - L) / H := div_le_div_of_nonneg_right h2 hH.le
  rw [sub_div, mul_div_cancel_left₀ _ hH.ne', mul_div_cancel_left₀ _ hH.ne'] at this
  exact this

open Classical in
/-- The beliefs supporting a strategy that survives elimination: Bayes' rule on the path (from
`ηon`); `H` after an off-path action dominated for `L` but not for `H`; `L` otherwise. -/
noncomputable def spSurvη (D : NNReal × ℝ → Bool → Prop) (aS : Bool → NNReal × ℝ)
    (ηon : NNReal × ℝ → ℝ) (a : NNReal × ℝ) : ℝ :=
  if ∃ t, aS t = a then ηon a else if D a false ∧ ¬ D a true then 0 else 1

/-- **Survival** in Example 1. A strategy survives the elimination of `D`-dominated strategies if
it is supported on the path by beliefs `ηon`, every type gets at least `L`, and no type gains
from an off-path action that is `D`-dominated for `L` but not for `H` when the firm believes `H`
and accepts. -/
theorem spence_survives_of {L H α : ℝ} (hL : 0 < L) (hLH : L < H)
    {D : NNReal × ℝ → Bool → Prop} {aS : Bool → NNReal × ℝ} {ηon : NNReal × ℝ → ℝ}
    (hηon : ∀ a, 0 ≤ ηon a ∧ ηon a ≤ 1)
    (hB : ∀ t, sigBayesAt (spPrior α) aS (aS t) (spBelief (ηon (aS t))))
    (hon : ∀ t t', (spence L H).pay1 (aS t') (spResp L H ηon (aS t')) t ≤
      (spence L H).pay1 (aS t) (spResp L H ηon (aS t)) t)
    (hU : ∀ t, L ≤ (spence L H).pay1 (aS t) (spResp L H ηon (aS t)) t)
    (hoff : ∀ a, (∀ t, aS t ≠ a) → D a false → ¬ D a true → a.2 ≤ H → ∀ t,
      (spence L H).pay1 a true t ≤ (spence L H).pay1 (aS t) (spResp L H ηon (aS t)) t) :
    (spence L H).SurvivesDom D (spPrior α) aS := by
  classical
  set η := spSurvη D aS ηon with hηdef
  have hon_eq : ∀ t, η (aS t) = ηon (aS t) := fun t => by
    simp [hηdef, spSurvη, show ∃ t', aS t' = aS t from ⟨t, rfl⟩]
  have hresp : ∀ t, spResp L H η (aS t) = spResp L H ηon (aS t) := fun t => by
    simp only [spResp, hon_eq]
  have hη01 : ∀ a, 0 ≤ η a ∧ η a ≤ 1 := fun a => by
    simp only [hηdef, spSurvη]
    split_ifs
    · exact hηon a
    · norm_num
    · norm_num
  refine ⟨spResp L H η, fun a => spBelief (η a), spence_isSigPBE_of hη01 (fun t a => ?_)
    (fun a => ?_), fun a hoffa hnd t hDt => ?_⟩
  · rw [hresp]
    by_cases ha : ∃ t', aS t' = a
    · obtain ⟨t', rfl⟩ := ha
      rw [hresp]
      exact hon t t'
    · push Not at ha
      by_cases hD : D a false ∧ ¬ D a true
      · have hη0 : η a = 0 := by
          simp [hηdef, spSurvη, ha, hD]
        rw [spResp_zero hη0]
        by_cases hw : a.2 ≤ H
        · simp only [hw, decide_true]
          exact hoff a ha hD.1 hD.2 hw t
        · simp only [hw, decide_false]
          linarith [spence_pay1_false_nonpos hL hLH a t, hU t]
      · have hη1 : η a = 1 := by
          simp [hηdef, spSurvη, ha, hD]
        linarith [spence_pay_resp_one hL hLH hη1 t, hU t]
  · by_cases ha : ∃ t', aS t' = a
    · obtain ⟨t', rfl⟩ := ha
      rw [hon_eq]
      exact hB t'
    · push Not at ha
      exact claim_11_6_offpath _ _ ha _
  · have hnot : ∀ t', aS t' ≠ a := hoffa
    have hex : ¬ ∃ t', aS t' = a := fun ⟨t', ht'⟩ => hnot t' ht'
    by_cases hD : D a false ∧ ¬ D a true
    · have hη0 : η a = 0 := by simp [hηdef, spSurvη, hex, hD]
      cases t
      · simp [spBelief, hη0]
      · exact absurd hDt hD.2
    · have hη1 : η a = 1 := by simp [hηdef, spSurvη, hex, hD]
      cases t
      · obtain ⟨t', ht'⟩ := hnd
        cases t'
        · exact absurd hDt ht'
        · exact absurd ⟨hDt, ht'⟩ hD
      · simp [spBelief, hη1]

/-- **Non-survival** in Example 1. If an off-path action `a` with `w < H` is `D`-dominated for `L`
but not for `H`, and `H` prefers `a` (accepted) to its equilibrium action, the strategy does not
survive: beliefs must put all weight on `H` after `a`, the firm accepts, and `H` deviates. -/
theorem spence_not_survives_of {L H α : ℝ} (hL : 0 < L) (hLH : L < H)
    {D : NNReal × ℝ → Bool → Prop} {aS : Bool → NNReal × ℝ} (a : NNReal × ℝ)
    (hoff : ∀ t, aS t ≠ a) (hDL : D a false) (hDH : ¬ D a true) (hw : a.2 < H)
    (hgain : (spence L H).pay1 (aS true) true true < (spence L H).pay1 a true true) :
    ¬ (spence L H).SurvivesDom D (spPrior α) aS := by
  rintro ⟨sS, μ, h, hR⟩
  have h0 : μ a false = 0 := hR a hoff ⟨true, hDH⟩ false hDL
  have hb := h.2.2.1 a
  obtain ⟨h1, -, -⟩ := spence_mean_mem hLH hb
  have h1' : μ a true = 1 := by linarith
  have hacc : sS a = true := by
    have := (claim_11_6_k_BR L H _ h1 a (sS a)).1 (h.1 a)
    cases hs : sS a
    · have := this.2 hs
      rw [h0, h1'] at this
      linarith
    · rfl
  have hdev := h.2.1 true a
  rw [hacc, spence_pbe_onpath_accept hL hLH h true] at hdev
  linarith

/-- The payoff of an accepted demand `(x⁺, w)` built from a real `x ≥ 0`. -/
theorem spence_pay1_mk {L H x : ℝ} (hx : 0 ≤ x) (w : ℝ) (t : Bool) :
    (spence L H).pay1 (Real.toNNReal x, w) true t = w - x / spTy L H t := by
  rw [spence_pay1_true, Real.coe_toNNReal _ hx]

theorem spSepη_mem (H : ℝ) (e : NNReal) (a : NNReal × ℝ) :
    0 ≤ spSepη H e a ∧ spSepη H e a ≤ 1 := by
  unfold spSepη
  split_ifs <;> norm_num

/-- On the path of the separating profile `L` earns `L` and `H` earns `H − e/H`. -/
theorem spSep_payoffs {L H : ℝ} (hLH : L < H) (e : NNReal) :
    (spence L H).pay1 (spSep L H e false) (spResp L H (spSepη H e) (spSep L H e false)) false = L ∧
      (spence L H).pay1 (spSep L H e true) (spResp L H (spSepη H e) (spSep L H e true)) true =
        H - e / H := by
  have hne' : ((0 : NNReal), L) ≠ (e, H) := by
    intro h
    have := congrArg Prod.snd h
    simp only at this
    linarith
  constructor
  · simp [spResp, spSepη, spSep, hne', spence, spTy]
  · simp [spResp, spSepη, spSep, spence, spTy]

/-- **Claim** (Tirole, p. 450), with Definition 1 read with best responses (the stronger
restriction of p. 448): "only one separating equilibrium survives once we eliminate weakly
dominated strategies when forming out-of-equilibrium beliefs": among the separating outcomes
`e ∈ [s, r]`, exactly the least-cost one `e = s` survives. (Any `(e', w)` with `w ≤ H` and
`e' > s` is dominated for `L` by `(0, w')`, `w' < L`, so `H` can demand nearly `H` with
education just above `s`.) -/
theorem claim_11_6_n {L H α : ℝ} (hL : 0 < L) (hLH : L < H) {e : NNReal}
    (hs : spS L H ≤ e) (hr : (e : ℝ) ≤ spR L H) :
    (spence L H).SurvivesDom (spence L H).WeakDomBR (spPrior α) (spSep L H e) ↔
      (e : ℝ) = spS L H := by
  have hH : 0 < H := hL.trans hLH
  obtain ⟨hsL, hrH, hs0, -⟩ := spS_spR hL hLH
  have hpbe := spSep_isSigPBE (α := α) hL hLH hs hr
  obtain ⟨hUL, hUH⟩ := spSep_payoffs hLH e
  constructor
  · intro hsurv
    by_contra hne
    have hgt : spS L H < e := lt_of_le_of_ne hs (Ne.symm hne)
    set d : ℝ := ((e : ℝ) - spS L H) / (2 * H) with hd
    have hd0 : 0 < d := div_pos (by linarith) (by positivity)
    have hdH : d * H = ((e : ℝ) - spS L H) / 2 := by rw [hd]; field_simp
    have hsH : spS L H / H * H = spS L H := div_mul_cancel₀ _ hH.ne'
    have heH : (e : ℝ) / H * H = e := div_mul_cancel₀ _ hH.ne'
    set a : NNReal × ℝ := (Real.toNNReal (spS L H), H - d) with ha
    refine spence_not_survives_of hL hLH a (fun t => ?_) ?_ ?_ (by simp only [ha]; linarith) ?_
      hsurv
    · intro hta
      cases t
      · have := congrArg (fun x => (x.1 : ℝ)) hta
        simp only [spSep, Bool.false_eq_true, ite_false, NNReal.coe_zero, ha,
          Real.coe_toNNReal _ hs0.le] at this
        linarith
      · have := congrArg Prod.snd hta
        simp only [spSep, ite_true, ha] at this
        linarith
    · refine spence_weakDomBR_of hL hLH ?_
      rw [ha, spence_pay1_mk hs0.le]
      simp only [spTy, Bool.false_eq_true, ite_false]
      linarith
    · intro hdom
      have hb := spence_weakDomBR_bound hL hLH hdom (by simp only [ha]; linarith)
      rw [ha, spence_pay1_mk hs0.le] at hb
      simp only [spTy, ite_true] at hb
      have hr' : (e : ℝ) - spS L H ≤ (H - L) * (H - L) := by unfold spR at hr; unfold spS; nlinarith
      have hb' : (H - d - spS L H / H) * H < L * H := mul_lt_mul_of_pos_right hb hH
      have h3 : (H - d - spS L H / H) * H = H * H - ((e : ℝ) - spS L H) / 2 - spS L H := by
        rw [sub_mul, sub_mul, hdH, hsH]
      rw [h3] at hb'
      unfold spS at hb' hr'
      nlinarith
    · rw [show (spence L H).pay1 (spSep L H e true) true true = H - e / H by
        simp [spSep, spence, spTy], ha, spence_pay1_mk hs0.le]
      simp only [spTy, ite_true]
      nlinarith
  · intro he
    refine spence_survives_of hL hLH (ηon := spSepη H e) (spSepη_mem H e)
      (fun t => hpbe.2.2.2 _) (fun t t' => hpbe.2.1 t _) (fun t => ?_) (fun a _ hDL _ hw t => ?_)
    · cases t
      · rw [hUL]
      · rw [hUH]
        have : (e : ℝ) / H ≤ H - L := by
          rw [div_le_iff₀ hH]; unfold spR at hr; linarith
        linarith
    · have hb := spence_weakDomBR_bound hL hLH hDL hw
      cases t
      · rw [hUL]; exact hb.le
      · rw [hUH, he]
        exact spence_BR_bound_H hL hLH hb.le hw

/-- Under the literal Definition 1, if `H`'s equilibrium payoff `U` is below `H − L` there is a
demand `w' ∈ (0, H)` with `U < w' − Lw'/H` (education `e' = Lw'`, dominated for `L` only). -/
theorem spence_lit_dev {L H U : ℝ} (hL : 0 < L) (hLH : L < H) (hU0 : 0 ≤ U) (hU : U < H - L) :
    ∃ w', 0 < w' ∧ w' < H ∧ U < w' - L * w' / H := by
  have hH : 0 < H := hL.trans hLH
  set dd := H - L - U with hdd
  refine ⟨H - H * dd / (2 * (H - L)), ?_, ?_, ?_⟩
  · have : H * dd / (2 * (H - L)) < H := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  · have : 0 < H * dd / (2 * (H - L)) := div_pos (by nlinarith) (by linarith)
    linarith
  · have e1 : (H - H * dd / (2 * (H - L))) - L * (H - H * dd / (2 * (H - L))) / H =
        (H - L) - dd / 2 := by
      have hHL : H - L ≠ 0 := by linarith
      field_simp
    rw [e1]
    linarith

/-- **Claim** (Tirole, p. 450) under Definition 1 read literally (all `a₂, a₂' ∈ {yes, no}`): a
separating outcome `e ∈ [s, r]` survives iff `e ≤ LH`. A demand is then dominated for `L` only
when `w' ≤ e'/L`, and the best such deviation gives `H` (nearly) `H − L`. -/
theorem claim_11_6_n_literal {L H α : ℝ} (hL : 0 < L) (hLH : L < H) {e : NNReal}
    (hs : spS L H ≤ e) (hr : (e : ℝ) ≤ spR L H) :
    (spence L H).SurvivesDom (spence L H).WeakDom (spPrior α) (spSep L H e) ↔
      (e : ℝ) ≤ L * H := by
  have hH : 0 < H := hL.trans hLH
  have hpbe := spSep_isSigPBE (α := α) hL hLH hs hr
  obtain ⟨hUL, hUH⟩ := spSep_payoffs hLH e
  have hUHL : L ≤ H - e / H := by
    have : (e : ℝ) / H ≤ H - L := by
      rw [div_le_iff₀ hH]; unfold spR at hr; linarith
    linarith
  have hpayH : (spence L H).pay1 (spSep L H e true) true true = H - e / H := by
    simp [spSep, spence, spTy]
  constructor
  · intro hsurv
    by_contra hgt
    rw [not_le] at hgt
    have hU : H - e / H < H - L := by
      have : L < (e : ℝ) / H := by rw [lt_div_iff₀ hH]; linarith
      linarith
    obtain ⟨w', hw0, hwH, hgain⟩ := spence_lit_dev hL hLH (by linarith) hU
    have hLw : 0 ≤ L * w' := by positivity
    set a : NNReal × ℝ := (Real.toNNReal (L * w'), w') with ha
    refine spence_not_survives_of hL hLH a (fun t hta => ?_) ?_ ?_ hwH ?_ hsurv
    · cases t
      · have := congrArg (fun x => (x.1 : ℝ)) hta
        simp only [spSep, Bool.false_eq_true, ite_false, NNReal.coe_zero, ha,
          Real.coe_toNNReal _ hLw] at this
        nlinarith
      · have := congrArg Prod.snd hta
        simp only [spSep, ite_true, ha] at this
        linarith
    · rw [spence_weakDom_iff hL hLH, ha]
      simp only [Real.coe_toNNReal _ hLw, spTy, Bool.false_eq_true, ite_false]
      rw [mul_div_cancel_left₀ _ hL.ne']
    · rw [spence_weakDom_iff hL hLH, ha]
      simp only [Real.coe_toNNReal _ hLw, spTy, ite_true, not_le]
      rw [div_lt_iff₀ hH]
      nlinarith
    · rw [hpayH, ha, spence_pay1_mk hLw]
      simpa [spTy] using hgain
  · intro hle
    refine spence_survives_of hL hLH (ηon := spSepη H e) (spSepη_mem H e)
      (fun t => hpbe.2.2.2 _) (fun t t' => hpbe.2.1 t _) (fun t => ?_) (fun a _ hDL _ hw t => ?_)
    · cases t
      · rw [hUL]
      · rw [hUH]; exact hUHL
    · rw [spence_weakDom_iff hL hLH] at hDL
      simp only [spTy, Bool.false_eq_true, ite_false] at hDL
      cases t
      · rw [hUL, spence_pay1_true]
        simp only [spTy, Bool.false_eq_true, ite_false]
        linarith
      · rw [hUH]
        have := spence_lit_bound_H hL hLH hDL hw
        have : (e : ℝ) / H ≤ L := by rw [div_le_iff₀ hH]; linarith
        linarith

/-- **Correction** (Tirole, p. 450). Read literally, Definition 1 does not single out the
least-cost separating equilibrium: with `L = 3`, `H = 4` (so `s = 3`, `r = 4`) both `e = s` and
`e = r` survive. -/
theorem claim_11_6_n_printed_false (α : ℝ) :
    spS 3 4 = 3 ∧ spR 3 4 = 4 ∧
      (spence 3 4).SurvivesDom (spence 3 4).WeakDom (spPrior α) (spSep 3 4 3) ∧
      (spence 3 4).SurvivesDom (spence 3 4).WeakDom (spPrior α) (spSep 3 4 4) := by
  have hs : spS (3 : ℝ) 4 = 3 := by norm_num [spS]
  have hr : spR (3 : ℝ) 4 = 4 := by norm_num [spR]
  refine ⟨hs, hr, (claim_11_6_n_literal (by norm_num) (by norm_num) ?_ ?_).2 ?_,
    (claim_11_6_n_literal (by norm_num) (by norm_num) ?_ ?_).2 ?_⟩ <;> simp [hs, hr] <;> norm_num

/-! ### Pooling equilibria -/

/-- The pooling profile: both types choose `(e, w)`. -/
def spPool (e : NNReal) (w : ℝ) (_t : Bool) : NNReal × ℝ := (e, w)

/-- The pooling beliefs (Tirole, p. 450): the prior after `(e, w)`, `η(a₁) = 1` (type `L`) after
every other action. -/
noncomputable def spPoolη (α : ℝ) (e : NNReal) (w : ℝ) (a : NNReal × ℝ) : ℝ :=
  if a = (e, w) then α else 1

theorem spPoolη_mem {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (e : NNReal) (w : ℝ)
    (a : NNReal × ℝ) : 0 ≤ spPoolη α e w a ∧ spPoolη α e w a ≤ 1 := by
  unfold spPoolη
  split_ifs <;> constructor <;> linarith

/-- On the pooling path the firm accepts iff `w ≤ M`, and then type `t₁` earns `w − e/t₁`. -/
theorem spPool_payoff {L H α : ℝ} {e : NNReal} {w : ℝ} (hw : w ≤ spMean L H α) (t : Bool) :
    (spence L H).pay1 (spPool e w t) (spResp L H (spPoolη α e w) (spPool e w t)) t =
      w - e / spTy L H t := by
  have : spResp L H (spPoolη α e w) (e, w) = true := by
    simp only [spResp, spPoolη, ite_true, decide_eq_true_eq]
    exact hw
  simp only [spPool, this, spence_pay1_true]

/-- **Claim** (Tirole, p. 450), for any pooling demand: both types choosing `(e, w)` is a PBE
outcome iff `w ≤ M` (the firm accepts at the prior) and `L ≤ w − e/L` (the most profitable
deviation is `e' = 0`, which with beliefs `η(e') = 1` yields `L`). -/
theorem claim_11_6_o_iff {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (e : NNReal) (w : ℝ) :
    (∃ sS μ, (spence L H).IsSigPBE (spPrior α) (spPool e w) sS μ) ↔
      w ≤ spMean L H α ∧ L ≤ w - e / L := by
  have hH : 0 < H := hL.trans hLH
  constructor
  · rintro ⟨sS, μ, h⟩
    have h' : (spence L H).IsSigPBE (spPrior α) (fun _ => ((e, w) : NNReal × ℝ)) sS μ := h
    obtain ⟨hb1, hb2⟩ := spence_pbe_pool_beliefs h'
    have hacc : sS (e, w) = true := spence_pbe_onpath_accept hL hLH h false
    have hbr := (claim_11_6_k_BR L H _ (by rw [hb1, hb2]; ring) _ _).1
      (hacc ▸ h.1 (e, w))
    rw [hb1, hb2] at hbr
    have hge := spence_pbe_eqPay_ge hLH h false
    rw [spence_pbe_eqPay hL hLH h] at hge
    refine ⟨hbr.1 rfl, ?_⟩
    simpa [spPool, spTy] using hge
  · rintro ⟨hw, hLw⟩
    refine ⟨_, _, spence_isSigPBE_of (spPoolη_mem hα0 hα1 e w) (fun t a => ?_)
      (spence_bayes_pool (by simp [spPoolη]))⟩
    rw [spPool_payoff hw]
    have hUt : L ≤ w - e / spTy L H t := by
      cases t
      · simpa [spTy] using hLw
      · have : (e : ℝ) / H ≤ e / L := div_le_div_of_nonneg_left e.coe_nonneg hL hLH.le
        simp only [spTy, ite_true]
        linarith
    by_cases ha : a = (e, w)
    · subst ha
      rw [← spPool_payoff hw t]
      rfl
    · have hη : spPoolη α e w a = 1 := by simp [spPoolη, ha]
      linarith [spence_pay_resp_one hL hLH hη t]

/-- **Claim** (Tirole, p. 450). With the wage `M`, any education `e` with `M − e/L ≥ L` defines a
pooling equilibrium, and only those: a continuum `e ∈ [0, v]` with `0 < v < s` (for
`0 < α < 1`). -/
theorem claim_11_6_o {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (hα0 : 0 < α) (hα1 : α < 1)
    (e : NNReal) :
    ((∃ sS μ, (spence L H).IsSigPBE (spPrior α) (spPool e (spMean L H α)) sS μ) ↔
      L ≤ spMean L H α - e / L) ∧
      ((∃ sS μ, (spence L H).IsSigPBE (spPrior α) (spPool e (spMean L H α)) sS μ) ↔
        (e : ℝ) ≤ spV L H α) ∧ 0 < spV L H α ∧ spV L H α < spS L H := by
  have h1 := claim_11_6_o_iff hL hLH hα0.le hα1.le e (spMean L H α)
  have hiff : L ≤ spMean L H α - e / L ↔ (e : ℝ) ≤ spV L H α := by
    unfold spV
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hL]
    constructor <;> intro h <;> linarith
  refine ⟨h1.trans ⟨fun h => h.2, fun h => ⟨le_rfl, h⟩⟩, ?_, ?_, ?_⟩
  · exact (h1.trans ⟨fun h => h.2, fun h => ⟨le_rfl, h⟩⟩).trans hiff
  · unfold spV spMean
    rw [show α * L + (1 - α) * H - L = (1 - α) * (H - L) by ring]
    exact mul_pos hL (mul_pos (by linarith) (by linarith))
  · unfold spV spMean spS
    rw [show α * L + (1 - α) * H - L = (1 - α) * (H - L) by ring]
    nlinarith [mul_pos hL (mul_pos hα0 (sub_pos.2 hLH))]

/-- The pooling profile with `w ≤ M` and `L ≤ w − e/L` and the pooling beliefs is a PBE. -/
theorem spPool_isSigPBE {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {e : NNReal} {w : ℝ} (hw : w ≤ spMean L H α) (hLw : L ≤ w - e / L) :
    (spence L H).IsSigPBE (spPrior α) (spPool e w) (spResp L H (spPoolη α e w))
      (fun a => spBelief (spPoolη α e w a)) := by
  refine spence_isSigPBE_of (spPoolη_mem hα0 hα1 e w) (fun t a => ?_)
    (spence_bayes_pool (by simp [spPoolη]))
  rw [spPool_payoff hw]
  have hUt : L ≤ w - e / spTy L H t := by
    cases t
    · simpa [spTy] using hLw
    · have : (e : ℝ) / H ≤ e / L := div_le_div_of_nonneg_left e.coe_nonneg hL hLH.le
      simp only [spTy, ite_true]
      linarith
  by_cases ha : a = (e, w)
  · subst ha
    rw [← spPool_payoff hw t]
    rfl
  · have hη : spPoolη α e w a = 1 := by simp [spPoolη, ha]
    linarith [spence_pay_resp_one hL hLH hη t]

/-- **Claim** (Tirole, p. 450), with Definition 1 read with best responses: a pooling PBE outcome
`(e, w)` survives the elimination of weakly dominated strategies iff `H` does not prefer demanding
(nearly) `H` with education (just above) `s`: `H − s/H ≤ w − e/H`. -/
theorem claim_11_6_p_BR {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {e : NNReal} {w : ℝ} (hw : w ≤ spMean L H α) (hLw : L ≤ w - e / L) :
    (spence L H).SurvivesDom (spence L H).WeakDomBR (spPrior α) (spPool e w) ↔
      H - spS L H / H ≤ w - e / H := by
  have hH : 0 < H := hL.trans hLH
  obtain ⟨hsL, -, hs0, -⟩ := spS_spR hL hLH
  have hpbe := spPool_isSigPBE hL hLH hα0 hα1 hw hLw
  have hUH : L ≤ w - e / H := by
    have : (e : ℝ) / H ≤ e / L := div_le_div_of_nonneg_left e.coe_nonneg hL hLH.le
    linarith
  have hpayH : (spence L H).pay1 (spPool e w true) true true = w - e / H := by
    simp [spPool, spence, spTy]
  constructor
  · intro hsurv
    by_contra hlt
    rw [not_le] at hlt
    set g := H - spS L H / H - (w - e / H) with hg
    have hg0 : 0 < g := by linarith
    set a : NNReal × ℝ := (Real.toNNReal (spS L H), H - g / 2) with ha
    have hpa : ∀ t, (spence L H).pay1 a true t = H - g / 2 - spS L H / spTy L H t := fun t => by
      rw [ha, spence_pay1_mk hs0.le]
    refine spence_not_survives_of hL hLH a (fun t hta => ?_) ?_ ?_ (by simp only [ha]; linarith)
      ?_ hsurv
    · have h1 := congrArg (fun x => (spence L H).pay1 x true true) hta
      simp only [spPool] at h1
      rw [hpa] at h1
      have h2 : (spence L H).pay1 ((e, w) : NNReal × ℝ) true true = w - e / H := by
        simp [spence, spTy]
      simp only [spTy, ite_true] at h1
      linarith
    · refine spence_weakDomBR_of hL hLH ?_
      rw [hpa]
      simp only [spTy, Bool.false_eq_true, ite_false]
      linarith
    · intro hdom
      have hb := spence_weakDomBR_bound hL hLH hdom (by simp only [ha]; linarith)
      rw [hpa] at hb
      simp only [spTy, ite_true] at hb
      linarith
    · rw [hpayH, hpa]
      simp only [spTy, ite_true]
      linarith
  · intro hle
    refine spence_survives_of hL hLH (ηon := spPoolη α e w) (spPoolη_mem hα0 hα1 e w)
      (fun t => spence_bayes_pool (by simp [spPoolη]) _) (fun t t' => le_rfl) (fun t => ?_)
      (fun a _ hDL _ hwa t => ?_)
    · rw [spPool_payoff hw]
      cases t
      · simpa [spTy] using hLw
      · simpa [spTy] using hUH
    · have hb := spence_weakDomBR_bound hL hLH hDL hwa
      rw [spPool_payoff hw]
      cases t
      · simp only [spTy, Bool.false_eq_true, ite_false]
        linarith
      · simp only [spTy, ite_true]
        exact (spence_BR_bound_H hL hLH hb.le hwa).trans hle

/-- **Claim** (Tirole, p. 450), with Definition 1 read literally: a pooling PBE outcome `(e, w)`
survives iff `H − L ≤ w − e/H`. -/
theorem claim_11_6_p_literal {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {e : NNReal} {w : ℝ} (hw : w ≤ spMean L H α) (hLw : L ≤ w - e / L) :
    (spence L H).SurvivesDom (spence L H).WeakDom (spPrior α) (spPool e w) ↔
      H - L ≤ w - e / H := by
  have hH : 0 < H := hL.trans hLH
  have hUH : L ≤ w - e / H := by
    have : (e : ℝ) / H ≤ e / L := div_le_div_of_nonneg_left e.coe_nonneg hL hLH.le
    linarith
  have hpayH : (spence L H).pay1 (spPool e w true) true true = w - e / H := by
    simp [spPool, spence, spTy]
  constructor
  · intro hsurv
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨w', hw0, hwH, hgain⟩ := spence_lit_dev hL hLH (by linarith) hlt
    have hLw' : 0 ≤ L * w' := by positivity
    set a : NNReal × ℝ := (Real.toNNReal (L * w'), w') with ha
    have hpa : (spence L H).pay1 a true true = w' - L * w' / H := by
      rw [ha, spence_pay1_mk hLw']
      simp [spTy]
    refine spence_not_survives_of hL hLH a (fun t hta => ?_) ?_ ?_ hwH ?_ hsurv
    · have h1 := congrArg (fun x => (spence L H).pay1 x true true) hta
      simp only [spPool] at h1
      rw [hpa] at h1
      have h2 : (spence L H).pay1 ((e, w) : NNReal × ℝ) true true = w - e / H := by
        simp [spence, spTy]
      linarith
    · rw [spence_weakDom_iff hL hLH, ha]
      simp only [Real.coe_toNNReal _ hLw', spTy, Bool.false_eq_true, ite_false]
      rw [mul_div_cancel_left₀ _ hL.ne']
    · rw [spence_weakDom_iff hL hLH, ha]
      simp only [Real.coe_toNNReal _ hLw', spTy, ite_true, not_le]
      rw [div_lt_iff₀ hH]
      nlinarith
    · rw [hpayH, hpa]
      exact hgain
  · intro hle
    refine spence_survives_of hL hLH (ηon := spPoolη α e w) (spPoolη_mem hα0 hα1 e w)
      (fun t => spence_bayes_pool (by simp [spPoolη]) _) (fun t t' => le_rfl) (fun t => ?_)
      (fun a _ hDL _ hwa t => ?_)
    · rw [spPool_payoff hw]
      cases t
      · simpa [spTy] using hLw
      · simpa [spTy] using hUH
    · rw [spence_weakDom_iff hL hLH] at hDL
      simp only [spTy, Bool.false_eq_true, ite_false] at hDL
      rw [spPool_payoff hw]
      cases t
      · rw [spence_pay1_true]
        simp only [spTy, Bool.false_eq_true, ite_false]
        linarith
      · simp only [spTy, ite_true]
        exact (spence_lit_bound_H hL hLH hDL hwa).trans hle

/-- **Claim** (Tirole, p. 450), with best responses and Tirole's pooling wage `M`: the pooling
education levels that survive are exactly `e ≤ (H − L)(L − αH)`, a strict subset of `[0, v]`
for `0 < α < 1`. -/
theorem claim_11_6_p_BR_M {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {e : NNReal} (he : (e : ℝ) ≤ spV L H α) :
    (spence L H).SurvivesDom (spence L H).WeakDomBR (spPrior α) (spPool e (spMean L H α)) ↔
      (e : ℝ) ≤ (H - L) * (L - α * H) := by
  have hH : 0 < H := hL.trans hLH
  have hLw : L ≤ spMean L H α - e / L := by
    have : (e : ℝ) / L ≤ spMean L H α - L := by
      rw [div_le_iff₀ hL]; unfold spV at he; linarith
    linarith
  rw [claim_11_6_p_BR hL hLH hα0 hα1 le_rfl hLw]
  have key : H - spS L H / H ≤ spMean L H α - e / H ↔
      spS L H / H - e / H ≥ H - spMean L H α := by constructor <;> intro h <;> linarith
  rw [key, ← sub_div, ge_iff_le, le_div_iff₀ hH]
  unfold spS spMean
  constructor <;> intro h <;> nlinarith

/-- **Correction** (Tirole, p. 450): "the simple elimination of weakly dominated strategies does
not reduce the set of pooling equilibria" is false when Definition 1 is read with best responses
(the reading needed for the separating selection, `claim_11_6_n`): for every `0 < α < 1` the
pooling PBE at `(v, M)` does not survive. -/
theorem claim_11_6_p_printed_false {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (hα0 : 0 < α)
    (hα1 : α < 1) :
    (∃ sS μ, (spence L H).IsSigPBE (spPrior α) (spPool (Real.toNNReal (spV L H α))
      (spMean L H α)) sS μ) ∧
      ¬ (spence L H).SurvivesDom (spence L H).WeakDomBR (spPrior α)
        (spPool (Real.toNNReal (spV L H α)) (spMean L H α)) := by
  obtain ⟨-, -, hv0, -⟩ := claim_11_6_o hL hLH hα0 hα1 0
  have hv : ((Real.toNNReal (spV L H α) : NNReal) : ℝ) = spV L H α :=
    Real.coe_toNNReal _ hv0.le
  refine ⟨(claim_11_6_o hL hLH hα0 hα1 _).2.1.2 hv.le, ?_⟩
  rw [claim_11_6_p_BR_M hL hLH hα0.le hα1.le hv.le, hv, not_le]
  unfold spV spMean
  nlinarith [mul_pos hα0 (mul_pos (sub_pos.2 hLH) (sub_pos.2 hLH))]

/-- **Claim** (Tirole, p. 450), with Definition 1 read literally: when `H ≤ 2L` the elimination
does not reduce the set of pooling equilibria (every pooling PBE outcome survives). -/
theorem claim_11_6_p {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (h2 : H ≤ 2 * L) {e : NNReal} {w : ℝ} (hw : w ≤ spMean L H α) (hLw : L ≤ w - e / L) :
    (spence L H).SurvivesDom (spence L H).WeakDom (spPrior α) (spPool e w) := by
  have hH : 0 < H := hL.trans hLH
  refine (claim_11_6_p_literal hL hLH hα0 hα1 hw hLw).2 ?_
  have : (e : ℝ) / H ≤ e / L := div_le_div_of_nonneg_left e.coe_nonneg hL hLH.le
  linarith

/-- **Correction** (Tirole, p. 450): even read literally, the elimination can reduce the set of
pooling equilibria: with `L = 1`, `H = 10`, `α = 1/2` (`M = 11/2`) pooling at `(0, M)` is a PBE
but does not survive (type `H` can demand `w' < 10` with education `w'`, which is dominated for
`L` only). -/
theorem claim_11_6_p_literal_false :
    (∃ sS μ, (spence 1 10).IsSigPBE (spPrior (1 / 2)) (spPool 0 (spMean 1 10 (1 / 2))) sS μ) ∧
      ¬ (spence 1 10).SurvivesDom (spence 1 10).WeakDom (spPrior (1 / 2))
        (spPool 0 (spMean 1 10 (1 / 2))) := by
  have hM : spMean (1 : ℝ) 10 (1 / 2) = 11 / 2 := by norm_num [spMean]
  refine ⟨(claim_11_6_o_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _).2
    ⟨le_rfl, by rw [hM]; norm_num⟩, ?_⟩
  rw [claim_11_6_p_literal (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by rw [hM]; norm_num), hM]
  norm_num

/-! ### The intuitive criterion -/

/-- **The intuitive criterion in Example 1.** A PBE fails the (corrected) intuitive criterion if
there is an off-path action `a₁` with `w < H` that `L` (accepted) likes less than its equilibrium
payoff, while `H` (accepted) likes it more: take `J = {L}`; then `BR(T₁ − J, a₁) = {yes}`. -/
theorem spence_failsIC_of_dev {L H α : ℝ} (hL : 0 < L) (hLH : L < H)
    {aS : Bool → NNReal × ℝ} {sS : NNReal × ℝ → Bool} {μ : NNReal × ℝ → Bool → ℝ}
    (h : (spence L H).IsSigPBE (spPrior α) aS sS μ) (a : NNReal × ℝ) (hoff : ∀ t, aS t ≠ a)
    (hw : a.2 < H) (hLd : (spence L H).pay1 a true false < (spence L H).eqPay aS sS false)
    (hHd : (spence L H).eqPay aS sS true < (spence L H).pay1 a true true) :
    (spence L H).FailsIC ((spence L H).eqPay aS sS) aS := by
  have hUL := spence_pbe_eqPay_ge hLH h false
  have hT : true ∈ (spence L H).BRon Set.univ a := spence_true_mem_BRon_H (Set.mem_univ _) hw.le
  refine ⟨a, hoff, {false}, ⟨true, by simp⟩, fun t ht => ?_, fun b hb => ?_⟩
  · rw [Set.mem_singleton_iff] at ht
    subst ht
    refine ⟨fun b _ => ?_, true, hT, hLd⟩
    cases b
    · linarith [spence_pay1_false_nonpos hL hLH a false]
    · exact hLd.le
  · rw [spence_BRon_H_eq hLH hw hb]
    exact ⟨true, by simp, hHd⟩

/-- **Claim** (Tirole, p. 450): "the intuitive criterion eliminates [all pooling equilibria]".
In every PBE in which both types choose the same `A = (e, w)` (`α > 0`), the deviation
`B = (e + δe, w + δw)` with `δe/H < δw < δe/L` (here `δw = (H − w)/4`,
`δe = (H − w)(L + H)/8`) is equilibrium dominated for `L` but not for `H`; believed to come from
`H` it is accepted (`w + δw < H` since `w ≤ M < H`), and `H` prefers it. -/
theorem claim_11_6_q {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (hα0 : 0 < α)
    {aS : Bool → NNReal × ℝ} {sS : NNReal × ℝ → Bool} {μ : NNReal × ℝ → Bool → ℝ}
    (h : (spence L H).IsSigPBE (spPrior α) aS sS μ) (hpool : aS false = aS true) :
    (spence L H).FailsIC ((spence L H).eqPay aS sS) aS := by
  have hH : 0 < H := hL.trans hLH
  rcases hx : aS true with ⟨e, w⟩
  have haS : aS = fun _ => ((e, w) : NNReal × ℝ) := by
    funext t; cases t
    · rw [hpool, hx]
    · exact hx
  have h' : (spence L H).IsSigPBE (spPrior α) (fun _ => ((e, w) : NNReal × ℝ)) sS μ :=
    haS ▸ h
  obtain ⟨hb1, hb2⟩ := spence_pbe_pool_beliefs h'
  have hacc : sS (e, w) = true := spence_pbe_onpath_accept hL hLH h' false
  have hbr := (claim_11_6_k_BR L H _ (by rw [hb1, hb2]; ring) _ _).1 (hacc ▸ h'.1 (e, w))
  rw [hb1, hb2] at hbr
  have hwM : w ≤ α * L + (1 - α) * H := hbr.1 rfl
  have hwH : w < H := by nlinarith
  set D := H - w with hD
  have hD0 : 0 < D := by linarith
  have hde0 : 0 ≤ (e : ℝ) + D * (L + H) / 8 := by
    have := e.coe_nonneg
    positivity
  set a : NNReal × ℝ := (Real.toNNReal ((e : ℝ) + D * (L + H) / 8), w + D / 4) with ha
  have hpa : ∀ t, (spence L H).pay1 a true t =
      w - e / spTy L H t + (D / 4 - D * (L + H) / 8 / spTy L H t) := fun t => by
    rw [ha, spence_pay1_mk hde0, add_div]
    ring
  have hU : ∀ t, (spence L H).eqPay aS sS t = w - e / spTy L H t := fun t => by
    rw [spence_pbe_eqPay hL hLH h, congrFun haS t]
  refine spence_failsIC_of_dev hL hLH h a (fun t hta => ?_) (by simp only [ha]; linarith) ?_ ?_
  · have := congrArg (fun x => (x.1 : ℝ)) hta
    rw [congrFun haS t] at this
    simp only [ha, Real.coe_toNNReal _ hde0] at this
    nlinarith
  · rw [hpa, hU]
    simp only [spTy, Bool.false_eq_true, ite_false]
    have : D / 4 < D * (L + H) / 8 / L := by
      rw [lt_div_iff₀ hL]; nlinarith
    linarith
  · rw [hpa, hU]
    simp only [spTy, ite_true]
    have : D * (L + H) / 8 / H < D / 4 := by
      rw [div_lt_iff₀ hH]; nlinarith
    linarith

/-- **The hybrid intuitive criterion in Example 1.** A hybrid PBE fails it if there is an
action `a₁` with `w < H` that `L` (accepted) likes less than his equilibrium payoff `≥ L`
while `H` (accepted) likes it more; such an action is never sent (`J = {L}`). -/
theorem spence_failsICHybrid_of_dev {L H α : ℝ} (hL : 0 < L) (hLH : L < H)
    {σ : Bool → NNReal × ℝ → ℝ} {sS : NNReal × ℝ → Bool} {μ : NNReal × ℝ → Bool → ℝ}
    (h : (spence L H).IsSigHybridPBE (spPrior α) σ sS μ) {uS : Bool → ℝ}
    (hu : ∀ t a, 0 < σ t a → uS t = (spence L H).pay1 a (sS a) t) (hUL : ∀ t, L ≤ uS t)
    (a : NNReal × ℝ) (hw : a.2 < H) (hLd : (spence L H).pay1 a true false < uS false)
    (hHd : uS true < (spence L H).pay1 a true true) :
    (spence L H).FailsICHybrid uS σ := by
  obtain ⟨h0, -, -, hopt, -, -⟩ := h
  have hT : true ∈ (spence L H).BRon Set.univ a := spence_true_mem_BRon_H (Set.mem_univ _) hw.le
  -- `a` is sent by no type
  have hoff : ∀ t, σ t a = 0 := by
    intro t
    by_contra hne
    have hpos : 0 < σ t a := lt_of_le_of_ne (h0 t a) (Ne.symm hne)
    have hut := hu t a hpos
    cases hs : sS a
    · rw [hs] at hut
      linarith [spence_pay1_false_nonpos hL hLH a t, hUL t]
    · rw [hs] at hut
      cases t
      · linarith
      · linarith
  refine ⟨a, hoff, {false}, ⟨true, by simp⟩, fun t ht => ?_, fun b hb => ?_⟩
  · rw [Set.mem_singleton_iff] at ht
    subst ht
    refine ⟨fun b _ => ?_, true, hT, hLd⟩
    cases b
    · linarith [spence_pay1_false_nonpos hL hLH a false, hUL false]
    · exact hLd.le
  · rw [spence_BRon_H_eq hLH hw hb]
    exact ⟨true, by simp, hHd⟩

/-- **Claim** (Tirole, p. 450, and footnote 35): "the intuitive criterion also disposes of the
mixed-strategy (or hybrid or semi-separating) equilibria". In every hybrid PBE of Example 1
(`0 < α < 1`) in which some action `A = (e, w)` is sent with positive probability by both
types, the deviation `B = (e + δe, w + δw)` of `claim_11_6_q` is never sent, is equilibrium
dominated for `L` but not for `H`, and is accepted when believed to come from `H`; so the PBE
fails the (hybrid) intuitive criterion. -/
theorem footnote_11_35 {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (hα0 : 0 < α) (hα1 : α < 1)
    {σ : Bool → NNReal × ℝ → ℝ} {sS : NNReal × ℝ → Bool} {μ : NNReal × ℝ → Bool → ℝ}
    (h : (spence L H).IsSigHybridPBE (spPrior α) σ sS μ) {e : NNReal} {w : ℝ}
    (hLa : 0 < σ false (e, w)) (hHa : 0 < σ true (e, w)) {uS : Bool → ℝ}
    (hu : ∀ t a, 0 < σ t a → uS t = (spence L H).pay1 a (sS a) t) :
    (spence L H).FailsICHybrid uS σ := by
  have hH : 0 < H := hL.trans hLH
  obtain ⟨-, -, hBR, hopt, hbel, hbay⟩ := id h
  -- every type gets at least `L`
  have hUL : ∀ t, L ≤ uS t := by
    intro t
    obtain ⟨a, ha⟩ : ∃ a, 0 < σ t a := by
      cases t
      · exact ⟨_, hLa⟩
      · exact ⟨_, hHa⟩
    by_contra hlt
    rw [not_le] at hlt
    set u := uS t
    have hw : ((0 : NNReal), (u + L) / 2).2 < L := by simp only; linarith
    have hacc := (claim_11_6_k hLH (hbel _) _).2.1 hw _ (hBR _)
    have hdev := hopt t a ha ((0 : NNReal), (u + L) / 2)
    rw [hacc, spence_pay1_true, ← hu t a ha] at hdev
    simp only [NNReal.coe_zero, zero_div, sub_zero] at hdev
    linarith
  -- `A` is accepted
  have hacc : sS (e, w) = true := by
    by_contra hne
    rw [Bool.not_eq_true] at hne
    have := hu false _ hLa
    rw [hne] at this
    linarith [spence_pay1_false_nonpos hL hLH (e, w) false, hUL false]
  -- the posterior at `A` puts positive weight on `L`, so `w < H`
  obtain ⟨hs1, hlo, hhi⟩ := spence_mean_mem hLH (hbel (e, w))
  have hbF := hbay (e, w) false
  have hsum : ∑ t', spPrior α t' * σ t' (e, w) =
      α * σ false (e, w) + (1 - α) * σ true (e, w) := by
    simp [spPrior]
    ring
  rw [hsum] at hbF
  simp only [spPrior, Bool.false_eq_true, ite_false] at hbF
  have hμF : 0 < μ (e, w) false := by
    by_contra hle
    rw [not_lt] at hle
    have : 0 < α * σ false (e, w) := mul_pos hα0 hLa
    have : 0 ≤ α * σ false (e, w) + (1 - α) * σ true (e, w) := by
      have := mul_pos (sub_pos.2 hα1) hHa
      positivity
    nlinarith
  have hwE := ((claim_11_6_k_BR L H _ hs1 _ _).1 (hacc ▸ hBR (e, w))).1 rfl
  have hwH : w < H := by nlinarith
  -- the deviation `B`
  set D := H - w with hD
  have hD0 : 0 < D := by linarith
  have hde0 : 0 ≤ (e : ℝ) + D * (L + H) / 8 := by
    have := e.coe_nonneg
    positivity
  set a : NNReal × ℝ := (Real.toNNReal ((e : ℝ) + D * (L + H) / 8), w + D / 4) with ha
  have hpa : ∀ t, (spence L H).pay1 a true t =
      w - e / spTy L H t + (D / 4 - D * (L + H) / 8 / spTy L H t) := fun t => by
    rw [ha, spence_pay1_mk hde0, add_div]
    ring
  have hU : ∀ t, uS t = w - e / spTy L H t := fun t => by
    have : 0 < σ t (e, w) := by cases t <;> assumption
    rw [hu t _ this, hacc, spence_pay1_true]
  refine spence_failsICHybrid_of_dev hL hLH h hu hUL a (by simp only [ha]; linarith) ?_ ?_
  · rw [hpa, hU]
    simp only [spTy, Bool.false_eq_true, ite_false]
    have : D / 4 < D * (L + H) / 8 / L := by
      rw [lt_div_iff₀ hL]; nlinarith
    linarith
  · rw [hpa, hU]
    simp only [spTy, ite_true]
    have : D * (L + H) / 8 / H < D / 4 := by
      rw [div_lt_iff₀ hH]; nlinarith
    linarith

/-- In a separating PBE the high type's equilibrium payoff is at most `H − s/H`, with equality
only at `(s, H)`. -/
theorem spence_sep_eqPayH_le {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (hα0 : 0 < α)
    (hα1 : α < 1) {aS : Bool → NNReal × ℝ} {sS : NNReal × ℝ → Bool} {μ : NNReal × ℝ → Bool → ℝ}
    (h : (spence L H).IsSigPBE (spPrior α) aS sS μ) (hne : aS false ≠ aS true) :
    (spence L H).eqPay aS sS true ≤ H - spS L H / H ∧
      ((spence L H).eqPay aS sS true = H - spS L H / H →
        aS true = (Real.toNNReal (spS L H), H)) := by
  have hH : 0 < H := hL.trans hLH
  obtain ⟨hw, h1, h2⟩ := claim_11_6_m_IC hL hLH hα0 hα1 h hne
  rw [spence_pbe_eqPay hL hLH h]
  simp only [spTy, ite_true]
  have hmul : ∀ x : ℝ, x / H * H = x := fun x => div_mul_cancel₀ x hH.ne'
  refine ⟨?_, fun heq => ?_⟩
  · have : ((aS true).1 : ℝ) / H ≥ spS L H / H - (H - (aS true).2) := by
      rw [ge_iff_le, ← sub_nonneg]
      have e1 : ((aS true).1 : ℝ) / H - (spS L H / H - (H - (aS true).2)) =
          (((aS true).1 : ℝ) - spS L H + H * (H - (aS true).2)) / H := by
        field_simp
        ring
      rw [e1]
      apply div_nonneg _ hH.le
      unfold spS
      nlinarith
    linarith
  · have e2 : ((aS true).1 : ℝ) = spS L H - H * (H - (aS true).2) := by
      have := congrArg (· * H) heq
      simp only [sub_mul, hmul] at this
      linarith
    have hwH : (aS true).2 = H := by
      unfold spS at e2
      nlinarith
    rw [hwH, sub_self, mul_zero, sub_zero] at e2
    refine Prod.ext ?_ hwH
    rw [← NNReal.coe_inj, e2, Real.coe_toNNReal _ (spS_spR hL hLH).2.2.1.le]

/-- **Claim** (Tirole, p. 450): "in this game the intuitive criterion selects a unique
pure-strategy equilibrium" — the least-cost separating one. (i) The separating PBE in which `L`
chooses `(0, L)` and `H` chooses `(s, H)` satisfies the intuitive criterion; (ii) every PBE
satisfying it (`0 < α < 1`) has this sender strategy. -/
theorem claim_11_6_s {L H α : ℝ} (hL : 0 < L) (hLH : L < H) :
    ((spence L H).IsSigPBE (spPrior α) (spSep L H (Real.toNNReal (spS L H)))
        (spResp L H (spSepη H (Real.toNNReal (spS L H))))
        (fun a => spBelief (spSepη H (Real.toNNReal (spS L H)) a)) ∧
      ¬ (spence L H).FailsIC ((spence L H).eqPay (spSep L H (Real.toNNReal (spS L H)))
        (spResp L H (spSepη H (Real.toNNReal (spS L H))))) (spSep L H (Real.toNNReal (spS L H))))
      ∧ (0 < α → α < 1 → ∀ (aS : Bool → NNReal × ℝ) (sS : NNReal × ℝ → Bool)
        (μ : NNReal × ℝ → Bool → ℝ), (spence L H).IsSigPBE (spPrior α) aS sS μ →
          ¬ (spence L H).FailsIC ((spence L H).eqPay aS sS) aS →
            aS = spSep L H (Real.toNNReal (spS L H))) := by
  have hH : 0 < H := hL.trans hLH
  obtain ⟨hsL, hrH, hs0, hsr⟩ := spS_spR hL hLH
  set e := Real.toNNReal (spS L H) with he
  have hec : (e : ℝ) = spS L H := Real.coe_toNNReal _ hs0.le
  refine ⟨⟨spSep_isSigPBE hL hLH hec.ge (hec ▸ hsr.le), ?_⟩, ?_⟩
  · obtain ⟨hUL, hUH⟩ := spSep_payoffs hLH e
    set uS := (spence L H).eqPay (spSep L H e) (spResp L H (spSepη H e)) with huS
    have hu0 : uS false = L := hUL
    have hu1 : uS true = H - spS L H / H := by rw [← hec]; exact hUH
    have hsH : spS L H / H ≤ H - L := by
      rw [div_le_iff₀ hH]; unfold spS; nlinarith
    have hge : ∀ t, L ≤ uS t := fun t => by
      cases t
      · rw [hu0]
      · rw [hu1]; linarith
    rintro ⟨a, -, J, ⟨t0, ht0⟩, hJ, hck⟩
    by_cases hLJ : false ∈ J
    · have hHJ : true ∉ J := by
        cases t0
        · exact absurd hLJ ht0
        · exact ht0
      have hHc : true ∈ Jᶜ := hHJ
      by_cases hw : a.2 ≤ H
      · have hdom := (hJ false hLJ).1 true (spence_true_mem_BRon_H (Set.mem_univ _) hw)
        rw [hu0] at hdom
        obtain ⟨t, htJ, hlt⟩ := hck true (spence_true_mem_BRon_H hHc hw)
        cases t
        · exact htJ hLJ
        · rw [hu1] at hlt
          linarith [spence_BR_bound_H hL hLH hdom hw]
      · obtain ⟨t, -, hlt⟩ := hck false (spence_false_mem_BRon_H hHc (le_of_not_ge hw))
        linarith [spence_pay1_false_nonpos hL hLH a t, hge t]
    · have hLc : false ∈ Jᶜ := hLJ
      by_cases hw : a.2 ≤ L
      · obtain ⟨t, -, hlt⟩ := hck true (spence_true_mem_BRon_L hLc hw)
        rw [spence_pay1_true] at hlt
        have := div_nonneg a.1.coe_nonneg (spTy_pos hL hLH t).le
        linarith [hge t]
      · obtain ⟨t, -, hlt⟩ := hck false (spence_false_mem_BRon_L hLc (le_of_not_ge hw))
        linarith [spence_pay1_false_nonpos hL hLH a t, hge t]
  · intro hα0 hα1 aS sS μ h hIC
    by_cases hpool : aS false = aS true
    · exact absurd (claim_11_6_q hL hLH hα0 h hpool) hIC
    have hl := claim_11_6_l hL hLH hα0 hα1 h hpool
    obtain ⟨hle, heq⟩ := spence_sep_eqPayH_le hL hLH hα0 hα1 h hpool
    have hUL : (spence L H).eqPay aS sS false = L := by
      rw [spence_pbe_eqPay hL hLH h, hl]
      simp [spTy]
    by_cases hlt : (spence L H).eqPay aS sS true < H - spS L H / H
    · exfalso
      apply hIC
      set g := H - spS L H / H - (spence L H).eqPay aS sS true with hg
      have hg0 : 0 < g := by linarith
      set a : NNReal × ℝ := (e, H - g / 2) with ha
      have hpa : ∀ t, (spence L H).pay1 a true t = H - g / 2 - spS L H / spTy L H t :=
        fun t => by rw [ha, spence_pay1_true, hec]
      refine spence_failsIC_of_dev hL hLH h a (fun t hta => ?_) (by simp only [ha]; linarith)
        ?_ ?_
      · cases t
        · have := congrArg (fun x => (x.1 : ℝ)) hta
          rw [hl] at this
          simp only [NNReal.coe_zero, ha, hec] at this
          linarith
        · have h1 := congrArg (fun x => (spence L H).pay1 x true true) hta
          have h2 : (spence L H).eqPay aS sS true = (spence L H).pay1 (aS true) true true := by
            rw [spence_pbe_eqPay hL hLH h, spence_pay1_true]
          have h3 := hpa true
          simp only [spTy, ite_true] at h3
          linarith
      · rw [hpa, hUL]
        simp only [spTy, Bool.false_eq_true, ite_false]
        linarith
      · rw [hpa]
        simp only [spTy, ite_true]
        linarith
    · have hHt := heq (le_antisymm hle (not_lt.1 hlt))
      funext t
      cases t
      · rw [hl]; rfl
      · rw [hHt]; rfl

/-- **Footnote 31** (Tirole, p. 449): "one could also think of equilibria in which
`E(t₁ | a₁) > w(a₁)`; however, such equilibria actually do not satisfy the refinement
criteria". Pooling at `(0, L)` is a PBE with `E(t₁ | a₁) = M > L = w` (`0 < α < 1`), it fails the
intuitive criterion, and in every PBE satisfying the criterion each type is paid its
productivity. -/
theorem footnote_11_31 {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (hα0 : 0 < α) (hα1 : α < 1) :
    (∃ sS μ, (spence L H).IsSigPBE (spPrior α) (spPool 0 L) sS μ) ∧ L < spMean L H α ∧
      (∀ sS μ, (spence L H).IsSigPBE (spPrior α) (spPool 0 L) sS μ →
        (spence L H).FailsIC ((spence L H).eqPay (spPool 0 L) sS) (spPool 0 L)) ∧
      ∀ aS sS μ, (spence L H).IsSigPBE (spPrior α) aS sS μ →
        ¬ (spence L H).FailsIC ((spence L H).eqPay aS sS) aS →
          (aS false).2 = L ∧ (aS true).2 = H := by
  have hM : L < spMean L H α := by unfold spMean; nlinarith
  refine ⟨(claim_11_6_o_iff hL hLH hα0.le hα1.le 0 L).2 ⟨hM.le, by simp⟩, hM,
    fun sS μ h => claim_11_6_q hL hLH hα0 h rfl, fun aS sS μ h hIC => ?_⟩
  rw [(claim_11_6_s (α := α) hL hLH).2 hα0 hα1 aS sS μ h hIC]
  simp [spSep]

/-- **Footnote 34** (Tirole, p. 450): the selected equilibrium is discontinuous in the firm's
beliefs. When it is common knowledge that the worker is of type `H` (`α = 0`, the firm always
believes `H`) the worker invests nothing and obtains `H`: pooling at `(0, H)` is then a PBE, and
`(0, H)` is `H`'s unique best action. For every `0 < α < 1` the intuitive criterion selects
`e(H) = s = L(H − L) > 0`, which does not depend on `α` and so does not converge to `0` as
`α → 0`. -/
theorem footnote_11_34 {L H : ℝ} (hL : 0 < L) (hLH : L < H) :
    (spence L H).IsSigPBE (spPrior 0) (spPool 0 H) (spResp L H fun _ => 0)
        (fun _ => spBelief 0) ∧
      (∀ a : NNReal × ℝ, (spence L H).pay1 a (spResp L H (fun _ => 0) a) true ≤ H ∧
        ((spence L H).pay1 a (spResp L H (fun _ => 0) a) true = H → a = (0, H))) ∧
      0 < spS L H ∧
      ∀ α, 0 < α → α < 1 → ∀ (aS : Bool → NNReal × ℝ) (sS : NNReal × ℝ → Bool)
        (μ : NNReal × ℝ → Bool → ℝ), (spence L H).IsSigPBE (spPrior α) aS sS μ →
          ¬ (spence L H).FailsIC ((spence L H).eqPay aS sS) aS → ((aS true).1 : ℝ) = spS L H := by
  have hH : 0 < H := hL.trans hLH
  have hs0 := (spS_spR hL hLH).2.2.1
  have hbest : ∀ a : NNReal × ℝ, (spence L H).pay1 a (spResp L H (fun _ => 0) a) true ≤ H ∧
      ((spence L H).pay1 a (spResp L H (fun _ => 0) a) true = H → a = (0, H)) := by
    intro a
    rw [spResp_zero (η := fun _ => (0 : ℝ)) rfl]
    have hx := div_nonneg a.1.coe_nonneg hH.le
    by_cases hw : a.2 ≤ H
    · simp only [hw, decide_true, spence_pay1_true, spTy, ite_true]
      refine ⟨by linarith, fun heq => ?_⟩
      have h2 : a.2 = H := by linarith
      have h1 : (a.1 : ℝ) / H = 0 := by linarith
      rw [div_eq_zero_iff] at h1
      exact Prod.ext (NNReal.coe_eq_zero.1 (h1.resolve_right hH.ne')) h2
    · simp only [hw, decide_false, spence_pay1_false, spTy, ite_true]
      exact ⟨by linarith, fun heq => by linarith⟩
  refine ⟨spence_isSigPBE_of (fun _ => ⟨le_rfl, zero_le_one⟩) (fun t a => ?_)
    (spence_bayes_pool rfl), hbest, hs0, fun α hα0 hα1 aS sS μ h hIC => ?_⟩
  · have hon : (spence L H).pay1 (spPool 0 H t) (spResp L H (fun _ => 0) (spPool 0 H t)) t =
        H := by simp [spPool, spResp, spence]
    rw [hon]
    rw [spResp_zero (η := fun _ => (0 : ℝ)) rfl]
    have hx := div_nonneg a.1.coe_nonneg (spTy_pos hL hLH t).le
    by_cases hw : a.2 ≤ H
    · simp only [hw, decide_true, spence_pay1_true]
      linarith
    · simp only [hw, decide_false]
      linarith [spence_pay1_false_nonpos hL hLH a t]
  · rw [(claim_11_6_s (α := α) hL hLH).2 hα0 hα1 aS sS μ h hIC]
    simp [spSep, Real.coe_toNNReal _ hs0.le]

/-! ### Figure 11.13 -/

/-- **Claim** (Tirole, p. 449, Figure 11.13). Type `t₁`'s indifference curves in the `(e, w)`
plane are the lines `w = const + e/t₁`, of slope `1/t₁`: `L`'s are steeper than `H`'s. -/
theorem claim_11_6_j {L H : ℝ} (hL : 0 < L) (hLH : L < H) (a a' : NNReal × ℝ) (t : Bool) :
    ((spence L H).pay1 a' true t = (spence L H).pay1 a true t ↔
      a'.2 - a.2 = ((a'.1 : ℝ) - a.1) * (1 / spTy L H t)) ∧ 1 / H < 1 / L := by
  refine ⟨?_, one_div_lt_one_div_of_lt hL hLH⟩
  rw [spence_pay1_true, spence_pay1_true, mul_one_div, sub_div]
  constructor <;> intro h <;> linarith

/-- **Figure 11.13** (Tirole, p. 449). From the pooling point `A = (e, w)`, a point
`B = (e + δe, w + δw)` with `δe > 0` and `δe/H < δw < δe/L` lies above `H`'s indifference curve
and below `L`'s: `H` strictly prefers `B`, `L` strictly prefers `A` (both accepted). -/
theorem figure_11_13 {L H : ℝ} (e : NNReal) (w δe δw : ℝ)
    (hδe : 0 < δe) (h1 : δe / H < δw) (h2 : δw < δe / L) :
    (spence L H).pay1 (Real.toNNReal ((e : ℝ) + δe), w + δw) true false <
        (spence L H).pay1 (e, w) true false ∧
      (spence L H).pay1 (e, w) true true <
        (spence L H).pay1 (Real.toNNReal ((e : ℝ) + δe), w + δw) true true := by
  have h0 : 0 ≤ (e : ℝ) + δe := by have := e.coe_nonneg; linarith
  rw [spence_pay1_mk h0, spence_pay1_mk h0, spence_pay1_true, spence_pay1_true]
  simp only [spTy, Bool.false_eq_true, ite_false, ite_true, add_div]
  constructor <;> linarith

/-! ### Bridge to MWG's education signalling model (Section 13.C) -/

/-- Example 1 in MWG's parameterisation: `θ_L = L`, `θ_H = H`, `λ = p₁(H) = 1 − α`, no home
production (`r = 0`) and cost `c(e, θ) = e/θ`. (MWG's firms bid wages; Tirole's worker demands
a wage from a passive firm: the reduced-form outcomes coincide.) -/
noncomputable def spenceMWG (L H α : ℝ) : SigModel where
  θL := L
  θH := H
  lam := 1 - α
  r := 0
  c := fun e θ => e / θ

/-- `spenceMWG` satisfies MWG's assumptions (single crossing: `(e' − e)/H < (e' − e)/L`). -/
theorem spenceMWG_valid {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (hα0 : 0 < α) (hα1 : α < 1) :
    (spenceMWG L H α).Valid := by
  have hH : 0 < H := hL.trans hLH
  have hθ : ∀ b, 0 < (spenceMWG L H α).θ b := fun b => by
    cases b <;> simp [SigModel.θ, spenceMWG, hL, hH]
  refine ⟨hL, hLH, by simp [spenceMWG]; linarith, by simp [spenceMWG]; linarith, le_rfl, hH,
    fun θ => by simp [spenceMWG], fun b x _ y _ hxy => ?_, fun b => ?_, fun e e' _ hee' => ?_⟩
  · exact div_lt_div_of_pos_right hxy (hθ b)
  · exact (continuous_id.div_const _).continuousOn
  · simp only [spenceMWG]
    rw [← sub_div, ← sub_div]
    exact div_lt_div_of_pos_left (by linarith) hL hLH

/-- **Bridge** (Tirole, p. 449; MWG Section 13.C, `separating_interval`): in MWG's model the
separating outcomes `(0, e)` are exactly `e ∈ [s, r]`. -/
theorem claim_11_6_m_mwg {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (hα0 : 0 < α) (hα1 : α < 1)
    {e : ℝ} (he : 0 ≤ e) :
    (∃ μ, (spenceMWG L H α).IsPBERed (fun b => if b then e else 0) μ ∧
      SigModel.Separating fun b => if b then e else 0) ↔ spS L H ≤ e ∧ e ≤ spR L H := by
  have hH : 0 < H := hL.trans hLH
  obtain ⟨hsL, hrH, hs0, hsr⟩ := spS_spR hL hLH
  refine SigModel.separating_interval (spenceMWG_valid hL hLH hα0 hα1) rfl hs0.le
    (hs0.trans hsr).le he ?_ ?_
  · simp only [spenceMWG]; linarith
  · simp only [spenceMWG]; linarith

/-- **Bridge** (Tirole, p. 450; MWG Section 13.C, `pooling_interval`): in MWG's model pooling at
`e` is an equilibrium outcome iff `e ≤ v`. -/
theorem claim_11_6_o_mwg {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (hα0 : 0 < α) (hα1 : α < 1)
    {e : ℝ} (he : 0 ≤ e) :
    (∃ μ, (spenceMWG L H α).IsPBERed (fun _ => e) μ) ↔ e ≤ spV L H α := by
  obtain ⟨-, -, hv0, -⟩ := claim_11_6_o hL hLH hα0 hα1 0
  refine SigModel.pooling_interval (spenceMWG_valid hL hLH hα0 hα1) rfl hv0.le he ?_
  simp only [spenceMWG, spV, SigModel.Eθ, spMean]
  field_simp
  ring

/-- **Bridge** (Tirole, p. 450; MWG Section 13.C, `refined_separating`): in MWG's model,
reasonable beliefs (`μ(e) = 1` above `s`) leave only the separating outcome `e(H) = s`. -/
theorem claim_11_6_n_mwg {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (hα0 : 0 < α) (hα1 : α < 1)
    {eS : Bool → ℝ} {μ : ℝ → ℝ} (h : (spenceMWG L H α).IsPBERed eS μ)
    (hsep : SigModel.Separating eS) (hμ : ∀ x, spS L H < x → μ x = 1) : eS true = spS L H := by
  obtain ⟨hsL, -, hs0, -⟩ := spS_spR hL hLH
  refine SigModel.refined_separating (spenceMWG_valid hL hLH hα0 hα1) hs0.le ?_ h hsep hμ
  simp only [spenceMWG, max_eq_left hL.le]
  linarith

end TIO.GameTheoryManual

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Example 2: limit pricing as sequential Cournot signalling (Gal-Or)

Tirole, §11.6.2.2, Example 2 (pp. 450-452), equations (11.18)-(11.23) and footnotes 36-37.

* **Model** (`galOr`): `Π^i = [t₁ − (q₁ + q₂)]q_i`, `t₁ ∈ {L, H}`; full information
  (`claim_11_6_t`); firm 2's reaction `R₂(q₁) = (E − q₁)/2` (`claim_11_6_u`,
  `claim_11_6_u_mono`); monotonicity (`claim_11_6_v`, `claim_11_6_v_pbe`); Spence-Mirrlees
  (`footnote_11_36`).
* **Separating PBE**: `H` plays `H/2` (`claim_11_6_w`, `footnote_11_37`); (11.18)
  (`eq_11_18`); (11.19) iff `L > H/3` (`claim_11_6_x`, `eq_11_19`); `q₁(L) ≤ s < L/2`
  (`claim_11_6_y`, `galS`, `galS_factor`); (11.20) (`eq_11_20`, `eq_11_20_max`); `q₁(L) ∈ [r, s]`
  (`claim_11_6_z`, `galR`) and conversely (`claim_11_6_aa`); elimination of weakly dominated
  strategies selects `s` with best responses (`claim_11_6_bb`) but has no bite read literally
  (`galOr_not_weakDom`, `claim_11_6_bb_literal`, `claim_11_6_bb_printed_false`).
* **Pooling PBE**: (11.21)-(11.22) (`eq_11_21_22`, `galOr_pool_payoff`), interval structure
  (`claim_11_6_cc`), the numerical interval for `H = 4`, `L = 3`, `α = 0.8`
  (`claim_11_6_cc_example`); (11.23) (`eq_11_23`, `galQ'`) and the intuitive criterion
  eliminates every pooling PBE (`claim_11_6_dd`, `galOr_failsIC_of_dev`).

Departures: quantities are real numbers with Tirole's formulas on all of `ℝ` (so
`max_x` is over `ℝ`); the necessity of (11.20)-(11.21) uses `H ≤ 2L` (the maximiser `L − H/2` is
then a nonnegative output, as in the numerical example); the elimination result needs
Definition 1 read with best responses.
-/

namespace TIO.GameTheoryManual

open MWG.AdverseSelection

/-! ### The model and full information -/

/-- **Example 2** (Tirole, §11.6.2.2, pp. 450-451; Gal-Or 1987). Firm 1 (who knows the demand
intercept `t₁ ∈ {L, H}`) chooses `a₁ = q₁`; firm 2 observes `q₁` and chooses `a₂ = q₂`;
`Π^i = [t₁ − (q₁ + q₂)]q_i`. Quantities are real numbers (the payoff formulas are used on all of
`ℝ`, as Tirole's `max_x`). -/
def galOr (L H : ℝ) : TSigGame Bool ℝ ℝ where
  pay1 q₁ q₂ t := (spTy L H t - (q₁ + q₂)) * q₁
  pay2 q₁ q₂ t := (spTy L H t - (q₁ + q₂)) * q₂

/-- Firm 2's reaction `R₂(q₁) = (E − q₁)/2` to the belief `η(q₁) = p̃₁(L | q₁)`, where
`E = ηL + (1 − η)H`. -/
noncomputable def galResp (L H : ℝ) (η : ℝ → ℝ) (q : ℝ) : ℝ :=
  (η q * L + (1 - η q) * H - q) / 2

/-- Firm 2's expected profit is `q₂(E − q₁ − q₂)`. -/
theorem galOr_expPay2 (L H : ℝ) (μ : Bool → ℝ) (hμ : μ false + μ true = 1) (q b : ℝ) :
    (galOr L H).expPay2 μ q b = (μ false * L + μ true * H - q - b) * b := by
  simp only [TSigGame.expPay2, galOr, Fintype.sum_bool, spTy, ite_true, Bool.false_eq_true,
    ite_false]
  linear_combination (-(q + b) * b) * hμ

/-- **Claim** (Tirole, p. 451). Firm 2 maximises `q₂({η(q₁)L + [1 − η(q₁)]H} − q₁ − q₂)`; its
unique optimal reaction is `R₂(q₁) = {η(q₁)L + [1 − η(q₁)]H − q₁}/2`, which grows with firm 2's
belief that demand is high (`1 − η`). -/
theorem claim_11_6_u (L H : ℝ) (μ : Bool → ℝ) (hμ : μ false + μ true = 1) (q b : ℝ) :
    b ∈ (galOr L H).BR μ q ↔ b = (μ false * L + μ true * H - q) / 2 := by
  simp only [TSigGame.BR, Set.mem_ofPred_eq, galOr_expPay2 L H μ hμ]
  set E := μ false * L + μ true * H
  constructor
  · intro h
    have := h ((E - q) / 2)
    nlinarith [sq_nonneg (b - (E - q) / 2)]
  · rintro rfl c
    nlinarith [sq_nonneg (c - (E - q) / 2)]

/-- **Claim** (Tirole, p. 451), monotonicity of the reaction: `R₂` decreases in `η`, i.e. it
increases with the belief `1 − η` that demand is high. -/
theorem claim_11_6_u_mono {L H : ℝ} (hLH : L < H) (q η η' : ℝ) (h : η < η') :
    galResp L H (fun _ => η') q < galResp L H (fun _ => η) q := by
  unfold galResp
  nlinarith

/-- **Claim** (Tirole, p. 451; full information). With `t₁` common knowledge, firm 2's unique
best reaction is `R₂(q₁) = (t₁ − q₁)/2`; firm 1's profit `[t₁ − q₁ − R₂(q₁)]q₁` is uniquely
maximised at `q₁ = t₁/2`; then `q₂ = t₁/4`, `Π¹ = t₁²/8`, `Π² = t₁²/16`. -/
theorem claim_11_6_t (t q₁ : ℝ) :
    (∀ q₂, (∀ x, (t - (q₁ + x)) * x ≤ (t - (q₁ + q₂)) * q₂) ↔ q₂ = (t - q₁) / 2) ∧
      (∀ x, (t - x - (t - x) / 2) * x ≤ (t - t / 2 - (t - t / 2) / 2) * (t / 2)) ∧
      (∀ x, (t - x - (t - x) / 2) * x = (t - t / 2 - (t - t / 2) / 2) * (t / 2) → x = t / 2) ∧
      (t - t / 2) / 2 = t / 4 ∧ (t - t / 2 - (t - t / 2) / 2) * (t / 2) = t ^ 2 / 8 ∧
      (t - (t / 2 + t / 4)) * (t / 4) = t ^ 2 / 16 := by
  refine ⟨fun q₂ => ?_, fun x => ?_, fun x hx => ?_, by ring, by ring, by ring⟩
  · constructor
    · intro h
      have := h ((t - q₁) / 2)
      nlinarith [sq_nonneg (q₂ - (t - q₁) / 2)]
    · rintro rfl x
      nlinarith [sq_nonneg (x - (t - q₁) / 2)]
  · nlinarith [sq_nonneg (x - t / 2)]
  · nlinarith [sq_nonneg (x - t / 2)]

/-! ### Perfect Bayesian equilibria -/

/-- Type `t₁`'s profit when firm 2 expects the intercept `E` and reacts `(E − q₁)/2`:
`q₁(2t₁ − E − q₁)/2`. -/
theorem galOr_pay_E (L H E q : ℝ) (t : Bool) :
    (galOr L H).pay1 q ((E - q) / 2) t = q * (2 * spTy L H t - E - q) / 2 := by
  simp only [galOr]
  ring

/-- A reaction in `BR(T₁, q₁)` is `(E − q₁)/2` for some `E ∈ [L, H]`. -/
theorem galOr_BRon_univ {L H : ℝ} (hLH : L < H) {K : Set Bool} {q b : ℝ}
    (hb : b ∈ (galOr L H).BRon K q) : ∃ E, L ≤ E ∧ E ≤ H ∧ b = (E - q) / 2 := by
  obtain ⟨μ, hμ, hbr⟩ := hb
  have hμ' : SignalingGame.IsBeliefOn Set.univ μ := ⟨hμ.1, hμ.2.1, fun _ _ => trivial⟩
  obtain ⟨h1, hL, hH⟩ := spence_mean_mem hLH hμ'
  exact ⟨_, hL, hH, (claim_11_6_u L H μ h1 q b).1 hbr⟩

/-- With beliefs concentrated on `L` (`I = T₁ − {H}`) firm 2 reacts `(L − q₁)/2`. -/
theorem galOr_BRon_L {L H : ℝ} {q b : ℝ} (hb : b ∈ (galOr L H).BRon {true}ᶜ q) :
    b = (L - q) / 2 := by
  obtain ⟨μ, hμ, hbr⟩ := hb
  have h0 : μ true = 0 :=
    le_antisymm (not_lt.1 fun hp => hμ.2.2 true hp rfl) (hμ.1 true)
  have h1 : μ false = 1 := by have := hμ.2.1; rw [Fintype.sum_bool] at this; linarith
  rw [(claim_11_6_u L H μ (by rw [h0, h1]; norm_num) q b).1 hbr, h0, h1]
  ring

/-- With beliefs concentrated on type `t₁ ∈ I`, `(t₁ − q₁)/2 ∈ BR(I, q₁)`. -/
theorem galOr_mem_BRon {L H : ℝ} {K : Set Bool} {t : Bool} (ht : t ∈ K) (q : ℝ) :
    (spTy L H t - q) / 2 ∈ (galOr L H).BRon K q := by
  refine ⟨_, spence_pointBelief K t ht, (claim_11_6_u L H _ (by cases t <;> simp) q _).2 ?_⟩
  cases t <;> simp [spTy]

/-- **Construction of a PBE** of Example 2 from beliefs `η(q₁) ∈ [0, 1]`, firm 2 reacting
`R₂(q₁) = {η(q₁)L + [1 − η(q₁)]H − q₁}/2`. -/
theorem galOr_isSigPBE_of {L H α : ℝ} {aS : Bool → ℝ} {η : ℝ → ℝ}
    (hη : ∀ q, 0 ≤ η q ∧ η q ≤ 1)
    (hP2 : ∀ t q, (galOr L H).pay1 q (galResp L H η q) t ≤
      (galOr L H).pay1 (aS t) (galResp L H η (aS t)) t)
    (hB : ∀ q, sigBayesAt (spPrior α) aS q (spBelief (η q))) :
    (galOr L H).IsSigPBE (spPrior α) aS (galResp L H η) (fun q => spBelief (η q)) := by
  refine ⟨fun q => ?_, hP2, fun q => spBelief_isBelief (hη q).1 (hη q).2, hB⟩
  rw [claim_11_6_u L H _ (by simp [spBelief]) q]
  simp [galResp, spBelief]

/-- Under the response `galResp`, type `t₁`'s profit is `q₁(2t₁ − E − q₁)/2`. -/
theorem galOr_pay_resp (L H : ℝ) (η : ℝ → ℝ) (q : ℝ) (t : Bool) :
    (galOr L H).pay1 q (galResp L H η q) t =
      q * (2 * spTy L H t - (η q * L + (1 - η q) * H) - q) / 2 := by
  rw [galResp, galOr_pay_E]

/-- In a PBE firm 2 reacts `(E − q₁)/2` to every `q₁`, `E` the posterior mean. -/
theorem galOr_pbe_resp {L H α : ℝ} {aS : Bool → ℝ} {sS : ℝ → ℝ} {μ : ℝ → Bool → ℝ}
    (hLH : L < H) (h : (galOr L H).IsSigPBE (spPrior α) aS sS μ) (q : ℝ) :
    sS q = (μ q false * L + μ q true * H - q) / 2 ∧ L ≤ μ q false * L + μ q true * H ∧
      μ q false * L + μ q true * H ≤ H := by
  obtain ⟨h1, hL, hH⟩ := spence_mean_mem hLH (h.2.2.1 q)
  exact ⟨(claim_11_6_u L H _ h1 q _).1 (h.1 q), hL, hH⟩

/-- In a PBE, deviating to `x ≥ 0` gives type `t₁` at least `x(2t₁ − H − x)/2` (the most
pessimistic belief). -/
theorem galOr_pbe_dev {L H α : ℝ} {aS : Bool → ℝ} {sS : ℝ → ℝ} {μ : ℝ → Bool → ℝ}
    (hLH : L < H) (h : (galOr L H).IsSigPBE (spPrior α) aS sS μ) {x : ℝ} (hx : 0 ≤ x)
    (t : Bool) : x * (2 * spTy L H t - H - x) / 2 ≤ (galOr L H).eqPay aS sS t := by
  obtain ⟨hr, -, hH⟩ := galOr_pbe_resp hLH h x
  have := h.2.1 t x
  rw [hr, galOr_pay_E] at this
  refine le_trans ?_ this
  have : x * H ≥ x * (μ x false * L + μ x true * H) := mul_le_mul_of_nonneg_left hH hx
  nlinarith

/-- In a separating PBE (`0 < α < 1`) firm 2 learns the type: the equilibrium profits are
`q(L)(L − q(L))/2` and `q(H)(H − q(H))/2`. -/
theorem galOr_sep_eqPay {L H α : ℝ} {aS : Bool → ℝ} {sS : ℝ → ℝ} {μ : ℝ → Bool → ℝ}
    (hLH : L < H) (hα0 : 0 < α) (hα1 : α < 1)
    (h : (galOr L H).IsSigPBE (spPrior α) aS sS μ) (hne : aS false ≠ aS true) :
    sS (aS false) = (L - aS false) / 2 ∧ sS (aS true) = (H - aS true) / 2 ∧
      (galOr L H).eqPay aS sS false = aS false * (L - aS false) / 2 ∧
      (galOr L H).eqPay aS sS true = aS true * (H - aS true) / 2 := by
  obtain ⟨b1, b2, b3, b4⟩ := spence_pbe_sep_beliefs hα0 hα1 h hne
  have rL := (galOr_pbe_resp hLH h (aS false)).1
  have rH := (galOr_pbe_resp hLH h (aS true)).1
  rw [b1, b2] at rL
  rw [b3, b4] at rH
  have rL' : sS (aS false) = (L - aS false) / 2 := by rw [rL]; ring
  have rH' : sS (aS true) = (H - aS true) / 2 := by rw [rH]; ring
  refine ⟨rL', rH', ?_, ?_⟩
  · rw [TSigGame.eqPay, rL', galOr_pay_E]; simp only [spTy, Bool.false_eq_true, ite_false]; ring
  · rw [TSigGame.eqPay, rH', galOr_pay_E]; simp only [spTy, ite_true]; ring

/-- **Claim** (Tirole, p. 451), the monotonicity property: if `q₁` and `q₁'` are optimal for `L`
and `H` against firm 2's reaction `R₂`, adding the two incentive constraints gives
`(q₁' − q₁)(H − L) ≥ 0`, so `q₁' ≥ q₁`. -/
theorem claim_11_6_v {L H : ℝ} (hLH : L < H) (R₂ : ℝ → ℝ) {q q' : ℝ}
    (hL : q' * (L - q' - R₂ q') ≤ q * (L - q - R₂ q))
    (hH : q * (H - q - R₂ q) ≤ q' * (H - q' - R₂ q')) : q ≤ q' := by
  have : 0 ≤ (q' - q) * (H - L) := by nlinarith
  nlinarith [(mul_nonneg_iff_of_pos_right (sub_pos.2 hLH)).1 this]

/-- **Claim** (Tirole, p. 451), in every PBE: `a₁*(L) ≤ a₁*(H)`. -/
theorem claim_11_6_v_pbe {L H α : ℝ} {aS : Bool → ℝ} {sS : ℝ → ℝ} {μ : ℝ → Bool → ℝ}
    (hLH : L < H) (h : (galOr L H).IsSigPBE (spPrior α) aS sS μ) : aS false ≤ aS true := by
  refine claim_11_6_v hLH sS ?_ ?_
  · have := h.2.1 false (aS true)
    simp only [galOr, spTy, Bool.false_eq_true, ite_false] at this
    linarith
  · have := h.2.1 true (aS false)
    simp only [galOr, spTy, ite_true] at this
    linarith

/-- **Footnote 36** (Tirole, p. 451). The Spence-Mirrlees condition
`∂/∂t₁(∂Π¹/∂q₁) > 0`: here `∂Π¹/∂q₁ = t₁ − 2q₁ − q₂`, whose derivative in `t₁` is `1`; in
difference form, `Π¹(q₁', q₂', H) − Π¹(q₁, q₂, H) − [Π¹(q₁', q₂', L) − Π¹(q₁, q₂, L)] =
(q₁' − q₁)(H − L)`. -/
theorem footnote_11_36 (L H t q₁ q₂ q₁' q₂' : ℝ) :
    HasDerivAt (fun q => (t - (q + q₂)) * q) (t - 2 * q₁ - q₂) q₁ ∧
      HasDerivAt (fun s => s - 2 * q₁ - q₂) 1 t ∧
      (galOr L H).pay1 q₁' q₂' true - (galOr L H).pay1 q₁ q₂ true -
          ((galOr L H).pay1 q₁' q₂' false - (galOr L H).pay1 q₁ q₂ false) =
        (q₁' - q₁) * (H - L) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun q => t - (q + q₂)) (-1) q₁ := by
      simpa using ((hasDerivAt_id q₁).add_const q₂).const_sub t
    exact (h1.mul (hasDerivAt_id' q₁)).congr_deriv (by ring)
  · simpa using ((hasDerivAt_id t).sub_const (2 * q₁)).sub_const q₂
  · simp only [galOr, spTy, ite_true, Bool.false_eq_true, ite_false]
    ring

/-- **Footnote 37** (Tirole, p. 451). If type `H` played `q₁` its profit (being recognised) would
be `q₁(H − q₁ − (H − q₁)/2) ≤ (H/2)(H − H/2 − (H − H/2)/2) ≤ (H/2)(H − H/2 − (t̃₁ − H/2)/2)`
whenever the posterior mean `t̃₁` after `H/2` does not exceed `H`. -/
theorem footnote_11_37 (H q₁ Et : ℝ) (hEt : Et ≤ H) (hH : 0 ≤ H) :
    q₁ * (H - q₁ - (H - q₁) / 2) ≤ H / 2 * (H - H / 2 - (H - H / 2) / 2) ∧
      H / 2 * (H - H / 2 - (H - H / 2) / 2) ≤ H / 2 * (H - H / 2 - (Et - H / 2) / 2) :=
  ⟨by nlinarith [sq_nonneg (q₁ - H / 2)], by nlinarith⟩

/-- **Claim** (Tirole, p. 451; footnote 37). In a separating PBE (`0 < α < 1`, `H > 0`) type `H`
plays its full-information quantity `H/2` (and so type `L` does not). -/
theorem claim_11_6_w {L H α : ℝ} {aS : Bool → ℝ} {sS : ℝ → ℝ} {μ : ℝ → Bool → ℝ}
    (hL : 0 < L) (hLH : L < H) (hα0 : 0 < α) (hα1 : α < 1)
    (h : (galOr L H).IsSigPBE (spPrior α) aS sS μ) (hne : aS false ≠ aS true) :
    aS true = H / 2 ∧ aS false ≠ H / 2 := by
  have hH : 0 < H := hL.trans hLH
  obtain ⟨-, -, -, hU⟩ := galOr_sep_eqPay hLH hα0 hα1 h hne
  have hdev := galOr_pbe_dev hLH h (x := H / 2) (by linarith) true
  rw [hU] at hdev
  simp only [spTy, ite_true] at hdev
  have : aS true = H / 2 := by nlinarith [sq_nonneg (aS true - H / 2)]
  exact ⟨this, fun h' => hne (h'.trans this.symm)⟩

/-- **(11.18)** (Tirole, p. 451). In a separating PBE type `H` does not want to play type `L`'s
quantity: `H²/8 ≥ q₁(H − q₁ − (L − q₁)/2)`. -/
theorem eq_11_18 {L H α : ℝ} {aS : Bool → ℝ} {sS : ℝ → ℝ} {μ : ℝ → Bool → ℝ}
    (hL : 0 < L) (hLH : L < H) (hα0 : 0 < α) (hα1 : α < 1)
    (h : (galOr L H).IsSigPBE (spPrior α) aS sS μ) (hne : aS false ≠ aS true) :
    aS false * (H - aS false - (L - aS false) / 2) ≤ H ^ 2 / 8 := by
  obtain ⟨rL, -, -, hU⟩ := galOr_sep_eqPay hLH hα0 hα1 h hne
  obtain ⟨hw, -⟩ := claim_11_6_w hL hLH hα0 hα1 h hne
  have := h.2.1 true (aS false)
  rw [rL] at this
  change _ ≤ (galOr L H).eqPay aS sS true at this
  rw [hU, hw] at this
  simp only [galOr, spTy, ite_true] at this
  nlinarith

/-- **(11.19)** and **Claim** (Tirole, pp. 451-452): "(11.19) is satisfied if `L` is sufficiently
close to `H`". Precisely, `H²/8 < (L/2)(H − 3L/4)` iff `L > H/3`, since the difference is
`(3L − H)(H − L)/8`. -/
theorem claim_11_6_x {L H : ℝ} (hLH : L < H) :
    H ^ 2 / 8 < L / 2 * (H - 3 * L / 4) ↔ H / 3 < L := by
  have : L / 2 * (H - 3 * L / 4) - H ^ 2 / 8 = (3 * L - H) * (H - L) / 8 := by ring
  constructor
  · intro h
    by_contra hn
    push Not at hn
    nlinarith
  · intro h
    nlinarith

/-- **(11.19)** (Tirole, p. 451) holds for `H = 4`, `L = 3`: `2 < 21/8`. -/
theorem eq_11_19 : (4 : ℝ) ^ 2 / 8 < 3 / 2 * (4 - 3 * 3 / 4) := by norm_num

/-- **Definition** (Tirole, p. 452). The roots `s ≤ s'` of (11.18) with equality,
`q(H − q − (L − q)/2) = H²/8`: `s = [(2H − L) − √((H − L)(3H − L))]/2`. -/
noncomputable def galS (L H : ℝ) : ℝ := (2 * H - L - Real.sqrt ((H - L) * (3 * H - L))) / 2

/-- The larger root `s'` of (11.18). -/
noncomputable def galS' (L H : ℝ) : ℝ := (2 * H - L + Real.sqrt ((H - L) * (3 * H - L))) / 2

/-- **(11.18)** factorised: `H²/8 − q(H − q − (L − q)/2) = (q − s)(q − s')/2`. -/
theorem galS_factor {L H : ℝ} (hL : 0 < L) (hLH : L < H) (q : ℝ) :
    H ^ 2 / 8 - q * (H - q - (L - q) / 2) = (q - galS L H) * (q - galS' L H) / 2 := by
  have hD : 0 ≤ (H - L) * (3 * H - L) := mul_nonneg (by linarith) (by linarith)
  have hs := Real.sq_sqrt hD
  unfold galS galS'
  linear_combination (1 / 8) * hs

/-- Properties of `s`: `0 < s`, `s ≤ s'`, `H/2 < s'` and `s + s' = 2H − L`. -/
theorem galS_props {L H : ℝ} (hL : 0 < L) (hLH : L < H) :
    0 < galS L H ∧ galS L H ≤ galS' L H ∧ H / 2 < galS' L H ∧
      galS L H + galS' L H = 2 * H - L := by
  have hD : 0 ≤ (H - L) * (3 * H - L) := mul_nonneg (by linarith) (by linarith)
  have hs := Real.sq_sqrt hD
  have h0 := Real.sqrt_nonneg ((H - L) * (3 * H - L))
  unfold galS galS'
  refine ⟨?_, by linarith, by linarith, by ring⟩
  have : Real.sqrt ((H - L) * (3 * H - L)) < 2 * H - L := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  linarith

/-- **Claim** (Tirole, p. 452). Under (11.19), monotonicity and (11.18) imply that type `L`'s
separating output does not exceed `s`, the smallest root of (11.18), and `s < L/2`; for
`H = 4`, `L = 3`, `s = 1`. -/
theorem claim_11_6_y {L H : ℝ} (hL : 0 < L) (hLH : L < H)
    (h19 : H ^ 2 / 8 < L / 2 * (H - 3 * L / 4)) :
    galS L H < L / 2 ∧ (∀ α (aS : Bool → ℝ) (sS : ℝ → ℝ) (μ : ℝ → Bool → ℝ), 0 < α → α < 1 →
      (galOr L H).IsSigPBE (spPrior α) aS sS μ → aS false ≠ aS true → aS false ≤ galS L H) ∧
      galS 3 4 = 1 := by
  obtain ⟨-, hss', hs'H, -⟩ := galS_props hL hLH
  have hf := galS_factor hL hLH (L / 2)
  refine ⟨?_, fun α aS sS μ hα0 hα1 h hne => ?_, ?_⟩
  · have hneg : (L / 2 - galS L H) * (L / 2 - galS' L H) < 0 := by nlinarith
    by_contra hge
    push Not at hge
    nlinarith
  · have h18 := eq_11_18 hL hLH hα0 hα1 h hne
    have hmono := claim_11_6_v_pbe hLH h
    rw [(claim_11_6_w hL hLH hα0 hα1 h hne).1] at hmono
    have hf' := galS_factor hL hLH (aS false)
    have hnn : 0 ≤ (aS false - galS L H) * (aS false - galS' L H) := by linarith
    by_contra hgt
    push Not at hgt
    nlinarith
  · unfold galS
    rw [show ((4 : ℝ) - 3) * (3 * 4 - 3) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num

/-- **(11.20)**, right-hand side (Tirole, p. 452): `max_x x(L − x − (H − x)/2) = (2L − H)²/8`,
attained at `x = L − H/2`. -/
theorem eq_11_20_max (L H x : ℝ) :
    x * (L - x - (H - x) / 2) ≤ (2 * L - H) ^ 2 / 8 ∧
      (L - H / 2) * (L - (L - H / 2) - (H - (L - H / 2)) / 2) = (2 * L - H) ^ 2 / 8 :=
  ⟨by nlinarith [sq_nonneg (x - (L - H / 2))], by ring⟩

/-- **(11.20)** (Tirole, p. 452), a necessary condition: in a separating PBE (`0 < α < 1`,
`H ≤ 2L`) type `L` does not want to deviate to `x = L − H/2` even under the most pessimistic
belief: `q₁(L − q₁ − (L − q₁)/2) ≥ max_x x(L − x − (H − x)/2) = (2L − H)²/8`. -/
theorem eq_11_20 {L H α : ℝ} {aS : Bool → ℝ} {sS : ℝ → ℝ} {μ : ℝ → Bool → ℝ}
    (hLH : L < H) (hα0 : 0 < α) (hα1 : α < 1) (h2L : H ≤ 2 * L)
    (h : (galOr L H).IsSigPBE (spPrior α) aS sS μ) (hne : aS false ≠ aS true) :
    (2 * L - H) ^ 2 / 8 ≤ aS false * (L - aS false - (L - aS false) / 2) := by
  obtain ⟨-, -, hU, -⟩ := galOr_sep_eqPay hLH hα0 hα1 h hne
  have := galOr_pbe_dev hLH h (x := L - H / 2) (by linarith) false
  rw [hU] at this
  simp only [spTy, Bool.false_eq_true, ite_false] at this
  nlinarith

/-- **Definition** (Tirole, p. 452). The roots `r ≤ r'` of (11.20) with equality,
`q(L − q)/2 = (2L − H)²/8`: `r = [L − √((H − L)(3L − H))]/2` (real when `3L ≥ H`). -/
noncomputable def galR (L H : ℝ) : ℝ := (L - Real.sqrt ((H - L) * (3 * L - H))) / 2

/-- The larger root `r'` of (11.20). -/
noncomputable def galR' (L H : ℝ) : ℝ := (L + Real.sqrt ((H - L) * (3 * L - H))) / 2

/-- **(11.20)** factorised (`H ≤ 3L`): `q(L − q)/2 − (2L − H)²/8 = −(q − r)(q − r')/2`; and
`0 ≤ r ≤ L/2 ≤ r'`. -/
theorem galR_factor {L H : ℝ} (hLH : L < H) (h3 : H ≤ 3 * L) (q : ℝ) :
    q * (L - q - (L - q) / 2) - (2 * L - H) ^ 2 / 8 = -((q - galR L H) * (q - galR' L H)) / 2 ∧
      0 ≤ galR L H ∧ galR L H ≤ L / 2 ∧ L / 2 ≤ galR' L H := by
  have hD : 0 ≤ (H - L) * (3 * L - H) := mul_nonneg (by linarith) (by linarith)
  have hs := Real.sq_sqrt hD
  have h0 := Real.sqrt_nonneg ((H - L) * (3 * L - H))
  unfold galR galR'
  refine ⟨by linear_combination (-1 / 8) * hs, ?_, by linarith, by linarith⟩
  have : Real.sqrt ((H - L) * (3 * L - H)) ≤ L := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith [sq_nonneg (2 * L - H)]
  linarith

/-- **Claim** (Tirole, p. 452): "(11.20) and our previous analysis imply that `q₁` must belong to
some interval `[r, s]`"; for `H = 4`, `L = 3`, `r = (3 − √5)/2 ∈ (0, 1)`. (Assumptions:
(11.19), i.e. `L > H/3`, and `H ≤ 2L`, which make `r` real and (11.20)'s maximiser
nonnegative.) -/
theorem claim_11_6_z {L H : ℝ} (hL : 0 < L) (hLH : L < H) (h19 : H / 3 < L) (h2L : H ≤ 2 * L) :
    (∀ α (aS : Bool → ℝ) (sS : ℝ → ℝ) (μ : ℝ → Bool → ℝ), 0 < α → α < 1 →
      (galOr L H).IsSigPBE (spPrior α) aS sS μ → aS false ≠ aS true →
        galR L H ≤ aS false ∧ aS false ≤ galS L H) ∧
      galR 3 4 = (3 - Real.sqrt 5) / 2 ∧ 0 < galR 3 4 ∧ galR 3 4 < 1 := by
  refine ⟨fun α aS sS μ hα0 hα1 h hne => ⟨?_, (claim_11_6_y hL hLH
    ((claim_11_6_x hLH).2 h19)).2.1 α aS sS μ hα0 hα1 h hne⟩, ?_, ?_, ?_⟩
  · have h20 := eq_11_20 hLH hα0 hα1 h2L h hne
    obtain ⟨hf, -, hrL, hLr'⟩ := galR_factor hLH (by linarith) (aS false)
    by_contra hlt
    push Not at hlt
    have : 0 < (aS false - galR L H) * (aS false - galR' L H) := by nlinarith
    linarith
  · unfold galR; norm_num
  · have : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    unfold galR
    norm_num
    linarith
  · have : 1 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    unfold galR
    norm_num
    linarith

/-- The separating profile of Example 2: `L` plays `q`, `H` plays `H/2`. -/
noncomputable def galSep (H q : ℝ) (t : Bool) : ℝ := if t then H / 2 else q

/-- The separating beliefs (Tirole, p. 452): low demand after `q`, high demand after every
other quantity. -/
noncomputable def galSepη (q : ℝ) (x : ℝ) : ℝ := if x = q then 1 else 0

/-- **Claim** (Tirole, p. 452): "conversely, any `q₁` in `[r, s]` is type `L`'s output of a
separating PBE", with beliefs "demand is high" after `q₁' ∉ {q₁, H/2}`: a continuum of
separating PBE. -/
theorem claim_11_6_aa {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (h19 : H / 3 < L)
    {q : ℝ} (hr : galR L H ≤ q) (hs : q ≤ galS L H) :
    (galOr L H).IsSigPBE (spPrior α) (galSep H q) (galResp L H (galSepη q))
      (fun x => spBelief (galSepη q x)) := by
  have hH : 0 < H := hL.trans hLH
  have hsL := (claim_11_6_y hL hLH ((claim_11_6_x hLH).2 h19)).1
  obtain ⟨-, hss', hs'H, -⟩ := galS_props hL hLH
  obtain ⟨hfr, -, hrL, hLr'⟩ := galR_factor hLH (by linarith) q
  have hqH : q ≠ H / 2 := by intro h; linarith
  have hne : galSep H q false ≠ galSep H q true := by simpa [galSep] using hqH
  have hη1 : galSepη q (galSep H q false) = 1 := by simp [galSepη, galSep]
  have hη0 : galSepη q (galSep H q true) = 0 := by simp [galSepη, galSep, Ne.symm hqH]
  refine galOr_isSigPBE_of (fun x => ⟨by unfold galSepη; split_ifs <;> norm_num,
    by unfold galSepη; split_ifs <;> norm_num⟩) (fun t x => ?_) (spence_bayes_sep hne hη1 hη0)
  rw [galOr_pay_resp, galOr_pay_resp]
  have hfs := galS_factor hL hLH q
  by_cases hx : x = q
  · subst hx
    cases t
    · exact le_rfl
    · simp only [galSepη, galSep, ite_true, Ne.symm hqH, ite_false, spTy]
      nlinarith
  · have hηx : galSepη q x = 0 := by simp [galSepη, hx]
    rw [hηx]
    cases t
    · simp only [galSepη, galSep, ite_true, Bool.false_eq_true, ite_false, spTy]
      nlinarith [sq_nonneg (x - (L - H / 2))]
    · have hηH : galSepη q (H / 2) = 0 := by simp [galSepη, Ne.symm hqH]
      simp only [galSep, ite_true, spTy, hηH]
      nlinarith [sq_nonneg (x - H / 2)]

/-! ### Elimination of weakly dominated strategies in Example 2 -/

/-- **Definition 1 with best responses** in Example 2: a quantity `0 ≤ x < s` is weakly
dominated for `H` by `H/2` (it gives `H` less than `H²/8` whatever firm 2 believes, while `H/2`
gives at least `H²/8`). -/
theorem galOr_domBR_H_of {L H : ℝ} (hL : 0 < L) (hLH : L < H) {x : ℝ} (hx0 : 0 ≤ x)
    (hxs : x < galS L H) : (galOr L H).WeakDomBR x true := by
  have hH : 0 < H := hL.trans hLH
  obtain ⟨-, hss', -, -⟩ := galS_props hL hLH
  have hf := galS_factor hL hLH x
  have hlow : ∀ b ∈ (galOr L H).BRon Set.univ x, (galOr L H).pay1 x b true < H ^ 2 / 8 := by
    intro b hb
    obtain ⟨E, hE1, -, rfl⟩ := galOr_BRon_univ hLH hb
    rw [galOr_pay_E]
    simp only [spTy, ite_true]
    have : x * E ≥ x * L := mul_le_mul_of_nonneg_left hE1 hx0
    nlinarith
  have hhigh : ∀ b' ∈ (galOr L H).BRon Set.univ (H / 2),
      H ^ 2 / 8 ≤ (galOr L H).pay1 (H / 2) b' true := by
    intro b' hb'
    obtain ⟨E, -, hE2, rfl⟩ := galOr_BRon_univ hLH hb'
    rw [galOr_pay_E]
    simp only [spTy, ite_true]
    nlinarith
  have hb := galOr_mem_BRon (L := L) (H := H) (Set.mem_univ false) x
  have hb' := galOr_mem_BRon (L := L) (H := H) (Set.mem_univ true) (H / 2)
  exact ⟨H / 2, fun b hb₁ b' hb₁' => (hlow b hb₁).le.trans (hhigh b' hb₁'), _, hb, _, hb',
    (hlow _ hb).trans_le (hhigh _ hb')⟩

/-- **Definition 1 with best responses** in Example 2: a quantity strictly between the roots
`r < x < r'` of (11.20) is not weakly dominated for `L` (believed to be `L` it gives more than
`(2L − H)²/8`, which bounds `L`'s profit from any action believed to be `H`). -/
theorem galOr_not_domBR_L {L H : ℝ} (hLH : L < H) (h3 : H ≤ 3 * L) {x : ℝ}
    (hr : galR L H < x) (hr' : x < galR' L H) : ¬ (galOr L H).WeakDomBR x false := by
  rintro ⟨x', h1, -⟩
  have hle := h1 _ (galOr_mem_BRon (L := L) (H := H) (Set.mem_univ false) x) _
    (galOr_mem_BRon (L := L) (H := H) (Set.mem_univ true) x')
  rw [galOr_pay_E, galOr_pay_E] at hle
  simp only [spTy, Bool.false_eq_true, ite_false, ite_true] at hle
  obtain ⟨hf, -⟩ := galR_factor hLH h3 x
  have hmax := (eq_11_20_max L H x').1
  have : 0 < -((x - galR L H) * (x - galR' L H)) := by nlinarith
  nlinarith

/-- If `x` is weakly dominated for `H` (with best responses), then `H`'s profit from `x` when
believed to be `L` is at most `H²/8`. -/
theorem galOr_domBR_H_bound {L H : ℝ} {x : ℝ}
    (h : (galOr L H).WeakDomBR x true) : x * (2 * H - L - x) / 2 ≤ H ^ 2 / 8 := by
  obtain ⟨x', h1, -⟩ := h
  have hle := h1 _ (galOr_mem_BRon (L := L) (H := H) (Set.mem_univ false) x) _
    (galOr_mem_BRon (L := L) (H := H) (Set.mem_univ true) x')
  rw [galOr_pay_E, galOr_pay_E] at hle
  simp only [spTy, Bool.false_eq_true, ite_false, ite_true] at hle
  nlinarith [sq_nonneg (x' - H / 2)]

/-- `L`'s full-information profit `x(L − x)/2` is at most `s(L − s)/2` when `x ≤ s` or
`x ≥ s'` (since `s ≤ L/2` and `s + s' ≥ L`). -/
theorem galOr_L_le_s {L H : ℝ} (hL : 0 < L) (hLH : L < H) (hsL : galS L H < L / 2) {x : ℝ}
    (hx : x ≤ galS L H ∨ galS' L H ≤ x) :
    x * (L - x) / 2 ≤ galS L H * (L - galS L H) / 2 := by
  obtain ⟨-, -, -, hsum⟩ := galS_props hL hLH
  rcases hx with hx | hx
  · nlinarith
  · nlinarith

open Classical in
/-- The beliefs supporting the least-cost separating PBE of Example 2 against elimination of
weakly dominated strategies: `L` after `s`, `H` after `H/2`, `L` after an off-path quantity
dominated for `H` but not for `L`, and `H` otherwise. -/
noncomputable def galSurvη (L H : ℝ) (x : ℝ) : ℝ :=
  if x = galS L H then 1 else if x = H / 2 then 0 else
    if (galOr L H).WeakDomBR x true ∧ ¬ (galOr L H).WeakDomBR x false then 1 else 0

/-- **Claim** (Tirole, p. 452), with Definition 1 read with best responses: "the elimination of
weakly dominated strategies leaves us with a unique separating equilibrium: the least-cost
separating one at `s`" — among the separating outcomes `q₁ ∈ [r, s]`, exactly `q₁ = s` survives
(`q₁ < s` is dominated by `H/2` for type `H`, so firm 2 believes demand is low after `q₁` slightly
below `s`, and `L` gains by producing it). Assumptions: (11.19) (`L > H/3`) and
`0 < α < 1`. -/
theorem claim_11_6_bb {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (h19 : H / 3 < L)
    (hα0 : 0 < α) (hα1 : α < 1) {q : ℝ} (hr : galR L H ≤ q)
    (hs : q ≤ galS L H) :
    (galOr L H).SurvivesDom (galOr L H).WeakDomBR (spPrior α) (galSep H q) ↔ q = galS L H := by
  have hH : 0 < H := hL.trans hLH
  have hsL := (claim_11_6_y hL hLH ((claim_11_6_x hLH).2 h19)).1
  obtain ⟨hs0, hss', hs'H, hsum⟩ := galS_props hL hLH
  obtain ⟨-, hr0, hrL, hLr'⟩ := galR_factor hLH (by linarith) q
  have hqH : q ≠ H / 2 := by intro h; linarith
  have hne : galSep H q false ≠ galSep H q true := by simpa [galSep] using hqH
  constructor
  · rintro ⟨sS, μ, h, hR⟩
    by_contra hqs
    have hlt : q < galS L H := lt_of_le_of_ne hs hqs
    set x := (q + galS L H) / 2 with hx
    have hxq : q < x := by rw [hx]; linarith
    have hxs : x < galS L H := by rw [hx]; linarith
    have hoff : ∀ t, galSep H q t ≠ x := fun t => by
      cases t
      · simp only [galSep, Bool.false_eq_true, ite_false]; exact hxq.ne
      · simp only [galSep, ite_true]; intro h'; linarith
    have hμ := hR x hoff ⟨false, galOr_not_domBR_L hLH (by linarith) (by linarith)
      (by linarith)⟩ true (galOr_domBR_H_of hL hLH (by linarith) hxs)
    obtain ⟨hresp, -, -⟩ := galOr_pbe_resp hLH h x
    have h1 : μ x false = 1 := by
      have := (h.2.2.1 x).2.1
      rw [Fintype.sum_bool, hμ] at this
      linarith
    rw [h1, hμ] at hresp
    obtain ⟨-, -, hUL, -⟩ := galOr_sep_eqPay hLH hα0 hα1 h hne
    have hdev := h.2.1 false x
    change _ ≤ (galOr L H).eqPay (galSep H q) sS false at hdev
    rw [hUL, hresp, show (1 * L + 0 * H - x) / 2 = (L - x) / 2 by ring, galOr_pay_E] at hdev
    simp only [galSep, spTy, Bool.false_eq_true, ite_false] at hdev
    nlinarith
  · rintro rfl
    classical
    have hηs : galSurvη L H (galS L H) = 1 := by simp [galSurvη]
    have hηH : galSurvη L H (H / 2) = 0 := by simp [galSurvη, Ne.symm hqH]
    have hη01 : ∀ x, 0 ≤ galSurvη L H x ∧ galSurvη L H x ≤ 1 := fun x => by
      unfold galSurvη; split_ifs <;> norm_num
    have hη0or1 : ∀ x, galSurvη L H x = 0 ∨ galSurvη L H x = 1 := fun x => by
      unfold galSurvη; split_ifs <;> simp
    obtain ⟨hfr, -, -, -⟩ := galR_factor hLH (by linarith) (galS L H)
    have hUL' : (2 * L - H) ^ 2 / 8 ≤ galS L H * (L - galS L H) / 2 := by
      have : 0 ≤ -((galS L H - galR L H) * (galS L H - galR' L H)) := by nlinarith
      nlinarith
    have hfs := galS_factor hL hLH (galS L H)
    have hpbe : (galOr L H).IsSigPBE (spPrior α) (galSep H (galS L H)) (galResp L H (galSurvη L H))
        (fun x => spBelief (galSurvη L H x)) := by
      refine galOr_isSigPBE_of hη01 (fun t x => ?_) (spence_bayes_sep hne
        (by simpa [galSep] using hηs) (by simpa [galSep] using hηH))
      rw [galOr_pay_resp, galOr_pay_resp]
      have hon : ∀ t', galSurvη L H (galSep H (galS L H) t') = if t' then 0 else 1 := fun t' => by
        cases t' <;> simp [galSep, hηs, hηH]
      rw [hon]
      by_cases hxs : x = galS L H
      · subst hxs
        rw [hηs]
        cases t
        · exact le_of_eq (by simp [galSep])
        · simp only [galSep, ite_true, spTy]
          nlinarith
      by_cases hxH : x = H / 2
      · subst hxH
        rw [hηH]
        cases t
        · simp only [galSep, Bool.false_eq_true, ite_false, spTy]
          nlinarith [(eq_11_20_max L H (H / 2)).1]
        · simp [galSep]
      rcases hη0or1 x with h0 | h1
      · rw [h0]
        cases t
        · simp only [galSep, Bool.false_eq_true, ite_false, spTy]
          nlinarith [(eq_11_20_max L H x).1]
        · simp only [galSep, ite_true, spTy]
          nlinarith [sq_nonneg (x - H / 2)]
      · rw [h1]
        have hD : (galOr L H).WeakDomBR x true ∧ ¬ (galOr L H).WeakDomBR x false := by
          by_contra hn
          simp [galSurvη, hxs, hxH, hn] at h1
        have hb := galOr_domBR_H_bound hD.1
        cases t
        · simp only [galSep, Bool.false_eq_true, ite_false, spTy]
          have hfx := galS_factor hL hLH x
          have hor : x ≤ galS L H ∨ galS' L H ≤ x := by
            by_contra hn
            push Not at hn
            nlinarith
          have := galOr_L_le_s hL hLH hsL hor
          nlinarith
        · simp only [galSep, ite_true, spTy]
          nlinarith
    refine ⟨_, _, hpbe, fun x hoff hnd t hDt => ?_⟩
    have hxs : x ≠ galS L H := fun h' => hoff false (by simp [galSep, h'])
    have hxH : x ≠ H / 2 := fun h' => hoff true (by simp [galSep, h'])
    by_cases hD : (galOr L H).WeakDomBR x true ∧ ¬ (galOr L H).WeakDomBR x false
    · have h1 : galSurvη L H x = 1 := by simp [galSurvη, hxs, hxH, hD]
      cases t
      · exact absurd hDt hD.2
      · simp [spBelief, h1]
    · have h0 : galSurvη L H x = 0 := by simp [galSurvη, hxs, hxH, hD]
      cases t
      · simp [spBelief, h0]
      · obtain ⟨t', ht'⟩ := hnd
        cases t'
        · exact absurd ⟨hDt, ht'⟩ hD
        · exact absurd hDt ht'

/-- **Definition 1 read literally** (all `q₂, q₂' ∈ ℝ`) has no bite in Example 2: no quantity is
weakly dominated, because firm 2's quantity can make any `q₁ ≠ 0` arbitrarily profitable or
unprofitable. -/
theorem galOr_not_weakDom (L H q : ℝ) (t : Bool) : ¬ (galOr L H).WeakDom q t := by
  rintro ⟨q', h1, b, b', h2⟩
  simp only [galOr] at h1 h2
  by_cases hq : q = 0
  · subst hq
    by_cases hq' : q' = 0
    · subst hq'
      simp at h2
    · have := h1 0 (spTy L H t - q' + 1 / q')
      field_simp at this
      nlinarith [this]
  · set P := (spTy L H t - (q' + 0)) * q'
    have := h1 (spTy L H t - q - (P + 1) / q) 0
    rw [show spTy L H t - (q + (spTy L H t - q - (P + 1) / q)) = (P + 1) / q by ring,
      div_mul_cancel₀ _ hq] at this
    linarith

/-- **Claim** (Tirole, p. 452), Definition 1 read literally: every separating outcome
`q₁ ∈ [r, s]` survives (`galOr_not_weakDom`). -/
theorem claim_11_6_bb_literal {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (h19 : H / 3 < L)
    {q : ℝ} (hr : galR L H ≤ q) (hs : q ≤ galS L H) :
    (galOr L H).SurvivesDom (galOr L H).WeakDom (spPrior α) (galSep H q) :=
  ⟨_, _, claim_11_6_aa hL hLH h19 hr hs, fun x _ _ t hD => absurd hD (galOr_not_weakDom L H x t)⟩

/-- **Correction** (Tirole, p. 452): read literally, Definition 1 does not select the least-cost
separating equilibrium of Example 2: for `H = 4`, `L = 3` both `q₁ = r` and `q₁ = s = 1` survive,
and `r < s`. -/
theorem claim_11_6_bb_printed_false (α : ℝ) :
    galR 3 4 < galS 3 4 ∧
      (galOr 3 4).SurvivesDom (galOr 3 4).WeakDom (spPrior α) (galSep 4 (galR 3 4)) ∧
      (galOr 3 4).SurvivesDom (galOr 3 4).WeakDom (spPrior α) (galSep 4 (galS 3 4)) := by
  obtain ⟨-, -, -, hr1⟩ := claim_11_6_z (L := 3) (H := 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hs1 := (claim_11_6_y (L := 3) (H := 4) (by norm_num) (by norm_num) (by norm_num)).2.2
  have hrs : galR 3 4 < galS 3 4 := by rw [hs1]; exact hr1
  exact ⟨hrs, claim_11_6_bb_literal (by norm_num) (by norm_num) (by norm_num) le_rfl hrs.le,
    claim_11_6_bb_literal (by norm_num) (by norm_num) (by norm_num) hrs.le le_rfl⟩

/-! ### Pooling equilibria of Example 2 -/

/-- The pooling profile: both types produce `q`. -/
def galPool (q : ℝ) (_t : Bool) : ℝ := q

/-- The pooling beliefs (Tirole, p. 452): the prior after `q`, high demand after any `q₁' ≠ q`. -/
noncomputable def galPoolη (α q : ℝ) (x : ℝ) : ℝ := if x = q then α else 0

/-- **Claim** (Tirole, p. 452). Under pooling firm 2's posterior mean is `M = αL + (1 − α)H`,
and type `t₁`'s profit is `q₁(t₁ − q₁ − (M − q₁)/2) = q₁(t₁ − M/2 − q₁/2)`. -/
theorem galOr_pool_payoff (L H α q : ℝ) (t : Bool) :
    (galOr L H).pay1 q (galResp L H (galPoolη α q) q) t =
      q * (spTy L H t - q - (spMean L H α - q) / 2) ∧
      q * (spTy L H t - q - (spMean L H α - q) / 2) =
        q * (spTy L H t - spMean L H α / 2 - q / 2) := by
  refine ⟨?_, by ring⟩
  rw [galOr_pay_resp]
  simp only [galPoolη, ite_true, spMean]
  ring

/-- **(11.21)-(11.22)** (Tirole, p. 452): "`q₁` will indeed be a pooling equilibrium output if
and only if" `q₁(L − M/2 − q₁/2) ≥ max_x x(L − x − (H − x)/2) = (2L − H)²/8` and
`q₁(H − M/2 − q₁/2) ≥ max_x x(H − x − (H − x)/2) = H²/8` (with `H ≤ 2L`, so that the maximiser
`L − H/2` is a nonnegative output). -/
theorem eq_11_21_22 {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (h2L : H ≤ 2 * L) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (q : ℝ) :
    (∃ sS μ, (galOr L H).IsSigPBE (spPrior α) (galPool q) sS μ) ↔
      (2 * L - H) ^ 2 / 8 ≤ q * (L - spMean L H α / 2 - q / 2) ∧
        H ^ 2 / 8 ≤ q * (H - spMean L H α / 2 - q / 2) := by
  have hH : 0 < H := hL.trans hLH
  constructor
  · rintro ⟨sS, μ, h⟩
    have h' : (galOr L H).IsSigPBE (spPrior α) (fun _ => q) sS μ := h
    obtain ⟨hb1, hb2⟩ := spence_pbe_pool_beliefs h'
    have hr := (galOr_pbe_resp hLH h q).1
    rw [hb1, hb2] at hr
    have hU : ∀ t, (galOr L H).eqPay (galPool q) sS t =
        q * (spTy L H t - spMean L H α / 2 - q / 2) := fun t => by
      simp only [TSigGame.eqPay, galPool]
      rw [hr, galOr_pay_E]
      unfold spMean
      ring
    have dL := galOr_pbe_dev hLH h (x := L - H / 2) (by linarith) false
    have dH := galOr_pbe_dev hLH h (x := H / 2) (by linarith) true
    rw [hU] at dL dH
    simp only [spTy, Bool.false_eq_true, ite_false, ite_true] at dL dH
    constructor <;> nlinarith
  · rintro ⟨h21, h22⟩
    have hη01 : ∀ x, 0 ≤ galPoolη α q x ∧ galPoolη α q x ≤ 1 := fun x => by
      unfold galPoolη; split_ifs <;> constructor <;> linarith
    refine ⟨_, _, galOr_isSigPBE_of (η := galPoolη α q) hη01 (fun t x => ?_)
      (spence_bayes_pool (by simp [galPoolη]))⟩
    change _ ≤ (galOr L H).pay1 q (galResp L H (galPoolη α q) q) t
    rw [(galOr_pool_payoff L H α q t).1, (galOr_pool_payoff L H α q t).2]
    by_cases hx : x = q
    · subst hx
      rw [(galOr_pool_payoff L H α x t).1, (galOr_pool_payoff L H α x t).2]
    · have hη : galPoolη α q x = 0 := by simp [galPoolη, hx]
      rw [galOr_pay_resp, hη]
      cases t
      · simp only [spTy, Bool.false_eq_true, ite_false] at h21 ⊢
        nlinarith [sq_nonneg (x - (L - H / 2))]
      · simp only [spTy, ite_true] at h22 ⊢
        nlinarith [sq_nonneg (x - H / 2)]

/-- **Claim** (Tirole, p. 452): "(11.22) defines an interval of allowable `q₁` that includes
`H/2`" (when `M ≤ H`), and "(11.21) also defines an interval located to the right of `r`"
(for `H/3 < L`, `H ≤ 2L`, `M ≥ L`, (11.21) implies (11.20), so `r ≤ q₁`). -/
theorem claim_11_6_cc {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (h2L : H ≤ 2 * L) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) :
    Set.OrdConnected {q : ℝ | H ^ 2 / 8 ≤ q * (H - spMean L H α / 2 - q / 2)} ∧
      H ^ 2 / 8 ≤ H / 2 * (H - spMean L H α / 2 - H / 2 / 2) ∧
      Set.OrdConnected {q : ℝ | (2 * L - H) ^ 2 / 8 ≤ q * (L - spMean L H α / 2 - q / 2)} ∧
      ∀ q, (2 * L - H) ^ 2 / 8 ≤ q * (L - spMean L H α / 2 - q / 2) → galR L H ≤ q := by
  have hH : 0 < H := hL.trans hLH
  have hM1 : L ≤ spMean L H α := by unfold spMean; nlinarith
  have hM2 : spMean L H α ≤ H := by unfold spMean; nlinarith
  have conn : ∀ c d : ℝ, Set.OrdConnected {q : ℝ | d ≤ q * (c - q / 2)} := fun c d =>
    ⟨fun x hx y hy z hz => by
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      obtain ⟨hxz, hzy⟩ := hz
      rcases eq_or_lt_of_le (hxz.trans hzy) with hxy | hxy
      · have h1 : z = x := le_antisymm (hxy ▸ hzy) hxz
        rw [h1]; exact hx
      · have key : (y - x) * (z * (c - z / 2) - d) = (y - z) * (x * (c - x / 2) - d) +
            (z - x) * (y * (c - y / 2) - d) + (y - x) * (z - x) * (y - z) / 2 := by ring
        have h2 : 0 ≤ (y - x) * (z * (c - z / 2) - d) := by
          rw [key]
          have := mul_nonneg (mul_nonneg (sub_nonneg.2 hxy.le) (sub_nonneg.2 hxz))
            (sub_nonneg.2 hzy)
          nlinarith [mul_nonneg (sub_nonneg.2 hzy) (sub_nonneg.2 hx),
            mul_nonneg (sub_nonneg.2 hxz) (sub_nonneg.2 hy)]
        have := (mul_nonneg_iff_of_pos_left (sub_pos.2 hxy)).1 h2
        linarith⟩
  refine ⟨?_, by nlinarith, ?_, fun q hq => ?_⟩
  · convert conn (H - spMean L H α / 2) (H ^ 2 / 8) using 3
  · convert conn (L - spMean L H α / 2) ((2 * L - H) ^ 2 / 8) using 3
  · have hq0 : 0 ≤ q := by
      by_contra hneg
      push Not at hneg
      have : 0 < L - spMean L H α / 2 - q / 2 := by linarith
      nlinarith [sq_nonneg (2 * L - H)]
    obtain ⟨hf, -, hrL, hLr'⟩ := galR_factor hLH (by linarith) q
    have h20 : (2 * L - H) ^ 2 / 8 ≤ q * (L - q - (L - q) / 2) := by nlinarith
    by_contra hlt
    push Not at hlt
    have : 0 < (q - galR L H) * (q - galR' L H) := by nlinarith
    linarith

/-- **Claim** (Tirole, p. 452), numerical case `H = 4`, `L = 3`, `α = 0.8` (`M = 3.2`): the
pooling outputs form the interval `[2.4 − √1.76, 1.4 + √0.96] ≈ [1.07, 2.38]`, which contains
`H/2 = 2`. -/
theorem claim_11_6_cc_example :
    {q : ℝ | ∃ sS μ, (galOr 3 4).IsSigPBE (spPrior (4 / 5)) (galPool q) sS μ} =
      Set.Icc (12 / 5 - Real.sqrt (44 / 25)) (7 / 5 + Real.sqrt (24 / 25)) ∧
      (2 : ℝ) ∈ Set.Icc (12 / 5 - Real.sqrt (44 / 25)) (7 / 5 + Real.sqrt (24 / 25)) := by
  have hM : spMean (3 : ℝ) 4 (4 / 5) = 16 / 5 := by norm_num [spMean]
  have sqiff : ∀ c d q : ℝ, 0 ≤ d → ((q - c) ^ 2 ≤ d ↔ c - Real.sqrt d ≤ q ∧
      q ≤ c + Real.sqrt d) := by
    intro c d q hd
    constructor
    · intro h
      have := abs_le.1 (Real.abs_le_sqrt h)
      constructor <;> linarith [this.1, this.2]
    · rintro ⟨h1, h2⟩
      have habs : |q - c| ≤ Real.sqrt d := abs_le.2 ⟨by linarith, by linarith⟩
      have := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rwa [sq_abs, Real.sq_sqrt hd] at this
  set a := Real.sqrt (24 / 25) with ha
  set b := Real.sqrt (44 / 25) with hb
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hab : a ≤ b := Real.sqrt_le_sqrt (by norm_num)
  have ha35 : 3 / 5 ≤ a := by rw [ha, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hba : b ≤ 1 + a := by
    rw [hb, Real.sqrt_le_left (by linarith)]
    nlinarith
  have hb25 : 2 / 5 ≤ b := by rw [hb, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  refine ⟨Set.ext fun q => ?_, ⟨by linarith, by linarith⟩⟩
  rw [Set.mem_ofPred_eq, eq_11_21_22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num), hM, Set.mem_Icc]
  have e1 : (2 * 3 - 4 : ℝ) ^ 2 / 8 ≤ q * (3 - 16 / 5 / 2 - q / 2) ↔ (q - 7 / 5) ^ 2 ≤ 24 / 25 := by
    constructor <;> intro h <;> nlinarith
  have e2 : (4 : ℝ) ^ 2 / 8 ≤ q * (4 - 16 / 5 / 2 - q / 2) ↔ (q - 12 / 5) ^ 2 ≤ 44 / 25 := by
    constructor <;> intro h <;> nlinarith
  rw [e1, e2, sqiff _ _ _ (by norm_num), sqiff _ _ _ (by norm_num)]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨h3, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨by linarith, h2⟩, h1, by linarith⟩

/-! ### The intuitive criterion in Example 2: (11.23) -/

/-- **The intuitive criterion in Example 2.** A PBE fails the (corrected) intuitive criterion if
some off-path `y ≥ 0` gives `H` less than its equilibrium profit even when believed to be `L`,
while `L`, believed to be `L`, gains: take `J = {H}`. -/
theorem galOr_failsIC_of_dev {L H : ℝ} {aS : Bool → ℝ} {sS : ℝ → ℝ}
    (hLH : L < H) (y : ℝ) (hoff : ∀ t, aS t ≠ y) (hy0 : 0 ≤ y)
    (hHd : y * (2 * H - L - y) / 2 < (galOr L H).eqPay aS sS true)
    (hLd : (galOr L H).eqPay aS sS false < y * (L - y) / 2) :
    (galOr L H).FailsIC ((galOr L H).eqPay aS sS) aS := by
  have hlow : ∀ b ∈ (galOr L H).BRon Set.univ y,
      (galOr L H).pay1 y b true < (galOr L H).eqPay aS sS true := by
    intro b hb
    obtain ⟨E, hE1, -, rfl⟩ := galOr_BRon_univ hLH hb
    rw [galOr_pay_E]
    simp only [spTy, ite_true]
    have : y * E ≥ y * L := mul_le_mul_of_nonneg_left hE1 hy0
    nlinarith
  refine ⟨y, hoff, {true}, ⟨false, by simp⟩, fun t ht => ?_, fun b hb => ?_⟩
  · rw [Set.mem_singleton_iff] at ht
    subst ht
    have hb := galOr_mem_BRon (L := L) (H := H) (Set.mem_univ false) y
    exact ⟨fun b hb' => (hlow b hb').le, _, hb, hlow _ hb⟩
  · rw [galOr_BRon_L hb]
    refine ⟨false, by simp, ?_⟩
    rw [galOr_pay_E]
    simp only [spTy, Bool.false_eq_true, ite_false]
    linarith

/-- The smallest root `q₁'` of (11.23): `q₁'(H − q₁' − (L − q₁')/2) = u`, i.e.
`q₁' = [(2H − L) − √((2H − L)² − 8u)]/2`. -/
noncomputable def galQ' (L H u : ℝ) : ℝ := (2 * H - L - Real.sqrt ((2 * H - L) ^ 2 - 8 * u)) / 2

/-- In a pooling PBE of Example 2 the pooled output is positive, firm 2 reacts `(M − q)/2`, and
the profits are `q(2t₁ − M − q)/2`. -/
theorem galOr_pool_facts {L H α : ℝ} {q : ℝ} {sS : ℝ → ℝ} {μ : ℝ → Bool → ℝ}
    (hL : 0 < L) (hLH : L < H) (hα0 : 0 ≤ α)
    (h : (galOr L H).IsSigPBE (spPrior α) (galPool q) sS μ) :
    0 < q ∧ ∀ t, (galOr L H).eqPay (galPool q) sS t =
      q * (2 * spTy L H t - spMean L H α - q) / 2 := by
  have hH : 0 < H := hL.trans hLH
  have h' : (galOr L H).IsSigPBE (spPrior α) (fun _ => q) sS μ := h
  obtain ⟨hb1, hb2⟩ := spence_pbe_pool_beliefs h'
  have hr := (galOr_pbe_resp hLH h q).1
  rw [hb1, hb2] at hr
  have hU : ∀ t, (galOr L H).eqPay (galPool q) sS t =
      q * (2 * spTy L H t - spMean L H α - q) / 2 := fun t => by
    simp only [TSigGame.eqPay, galPool]
    rw [hr, galOr_pay_E]
    unfold spMean
    ring
  refine ⟨?_, hU⟩
  have dH := galOr_pbe_dev hLH h (x := H / 2) (by linarith) true
  rw [hU] at dH
  simp only [spTy, ite_true] at dH
  have hM2 : spMean L H α ≤ H := by unfold spMean; nlinarith
  by_contra hq
  push Not at hq
  have : 0 ≤ 2 * H - spMean L H α - q := by linarith
  nlinarith [mul_nonneg (neg_nonneg.2 hq) this, sq_nonneg H]

/-- **(11.23)** (Tirole, p. 452). For a pooling output `q₁` (`0 < α < 1`), the smallest root
`q₁' = galQ'` of `q₁'(H − q₁' − (L − q₁')/2) = q₁(H − q₁ − (M − q₁)/2)` exists and satisfies
`0 < q₁' < q₁` (the left side is `0` at `0` and exceeds the right side at `q₁` because `M > L`). -/
theorem eq_11_23 {L H α : ℝ} {q : ℝ} {sS : ℝ → ℝ} {μ : ℝ → Bool → ℝ}
    (hL : 0 < L) (hLH : L < H) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (h : (galOr L H).IsSigPBE (spPrior α) (galPool q) sS μ) :
    let u := q * (H - q - (spMean L H α - q) / 2)
    galQ' L H u * (H - galQ' L H u - (L - galQ' L H u) / 2) = u ∧ 0 < galQ' L H u ∧
      galQ' L H u < q ∧ galQ' L H u < (2 * H - L) / 2 ∧
      ∀ x, x * (H - x - (L - x) / 2) = u → galQ' L H u ≤ x := by
  intro u
  have hu' : u = q * (H - q - (spMean L H α - q) / 2) := rfl
  clear_value u
  have hH : 0 < H := hL.trans hLH
  obtain ⟨hq0, hU⟩ := galOr_pool_facts hL hLH hα0 h
  have hML : L < spMean L H α := by unfold spMean; nlinarith
  have hu : u = q * (2 * H - spMean L H α - q) / 2 := by rw [hu']; ring
  have hupos : 0 < u := by
    have := hU true
    have dH := galOr_pbe_dev hLH h (x := H / 2) (by linarith) true
    rw [this] at dH
    simp only [spTy, ite_true] at dH this
    rw [hu]
    nlinarith
  have hψq : u < q * (2 * H - L - q) / 2 := by rw [hu]; nlinarith
  have hΔ : 0 < (2 * H - L) ^ 2 - 8 * u := by nlinarith [sq_nonneg (q - (2 * H - L) / 2)]
  have hs := Real.sq_sqrt hΔ.le
  have hs0 := Real.sqrt_pos.2 hΔ
  have hsl : Real.sqrt ((2 * H - L) ^ 2 - 8 * u) < 2 * H - L := by
    rw [Real.sqrt_lt' (by linarith)]
    linarith
  have hroot : galQ' L H u * (H - galQ' L H u - (L - galQ' L H u) / 2) = u := by
    unfold galQ'
    linear_combination (-1 / 8) * hs
  have hfac : ∀ x, x * (H - x - (L - x) / 2) - u = -((x - galQ' L H u) *
      (x - (2 * H - L + Real.sqrt ((2 * H - L) ^ 2 - 8 * u)) / 2)) / 2 := fun x => by
    unfold galQ'
    linear_combination (-1 / 8) * hs
  have hpos : 0 < galQ' L H u := by unfold galQ'; linarith
  have hvert : galQ' L H u < (2 * H - L) / 2 := by unfold galQ'; linarith
  refine ⟨hroot, hpos, ?_, hvert, fun x hx => ?_⟩
  · by_contra hge
    push Not at hge
    have h1 : 0 ≤ galQ' L H u - q := by linarith
    have h2 : 0 < 2 * H - L - galQ' L H u - q := by linarith
    have h3 := mul_nonneg h1 h2.le
    have e1 : galQ' L H u * (2 * H - L - galQ' L H u) / 2 - q * (2 * H - L - q) / 2 =
        (galQ' L H u - q) * (2 * H - L - galQ' L H u - q) / 2 := by ring
    have e2 : galQ' L H u * (2 * H - L - galQ' L H u) / 2 =
        galQ' L H u * (H - galQ' L H u - (L - galQ' L H u) / 2) := by ring
    linarith
  · have := hfac x
    rw [hx, sub_self] at this
    by_contra hlt
    push Not at hlt
    have : x - (2 * H - L + Real.sqrt ((2 * H - L) ^ 2 - 8 * u)) / 2 < 0 := by
      unfold galQ' at hlt; linarith
    nlinarith

/-- **Claim** (Tirole, p. 452): "playing `q₁' − ε` is equilibrium dominated for type `H`, but not
for type `L`. So firm 2's posterior beliefs should put all the weight on type `L` following
output `q₁' − ε`. But, from (11.23), type `L` prefers playing `q₁' − ε` to playing `q₁`. Thus,
`q₁` is not a pooling output anymore": every pooling PBE of Example 2 (`0 < α < 1`) fails the
intuitive criterion. -/
theorem claim_11_6_dd {L H α : ℝ} {aS : Bool → ℝ} {sS : ℝ → ℝ} {μ : ℝ → Bool → ℝ}
    (hL : 0 < L) (hLH : L < H) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (h : (galOr L H).IsSigPBE (spPrior α) aS sS μ) (hpool : aS false = aS true) :
    (galOr L H).FailsIC ((galOr L H).eqPay aS sS) aS := by
  have hH : 0 < H := hL.trans hLH
  have haS : aS = galPool (aS true) := by
    funext t; cases t
    · exact hpool
    · rfl
  rw [haS] at h ⊢
  set q := aS true
  obtain ⟨hq0, hU⟩ := galOr_pool_facts hL hLH hα0 h
  obtain ⟨hroot, hpos, hlt, hvert, -⟩ := eq_11_23 hL hLH hα0 hα1 h
  set u := q * (H - q - (spMean L H α - q) / 2) with hu
  set q' := galQ' L H u with hq'
  set κ := (H - L) * (q - q') with hκ
  have hκ0 : 0 < κ := mul_pos (by linarith) (by linarith)
  set ε := min (q' / 2) (κ / (2 * H - L)) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (div_pos hκ0 (by linarith))
  have hε1 : ε ≤ q' / 2 := min_le_left _ _
  have hε2 : ε * (2 * H - L) ≤ κ := by
    have := min_le_right (q' / 2) (κ / (2 * H - L))
    rw [← hε, le_div_iff₀ (by linarith)] at this
    exact this
  have hUH : (galOr L H).eqPay (galPool q) sS true = u := by
    rw [hU]; simp only [spTy, ite_true, hu]; ring
  have hUL : (galOr L H).eqPay (galPool q) sS false = u - (H - L) * q := by
    rw [hU]; simp only [spTy, Bool.false_eq_true, ite_false, hu]; ring
  set y := q' - ε with hy
  have hroot' : q' * (2 * H - L - q') / 2 = u := by
    have : q' * (2 * H - L - q') / 2 = q' * (H - q' - (L - q') / 2) := by ring
    linarith
  have hdiff : u - y * (2 * H - L - y) / 2 = ε * (2 * H - L - q' - y) / 2 := by
    rw [← hroot', hy]; ring
  refine galOr_failsIC_of_dev hLH y (fun t ht => ?_) (by linarith) ?_ ?_
  · simp only [galPool] at ht
    linarith
  · rw [hUH]
    have : 0 < ε * (2 * H - L - q' - y) := mul_pos hε0 (by linarith)
    linarith
  · rw [hUL]
    have h1 : y * (L - y) / 2 = y * (2 * H - L - y) / 2 - (H - L) * y := by ring
    have h2 : ε * (2 * H - L - q' - y) ≤ ε * (2 * H - L) := by
      apply mul_le_mul_of_nonneg_left _ hε0.le
      linarith
    have h3 : (H - L) * q - (H - L) * y = κ + (H - L) * ε := by rw [hκ, hy]; ring
    have h4 : 0 < (H - L) * ε := mul_pos (by linarith) hε0
    linarith

end TIO.GameTheoryManual

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Exercises 11.13 and 11.14

Tirole, Exercises 11.13-11.14 (pp. 452-453, footnote 38) and their Answers (pp. 456-457), and
a semi-separating PBE of Example 1 for footnote 35 (p. 450).

* **Exercise 11.13** (continuum of types): firm 2's reaction to a revealing output
  (`answer_11_13_i`); the first-order condition gives `q₁T'(q₁) = T(q₁) − 2q₁`
  (`exercise_11_13_i`); the boundary condition `T(H/2) = H` and the solution
  `T(q₁) = [2 + 2 ln((H/2)/q₁)]q₁` (`exercise_11_13_ii`, `exT`); the second-order condition
  (global optimality on `(0, H/2)`, `answer_11_13_soc`, `exT_mono`); `T(s) > L` for all
  `0 < L < H` (`exercise_11_13_iii`, via `log_ge_two_mul_div`) and the numerical case
  (`answer_11_13_iii`).
* **Exercise 11.14** (two-part tariff): the retail stage (`exercise_11_14_retail`); full
  information `p_w = c`, `A = (t₁ − c)²/4` (`exercise_11_14_i`); the signalling game
  (`exFr`); monotonicity (`exercise_11_14_ii_mono`); in every separating PBE `p_w(L) = c` and
  `p_w(H) > c` (`exercise_11_14_ii_sep`); every pooling PBE fails the intuitive criterion
  (`exercise_11_14_ii_pool`); the least-cost separating PBE (`exLCS`, `exLCS_isSigPBE`) satisfies
  it, and every PBE satisfying it has `p_w(L) = c < p_w(H)` (`exercise_11_14_ii`).
* **Footnote 35** (Example 1 with `L = 1`, `H = 2`, `α = 1/2`): type `L` randomises between
  `(0, 1)` and `(2/3, 5/3)`, which `H` sends; this is a hybrid PBE and it fails the intuitive
  criterion (`footnote_11_35_instance`, via `footnote_11_35`).

Departures: in Exercise 11.14 the retailer's pricing stage (after it learns `t₁`) is solved
first and the signalling game is played in reduced form; `c < L` is assumed.
-/

namespace TIO.GameTheoryManual

open MWG.AdverseSelection

/-! ### Exercise 11.13: a continuum of types -/

/-- **Exercise 11.13** (Tirole, pp. 452-453; Answer, p. 456). With a separating schedule whose
inverse is `T` (`T(q₁)` the type choosing `q₁`), firm 2 infers the type `T(q₁)` and reacts
`q₂ = (T(q₁) − q₁)/2`; type `t₁` then earns `q₁(t₁ − q₁ − (T(q₁) − q₁)/2)`. -/
noncomputable def ex13Pay (T : ℝ → ℝ) (t x : ℝ) : ℝ := x * (t - x - (T x - x) / 2)

/-- **Answer 11.13 (i)** (Tirole, p. 456): firm 2's reaction to `q₁` revealing type `T(q₁)` is
`(T(q₁) − q₁)/2`, and type `t₁`'s profit is then `ex13Pay T t₁ q₁`. -/
theorem answer_11_13_i (L H : ℝ) (T : ℝ → ℝ) (t : Bool) (q : ℝ) :
    (∀ b, (∀ x, (T q - (q + x)) * x ≤ (T q - (q + b)) * b) ↔ b = (T q - q) / 2) ∧
      (galOr L H).pay1 q ((T q - q) / 2) t = ex13Pay T (spTy L H t) q := by
  refine ⟨(claim_11_6_t (T q) q).1, ?_⟩
  simp only [galOr, ex13Pay]
  ring

/-- The derivative of `x ↦ x(t − x − (T(x) − x)/2)`. -/
theorem ex13Pay_hasDerivAt {T : ℝ → ℝ} {T' t x : ℝ} (hT : HasDerivAt T T' x) :
    HasDerivAt (ex13Pay T t) (t - x - (T x - x) / 2 + x * (-1 - (T' - 1) / 2)) x := by
  have hg : HasDerivAt (fun y => t - y - (T y - y) / 2) (-1 - (T' - 1) / 2) x := by
    have := ((hasDerivAt_const x t).sub (hasDerivAt_id' x)).sub
      ((hT.sub (hasDerivAt_id' x)).div_const 2)
    exact this.congr_deriv (by ring)
  exact ((hasDerivAt_id' x).mul hg).congr_deriv (by ring)

/-- **Exercise 11.13 (i)** (Tirole, p. 452). If `T` is differentiable at `q₁` and type
`t₁ = T(q₁)` maximises (locally) `x(t₁ − x − (T(x) − x)/2)` at `x = q₁` (the separating
equilibrium condition), the first-order condition gives `q₁T'(q₁) = T(q₁) − 2q₁`. -/
theorem exercise_11_13_i {T : ℝ → ℝ} {q T' : ℝ} (hT : HasDerivAt T T' q)
    (hmax : IsLocalMax (ex13Pay T (T q)) q) : q * T' = T q - 2 * q := by
  have := hmax.hasDerivAt_eq_zero (ex13Pay_hasDerivAt (t := T q) hT)
  linear_combination (-2) * this

/-- **Exercise 11.13 (ii)** (Tirole, p. 453): the solution `T(q₁) = [2 + 2 ln((H/2)/q₁)]q₁`. -/
noncomputable def exT (H q : ℝ) : ℝ := (2 + 2 * Real.log (H / 2 / q)) * q

/-- **Exercise 11.13 (ii)** (Tirole, p. 453; Answer, p. 456). The boundary condition is
`T(H/2) = H` (type `H` "might as well choose its full-information output `H/2`"), and
`T(q₁) = [2 + 2 ln((H/2)/q₁)]q₁` solves `q₁T'(q₁) = T(q₁) − 2q₁` with `T'(q₁) = 2 ln((H/2)/q₁)`. -/
theorem exercise_11_13_ii {H : ℝ} (hH : 0 < H) :
    exT H (H / 2) = H ∧ ∀ q, 0 < q → HasDerivAt (exT H) (2 * Real.log (H / 2 / q)) q ∧
      q * (2 * Real.log (H / 2 / q)) = exT H q - 2 * q := by
  refine ⟨?_, fun q hq => ⟨?_, by unfold exT; ring⟩⟩
  · unfold exT
    rw [div_self (by positivity), Real.log_one]
    ring
  · have h1 : HasDerivAt (fun y => H / 2 / y) (-(H / 2) / q ^ 2) q := by
      have := (hasDerivAt_inv hq.ne').const_mul (H / 2)
      refine (this.congr_deriv (by ring)).congr_of_eventuallyEq ?_
      exact Filter.Eventually.of_forall fun y => by simp [div_eq_mul_inv]
    have h2 := h1.log (by positivity)
    have h3 : HasDerivAt (fun y => (2 + 2 * Real.log (H / 2 / y)) * y)
        ((2 * (-(H / 2) / q ^ 2 / (H / 2 / q))) * q + (2 + 2 * Real.log (H / 2 / q)) * 1) q :=
      ((h2.const_mul 2).const_add 2).mul (hasDerivAt_id' q)
    refine h3.congr_deriv ?_
    field_simp
    ring

/-- `T` is nondecreasing on `(0, H/2]` (`T'(q) = 2 ln((H/2)/q) ≥ 0`). -/
theorem exT_mono {H y z : ℝ} (hy : 0 < y) (hyz : y ≤ z) (hz : z ≤ H / 2) : exT H y ≤ exT H z := by
  have hz0 : 0 < z := hy.trans_le hyz
  have hK : 0 < H / 2 := hz0.trans_le hz
  have hsplit : Real.log (H / 2 / y) = Real.log (H / 2 / z) + Real.log (z / y) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have hlog1 : Real.log (z / y) ≤ z / y - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hlog2 : 0 ≤ Real.log (H / 2 / z) := Real.log_nonneg (by rw [le_div_iff₀ hz0]; linarith)
  have hyl : y * Real.log (z / y) ≤ z - y := by
    have := mul_le_mul_of_nonneg_left hlog1 hy.le
    rwa [mul_sub, mul_div_cancel₀ _ hy.ne', mul_one] at this
  unfold exT
  rw [hsplit]
  nlinarith [mul_nonneg (sub_nonneg.2 hyz) hlog2]

/-- **Answer 11.13 (i)** (Tirole, p. 456): "it is easily checked (using the first-order condition
as an identity) that the second-order condition is satisfied". For the solution of (ii) the
derivative of type `T(q)`'s profit at `x` is `T(q) − T(x)`, so each type `T(q)`, `0 < q < H/2`,
maximises its profit over `(0, H/2)` at `x = q`: the hypothesis of `exercise_11_13_i` holds. -/
theorem answer_11_13_soc {H q : ℝ} (hq : 0 < q) (hqH : q < H / 2) :
    IsMaxOn (ex13Pay (exT H) (exT H q)) (Set.Ioo 0 (H / 2)) q ∧
      IsLocalMax (ex13Pay (exT H) (exT H q)) q := by
  have hH : 0 < H := by linarith
  have hd : ∀ x, 0 < x → HasDerivAt (ex13Pay (exT H) (exT H q)) (exT H q - exT H x) x := by
    intro x hx
    obtain ⟨hT, hode⟩ := (exercise_11_13_ii hH).2 x hx
    refine (ex13Pay_hasDerivAt hT).congr_deriv ?_
    linear_combination (-1 / 2) * hode
  have hcont : ContinuousAt (ex13Pay (exT H) (exT H q)) q := (hd q hq).continuousAt
  have hdiff : ∀ a b, 0 ≤ a → DifferentiableOn ℝ (ex13Pay (exT H) (exT H q)) (Set.Ioo a b) :=
    fun a b ha x hx => (hd x (ha.trans_lt hx.1)).differentiableAt.differentiableWithinAt
  have h0 : ∀ x ∈ Set.Ioo 0 q, 0 ≤ deriv (ex13Pay (exT H) (exT H q)) x := fun x hx => by
    rw [(hd x hx.1).deriv]
    linarith [exT_mono hx.1 hx.2.le hqH.le]
  have h1 : ∀ x ∈ Set.Ioo q (H / 2), deriv (ex13Pay (exT H) (exT H q)) x ≤ 0 := fun x hx => by
    rw [(hd x (hq.trans hx.1)).deriv]
    linarith [exT_mono hq hx.1.le hx.2.le]
  exact ⟨isMaxOn_Ioo_of_deriv hcont (hdiff 0 q le_rfl) (hdiff q (H / 2) hq.le) h0 h1,
    isLocalMax_of_deriv_Ioo hq hqH hcont (hdiff 0 q le_rfl) (hdiff q (H / 2) hq.le) h0 h1⟩

/-- The hypotheses of `exercise_11_13_i` are met: the solution of (ii) satisfies it at every
`0 < q < H/2`, and the conclusion is the differential equation. -/
theorem exercise_11_13_i_example {H q : ℝ} (hq : 0 < q) (hqH : q < H / 2) :
    q * (2 * Real.log (H / 2 / q)) = exT H q - 2 * q :=
  exercise_11_13_i ((exercise_11_13_ii (by linarith)).2 q hq).1 (answer_11_13_soc hq hqH).2

/-- `ln k ≥ 2(k − 1)/(k + 1)` for `k ≥ 1`. -/
theorem log_ge_two_mul_div {k : ℝ} (hk : 1 ≤ k) : 2 * (k - 1) / (k + 1) ≤ Real.log k := by
  set φ : ℝ → ℝ := fun x => Real.log x - 2 * (x - 1) / (x + 1) with hφ
  have hd : ∀ x, 0 < x → HasDerivAt φ (x⁻¹ - 4 / (x + 1) ^ 2) x := by
    intro x hx
    have h1 := Real.hasDerivAt_log hx.ne'
    have h2 : HasDerivAt (fun y => 2 * (y - 1) / (y + 1)) (4 / (x + 1) ^ 2) x := by
      have := (((hasDerivAt_id' x).sub_const 1).const_mul 2).div
        ((hasDerivAt_id' x).add_const 1) (by linarith)
      refine this.congr_deriv ?_
      field_simp
      ring
    exact h1.sub h2
  have hmono : MonotoneOn φ (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · exact fun x hx => (hd x (by linarith [Set.mem_Ici.1 hx])).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun x hx => (hd x (by linarith [Set.mem_Ioi.1 hx])).differentiableAt
        |>.differentiableWithinAt
    · rw [interior_Ici]
      intro x hx
      have hx1 : 1 < x := hx
      rw [(hd x (by linarith)).deriv]
      have : x⁻¹ - 4 / (x + 1) ^ 2 = (x - 1) ^ 2 / (x * (x + 1) ^ 2) := by
        field_simp
        ring
      rw [this]
      positivity
  have := hmono (Set.mem_Ici.2 le_rfl) hk hk
  simp only [hφ, Real.log_one] at this
  norm_num at this
  linarith

/-- `s < H/2`: the least-cost separating output of the two-type case is below `H/2`. -/
theorem galS_lt_half {L H : ℝ} (hL : 0 < L) (hLH : L < H) : galS L H < H / 2 := by
  obtain ⟨-, -, hs'H, -⟩ := galS_props hL hLH
  have hf := galS_factor hL hLH (H / 2)
  have : (H / 2 - galS L H) * (H / 2 - galS' L H) < 0 := by nlinarith
  by_contra hn
  push Not at hn
  nlinarith

/-- **Exercise 11.13 (iii)** (Tirole, p. 453): "argue that `T(s) > L`, where `s` is the least-cost
separating output in the discrete case". Proved for all `0 < L < H` (with
`ln k ≥ 2(k − 1)/(k + 1)` at `k = (H/2)/s`). Consequently, if type `L`'s output `q_L ∈ (0, H/2]`
in the continuum equilibrium satisfies `T(q_L) = L`, then `q_L < s`: with a continuum of types
`L` must distort its output further. -/
theorem exercise_11_13_iii {L H : ℝ} (hL : 0 < L) (hLH : L < H) :
    L < exT H (galS L H) ∧ ∀ q, 0 < q → q ≤ H / 2 → exT H q = L → q < galS L H := by
  have hH : 0 < H := hL.trans hLH
  obtain ⟨hs0, -, -, -⟩ := galS_props hL hLH
  have hsH := galS_lt_half hL hLH
  set s := galS L H with hs
  have hroot : s ^ 2 = (2 * H - L) * s - H ^ 2 / 4 := by
    have := galS_factor hL hLH s
    rw [sub_self, zero_mul, zero_div] at this
    linarith
  have hk : 1 ≤ H / 2 / s := by rw [le_div_iff₀ hs0]; linarith
  have hlog := log_ge_two_mul_div hk
  have hkk : 2 * (H / 2 / s - 1) / (H / 2 / s + 1) = 2 * (H - 2 * s) / (H + 2 * s) := by
    field_simp
  rw [hkk] at hlog
  have hmain : L < (2 + 2 * (2 * (H - 2 * s) / (H + 2 * s))) * s := by
    have e : (2 + 2 * (2 * (H - 2 * s) / (H + 2 * s))) * s - L =
        (H - L) * (H - 2 * s) / (H + 2 * s) := by
      field_simp
      linear_combination (-4) * hroot
    have : 0 < (H - L) * (H - 2 * s) / (H + 2 * s) :=
      div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    linarith
  have hTs : L < exT H s := by
    unfold exT
    nlinarith
  refine ⟨hTs, fun q hq hqH hTq => ?_⟩
  by_contra hge
  push Not at hge
  have := exT_mono hs0 hge hqH
  linarith

/-- **Answer 11.13 (iii)** (Tirole, p. 457): for `H = 4`, `L = 3`: `s = 1` and
`T(1) = 2 + 2 ln 2 > L`. -/
theorem answer_11_13_iii : galS 3 4 = 1 ∧ exT 4 1 = 2 + 2 * Real.log 2 ∧
    (3 : ℝ) < 2 + 2 * Real.log 2 := by
  have hs1 := (claim_11_6_y (L := 3) (H := 4) (by norm_num) (by norm_num) (by norm_num)).2.2
  have hT : exT 4 1 = 2 + 2 * Real.log 2 := by unfold exT; norm_num
  refine ⟨hs1, hT, ?_⟩
  have := (exercise_11_13_iii (L := 3) (H := 4) (by norm_num) (by norm_num)).1
  rwa [hs1, hT] at this

/-! ### Exercise 11.14: signalling through a two-part tariff -/

/-- **Exercise 11.14** (Tirole, p. 453; Answer, p. 457), retailing stage: after accepting
`{A, p_w}` and learning `t₁`, the retailer's profit `(p − p_w)(t₁ − p) − A` is uniquely maximised
at `p = (t₁ + p_w)/2`, giving `(t₁ − p_w)²/4 − A`; the quantity sold is `(t₁ − p_w)/2`. -/
theorem exercise_11_14_retail (t pw A : ℝ) :
    (∀ p, (p - pw) * (t - p) - A ≤ (t - pw) ^ 2 / 4 - A) ∧
      (∀ p, (p - pw) * (t - p) - A = (t - pw) ^ 2 / 4 - A → p = (t + pw) / 2) ∧
      ((t + pw) / 2 - pw) * (t - (t + pw) / 2) - A = (t - pw) ^ 2 / 4 - A ∧
      t - (t + pw) / 2 = (t - pw) / 2 :=
  ⟨fun p => by nlinarith [sq_nonneg (p - (t + pw) / 2)],
    fun p hp => by nlinarith [sq_nonneg (p - (t + pw) / 2)], by ring, by ring⟩

/-- **Exercise 11.14 (i)** (Tirole, p. 453; Answer, p. 457). Under full information the
retailer accepts iff `A ≤ A(p_w) = (t₁ − p_w)²/4`; the manufacturer's profit
`A + (p_w − c)(t₁ − p_w)/2` is then at most `(t₁ − c)²/4`, attained only by `p_w = c`,
`A = (t₁ − c)²/4`. -/
theorem exercise_11_14_i (t c : ℝ) :
    (∀ pw, (t - pw) ^ 2 / 4 + (pw - c) * (t - pw) / 2 = ((t - c) ^ 2 - (pw - c) ^ 2) / 4) ∧
      (∀ A pw, A ≤ (t - pw) ^ 2 / 4 → A + (pw - c) * (t - pw) / 2 ≤ (t - c) ^ 2 / 4) ∧
      (∀ A pw, A ≤ (t - pw) ^ 2 / 4 → A + (pw - c) * (t - pw) / 2 = (t - c) ^ 2 / 4 →
        pw = c ∧ A = (t - c) ^ 2 / 4) ∧
      (t - c) ^ 2 / 4 + (c - c) * (t - c) / 2 = (t - c) ^ 2 / 4 := by
  refine ⟨fun pw => by ring, fun A pw hA => by nlinarith [sq_nonneg (pw - c)],
    fun A pw hA heq => ?_, by ring⟩
  have h1 : (pw - c) ^ 2 ≤ 0 := by nlinarith
  have h2 : pw = c := by nlinarith [sq_nonneg (pw - c)]
  subst h2
  constructor
  · rfl
  · linarith

/-- **Exercise 11.14 (ii)** (Tirole, p. 453), reduced form: the manufacturer (types `L < H`, the
demand intercept) offers `a₁ = (A, p_w)`; the retailer accepts or refuses, and after accepting
learns `t₁` and sets `p = (t₁ + p_w)/2` (`exercise_11_14_retail`). Payoffs if accepted:
manufacturer `A + (p_w − c)(t₁ − p_w)/2`, retailer `(t₁ − p_w)²/4 − A`; `0` otherwise. -/
noncomputable def exFr (L H c : ℝ) : TSigGame Bool (ℝ × ℝ) Bool where
  pay1 a b t := if b then a.1 + (a.2 - c) * (spTy L H t - a.2) / 2 else 0
  pay2 a b t := if b then (spTy L H t - a.2) ^ 2 / 4 - a.1 else 0

/-- The retailer's expected profit from accepting `(A, p_w)`. -/
noncomputable def exFrV (L H : ℝ) (μ : Bool → ℝ) (pw : ℝ) : ℝ :=
  (μ false * (L - pw) ^ 2 + μ true * (H - pw) ^ 2) / 4

/-- The retailer accepts only if `A ≤ E[(t₁ − p_w)²]/4` and refuses only if `A ≥` it. -/
theorem exFr_BR (L H c : ℝ) (μ : Bool → ℝ) (hμ : μ false + μ true = 1) (a : ℝ × ℝ) (b : Bool) :
    b ∈ (exFr L H c).BR μ a ↔
      (b = true → a.1 ≤ exFrV L H μ a.2) ∧ (b = false → exFrV L H μ a.2 ≤ a.1) := by
  have hE : ∀ b', (exFr L H c).expPay2 μ a b' = if b' then exFrV L H μ a.2 - a.1 else 0 := by
    intro b'
    cases b'
    · simp [TSigGame.expPay2, exFr]
    · simp only [TSigGame.expPay2, exFr, Fintype.sum_bool, spTy, ite_true, Bool.false_eq_true,
        ite_false, exFrV]
      linear_combination (-a.1) * hμ
  simp only [TSigGame.BR, Set.mem_ofPred_eq, hE]
  constructor
  · intro h
    refine ⟨fun hb => ?_, fun hb => ?_⟩
    · have := h false; simp [hb] at this; linarith
    · have := h true; simp [hb] at this; linarith
  · rintro ⟨h1, h2⟩ b'
    cases b <;> cases b' <;> simp at h1 h2 ⊢ <;> linarith

/-- The response of the retailer to beliefs `η` (probability of `L`): accept iff
`A ≤ E[(t₁ − p_w)²]/4`. -/
noncomputable def exFrResp (L H : ℝ) (η : ℝ × ℝ → ℝ) (a : ℝ × ℝ) : Bool :=
  decide (a.1 ≤ exFrV L H (spBelief (η a)) a.2)

theorem exFrResp_mem_BR (L H c : ℝ) (η : ℝ × ℝ → ℝ) (a : ℝ × ℝ) :
    exFrResp L H η a ∈ (exFr L H c).BR (spBelief (η a)) a := by
  rw [exFr_BR L H c _ (by simp [spBelief]) a]
  unfold exFrResp
  by_cases h : a.1 ≤ exFrV L H (spBelief (η a)) a.2
  · simp [h]
  · simp only [h, decide_false, Bool.false_eq_true, false_implies, true_and]
    intro _
    linarith

/-- With beliefs concentrated on type `t₁ ∈ I` the retailer's response "accept iff
`A ≤ (t₁ − p_w)²/4`" is in `BR(I, a₁)`. -/
theorem exFr_mem_BRon {L H c : ℝ} {K : Set Bool} {t : Bool} (ht : t ∈ K) (a : ℝ × ℝ) :
    decide (a.1 ≤ (spTy L H t - a.2) ^ 2 / 4) ∈ (exFr L H c).BRon K a := by
  refine ⟨_, spence_pointBelief K t ht, (exFr_BR L H c _ (by cases t <;> simp) a _).2 ?_⟩
  have hV : exFrV L H (fun t' => if t' = t then 1 else 0) a.2 = (spTy L H t - a.2) ^ 2 / 4 := by
    cases t <;> simp [exFrV, spTy]
  rw [hV]
  by_cases h : a.1 ≤ (spTy L H t - a.2) ^ 2 / 4
  · simp [h]
  · simp only [h, decide_false, Bool.false_eq_true, false_implies, true_and]
    intro _
    linarith

/-- With beliefs concentrated on `H` and `A < (H − p_w)²/4` the retailer accepts. -/
theorem exFr_BRon_H {L H c : ℝ} {a : ℝ × ℝ} (hA : a.1 < (H - a.2) ^ 2 / 4) {b : Bool}
    (hb : b ∈ (exFr L H c).BRon {false}ᶜ a) : b = true := by
  obtain ⟨μ, hμ, hbr⟩ := hb
  have h0 : μ false = 0 :=
    le_antisymm (not_lt.1 fun hp => hμ.2.2 false hp rfl) (hμ.1 false)
  have h1 : μ true = 1 := by have := hμ.2.1; rw [Fintype.sum_bool, h0] at this; linarith
  have := (exFr_BR L H c μ (by rw [h0, h1]; norm_num) a b).1 hbr
  cases b
  · have := this.2 rfl
    simp only [exFrV, h0, h1] at this
    linarith
  · rfl

/-- In a PBE (`c < L`) every type earns at least `(L − c)²/4` (a contract `(A', c)` with
`A' < (L − c)²/4` is accepted whatever the retailer believes), every equilibrium contract is
accepted, and type `t₁` earns `A + (p_w − c)(t₁ − p_w)/2`. -/
theorem exFr_pbe_facts {L H c α : ℝ} {aS : Bool → ℝ × ℝ} {sS : ℝ × ℝ → Bool}
    {μ : ℝ × ℝ → Bool → ℝ} (hcL : c < L) (hLH : L < H)
    (h : (exFr L H c).IsSigPBE (spPrior α) aS sS μ) (t : Bool) :
    (L - c) ^ 2 / 4 ≤ (exFr L H c).eqPay aS sS t ∧ sS (aS t) = true ∧
      (exFr L H c).eqPay aS sS t = (aS t).1 + ((aS t).2 - c) * (spTy L H t - (aS t).2) / 2 := by
  have hacc : ∀ A', A' < (L - c) ^ 2 / 4 → sS (A', c) = true := by
    intro A' hA'
    obtain ⟨h1, -, -⟩ := spence_mean_mem hLH (h.2.2.1 (A', c))
    have hbr := (exFr_BR L H c _ h1 _ _).1 (h.1 (A', c))
    cases hs : sS (A', c)
    · have := hbr.2 hs
      simp only [exFrV] at this
      have hμ0 := (h.2.2.1 (A', c)).1
      have : (L - c) ^ 2 ≤ (H - c) ^ 2 := by nlinarith
      nlinarith [hμ0 false, hμ0 true]
    · rfl
  have hge : (L - c) ^ 2 / 4 ≤ (exFr L H c).eqPay aS sS t := by
    by_contra hlt
    push Not at hlt
    set u := (exFr L H c).eqPay aS sS t
    have hdev := h.2.1 t (((u + (L - c) ^ 2 / 4) / 2), c)
    rw [hacc _ (by linarith)] at hdev
    simp only [exFr, ite_true, sub_self, zero_mul, zero_div, add_zero] at hdev
    change _ ≤ u at hdev
    linarith
  have hpos : 0 < (L - c) ^ 2 / 4 := by have : 0 < L - c := by linarith
                                        positivity
  have hon : sS (aS t) = true := by
    by_contra hne
    rw [Bool.not_eq_true] at hne
    have : (exFr L H c).eqPay aS sS t = 0 := by simp [TSigGame.eqPay, hne, exFr]
    linarith
  refine ⟨hge, hon, ?_⟩
  simp [TSigGame.eqPay, hon, exFr]

/-- **Exercise 11.14 (ii)** (Tirole, p. 453; Answer, p. 457), monotonicity: "the intermediate
price is a nondecreasing function of `t₁`" — in every PBE (`c < L`), `p_w(L) ≤ p_w(H)`, from
the two incentive constraints. -/
theorem exercise_11_14_ii_mono {L H c α : ℝ} {aS : Bool → ℝ × ℝ} {sS : ℝ × ℝ → Bool}
    {μ : ℝ × ℝ → Bool → ℝ} (hcL : c < L) (hLH : L < H)
    (h : (exFr L H c).IsSigPBE (spPrior α) aS sS μ) : (aS false).2 ≤ (aS true).2 := by
  obtain ⟨-, hL1, hL2⟩ := exFr_pbe_facts hcL hLH h false
  obtain ⟨-, hH1, hH2⟩ := exFr_pbe_facts hcL hLH h true
  have icL := h.2.1 false (aS true)
  have icH := h.2.1 true (aS false)
  change _ ≤ (exFr L H c).eqPay aS sS false at icL
  change _ ≤ (exFr L H c).eqPay aS sS true at icH
  rw [hH1, hL2] at icL
  rw [hL1, hH2] at icH
  simp only [exFr, ite_true, spTy, Bool.false_eq_true, ite_false] at icL icH
  have : 0 ≤ ((aS true).2 - (aS false).2) * (H - L) := by nlinarith
  nlinarith [(mul_nonneg_iff_of_pos_right (sub_pos.2 hLH)).1 this]

/-- **Exercise 11.14 (ii)** (Tirole, p. 453): in every separating PBE (`c < L`, `0 < α < 1`)
type `L` is revealed and charges `p_w = c` (with `A = (L − c)²/4`: efficiency), and type `H`
charges an intermediate price strictly above `c`. -/
theorem exercise_11_14_ii_sep {L H c α : ℝ} {aS : Bool → ℝ × ℝ} {sS : ℝ × ℝ → Bool}
    {μ : ℝ × ℝ → Bool → ℝ} (hcL : c < L) (hLH : L < H) (hα0 : 0 < α) (hα1 : α < 1)
    (h : (exFr L H c).IsSigPBE (spPrior α) aS sS μ) (hne : aS false ≠ aS true) :
    aS false = ((L - c) ^ 2 / 4, c) ∧ c < (aS true).2 := by
  obtain ⟨b1, b2, -, -⟩ := spence_pbe_sep_beliefs hα0 hα1 h hne
  obtain ⟨hgeL, hL1, hL2⟩ := exFr_pbe_facts hcL hLH h false
  obtain ⟨-, hH1, hH2⟩ := exFr_pbe_facts hcL hLH h true
  have hbr := ((exFr_BR L H c _ (by rw [b1, b2]; norm_num) _ _).1 (hL1 ▸ h.1 (aS false))).1 rfl
  simp only [exFrV, b1, b2] at hbr
  rw [hL2] at hgeL
  simp only [spTy, Bool.false_eq_true, ite_false] at hgeL hL2
  have hpc : (aS false).2 = c := by nlinarith [sq_nonneg ((aS false).2 - c)]
  have hA : (aS false).1 = (L - c) ^ 2 / 4 := by
    rw [hpc] at hbr hgeL
    simp only [sub_self, zero_mul, zero_div, add_zero] at hgeL
    linarith
  have hLc : aS false = ((L - c) ^ 2 / 4, c) := Prod.ext hA hpc
  refine ⟨hLc, ?_⟩
  have hmono := exercise_11_14_ii_mono hcL hLH h
  rw [hpc] at hmono
  rcases eq_or_lt_of_le hmono with heq | hlt
  · exfalso
    have icL := h.2.1 false (aS true)
    have icH := h.2.1 true (aS false)
    change _ ≤ (exFr L H c).eqPay aS sS false at icL
    change _ ≤ (exFr L H c).eqPay aS sS true at icH
    rw [hH1, hL2] at icL
    rw [hL1, hH2] at icH
    simp only [exFr, ite_true, spTy, Bool.false_eq_true, ite_false, ← heq, hpc, hA, sub_self,
      zero_mul, zero_div, add_zero] at icL icH
    apply hne
    rw [hLc]
    refine Prod.ext ?_ heq
    simp only
    linarith
  · exact hlt

/-- **The intuitive criterion in Exercise 11.14.** A PBE fails it if an off-path contract that
the retailer accepts when it believes `H` (strictly) gives `L` less and `H` more than in
equilibrium: take `J = {L}`. -/
theorem exFr_failsIC_of_dev {L H c : ℝ} {aS : Bool → ℝ × ℝ} {sS : ℝ × ℝ → Bool}
    (a : ℝ × ℝ) (hoff : ∀ t, aS t ≠ a) (hacc : a.1 < (H - a.2) ^ 2 / 4)
    (hUL : 0 < (exFr L H c).eqPay aS sS false)
    (hLd : (exFr L H c).pay1 a true false < (exFr L H c).eqPay aS sS false)
    (hHd : (exFr L H c).eqPay aS sS true < (exFr L H c).pay1 a true true) :
    (exFr L H c).FailsIC ((exFr L H c).eqPay aS sS) aS := by
  have hT : true ∈ (exFr L H c).BRon Set.univ a := by
    have := exFr_mem_BRon (L := L) (H := H) (c := c) (Set.mem_univ true) a
    simpa [spTy, hacc.le] using this
  refine ⟨a, hoff, {false}, ⟨true, by simp⟩, fun t ht => ?_, fun b hb => ?_⟩
  · rw [Set.mem_singleton_iff] at ht
    subst ht
    refine ⟨fun b _ => ?_, true, hT, hLd⟩
    cases b
    · simp only [exFr, Bool.false_eq_true, ite_false]; exact hUL.le
    · exact hLd.le
  · rw [exFr_BRon_H hacc hb]
    exact ⟨true, by simp, hHd⟩

/-- **Exercise 11.14 (ii)** (Tirole, p. 453; Answer, p. 457): "to eliminate the pooling
equilibria using the intuitive criterion, start from a pooling contract `{p_w, A}` and consider
a new contract with a slightly higher intermediate price and a slightly lower franchise fee,
which type `H` (but not type `L`) prefers to the pooling contract". Every pooling PBE
(`c < L`, `0 < α < 1`) fails the intuitive criterion. -/
theorem exercise_11_14_ii_pool {L H c α : ℝ} {aS : Bool → ℝ × ℝ} {sS : ℝ × ℝ → Bool}
    {μ : ℝ × ℝ → Bool → ℝ} (hcL : c < L) (hLH : L < H) (hα0 : 0 < α) (hα1 : α < 1)
    (h : (exFr L H c).IsSigPBE (spPrior α) aS sS μ) (hpool : aS false = aS true) :
    (exFr L H c).FailsIC ((exFr L H c).eqPay aS sS) aS := by
  rcases hx : aS true with ⟨A, p⟩
  have haS : aS = fun _ => ((A, p) : ℝ × ℝ) := by
    funext t; cases t
    · rw [hpool, hx]
    · exact hx
  have h' : (exFr L H c).IsSigPBE (spPrior α) (fun _ => ((A, p) : ℝ × ℝ)) sS μ := haS ▸ h
  obtain ⟨b1, b2⟩ := spence_pbe_pool_beliefs h'
  obtain ⟨hgeL, hacc, hUL⟩ := exFr_pbe_facts hcL hLH h' false
  obtain ⟨-, -, hUH⟩ := exFr_pbe_facts hcL hLH h' true
  have hbr := ((exFr_BR L H c _ (by rw [b1, b2]; ring) _ _).1 (hacc ▸ h'.1 (A, p))).1 rfl
  simp only [exFrV, b1, b2] at hbr
  simp only [spTy, Bool.false_eq_true, ite_false, ite_true] at hUL hUH hgeL
  rw [hUL] at hgeL
  -- the pooling price is below `(L + H)/2`
  have hp : 2 * p < L + H := by
    by_contra hn
    push Not at hn
    have hx0 : 0 < p - c := by linarith
    nlinarith [mul_nonneg (sub_nonneg.2 hα1.le) (mul_nonneg (sub_nonneg.2 hLH.le)
      (sub_nonneg.2 hn)), sq_nonneg (p - c), mul_pos hx0 hx0]
  have hsq : (L - p) ^ 2 < (H - p) ^ 2 := by nlinarith
  set G := (H - p) ^ 2 / 4 - A with hG
  have hG0 : 0 < G := by nlinarith
  set K := (p - c) / 2 + (H - L) / 4 with hK
  set δ := min 1 (G / (2 * (|K| + 1))) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (div_pos hG0 (by positivity))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ * (2 * (|K| + 1)) ≤ G := by
    have := min_le_right 1 (G / (2 * (|K| + 1)))
    rwa [← hδ, le_div_iff₀ (by positivity)] at this
  set a : ℝ × ℝ := (A + δ * (2 * p - c - L + δ) / 2 - δ * (H - L) / 4, p + δ) with ha
  have hpayL : (exFr L H c).pay1 a true false =
      A + (p - c) * (L - p) / 2 - δ * (H - L) / 4 := by
    simp only [exFr, ite_true, spTy, Bool.false_eq_true, ite_false, ha]
    ring
  have hpayH : (exFr L H c).pay1 a true true =
      A + (p - c) * (H - p) / 2 + δ * (H - L) / 4 := by
    simp only [exFr, ite_true, spTy, ha]
    ring
  have hKabs : δ * K ≤ δ * |K| := mul_le_mul_of_nonneg_left (le_abs_self K) hδ0.le
  refine exFr_failsIC_of_dev a (fun t ht => ?_) ?_ ?_ ?_ ?_
  · have := congrArg Prod.snd ht
    rw [haS] at this
    simp only [ha] at this
    linarith
  · simp only [ha]
    nlinarith [abs_nonneg K]
  · rw [haS, hUL]; nlinarith [sq_nonneg (L - c)]
  · rw [hpayL, haS, hUL]
    nlinarith
  · rw [hpayH, haS, hUH]
    nlinarith

/-- The least-cost separating margin `x* = p_w(H) − c`: the positive root of `L`'s binding
incentive constraint `x² + 2(H − L)x = (H − c)² − (L − c)²`, i.e.
`x* = √(2(H − c)(H − L)) − (H − L)`. -/
noncomputable def exXs (L H c : ℝ) : ℝ := Real.sqrt (2 * (H - c) * (H - L)) - (H - L)

theorem exXs_props {L H c : ℝ} (hcL : c < L) (hLH : L < H) :
    0 < exXs L H c ∧ exXs L H c ^ 2 + 2 * (H - L) * exXs L H c = (H - c) ^ 2 - (L - c) ^ 2 := by
  have hD : 0 ≤ 2 * (H - c) * (H - L) := by
    have : 0 ≤ H - c := by linarith
    have : 0 ≤ H - L := by linarith
    positivity
  have hs := Real.sq_sqrt hD
  refine ⟨?_, by unfold exXs; linear_combination hs⟩
  unfold exXs
  have : H - L < Real.sqrt (2 * (H - c) * (H - L)) := by
    rw [Real.lt_sqrt (by linarith)]
    nlinarith
  linarith

/-- The least-cost separating contracts: `L` offers `((L − c)²/4, c)`, `H` offers
`((H − c − x*)²/4, c + x*)`. -/
noncomputable def exLCS (L H c : ℝ) (t : Bool) : ℝ × ℝ :=
  if t then ((H - c - exXs L H c) ^ 2 / 4, c + exXs L H c) else ((L - c) ^ 2 / 4, c)

/-- The supporting beliefs: `H` after `H`'s contract; off the path, `L` after
`p_w ≤ c + x*` and `H` after `p_w > c + x*`. -/
noncomputable def exLCSη (L H c : ℝ) (a : ℝ × ℝ) : ℝ :=
  if a = exLCS L H c true then 0 else if a.2 ≤ c + exXs L H c then 1 else 0

/-- **Exercise 11.14 (ii)**: the least-cost separating contracts with the beliefs `exLCSη` form a
PBE (type `L` is indifferent between its contract and `H`'s), and type `t₁`'s payoff from any
contract is at most its equilibrium payoff. -/
theorem exLCS_isSigPBE {L H c α : ℝ} (hcL : c < L) (hLH : L < H) :
    (exFr L H c).IsSigPBE (spPrior α) (exLCS L H c) (exFrResp L H (exLCSη L H c))
      (fun a => spBelief (exLCSη L H c a)) ∧
      (exFr L H c).eqPay (exLCS L H c) (exFrResp L H (exLCSη L H c)) false = (L - c) ^ 2 / 4 ∧
      (exFr L H c).eqPay (exLCS L H c) (exFrResp L H (exLCSη L H c)) true =
        ((H - c) ^ 2 - exXs L H c ^ 2) / 4 := by
  obtain ⟨hx0, hxid⟩ := exXs_props hcL hLH
  have hne : exLCS L H c false ≠ exLCS L H c true := by
    intro h'
    have := congrArg Prod.snd h'
    simp only [exLCS, Bool.false_eq_true, ite_false, ite_true] at this
    linarith
  have hηL : exLCSη L H c (exLCS L H c false) = 1 := by
    have : (exLCS L H c false).2 ≤ c + exXs L H c := by simp [exLCS]; linarith
    simp [exLCSη, hne, this]
  have hηH : exLCSη L H c (exLCS L H c true) = 0 := by simp [exLCSη]
  have hrL : exFrResp L H (exLCSη L H c) (exLCS L H c false) = true := by
    rw [exFrResp, hηL, decide_eq_true_eq]
    simp only [exFrV, spBelief, exLCS, Bool.false_eq_true, ite_false, ite_true]
    apply le_of_eq; ring
  have hrH : exFrResp L H (exLCSη L H c) (exLCS L H c true) = true := by
    rw [exFrResp, hηH, decide_eq_true_eq]
    simp only [exFrV, spBelief, exLCS, ite_true, Bool.false_eq_true, ite_false]
    apply le_of_eq; ring
  have hUL : (exFr L H c).eqPay (exLCS L H c) (exFrResp L H (exLCSη L H c)) false =
      (L - c) ^ 2 / 4 := by
    simp only [TSigGame.eqPay, hrL]
    simp only [exFr, exLCS, ite_true, Bool.false_eq_true, ite_false, spTy]
    ring
  have hUH : (exFr L H c).eqPay (exLCS L H c) (exFrResp L H (exLCSη L H c)) true =
      ((H - c) ^ 2 - exXs L H c ^ 2) / 4 := by
    simp only [TSigGame.eqPay, hrH]
    simp only [exFr, exLCS, ite_true, spTy]
    ring
  refine ⟨⟨fun a => exFrResp_mem_BR L H c _ a, fun t a => ?_, fun a => spBelief_isBelief
    (by unfold exLCSη; split_ifs <;> norm_num) (by unfold exLCSη; split_ifs <;> norm_num),
    spence_bayes_sep hne hηL hηH⟩, hUL, hUH⟩
  change _ ≤ (exFr L H c).eqPay (exLCS L H c) (exFrResp L H (exLCSη L H c)) t
  have hpay : ∀ b : Bool, (exFr L H c).pay1 a b t =
      if b then a.1 + (a.2 - c) * (spTy L H t - a.2) / 2 else 0 := fun b => rfl
  rw [hpay]
  have hU0 : ∀ t', 0 ≤ (exFr L H c).eqPay (exLCS L H c) (exFrResp L H (exLCSη L H c)) t' := by
    intro t'
    cases t'
    · rw [hUL]; positivity
    · rw [hUH]; nlinarith
  split_ifs with hacc
  · rw [exFrResp, decide_eq_true_eq] at hacc
    by_cases haH : a = exLCS L H c true
    · subst haH
      cases t
      · rw [hUL]
        simp only [exLCS, ite_true, spTy, Bool.false_eq_true, ite_false]
        nlinarith
      · rw [hUH]
        simp only [exLCS, ite_true, spTy]
        nlinarith
    · by_cases hlow : a.2 ≤ c + exXs L H c
      · have hη : exLCSη L H c a = 1 := by simp [exLCSη, haH, hlow]
        rw [hη] at hacc
        simp only [exFrV, spBelief, Bool.false_eq_true, ite_false, ite_true, sub_self,
          zero_mul, one_mul, add_zero] at hacc
        cases t
        · rw [hUL]
          simp only [spTy, Bool.false_eq_true, ite_false]
          nlinarith [sq_nonneg (a.2 - c)]
        · rw [hUH]
          simp only [spTy, ite_true]
          nlinarith [sq_nonneg (a.2 - c)]
      · have hη : exLCSη L H c a = 0 := by simp [exLCSη, haH, hlow]
        rw [hη] at hacc
        simp only [exFrV, spBelief, Bool.false_eq_true, ite_false, ite_true, sub_zero,
          zero_mul, one_mul, zero_add] at hacc
        push Not at hlow
        cases t
        · rw [hUL]
          simp only [spTy, Bool.false_eq_true, ite_false]
          nlinarith [mul_pos hx0 (sub_pos.2 hLH)]
        · rw [hUH]
          simp only [spTy, ite_true]
          nlinarith
  · exact hU0 t

/-- **Exercise 11.14 (ii)** (Tirole, p. 453): the least-cost separating PBE (`p_w(L) = c`,
`p_w(H) = c + x* > c`) satisfies the intuitive criterion; and every PBE (`c < L`, `0 < α < 1`)
satisfying it is separating, with type `L` charging `p_w = c` and type `H` charging
`p_w > c`. -/
theorem exercise_11_14_ii {L H c α : ℝ} (hcL : c < L) (hLH : L < H) (hα0 : 0 < α)
    (hα1 : α < 1) :
    ((exFr L H c).IsSigPBE (spPrior α) (exLCS L H c) (exFrResp L H (exLCSη L H c))
        (fun a => spBelief (exLCSη L H c a)) ∧
      ¬ (exFr L H c).FailsIC ((exFr L H c).eqPay (exLCS L H c) (exFrResp L H (exLCSη L H c)))
        (exLCS L H c) ∧ (exLCS L H c false).2 = c ∧ c < (exLCS L H c true).2) ∧
      ∀ (aS : Bool → ℝ × ℝ) (sS : ℝ × ℝ → Bool) (μ : ℝ × ℝ → Bool → ℝ),
        (exFr L H c).IsSigPBE (spPrior α) aS sS μ →
          ¬ (exFr L H c).FailsIC ((exFr L H c).eqPay aS sS) aS →
            (aS false).2 = c ∧ c < (aS true).2 := by
  obtain ⟨hx0, hxid⟩ := exXs_props hcL hLH
  obtain ⟨hpbe, hUL, hUH⟩ := exLCS_isSigPBE (α := α) hcL hLH
  refine ⟨⟨hpbe, ?_, by simp [exLCS], by simpa [exLCS] using hx0⟩, fun aS sS μ h hIC => ?_⟩
  · have hl0 : 0 < L - c := by linarith
    have hUL0 : 0 < (exFr L H c).eqPay (exLCS L H c) (exFrResp L H (exLCSη L H c)) false := by
      rw [hUL]; positivity
    have hUH0 : 0 < (exFr L H c).eqPay (exLCS L H c) (exFrResp L H (exLCSη L H c)) true := by
      rw [hUH]; nlinarith
    rintro ⟨a, -, J, ⟨t0, ht0⟩, hJ, hck⟩
    by_cases hLJ : false ∈ J
    · have hHJ : true ∉ J := by
        cases t0
        · exact absurd hLJ ht0
        · exact ht0
      have hmem := exFr_mem_BRon (L := L) (H := H) (c := c) (show true ∈ Jᶜ from hHJ) a
      obtain ⟨t, htJ, hlt⟩ := hck _ hmem
      cases t
      · exact htJ hLJ
      rw [hUH] at hlt
      by_cases hacc : a.1 ≤ (H - a.2) ^ 2 / 4
      · simp only [exFr, ite_true, spTy, hacc, decide_true] at hlt
        have hT : true ∈ (exFr L H c).BRon Set.univ a := by
          have := exFr_mem_BRon (L := L) (H := H) (c := c) (Set.mem_univ true) a
          simpa [spTy, hacc] using this
        have hdom := (hJ false hLJ).1 true hT
        rw [hUL] at hdom
        simp only [exFr, ite_true, spTy, Bool.false_eq_true, ite_false] at hdom
        by_cases hxx : exXs L H c ≤ a.2 - c
        · nlinarith [sq_nonneg (a.2 - c - exXs L H c)]
        · push Not at hxx
          nlinarith
      · simp only [exFr, ite_true, spTy, hacc, decide_false, Bool.false_eq_true,
          ite_false] at hlt
        nlinarith
    · by_cases hHJ : true ∈ J
      · have hmem := exFr_mem_BRon (L := L) (H := H) (c := c) (show false ∈ Jᶜ from hLJ) a
        obtain ⟨t, htJ, hlt⟩ := hck _ hmem
        cases t
        · rw [hUL] at hlt
          by_cases hacc : a.1 ≤ (L - a.2) ^ 2 / 4
          · simp only [exFr, spTy, Bool.false_eq_true, ite_false, hacc, decide_true,
              ite_true] at hlt
            nlinarith [sq_nonneg (a.2 - c)]
          · simp only [exFr, spTy, Bool.false_eq_true, ite_false, hacc, decide_false] at hlt
            nlinarith [sq_nonneg (L - c)]
        · exact htJ hHJ
      · have hall : ∀ t, t ∈ Jᶜ := fun t => by cases t <;> assumption
        have hmem : exFrResp L H (exLCSη L H c) a ∈ (exFr L H c).BRon Jᶜ a :=
          ⟨_, ⟨(spBelief_isBelief (η := exLCSη L H c a) (by unfold exLCSη; split_ifs <;> norm_num)
            (by unfold exLCSη; split_ifs <;> norm_num)).1, (spBelief_isBelief (η := exLCSη L H c a)
            (by unfold exLCSη; split_ifs <;> norm_num)
            (by unfold exLCSη; split_ifs <;> norm_num)).2.1, fun t _ => hall t⟩,
            exFrResp_mem_BR L H c _ a⟩
        obtain ⟨t, -, hlt⟩ := hck _ hmem
        exact absurd hlt (not_lt.2 (hpbe.2.1 t a))
  · by_cases hpool : aS false = aS true
    · exact absurd (exercise_11_14_ii_pool hcL hLH hα0 hα1 h hpool) hIC
    · obtain ⟨hL, hH⟩ := exercise_11_14_ii_sep hcL hLH hα0 hα1 h hpool
      exact ⟨by rw [hL], hH⟩

/-! ### Footnote 35: a semi-separating PBE of Example 1 -/

/-- The pooled action `(2/3, 5/3)` of the semi-separating instance (`L = 1`, `H = 2`). -/
noncomputable def spHybA : NNReal × ℝ := (⟨2 / 3, by norm_num⟩, 5 / 3)

/-- The separating action `(0, 1)` of the semi-separating instance. -/
def spHybB : NNReal × ℝ := (0, 1)

/-- The semi-separating sender strategy (`L = 1`, `H = 2`, `α = 1/2`): `L` sends `(0, 1)` and
`(2/3, 5/3)` with probability `1/2` each, `H` sends `(2/3, 5/3)`. -/
noncomputable def spHybσ (t : Bool) (a : NNReal × ℝ) : ℝ :=
  if t then (if a = spHybA then 1 else 0)
  else (if a = spHybA then 1 / 2 else if a = spHybB then 1 / 2 else 0)

/-- The belief `p̃₁(L | a₁)`: `1/3` after `(2/3, 5/3)` (Bayes), `1` otherwise. -/
noncomputable def spHybη (a : NNReal × ℝ) : ℝ := if a = spHybA then 1 / 3 else 1

theorem spHybA_ne_B : spHybA ≠ spHybB := by
  intro h
  have := congrArg Prod.snd h
  norm_num [spHybA, spHybB] at this

/-- **Footnote 35** (Tirole, p. 450), instance: Example 1 with `L = 1`, `H = 2`, `α = 1/2` has a
genuinely semi-separating PBE (type `L` randomises between `(0, 1)` and the pooled action
`(2/3, 5/3)`, which `H` sends; the firm accepts both), so `footnote_11_35` is not vacuous; and
this hybrid PBE fails the intuitive criterion, with equilibrium payoffs `1` and `4/3`. -/
theorem footnote_11_35_instance :
    (spence 1 2).IsSigHybridPBE (spPrior (1 / 2)) spHybσ (spResp 1 2 spHybη)
        (fun a => spBelief (spHybη a)) ∧
      0 < spHybσ false spHybA ∧ 0 < spHybσ true spHybA ∧ 0 < spHybσ false spHybB ∧
      (spence 1 2).FailsICHybrid (fun t => if t then 4 / 3 else 1) spHybσ := by
  have hAB := spHybA_ne_B
  have hBA := hAB.symm
  have hrA : spResp 1 2 spHybη spHybA = true := by
    simp [spResp, spHybη, spHybA]
    norm_num
  have hrB : spResp 1 2 spHybη spHybB = true := by
    simp only [spResp, spHybη, hBA, ↓reduceIte, decide_eq_true_eq]
    norm_num [spHybB]
  have hpA : ∀ t, (spence 1 2).pay1 spHybA true t = if t then 4 / 3 else 1 := by
    intro t
    have hA1 : ((spHybA.1 : NNReal) : ℝ) = 2 / 3 := rfl
    have hA2 : spHybA.2 = 5 / 3 := rfl
    rw [spence_pay1_true, hA1, hA2]
    cases t <;> simp only [spTy, ite_true, Bool.false_eq_true, ite_false] <;> norm_num
  have hpB : (spence 1 2).pay1 spHybB true false = 1 := by simp [spence, spHybB, spTy]
  -- every action gives at most `1` to both types except `(2/3, 5/3)`
  have hother : ∀ a t, a ≠ spHybA →
      (spence 1 2).pay1 a (spResp 1 2 spHybη a) t ≤ 1 := by
    intro a t ha
    have hη : spHybη a = 1 := by simp [spHybη, ha]
    have hd : 0 ≤ (a.1 : ℝ) / spTy 1 2 t := div_nonneg a.1.coe_nonneg (spTy_pos one_pos
      one_lt_two t).le
    cases hr : spResp 1 2 spHybη a
    · linarith [spence_pay1_false_nonpos one_pos one_lt_two a t]
    · rw [spence_pay1_true]
      have : a.2 ≤ 1 := by
        simp only [spResp, hη, decide_eq_true_eq] at hr
        linarith
      linarith
  have hH : (spence 1 2).IsSigHybridPBE (spPrior (1 / 2)) spHybσ (spResp 1 2 spHybη)
      (fun a => spBelief (spHybη a)) := by
    refine ⟨fun t a => ?_, ⟨{spHybA, spHybB}, fun t => ⟨fun a ha => ?_, ?_⟩⟩,
      fun a => spResp_mem_BR 1 2 spHybη a, fun t a ha a' => ?_, fun a => ?_, fun a t => ?_⟩
    · unfold spHybσ; split_ifs <;> norm_num
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      cases t <;> simp [spHybσ, ha.1, ha.2]
    · rw [Finset.sum_pair hAB]
      cases t <;> norm_num [spHybσ, hBA]
    · have hu : (spence 1 2).pay1 a (spResp 1 2 spHybη a) t = if t then 4 / 3 else 1 := by
        by_cases haA : a = spHybA
        · rw [haA, hrA, hpA]
        · have haB : a = spHybB := by
            by_contra hne
            cases t <;> simp [spHybσ, haA, hne] at ha
          have ht : t = false := by
            cases t
            · rfl
            · simp [spHybσ, haA] at ha
          rw [haB, hrB, ht, hpB]
          simp
      rw [hu]
      by_cases ha' : a' = spHybA
      · rw [ha', hrA, hpA]
      · have := hother a' t ha'
        cases t <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> linarith
    · change SignalingGame.IsBeliefOn Set.univ (spBelief (spHybη a))
      exact spBelief_isBelief (by unfold spHybη; split_ifs <;> norm_num)
        (by unfold spHybη; split_ifs <;> norm_num)
    · simp only [Fintype.sum_bool, spPrior, spHybσ, spHybη, spBelief, ite_true,
        Bool.false_eq_true, ite_false]
      by_cases haA : a = spHybA
      · cases t <;> simp [haA] <;> norm_num
      · by_cases haB : a = spHybB
        · cases t <;> simp [haB, hBA]
        · cases t <;> simp [haA, haB]
  refine ⟨hH, by simp [spHybσ], by simp [spHybσ], by simp [spHybσ, hBA], ?_⟩
  refine footnote_11_35 one_pos one_lt_two (by norm_num) (by norm_num) hH
    (e := spHybA.1) (w := spHybA.2) (by simp [spHybσ]) (by simp [spHybσ]) ?_
  intro t a ha
  by_cases haA : a = spHybA
  · rw [haA, hrA, hpA]
  · have haB : a = spHybB := by
      by_contra hne
      cases t <;> simp [spHybσ, haA, hne] at ha
    have ht : t = false := by
      cases t
      · rfl
      · simp [spHybσ, haA] at ha
    rw [haB, hrB, ht, hpB]
    simp

end TIO.GameTheoryManual

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Review Exercise 39: increasing and decreasing stakes

Tirole, Review Exercise 39 [11]*** (pp. 470-471): the stakes of a repeated relationship with
asymmetric information, after Sobel (1985), and a two-market chain store.

* **Increasing stakes** (`LendModel`). A lender pays `C(A)` (with `C(0) = 0`, `C'(0) = 0`,
  `C'(A) > 0` for `A > 0`, `C'' > 0`) for an investment yielding `A`; the borrower defaults
  (keeps `A`) or reimburses. An honest borrower (prior `x₁`) always reimburses; a dishonest one
  maximises his payoff. `A*` and `A**` solve `C'(A*) = 1`, `C'(A**) = x₁`.
  * (i) `A*` is the unique maximiser of `A − C(A)` (the efficient loan, the lender's optimum
    against a surely honest borrower), `A**` the unique maximiser of `x₁A − C(A)` (the one-shot
    loan, the dishonest type surely defaulting), `0 < A** < A*` (`review_exercise_39_i`); in the
    one-period game the loan is `A**` (`review_exercise_39_i_oneshot`).
  * (ii) After any first loan `A₁ ≥ 0` (`LoanCont`, the continuation PBE), the second loan is
    `0` after a default and `min(max(A₁/δ, A**), A*)` after reimbursement
    (`review_exercise_39_ii`); the hint's three regions (`review_exercise_39_ii_low`,
    `review_exercise_39_ii_high`, `review_exercise_39_ii_mid`); continuation equilibria exist
    (`review_exercise_39_ii_exists`).
* **Correction**: "`A₂ = A₁/δ` if the first loan was reimbursed" holds exactly when
  `δA** ≤ A₁ ≤ δA*` (`review_exercise_39_ii_iff`), and it fails on the equilibrium path: with
  `C(A) = A²/2`, `x₁ = 1/2`, `δ = 1/10` every PBE (`LoanPBE`) has `A₁ = 1/2`, `A₂ = 1 ≠ A₁/δ`
  after reimbursement, and a PBE exists (`review_exercise_39_ii_false`).
* **Decreasing stakes** (`CSChain`): the chain store of Exercise 11.12 (payoffs `csGain`,
  `figure_11_12`) with one entrant, two periods and two markets, the big one with payoffs doubled.
  Last-period market play (`CSLast`) is Exercise 11.12's one-market stage scaled
  (`csLast_bridge`). (iii) For `0 < x₁ < 1/2` the entrant enters the big market first in every
  PBE, then enters the small market exactly when the incumbent acquiesced
  (`review_exercise_39_iii`); a PBE exists (`review_exercise_39_iii_exists`); entrant values
  `3 − 5x₁` (big first), `3 − 8x₁` (small first), `2(1 − 2x₁)` (wait)
  (`review_exercise_39_iii_values`).
* **Departure**: at `x₁ = 0` (allowed by the printed `x₁ < 1/2`) entering the small market first
  is also an equilibrium (`review_exercise_39_iii_zero`).
Modelling choices (see the corrections file): `C` is differentiable on all of `ℝ`; the belief
after a default is `0` (only the dishonest type defaults); in the chain store each market's
Figure 11.12 game is played once, in the period the entrant chooses it, and the belief after
acquiescence is `0`; the lender's first loan is chosen in pure strategies.
-/

namespace TIO.GameTheoryManual

/-! ### Increasing stakes: the lending model -/

/-- **Review Exercise 39, increasing stakes** (Tirole, pp. 470-471). The cost `C` of a loan
yielding `A`, with derivatives `C'`, `C''`; `C(0) = 0`, `C'(0) = 0`, `C'(A) > 0` for `A > 0`,
`C'' > 0`; the prior `x₁ ∈ (0, 1)` that the borrower is honest; the discount factor
`δ ∈ (0, 1)`; and `A*`, `A**` with `C'(A*) = 1`, `C'(A**) = x₁`. -/
structure LendModel where
  /-- Cost of a loan yielding `A`. -/
  C : ℝ → ℝ
  /-- Derivative of `C`. -/
  C' : ℝ → ℝ
  /-- Second derivative of `C`. -/
  C'' : ℝ → ℝ
  /-- Prior probability that the borrower is honest. -/
  x₁ : ℝ
  /-- Discount factor. -/
  δ : ℝ
  /-- `A*`, with `C'(A*) = 1`. -/
  Astar : ℝ
  /-- `A**`, with `C'(A**) = x₁`. -/
  Astar2 : ℝ
  C_zero : C 0 = 0
  C'_zero : C' 0 = 0
  hasDeriv : ∀ A, HasDerivAt C (C' A) A
  hasDeriv' : ∀ A, HasDerivAt C' (C'' A) A
  C'_pos : ∀ A, 0 < A → 0 < C' A
  C''_pos : ∀ A, 0 ≤ A → 0 < C'' A
  x₁_pos : 0 < x₁
  x₁_lt : x₁ < 1
  δ_pos : 0 < δ
  δ_lt : δ < 1
  Astar_nonneg : 0 ≤ Astar
  Astar2_nonneg : 0 ≤ Astar2
  C'_Astar : C' Astar = 1
  C'_Astar2 : C' Astar2 = x₁

/-- `C'` is strictly increasing on `[0, ∞)` (from `C'' > 0`). -/
theorem lend_C'_lt (M : LendModel) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : M.C' a < M.C' b := by
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope M.C' M.C'' hab
    (fun t _ => (M.hasDeriv' t).continuousAt.continuousWithinAt) (fun t _ => M.hasDeriv' t)
  have hpos : 0 < M.C'' c := M.C''_pos c (by linarith [hc.1])
  have hba : 0 < b - a := by linarith
  have h2 : M.C' b - M.C' a = M.C'' c * (b - a) := by rw [hc']; field_simp
  nlinarith [mul_pos hpos hba]

theorem lend_C'_le_iff (M : LendModel) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    M.C' a ≤ M.C' b ↔ a ≤ b := by
  constructor
  · intro h
    by_contra hlt
    exact absurd h (not_le.mpr (lend_C'_lt M hb (lt_of_not_ge hlt)))
  · intro h
    rcases h.eq_or_lt with h | h
    · rw [h]
    · exact (lend_C'_lt M ha h).le

theorem lend_C'_inj (M : LendModel) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : M.C' a = M.C' b) : a = b :=
  le_antisymm ((lend_C'_le_iff M ha hb).mp h.le) ((lend_C'_le_iff M hb ha).mp h.ge)

/-- The strict tangent-line inequality for `C` on `[0, ∞)`. -/
theorem lend_tangent (M : LendModel) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hne : a ≠ b) :
    M.C b + M.C' b * (a - b) < M.C a := by
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope M.C M.C' h
      (fun t _ => (M.hasDeriv t).continuousAt.continuousWithinAt) (fun t _ => M.hasDeriv t)
    have hlt : M.C' c < M.C' b := lend_C'_lt M (by linarith [hc.1]) hc.2
    have hba : 0 < b - a := by linarith
    have h2 : M.C b - M.C a = M.C' c * (b - a) := by rw [hc']; field_simp
    nlinarith [mul_lt_mul_of_pos_right hlt hba]
  · obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope M.C M.C' h
      (fun t _ => (M.hasDeriv t).continuousAt.continuousWithinAt) (fun t _ => M.hasDeriv t)
    have hlt : M.C' b < M.C' c := lend_C'_lt M hb hc.1
    have hab : 0 < a - b := by linarith
    have h2 : M.C a - M.C b = M.C' c * (a - b) := by rw [hc']; field_simp
    nlinarith [mul_lt_mul_of_pos_right hlt hab]

/-- If `C'(b) = s` with `b ≥ 0`, then `b` is the unique maximiser of `sA − C(A)` on `A ≥ 0`. -/
theorem lend_argmax (M : LendModel) {s b : ℝ} (hb : 0 ≤ b) (hs : M.C' b = s) {a : ℝ}
    (ha : 0 ≤ a) (hne : a ≠ b) : s * a - M.C a < s * b - M.C b := by
  have := lend_tangent M ha hb hne
  rw [hs] at this
  linarith

theorem lend_argmax_le (M : LendModel) {s b : ℝ} (hb : 0 ≤ b) (hs : M.C' b = s) {a : ℝ}
    (ha : 0 ≤ a) : s * a - M.C a ≤ s * b - M.C b := by
  rcases eq_or_ne a b with h | h
  · rw [h]
  · exact (lend_argmax M hb hs ha h).le

theorem lend_Astar2_pos (M : LendModel) : 0 < M.Astar2 := by
  rcases M.Astar2_nonneg.eq_or_lt with h | h
  · have := M.C'_Astar2
    rw [← h, M.C'_zero] at this
    linarith [M.x₁_pos]
  · exact h

theorem lend_Astar2_lt (M : LendModel) : M.Astar2 < M.Astar := by
  by_contra h
  have h1 := (lend_C'_le_iff M M.Astar_nonneg M.Astar2_nonneg).mpr (not_lt.mp h)
  rw [M.C'_Astar, M.C'_Astar2] at h1
  linarith [M.x₁_lt]

/-- **Review Exercise 39 (i)** (Tirole, p. 471). Interpretation of `A*` and `A**`: `A*` is the
unique maximiser of `A − C(A)` over loans `A ≥ 0` (the efficient loan, and the lender's optimum
against a borrower who surely reimburses); `A**` is the unique maximiser of `x₁A − C(A)` (the
lender's optimum when only the honest type reimburses, as in a single period); and
`0 < A** < A*`. -/
theorem review_exercise_39_i (M : LendModel) :
    (∀ a, 0 ≤ a → a ≠ M.Astar → a - M.C a < M.Astar - M.C M.Astar) ∧
    (∀ a, 0 ≤ a → a ≠ M.Astar2 → M.x₁ * a - M.C a < M.x₁ * M.Astar2 - M.C M.Astar2) ∧
    0 < M.Astar2 ∧ M.Astar2 < M.Astar := by
  refine ⟨fun a ha hne => ?_, fun a ha hne => lend_argmax M M.Astar2_nonneg M.C'_Astar2 ha hne,
    lend_Astar2_pos M, lend_Astar2_lt M⟩
  have := lend_argmax M M.Astar_nonneg M.C'_Astar ha hne
  linarith

/-- **Review Exercise 39, last period** (Tirole, p. 471). Equilibrium of a final period with
posterior `p` that the borrower is honest: the loan `A ≥ 0`; the dishonest type's reimbursement
probability `σ a` after each loan `a`, positive only if reimbursing (payoff `0`) is at least as
good as defaulting (payoff `a`; defaulting is always optimal for `a ≥ 0`); the loan maximises
the lender's expected payoff `(p + (1 − p)σ(a))a − C(a)` against every deviation. -/
structure LastLoan (M : LendModel) (p : ℝ) where
  /-- The loan. -/
  A : ℝ
  /-- The dishonest type's reimbursement probability after each loan. -/
  σ : ℝ → ℝ
  A_nonneg : 0 ≤ A
  σ_mem : ∀ a, σ a ∈ Set.Icc (0 : ℝ) 1
  dishOpt : ∀ a, 0 ≤ a → 0 < σ a → a ≤ 0
  lendOpt : ∀ a, 0 ≤ a →
    (p + (1 - p) * σ a) * a - M.C a ≤ (p + (1 - p) * σ A) * A - M.C A

/-- The dishonest borrower's payoff in a last period. -/
def LastLoan.payB {M : LendModel} {p : ℝ} (L : LastLoan M p) : ℝ := (1 - L.σ L.A) * L.A

/-- The lender's expected payoff in a last period. -/
def LastLoan.payL {M : LendModel} {p : ℝ} (L : LastLoan M p) : ℝ :=
  (p + (1 - p) * L.σ L.A) * L.A - M.C L.A

theorem lastLoan_σ {M : LendModel} {p : ℝ} (L : LastLoan M p) {a : ℝ} (ha : 0 < a) :
    L.σ a = 0 := by
  rcases (L.σ_mem a).1.eq_or_lt with h | h
  · exact h.symm
  · linarith [L.dishOpt a ha.le h]

theorem lastLoan_obj {M : LendModel} {p : ℝ} (L : LastLoan M p) {a : ℝ} (ha : 0 ≤ a) :
    (p + (1 - p) * L.σ a) * a - M.C a = p * a - M.C a := by
  rcases ha.eq_or_lt with h | h
  · rw [← h]; ring
  · rw [lastLoan_σ L h]; ring

theorem lastLoan_max {M : LendModel} {p : ℝ} (L : LastLoan M p) {a : ℝ} (ha : 0 ≤ a) :
    p * a - M.C a ≤ p * L.A - M.C L.A := by
  rw [← lastLoan_obj L ha, ← lastLoan_obj L L.A_nonneg]
  exact L.lendOpt a ha

/-- In a last period the loan is the solution `b` of `C'(b) = p`. -/
theorem lastLoan_eq {M : LendModel} {p : ℝ} (L : LastLoan M p) {b : ℝ} (hb : 0 ≤ b)
    (hC : M.C' b = p) : L.A = b := by
  by_contra hne
  have h1 := lend_argmax M hb hC L.A_nonneg hne
  have h2 := lastLoan_max L hb
  linarith

theorem lastLoan_payB {M : LendModel} {p : ℝ} (L : LastLoan M p) : L.payB = L.A := by
  unfold LastLoan.payB
  rcases L.A_nonneg.eq_or_lt with h | h
  · rw [← h]; ring
  · rw [lastLoan_σ L h]; ring

theorem lastLoan_payL {M : LendModel} {p : ℝ} (L : LastLoan M p) :
    L.payL = p * L.A - M.C L.A := lastLoan_obj L L.A_nonneg

/-- A last-period equilibrium with loan `b` when `C'(b) = p`: the dishonest type always
defaults. -/
def lastLoanOf (M : LendModel) {p b : ℝ} (hb : 0 ≤ b) (hC : M.C' b = p) : LastLoan M p where
  A := b
  σ := fun _ => 0
  A_nonneg := hb
  σ_mem := fun _ => ⟨le_rfl, zero_le_one⟩
  dishOpt := fun _ _ h => absurd h (lt_irrefl 0)
  lendOpt := fun a ha => by
    have := lend_argmax_le M hb hC ha
    simp only [mul_zero, add_zero]
    exact this

/-- **Review Exercise 39 (i)** (Tirole, p. 471): `A**` is the one-shot loan. In every
equilibrium of a single period with prior `x₁` the dishonest type defaults on every positive
loan and the loan is `A**`; such an equilibrium exists. -/
theorem review_exercise_39_i_oneshot (M : LendModel) :
    (∀ L : LastLoan M M.x₁, L.A = M.Astar2 ∧ ∀ a, 0 < a → L.σ a = 0) ∧
    Nonempty (LastLoan M M.x₁) :=
  ⟨fun L => ⟨lastLoan_eq L M.Astar2_nonneg M.C'_Astar2, fun _ ha => lastLoan_σ L ha⟩,
    ⟨lastLoanOf M M.Astar2_nonneg M.C'_Astar2⟩⟩

/-- Every posterior `p ∈ [x₁, 1]` is `C'(b)` for some `b ∈ [A**, A*]`. -/
theorem lend_exists_C' (M : LendModel) {p : ℝ} (hp : p ∈ Set.Icc M.x₁ 1) :
    ∃ b ∈ Set.Icc M.Astar2 M.Astar, M.C' b = p := by
  have hcont : ContinuousOn M.C' (Set.Icc M.Astar2 M.Astar) :=
    fun t _ => (M.hasDeriv' t).continuousAt.continuousWithinAt
  have := intermediate_value_Icc (lend_Astar2_lt M).le hcont
  rw [M.C'_Astar, M.C'_Astar2] at this
  exact this hp

/-- **Review Exercise 39 (ii), continuation after the first loan** (Tirole, p. 471). After a
first loan `A₁`: the dishonest type's reimbursement probability `ρ`, the posterior `x₂` after
reimbursement (Bayes' rule; the honest type always reimburses), last-period equilibria `R`
after reimbursement (posterior `x₂`) and `D` after a default (posterior `0`: only the
dishonest type defaults), and optimality of `ρ`: reimbursing gives `δ` times the second-period
payoff after reimbursement, defaulting gives `A₁` plus `δ` times that after a default. -/
structure LoanCont (M : LendModel) (A₁ : ℝ) where
  /-- The dishonest type's probability of reimbursing the first loan. -/
  ρ : ℝ
  /-- Posterior that the borrower is honest after reimbursement. -/
  x₂ : ℝ
  /-- Second period after reimbursement. -/
  R : LastLoan M x₂
  /-- Second period after a default. -/
  D : LastLoan M 0
  ρ_mem : ρ ∈ Set.Icc (0 : ℝ) 1
  bayes : x₂ * (M.x₁ + (1 - M.x₁) * ρ) = M.x₁
  reimbOpt : 0 < ρ → A₁ + M.δ * D.payB ≤ M.δ * R.payB
  defOpt : ρ < 1 → M.δ * R.payB ≤ A₁ + M.δ * D.payB

/-- The facts behind Review Exercise 39 (ii): after a default the loan is `0`; after
reimbursement the posterior is in `[x₁, 1]` (`> x₁` unless `ρ = 1`, `< 1` unless `ρ = 0`) and
the loan `A₂ ∈ [A**, A*]` solves `C'(A₂) = x₂`; the dishonest type's second-period payoffs are
`0` and `A₂`. -/
theorem loanCont_spec {M : LendModel} {A₁ : ℝ} (k : LoanCont M A₁) :
    k.D.A = 0 ∧ k.D.payB = 0 ∧ k.R.payB = k.R.A ∧ M.C' k.R.A = k.x₂ ∧
    k.R.A ∈ Set.Icc M.Astar2 M.Astar ∧ k.x₂ ∈ Set.Icc M.x₁ 1 ∧
    (k.ρ < 1 → M.x₁ < k.x₂) ∧ (0 < k.ρ → k.x₂ < 1) := by
  have hD : k.D.A = 0 := lastLoan_eq k.D le_rfl M.C'_zero
  have hx1 := M.x₁_pos
  have hx1' := M.x₁_lt
  have hρ := k.ρ_mem
  set d := M.x₁ + (1 - M.x₁) * k.ρ with hd
  have hdpos : 0 < d := by nlinarith [hρ.1]
  have hdle : d ≤ 1 := by nlinarith [hρ.2]
  have hx₂ : k.x₂ = M.x₁ / d := eq_div_of_mul_eq hdpos.ne' k.bayes
  have hlo : M.x₁ ≤ k.x₂ := by
    rw [hx₂, le_div_iff₀ hdpos]; nlinarith
  have hhi : k.x₂ ≤ 1 := by
    rw [hx₂, div_le_one hdpos]; nlinarith [hρ.1]
  obtain ⟨b, hb, hCb⟩ := lend_exists_C' M ⟨hlo, hhi⟩
  have hRA : k.R.A = b := lastLoan_eq k.R (le_trans M.Astar2_nonneg hb.1) hCb
  refine ⟨hD, ?_, lastLoan_payB k.R, by rw [hRA, hCb], by rw [hRA]; exact hb, ⟨hlo, hhi⟩,
    fun h => ?_, fun h => ?_⟩
  · rw [lastLoan_payB, hD]
  · have : d < 1 := by nlinarith
    rw [hx₂, lt_div_iff₀ hdpos]; nlinarith
  · have : M.x₁ < d := by nlinarith
    rw [hx₂, div_lt_one hdpos]; exact this

/-- **Review Exercise 39 (ii), hint** (Tirole, p. 471): for `A₁ ≤ δA**` the first loan is always
reimbursed (`ρ = 1`) and the second loan after reimbursement is `A**`. -/
theorem review_exercise_39_ii_low {M : LendModel} {A₁ : ℝ} (k : LoanCont M A₁)
    (h : A₁ ≤ M.δ * M.Astar2) : k.ρ = 1 ∧ k.R.A = M.Astar2 := by
  obtain ⟨_, hDp, hRp, hC, hRA, _, hlt, _⟩ := loanCont_spec k
  have hρ1 : k.ρ = 1 := by
    by_contra hne
    have hρ : k.ρ < 1 := lt_of_le_of_ne k.ρ_mem.2 hne
    have hx := hlt hρ
    have hgt : M.Astar2 < k.R.A := by
      by_contra hle
      have := (lend_C'_le_iff M (le_trans M.Astar2_nonneg hRA.1) M.Astar2_nonneg).mpr
        (not_lt.mp hle)
      rw [hC, M.C'_Astar2] at this
      linarith
    have := k.defOpt hρ
    rw [hDp, hRp] at this
    nlinarith [M.δ_pos]
  refine ⟨hρ1, ?_⟩
  have hx : k.x₂ = M.x₁ := by have := k.bayes; rw [hρ1] at this; linarith
  exact lend_C'_inj M (le_trans M.Astar2_nonneg hRA.1) M.Astar2_nonneg
    (by rw [hC, hx, M.C'_Astar2])

/-- **Review Exercise 39 (ii), hint** (Tirole, p. 471): for `A₁ ≥ δA*` the dishonest type
does not reimburse (`ρ = 0`), the posterior after reimbursement is `1` and the second loan is
`A*`. -/
theorem review_exercise_39_ii_high {M : LendModel} {A₁ : ℝ} (k : LoanCont M A₁)
    (h : M.δ * M.Astar ≤ A₁) : k.ρ = 0 ∧ k.x₂ = 1 ∧ k.R.A = M.Astar := by
  obtain ⟨_, hDp, hRp, hC, hRA, _, _, hgt⟩ := loanCont_spec k
  have hρ0 : k.ρ = 0 := by
    by_contra hne
    have hρ : 0 < k.ρ := lt_of_le_of_ne k.ρ_mem.1 (Ne.symm hne)
    have hx := hgt hρ
    have hlt : k.R.A < M.Astar := by
      by_contra hle
      have := (lend_C'_le_iff M M.Astar_nonneg (le_trans M.Astar2_nonneg hRA.1)).mpr
        (not_lt.mp hle)
      rw [hC, M.C'_Astar] at this
      linarith
    have := k.reimbOpt hρ
    rw [hDp, hRp] at this
    nlinarith [M.δ_pos]
  have hx : k.x₂ = 1 := by
    have := k.bayes; rw [hρ0] at this
    have := M.x₁_pos
    nlinarith
  refine ⟨hρ0, hx, ?_⟩
  exact lend_C'_inj M (le_trans M.Astar2_nonneg hRA.1) M.Astar_nonneg
    (by rw [hC, hx, M.C'_Astar])

/-- **Review Exercise 39 (ii), hint** (Tirole, p. 471): for `δA** < A₁ < δA*` the dishonest
type randomises (`0 < ρ < 1`), the second loan after reimbursement is `A₁/δ` and the posterior
is `x₂ = C'(A₁/δ)`. -/
theorem review_exercise_39_ii_mid {M : LendModel} {A₁ : ℝ} (k : LoanCont M A₁)
    (h1 : M.δ * M.Astar2 < A₁) (h2 : A₁ < M.δ * M.Astar) :
    0 < k.ρ ∧ k.ρ < 1 ∧ k.R.A = A₁ / M.δ ∧ k.x₂ = M.C' (A₁ / M.δ) := by
  obtain ⟨_, hDp, hRp, hC, hRA, hx₂, hlt, hgt⟩ := loanCont_spec k
  have hδ := M.δ_pos
  have hρ0 : 0 < k.ρ := by
    by_contra hle
    have h0 : k.ρ = 0 := le_antisymm (not_lt.mp hle) k.ρ_mem.1
    have hx : k.x₂ = 1 := by
      have := k.bayes; rw [h0] at this
      have := M.x₁_pos
      nlinarith
    have hR : k.R.A = M.Astar := lend_C'_inj M (le_trans M.Astar2_nonneg hRA.1)
      M.Astar_nonneg (by rw [hC, hx, M.C'_Astar])
    have := k.defOpt (by rw [h0]; norm_num)
    rw [hDp, hRp, hR] at this
    linarith
  have hρ1 : k.ρ < 1 := by
    by_contra hle
    have h0 : k.ρ = 1 := le_antisymm k.ρ_mem.2 (not_lt.mp hle)
    have hx : k.x₂ = M.x₁ := by have := k.bayes; rw [h0] at this; linarith
    have hR : k.R.A = M.Astar2 := lend_C'_inj M (le_trans M.Astar2_nonneg hRA.1)
      M.Astar2_nonneg (by rw [hC, hx, M.C'_Astar2])
    have := k.reimbOpt hρ0
    rw [hDp, hRp, hR] at this
    linarith
  have e1 := k.reimbOpt hρ0
  have e2 := k.defOpt hρ1
  rw [hDp, hRp] at e1 e2
  have hR : k.R.A = A₁ / M.δ := by
    rw [eq_div_iff hδ.ne']; linarith
  exact ⟨hρ0, hρ1, hR, by rw [← hR, hC]⟩

/-- **Review Exercise 39 (ii)** (Tirole, p. 471), corrected. After any first loan `A₁ ≥ 0`, in
every continuation equilibrium the second loan is `0` after a default and
`min(max(A₁/δ, A**), A*)` after reimbursement (it equals `A₁/δ` only when
`δA** ≤ A₁ ≤ δA*`, `review_exercise_39_ii_iff`). -/
theorem review_exercise_39_ii {M : LendModel} {A₁ : ℝ} (k : LoanCont M A₁) :
    k.D.A = 0 ∧ k.R.A = min (max (A₁ / M.δ) M.Astar2) M.Astar := by
  have hδ := M.δ_pos
  have hlt := lend_Astar2_lt M
  refine ⟨(loanCont_spec k).1, ?_⟩
  have ht : A₁ = M.δ * (A₁ / M.δ) := by field_simp
  rcases le_or_gt A₁ (M.δ * M.Astar2) with h | h
  · rw [(review_exercise_39_ii_low k h).2]
    have : A₁ / M.δ ≤ M.Astar2 := by rw [div_le_iff₀ hδ]; linarith
    rw [max_eq_right this, min_eq_left hlt.le]
  rcases le_or_gt (M.δ * M.Astar) A₁ with h' | h'
  · rw [(review_exercise_39_ii_high k h').2.2]
    have : M.Astar ≤ A₁ / M.δ := by rw [le_div_iff₀ hδ]; linarith
    rw [max_eq_left (by linarith), min_eq_right this]
  · rw [(review_exercise_39_ii_mid k h h').2.2.1]
    have a1 : M.Astar2 ≤ A₁ / M.δ := by rw [le_div_iff₀ hδ]; linarith
    have a2 : A₁ / M.δ ≤ M.Astar := by rw [div_le_iff₀ hδ]; linarith
    rw [max_eq_left a1, min_eq_left a2]

/-- **Review Exercise 39 (ii)** (Tirole, p. 471): the printed "`A₂ = A₁/δ` if the first loan was
reimbursed" holds exactly for `δA** ≤ A₁ ≤ δA*`. -/
theorem review_exercise_39_ii_iff {M : LendModel} {A₁ : ℝ} (k : LoanCont M A₁) :
    k.R.A = A₁ / M.δ ↔ M.δ * M.Astar2 ≤ A₁ ∧ A₁ ≤ M.δ * M.Astar := by
  have hδ := M.δ_pos
  have hlt := lend_Astar2_lt M
  rw [(review_exercise_39_ii k).2]
  constructor
  · intro h
    have h1 : M.Astar2 ≤ A₁ / M.δ := by
      rw [← h]; exact le_min (le_max_right _ _) hlt.le
    have h2 : A₁ / M.δ ≤ M.Astar := by rw [← h]; exact min_le_right _ _
    rw [le_div_iff₀ hδ] at h1
    rw [div_le_iff₀ hδ] at h2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    have a1 : M.Astar2 ≤ A₁ / M.δ := by rw [le_div_iff₀ hδ]; linarith
    have a2 : A₁ / M.δ ≤ M.Astar := by rw [div_le_iff₀ hδ]; linarith
    rw [max_eq_left a1, min_eq_left a2]

/-- **Review Exercise 39 (ii)** (Tirole, p. 471): a continuation equilibrium exists after every
first loan `A₁ ≥ 0`: second loan `A₂ = min(max(A₁/δ, A**), A*)` after reimbursement, posterior
`x₂ = C'(A₂)`, and `ρ` from Bayes' rule. -/
theorem review_exercise_39_ii_exists (M : LendModel) (A₁ : ℝ) :
    Nonempty (LoanCont M A₁) := by
  have hδ := M.δ_pos
  have hlt := lend_Astar2_lt M
  have hx1 := M.x₁_pos
  have hx1' := M.x₁_lt
  set t := A₁ / M.δ with ht
  have htA : A₁ = M.δ * t := by rw [ht]; field_simp
  set A₂ := min (max t M.Astar2) M.Astar with hA₂
  have hA₂lo : M.Astar2 ≤ A₂ := le_min (le_max_right _ _) hlt.le
  have hA₂hi : A₂ ≤ M.Astar := min_le_right _ _
  have hA₂0 : 0 ≤ A₂ := le_trans M.Astar2_nonneg hA₂lo
  set x₂ := M.C' A₂ with hx₂
  have hxlo : M.x₁ ≤ x₂ := by
    rw [← M.C'_Astar2]; exact (lend_C'_le_iff M M.Astar2_nonneg hA₂0).mpr hA₂lo
  have hxhi : x₂ ≤ 1 := by
    rw [← M.C'_Astar]; exact (lend_C'_le_iff M hA₂0 M.Astar_nonneg).mpr hA₂hi
  have hx2pos : 0 < x₂ := lt_of_lt_of_le hx1 hxlo
  have hden : 0 < x₂ * (1 - M.x₁) := mul_pos hx2pos (by linarith)
  set ρ := M.x₁ * (1 - x₂) / (x₂ * (1 - M.x₁)) with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg (mul_nonneg hx1.le (by linarith)) hden.le
  have hρ1 : ρ ≤ 1 := by rw [hρ, div_le_one hden]; nlinarith
  let R : LastLoan M x₂ := lastLoanOf M hA₂0 rfl
  let D : LastLoan M 0 := lastLoanOf M le_rfl M.C'_zero
  have hRp : R.payB = A₂ := lastLoan_payB R
  have hDp : D.payB = 0 := lastLoan_payB D
  refine ⟨⟨ρ, x₂, R, D, ⟨hρ0, hρ1⟩, ?_, fun h => ?_, fun h => ?_⟩⟩
  · have h1x : (1 - M.x₁) ≠ 0 := (by linarith : (0 : ℝ) < 1 - M.x₁).ne'
    have h2x : x₂ ≠ 0 := hx2pos.ne'
    rw [hρ]; field_simp; ring
  · rw [hRp, hDp]
    have hx : x₂ < 1 := by
      by_contra hle
      have : x₂ = 1 := le_antisymm hxhi (not_lt.mp hle)
      rw [hρ, this] at h; simp at h
    have hAlt : A₂ < M.Astar := by
      by_contra hle
      have := (lend_C'_le_iff M M.Astar_nonneg hA₂0).mpr (not_lt.mp hle)
      rw [M.C'_Astar] at this; linarith
    have hm : A₂ = max t M.Astar2 := by
      rw [hA₂] at hAlt ⊢
      exact min_eq_left (le_of_lt (min_lt_iff.mp hAlt |>.resolve_right (lt_irrefl _)))
    have : t ≤ A₂ := by rw [hm]; exact le_max_left _ _
    nlinarith
  · rw [hRp, hDp]
    have hx : M.x₁ < x₂ := by
      by_contra hle
      have he : x₂ = M.x₁ := le_antisymm (not_lt.mp hle) hxlo
      have : ρ = 1 := by
        rw [hρ, he, div_self (mul_pos hx1 (by linarith)).ne']
      linarith
    have hAgt : M.Astar2 < A₂ := by
      by_contra hle
      have := (lend_C'_le_iff M hA₂0 M.Astar2_nonneg).mpr (not_lt.mp hle)
      rw [M.C'_Astar2] at this; linarith
    have hm : M.Astar2 < max t M.Astar2 := lt_of_lt_of_le hAgt (min_le_left _ _)
    have htm : max t M.Astar2 = t :=
      max_eq_left (le_of_lt ((lt_max_iff.mp hm).resolve_right (lt_irrefl _)))
    have : A₂ ≤ t := by rw [hA₂, htm]; exact min_le_left _ _
    nlinarith

/-- The lender's expected two-period payoff from first loan `A₁` followed by the continuation
equilibrium `k`. -/
def LoanCont.lenderVal {M : LendModel} {A₁ : ℝ} (k : LoanCont M A₁) : ℝ :=
  (M.x₁ + (1 - M.x₁) * k.ρ) * A₁ - M.C A₁ +
    M.δ * ((M.x₁ + (1 - M.x₁) * k.ρ) * k.R.payL + (1 - M.x₁) * (1 - k.ρ) * k.D.payL)

/-- **Review Exercise 39 (ii), the whole game** (Tirole, p. 471). A perfect Bayesian
equilibrium: the first loan `A₁ ≥ 0`, a continuation equilibrium after every first loan, and
optimality of `A₁` against every deviation. -/
structure LoanPBE (M : LendModel) where
  /-- The first loan. -/
  A₁ : ℝ
  A₁_nonneg : 0 ≤ A₁
  /-- Continuation equilibrium after every first loan. -/
  cont : ∀ a : ℝ, 0 ≤ a → LoanCont M a
  lendOpt : ∀ a (ha : 0 ≤ a), (cont a ha).lenderVal ≤ (cont A₁ A₁_nonneg).lenderVal

/-- The example `C(A) = A²/2`, `x₁ = 1/2`, `δ = 1/10`: `A* = 1`, `A** = 1/2`. -/
noncomputable def lendExample : LendModel where
  C := fun A => A ^ 2 / 2
  C' := fun A => A
  C'' := fun _ => 1
  x₁ := 1 / 2
  δ := 1 / 10
  Astar := 1
  Astar2 := 1 / 2
  C_zero := by norm_num
  C'_zero := rfl
  hasDeriv := fun A => ((hasDerivAt_pow 2 A).div_const 2).congr_deriv (by norm_num)
  hasDeriv' := fun A => hasDerivAt_id' A
  C'_pos := fun _ h => h
  C''_pos := fun _ _ => one_pos
  x₁_pos := by norm_num
  x₁_lt := by norm_num
  δ_pos := by norm_num
  δ_lt := by norm_num
  Astar_nonneg := zero_le_one
  Astar2_nonneg := by norm_num
  C'_Astar := rfl
  C'_Astar2 := rfl

/-- In `lendExample`, the lender's payoff from a first loan `a` is at most `3/20`, with equality
only at `a = 1/2`. -/
theorem lendExample_val {a : ℝ} (ha : 0 ≤ a) (k : LoanCont lendExample a) :
    k.lenderVal ≤ 3 / 20 ∧ (k.lenderVal = 3 / 20 → a = 1 / 2) := by
  obtain ⟨hD, _, _, hC, hRA, hx₂, _, _⟩ := loanCont_spec k
  have hRL : k.R.payL = k.x₂ * k.R.A - k.R.A ^ 2 / 2 := lastLoan_payL k.R
  have hDL : k.D.payL = 0 := by
    rw [lastLoan_payL, hD]; change (0 : ℝ) * 0 - 0 ^ 2 / 2 = 0; norm_num
  have hρ := k.ρ_mem
  have hval : k.lenderVal = (1 / 2 + (1 - 1 / 2) * k.ρ) * a - a ^ 2 / 2 +
      1 / 10 * ((1 / 2 + (1 - 1 / 2) * k.ρ) * k.R.payL + (1 - 1 / 2) * (1 - k.ρ) * 0) := by
    rw [← hDL]; rfl
  rcases le_or_gt (1 / 10) a with h | h
  · have hh := review_exercise_39_ii_high k (by change (1 : ℝ) / 10 * 1 ≤ a; linarith)
    have e1 : k.R.payL = 1 / 2 := by
      rw [hRL, hh.2.2, hh.2.1]; change (1 : ℝ) * 1 - 1 ^ 2 / 2 = 1 / 2; norm_num
    rw [hval, e1, hh.1]
    constructor
    · nlinarith [sq_nonneg (a - 1 / 2)]
    · intro he
      have : (a - 1 / 2) ^ 2 = 0 := by nlinarith
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      linarith
  · have hR0 : 0 ≤ k.R.A := le_trans lendExample.Astar2_nonneg hRA.1
    have hpay : k.R.payL ≤ 1 / 2 := by
      rw [hRL]; nlinarith [sq_nonneg (k.R.A - 1), hx₂.2]
    have hP0 : 0 ≤ 1 / 2 + (1 - 1 / 2) * k.ρ := by nlinarith [hρ.1]
    have hP1 : 1 / 2 + (1 - 1 / 2) * k.ρ ≤ 1 := by nlinarith [hρ.2]
    have hPR : (1 / 2 + (1 - 1 / 2) * k.ρ) * k.R.payL ≤ 1 / 2 := by
      nlinarith [mul_nonneg hP0 (by linarith : (0 : ℝ) ≤ 1 / 2 - k.R.payL)]
    have hPa : (1 / 2 + (1 - 1 / 2) * k.ρ) * a ≤ a := by nlinarith
    have hlt : k.lenderVal < 3 / 20 := by
      rw [hval]; nlinarith [sq_nonneg a]
    exact ⟨hlt.le, fun he => absurd he hlt.ne⟩

/-- **Review Exercise 39 (ii)**: the printed claim fails on the equilibrium path (Tirole,
p. 471). In `lendExample` (`C(A) = A²/2`, `x₁ = 1/2`, `δ = 1/10`) a PBE exists, and in every
PBE the first loan is `A₁ = 1/2 > δA*`, reimbursed with probability `1/2` (by the honest type
only), and the second loan after reimbursement is `A* = 1 ≠ A₁/δ = 5`. -/
theorem review_exercise_39_ii_false :
    Nonempty (LoanPBE lendExample) ∧ ∀ E : LoanPBE lendExample,
      E.A₁ = 1 / 2 ∧ (E.cont E.A₁ E.A₁_nonneg).ρ = 0 ∧ (E.cont E.A₁ E.A₁_nonneg).R.A = 1 ∧
      (E.cont E.A₁ E.A₁_nonneg).R.A ≠ E.A₁ / lendExample.δ := by
  have hcont : ∀ a : ℝ, 0 ≤ a → LoanCont lendExample a :=
    fun a _ => Classical.choice (review_exercise_39_ii_exists lendExample a)
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hval : ∀ k : LoanCont lendExample (1 / 2), k.lenderVal = 3 / 20 := by
    intro k
    have hh := review_exercise_39_ii_high k (by change (1 : ℝ) / 10 * 1 ≤ 1 / 2; norm_num)
    obtain ⟨hD, _⟩ := loanCont_spec k
    have hRL : k.R.payL = k.x₂ * k.R.A - k.R.A ^ 2 / 2 := lastLoan_payL k.R
    have hDL : k.D.payL = 0 := by
      rw [lastLoan_payL, hD]; change (0 : ℝ) * 0 - 0 ^ 2 / 2 = 0; norm_num
    have e1 : k.R.payL = 1 / 2 := by
      rw [hRL, hh.2.2, hh.2.1]; change (1 : ℝ) * 1 - 1 ^ 2 / 2 = 1 / 2; norm_num
    unfold LoanCont.lenderVal
    rw [e1, hDL, hh.1]
    change (1 / 2 + (1 - 1 / 2) * 0) * (1 / 2) - (1 / 2) ^ 2 / 2 +
      1 / 10 * ((1 / 2 + (1 - 1 / 2) * 0) * (1 / 2) + (1 - 1 / 2) * (1 - 0) * 0)
        = (3 : ℝ) / 20
    norm_num
  refine ⟨⟨⟨1 / 2, hhalf, hcont, fun a ha => ?_⟩⟩, fun E => ?_⟩
  · rw [hval]; exact (lendExample_val ha _).1
  · have hge := E.lendOpt (1 / 2) hhalf
    rw [hval] at hge
    have hle := (lendExample_val E.A₁_nonneg (E.cont E.A₁ E.A₁_nonneg)).1
    have hA : E.A₁ = 1 / 2 :=
      (lendExample_val E.A₁_nonneg (E.cont E.A₁ E.A₁_nonneg)).2 (le_antisymm hle hge)
    have hh := review_exercise_39_ii_high (E.cont E.A₁ E.A₁_nonneg)
      (by rw [hA]; change (1 : ℝ) / 10 * 1 ≤ 1 / 2; norm_num)
    refine ⟨hA, hh.1, hh.2.2, ?_⟩
    rw [hh.2.2, hA]
    change (1 : ℝ) ≠ 1 / 2 / (1 / 10)
    norm_num

/-- **Review Exercise 39 (ii)** (Tirole, p. 471): a counterexample to the printed claim in a
subgame: in `lendExample`, after the first loan `A₁ = 0 ≤ δA**` the second loan after
reimbursement is `A** = 1/2`, not `A₁/δ = 0`. -/
theorem review_exercise_39_ii_false_subgame :
    Nonempty (LoanCont lendExample 0) ∧
      ∀ k : LoanCont lendExample 0, k.R.A = 1 / 2 ∧ k.R.A ≠ 0 / lendExample.δ := by
  refine ⟨review_exercise_39_ii_exists lendExample 0, fun k => ?_⟩
  have h := (review_exercise_39_ii_low k (by change (0 : ℝ) ≤ 1 / 10 * (1 / 2); norm_num)).2
  refine ⟨h, ?_⟩
  rw [h, zero_div]; exact (lend_Astar2_pos lendExample).ne'

/-! ### Decreasing stakes: the two-market chain store -/

theorem csGain_zero (p : ℝ) : csGain p 0 = 1 - 2 * p := by unfold csGain; ring

/-- **Review Exercise 39, decreasing stakes, last period** (Tirole, p. 471). The Figure 11.12
game in a market of scale `m` (all payoffs multiplied by `m`) in the last period, posterior
`p` that the incumbent always preys: entry probability `e`, the sane incumbent's predation
probability `y`, the entrant's optimality (gain `m·csGain p y`) and the sane incumbent's
(predation `−m`, acquiescence `0`). -/
structure CSLast (m p : ℝ) where
  /-- Entry probability. -/
  e : ℝ
  /-- The sane incumbent's predation probability. -/
  y : ℝ
  he : e ∈ Set.Icc (0 : ℝ) 1
  hy : y ∈ Set.Icc (0 : ℝ) 1
  entPos : 0 < e → 0 ≤ m * csGain p y
  entLt : e < 1 → m * csGain p y ≤ 0
  softPos : 0 < y → 0 ≤ -m
  softLt : y < 1 → -m ≤ 0

/-- The sane incumbent's payoff in the market (`3m/4` if no entry). -/
noncomputable def CSLast.softVal {m p : ℝ} (s : CSLast m p) : ℝ :=
  s.e * (s.y * (-m)) + (1 - s.e) * (3 / 4 * m)

/-- The entrant's expected payoff in the market. -/
def CSLast.entVal {m p : ℝ} (s : CSLast m p) : ℝ := s.e * (m * csGain p s.y)

theorem csLast_y {m p : ℝ} (hm : 0 < m) (s : CSLast m p) : s.y = 0 := by
  by_contra h
  have := s.softPos (lt_of_le_of_ne s.hy.1 (Ne.symm h))
  linarith

theorem csLast_e_one {m p : ℝ} (hm : 0 < m) (hp : p < 1 / 2) (s : CSLast m p) : s.e = 1 := by
  by_contra h
  have := s.entLt (lt_of_le_of_ne s.he.2 h)
  rw [csLast_y hm s, csGain_zero] at this
  nlinarith

theorem csLast_e_zero {m p : ℝ} (hm : 0 < m) (hp : 1 / 2 < p) (s : CSLast m p) : s.e = 0 := by
  by_contra h
  have := s.entPos (lt_of_le_of_ne s.he.1 (Ne.symm h))
  rw [csLast_y hm s, csGain_zero] at this
  nlinarith

theorem csLast_softVal {m p : ℝ} (hm : 0 < m) (s : CSLast m p) :
    s.softVal = (1 - s.e) * (3 / 4 * m) := by
  rw [CSLast.softVal, csLast_y hm s]; ring

/-- In the last period the entrant gets `m·max(0, 1 − 2p)`. -/
theorem csLast_entVal {m p : ℝ} (hm : 0 < m) (s : CSLast m p) :
    s.entVal = m * max 0 (1 - 2 * p) := by
  rw [CSLast.entVal, csLast_y hm s, csGain_zero]
  rcases lt_trichotomy (1 - 2 * p) 0 with h | h | h
  · rw [csLast_e_zero hm (by linarith) s, max_eq_left h.le]; ring
  · rw [h]; simp
  · rw [csLast_e_one hm (by linarith) s, max_eq_right h.le]; ring

/-- **Exercise 11.12 reused** (Tirole, pp. 440, 471): the sane incumbent's equilibrium payoffs in
a last market of scale `m > 0` are `m` times those of Exercise 11.12's one-market stage,
`csVals 1 p`. -/
theorem csLast_bridge {m p v : ℝ} (hm : 0 < m) :
    (∃ s : CSLast m p, s.softVal = v) ↔ ∃ w ∈ csVals 1 p, v = m * w := by
  constructor
  · rintro ⟨s, rfl⟩
    have hy := csLast_y hm s
    have hg : 0 < s.e → 0 ≤ csGain p 0 := fun h => by
      have := s.entPos h; rw [hy] at this; exact nonneg_of_mul_nonneg_right
        (by linarith) hm
    have hg' : s.e < 1 → csGain p 0 ≤ 0 := fun h => by
      have := s.entLt h; rw [hy] at this; exact nonpos_of_mul_nonpos_right this hm
    refine ⟨(1 - s.e) * (3 / 4), mem_csVals_of s.e 0 1 0 0 0 s.he (by norm_num) (by norm_num)
      (by ring) rfl rfl rfl hg hg' (fun h => absurd h (lt_irrefl 0)) (fun _ => by norm_num)
      (by ring), ?_⟩
    rw [csLast_softVal hm]; ring
  · rintro ⟨w, ⟨t, rfl⟩, rfl⟩
    have hP : t.wP = 0 := Set.mem_singleton_iff.mp t.memP
    have hA : t.wA = 0 := Set.mem_singleton_iff.mp t.memA
    have hO : t.wO = 0 := Set.mem_singleton_iff.mp t.memO
    have hy : t.y = 0 := by
      by_contra h
      have := t.softPos (lt_of_le_of_ne t.hy.1 (Ne.symm h))
      rw [hP, hA] at this; linarith
    refine ⟨⟨t.e, t.y, t.he, t.hy, fun h => mul_nonneg hm.le (t.entPos h),
      fun h => mul_nonpos_of_nonneg_of_nonpos hm.le (t.entLt h),
      fun h => absurd h (by rw [hy]; exact lt_irrefl 0), fun _ => by linarith⟩, ?_⟩
    simp only [CSLast.softVal, CSStage.value, hP, hA, hO, hy]
    ring

/-- A last-market equilibrium in which the sane incumbent acquiesces and the entrant enters
with probability `e`. -/
def csLastOf (m p e : ℝ) (hm : 0 < m) (he : e ∈ Set.Icc (0 : ℝ) 1)
    (h1 : 0 < e → 0 ≤ 1 - 2 * p) (h2 : e < 1 → 1 - 2 * p ≤ 0) : CSLast m p where
  e := e
  y := 0
  he := he
  hy := ⟨le_rfl, zero_le_one⟩
  entPos := fun h => by rw [csGain_zero]; exact mul_nonneg hm.le (h1 h)
  entLt := fun h => by rw [csGain_zero]; exact mul_nonpos_of_nonneg_of_nonpos hm.le (h2 h)
  softPos := fun h => absurd h (lt_irrefl 0)
  softLt := fun _ => by linarith

/-- **Review Exercise 39, decreasing stakes, first period** (Tirole, p. 471). The entrant has
entered a market of scale `m` in period 1; the other market (scale `m'`) is played in period 2.
The sane incumbent preys with probability `y`; the posterior after predation is `q` (Bayes);
after acquiescence it is `0`; the period-2 plays `sP`, `sA` are last-market equilibria; the
sane incumbent compares `−m` plus its period-2 payoff after predation with `0` plus that after
acquiescence. -/
structure CSFirst (m m' x : ℝ) where
  /-- The sane incumbent's predation probability. -/
  y : ℝ
  /-- Posterior after predation. -/
  q : ℝ
  hy : y ∈ Set.Icc (0 : ℝ) 1
  hq : q ∈ Set.Icc (0 : ℝ) 1
  bayes : q * (x + (1 - x) * y) = x
  /-- Period 2 after predation. -/
  sP : CSLast m' q
  /-- Period 2 after acquiescence. -/
  sA : CSLast m' 0
  softPos : 0 < y → sA.softVal ≤ -m + sP.softVal
  softLt : y < 1 → -m + sP.softVal ≤ sA.softVal

/-- The entrant's total expected payoff when it enters the market of scale `m` first. -/
def CSFirst.entVal {m m' x : ℝ} (s : CSFirst m m' x) : ℝ :=
  m * csGain x s.y + (x + (1 - x) * s.y) * s.sP.entVal + (1 - x) * (1 - s.y) * s.sA.entVal

/-- **Review Exercise 39 (iii), big market first** (Tirole, p. 471). The sane incumbent
acquiesces in the big market (preying costs `2` and protects at most `3/4`), the entrant then
enters the small market for sure after acquiescence and (if `x > 0`) stays out after
predation; its total payoff is `3 − 5x`. -/
theorem csFirst_big {x : ℝ} (s : CSFirst 2 1 x) :
    s.y = 0 ∧ s.sA.e = 1 ∧ (0 < x → s.q = 1 ∧ s.sP.e = 0) ∧ s.entVal = 3 - 5 * x := by
  have hAe : s.sA.e = 1 := csLast_e_one one_pos (by norm_num) s.sA
  have hAv : s.sA.softVal = 0 := by rw [csLast_softVal one_pos, hAe]; ring
  have hPv : s.sP.softVal ≤ 3 / 4 := by
    rw [csLast_softVal one_pos]; nlinarith [s.sP.he.1]
  have hy : s.y = 0 := by
    by_contra h
    have := s.softPos (lt_of_le_of_ne s.hy.1 (Ne.symm h))
    linarith
  have hq : x ≠ 0 → s.q = 1 := fun hx => by
    have := s.bayes; rw [hy] at this
    have h2 : (s.q - 1) * x = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h | h
    · linarith
    · exact absurd h hx
  have hPe : x ≠ 0 → s.sP.e = 0 := fun hx =>
    csLast_e_zero one_pos (by rw [hq hx]; norm_num) s.sP
  refine ⟨hy, hAe, fun hx => ⟨hq hx.ne', hPe hx.ne'⟩, ?_⟩
  have hAent : s.sA.entVal = 1 := by rw [csLast_entVal one_pos]; norm_num
  have hPent : x * s.sP.entVal = 0 := by
    rcases eq_or_ne x 0 with h | h
    · subst h; exact zero_mul _
    · rw [csLast_entVal one_pos, hq h]; norm_num
  rw [CSFirst.entVal, hy, csGain_zero, hAent]
  linarith

/-- **Review Exercise 39 (iii), small market first** (Tirole, p. 471). For `0 < x < 1/2` the sane
incumbent preys with probability `x/(1 − x)` in the small market to raise the posterior to
`1/2`, the entrant then enters the big market with probability `1/3`, and the entrant's total
payoff is `3 − 8x`. -/
theorem csFirst_small {x : ℝ} (hx0 : 0 < x) (hx : x < 1 / 2) (s : CSFirst 1 2 x) :
    s.q = 1 / 2 ∧ s.y = x / (1 - x) ∧ s.sP.e = 1 / 3 ∧ s.entVal = 3 - 8 * x := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hAe : s.sA.e = 1 := csLast_e_one h2 (by norm_num) s.sA
  have hAv : s.sA.softVal = 0 := by rw [csLast_softVal h2, hAe]; ring
  have hPv : s.sP.softVal = (1 - s.sP.e) * (3 / 2) := by rw [csLast_softVal h2]; ring
  have hy0 : 0 < s.y := by
    by_contra h
    have hy : s.y = 0 := le_antisymm (not_lt.mp h) s.hy.1
    have hq : s.q = 1 := by
      have := s.bayes; rw [hy] at this
      have h3 : (s.q - 1) * x = 0 := by linarith
      rcases mul_eq_zero.mp h3 with h | h
      · linarith
      · linarith
    have he := csLast_e_zero h2 (by rw [hq]; norm_num) s.sP
    have := s.softLt (by rw [hy]; norm_num)
    rw [hAv, hPv, he] at this; linarith
  have hy1 : s.y < 1 := by
    by_contra h
    have hy : s.y = 1 := le_antisymm s.hy.2 (not_lt.mp h)
    have hq : s.q = x := by have := s.bayes; rw [hy] at this; linarith
    have he := csLast_e_one h2 (by rw [hq]; exact hx) s.sP
    have := s.softPos (by rw [hy]; norm_num)
    rw [hAv, hPv, he] at this; linarith
  have a1 := s.softPos hy0
  have a2 := s.softLt hy1
  rw [hAv, hPv] at a1 a2
  have he : s.sP.e = 1 / 3 := by linarith
  have hyP := csLast_y h2 s.sP
  have g1 := s.sP.entPos (by rw [he]; norm_num)
  have g2 := s.sP.entLt (by rw [he]; norm_num)
  rw [hyP, csGain_zero] at g1 g2
  have hq : s.q = 1 / 2 := by linarith
  have hP : x + (1 - x) * s.y = 2 * x := by
    have := s.bayes; rw [hq] at this; linarith
  have hyv : s.y = x / (1 - x) := by
    rw [eq_div_iff (by linarith)]; linarith
  refine ⟨hq, hyv, he, ?_⟩
  have hAent : s.sA.entVal = 2 := by rw [csLast_entVal h2]; norm_num
  have hPent : s.sP.entVal = 0 := by rw [csLast_entVal h2, hq]; norm_num
  rw [CSFirst.entVal, hAent, hPent]
  unfold csGain
  linear_combination (-4) * hP

/-- **Review Exercise 39, decreasing stakes** (Tirole, p. 471). A perfect Bayesian equilibrium
of the two-period, two-market chain store with prior `x` that the incumbent always preys: in
period 1 the entrant enters the big market (probability `pB`), the small one (`pS`) or neither
(`pO`); `big`, `small` are the continuation equilibria after entering the big / small market;
after staying out, in period 2 the entrant picks the big market with probability `r`
(`outB`, `outS` the play there); each choice is optimal given the continuation payoffs. -/
structure CSChain (x : ℝ) where
  /-- Probability of entering the big market in period 1. -/
  pB : ℝ
  /-- Probability of entering the small market in period 1. -/
  pS : ℝ
  /-- Probability of entering no market in period 1. -/
  pO : ℝ
  /-- After staying out, probability of choosing the big market in period 2. -/
  r : ℝ
  pB_nonneg : 0 ≤ pB
  pS_nonneg : 0 ≤ pS
  pO_nonneg : 0 ≤ pO
  sum_one : pB + pS + pO = 1
  hr : r ∈ Set.Icc (0 : ℝ) 1
  /-- Big market first. -/
  big : CSFirst 2 1 x
  /-- Small market first. -/
  small : CSFirst 1 2 x
  /-- Big market in period 2 after staying out. -/
  outB : CSLast 2 x
  /-- Small market in period 2 after staying out. -/
  outS : CSLast 1 x
  rPos : 0 < r → outS.entVal ≤ outB.entVal
  rLt : r < 1 → outB.entVal ≤ outS.entVal
  optB : 0 < pB → small.entVal ≤ big.entVal ∧
    r * outB.entVal + (1 - r) * outS.entVal ≤ big.entVal
  optS : 0 < pS → big.entVal ≤ small.entVal ∧
    r * outB.entVal + (1 - r) * outS.entVal ≤ small.entVal
  optO : 0 < pO → big.entVal ≤ r * outB.entVal + (1 - r) * outS.entVal ∧
    small.entVal ≤ r * outB.entVal + (1 - r) * outS.entVal

/-- **Review Exercise 39 (iii)** (Tirole, p. 471): the entrant's continuation values for
`0 < x < 1/2`: big market first `3 − 5x`, small market first `3 − 8x`, staying out (then the
big market) `2(1 − 2x)`. -/
theorem review_exercise_39_iii_values {x : ℝ} (hx0 : 0 < x) (hx : x < 1 / 2) (E : CSChain x) :
    E.big.entVal = 3 - 5 * x ∧ E.small.entVal = 3 - 8 * x ∧ E.r = 1 ∧
      E.r * E.outB.entVal + (1 - E.r) * E.outS.entVal = 2 * (1 - 2 * x) := by
  have hB : E.outB.entVal = 2 * (1 - 2 * x) := by
    rw [csLast_entVal (by norm_num), max_eq_right (by linarith)]
  have hS : E.outS.entVal = 1 - 2 * x := by
    rw [csLast_entVal one_pos, max_eq_right (by linarith)]; ring
  have hr : E.r = 1 := by
    by_contra h
    have := E.rLt (lt_of_le_of_ne E.hr.2 h)
    rw [hB, hS] at this; linarith
  refine ⟨(csFirst_big E.big).2.2.2, (csFirst_small hx0 hx E.small).2.2.2, hr, ?_⟩
  rw [hr, hB]; ring

/-- **Review Exercise 39 (iii)** (Tirole, p. 471). With `0 < x₁ < 1/2`, in every PBE the entrant
enters the big market in the first period (`pB = 1`); the sane incumbent acquiesces there; in
the second period the entrant enters the small market for sure after acquiescence and stays
out after predation (which reveals the incumbent that always preys). -/
theorem review_exercise_39_iii {x : ℝ} (hx0 : 0 < x) (hx : x < 1 / 2) (E : CSChain x) :
    E.pB = 1 ∧ E.big.y = 0 ∧ E.big.sA.e = 1 ∧ E.big.sP.e = 0 := by
  obtain ⟨hb, hs, _, ho⟩ := review_exercise_39_iii_values hx0 hx E
  have hS : E.pS = 0 := by
    by_contra h
    have := (E.optS (lt_of_le_of_ne E.pS_nonneg (Ne.symm h))).1
    rw [hb, hs] at this; linarith
  have hO : E.pO = 0 := by
    by_contra h
    have := (E.optO (lt_of_le_of_ne E.pO_nonneg (Ne.symm h))).1
    rw [hb, ho] at this; linarith
  obtain ⟨hy, hA, hP, _⟩ := csFirst_big E.big
  refine ⟨by linarith [E.sum_one], hy, hA, (hP hx0).2⟩

/-- **Review Exercise 39 (iii)** (Tirole, p. 471): for `0 < x < 1/2` a PBE exists (big market
first; small-market-first continuation with predation probability `x/(1 − x)` and big-market
entry probability `1/3`). -/
theorem review_exercise_39_iii_exists {x : ℝ} (hx0 : 0 < x) (hx : x < 1 / 2) :
    Nonempty (CSChain x) := by
  have hx1 : 0 < 1 - x := by linarith
  let bP : CSLast 1 1 := csLastOf 1 1 0 one_pos ⟨le_rfl, zero_le_one⟩
    (fun h => absurd h (lt_irrefl 0)) (fun _ => by norm_num)
  let bA : CSLast 1 0 := csLastOf 1 0 1 one_pos ⟨zero_le_one, le_rfl⟩
    (fun _ => by norm_num) (fun h => absurd h (lt_irrefl 1))
  have hbP : bP.softVal = 3 / 4 := by
    change 0 * (0 * (-1)) + (1 - 0) * (3 / 4 * 1) = (3 : ℝ) / 4; norm_num
  have hbA : bA.softVal = 0 := by
    change 1 * (0 * (-1)) + (1 - 1) * (3 / 4 * 1) = (0 : ℝ); norm_num
  let big : CSFirst 2 1 x := ⟨0, 1, ⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩, by ring, bP, bA,
    fun h => absurd h (lt_irrefl 0), fun _ => by rw [hbP, hbA]; norm_num⟩
  let sP : CSLast 2 (1 / 2) := csLastOf 2 (1 / 2) (1 / 3) (by norm_num) ⟨by norm_num, by norm_num⟩
    (fun _ => by norm_num) (fun _ => by norm_num)
  let sA : CSLast 2 0 := csLastOf 2 0 1 (by norm_num) ⟨zero_le_one, le_rfl⟩
    (fun _ => by norm_num) (fun h => absurd h (lt_irrefl 1))
  have hsP : sP.softVal = 1 := by
    change 1 / 3 * (0 * (-2)) + (1 - 1 / 3) * (3 / 4 * 2) = (1 : ℝ); norm_num
  have hsA : sA.softVal = 0 := by
    change 1 * (0 * (-2)) + (1 - 1) * (3 / 4 * 2) = (0 : ℝ); norm_num
  have hyv : x / (1 - x) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hx0.le hx1.le, by rw [div_le_one hx1]; linarith⟩
  let small : CSFirst 1 2 x := ⟨x / (1 - x), 1 / 2, hyv, ⟨by norm_num, by norm_num⟩,
    by field_simp; ring, sP, sA,
    fun _ => by rw [hsP, hsA]; norm_num, fun _ => by rw [hsP, hsA]; norm_num⟩
  let oB : CSLast 2 x := csLastOf 2 x 1 (by norm_num) ⟨zero_le_one, le_rfl⟩
    (fun _ => by linarith) (fun h => absurd h (lt_irrefl 1))
  let oS : CSLast 1 x := csLastOf 1 x 1 one_pos ⟨zero_le_one, le_rfl⟩
    (fun _ => by linarith) (fun h => absurd h (lt_irrefl 1))
  have hb : big.entVal = 3 - 5 * x := (csFirst_big big).2.2.2
  have hs : small.entVal = 3 - 8 * x := (csFirst_small hx0 hx small).2.2.2
  have hoB : oB.entVal = 2 * (1 - 2 * x) := by
    rw [csLast_entVal (by norm_num), max_eq_right (by linarith)]
  have hoS : oS.entVal = 1 - 2 * x := by
    rw [csLast_entVal one_pos, max_eq_right (by linarith)]; ring
  exact ⟨⟨1, 0, 0, 1, zero_le_one, le_rfl, le_rfl, by norm_num, ⟨zero_le_one, le_rfl⟩,
    big, small, oB, oS, fun _ => by rw [hoB, hoS]; linarith,
    fun h => absurd h (lt_irrefl 1),
    fun _ => ⟨by rw [hb, hs]; linarith, by rw [hb, hoB, hoS]; linarith⟩,
    fun h => absurd h (lt_irrefl 0), fun h => absurd h (lt_irrefl 0)⟩⟩

/-- **Review Exercise 39 (iii)**, the boundary `x₁ = 0` (Tirole, p. 471): the printed condition
`x₁ < 1/2` allows `x₁ = 0`, where both orders give the entrant `3`, and a PBE exists in which
the entrant enters the small market first. -/
theorem review_exercise_39_iii_zero : ∃ E : CSChain 0, E.pS = 1 := by
  let bP : CSLast 1 1 := csLastOf 1 1 0 one_pos ⟨le_rfl, zero_le_one⟩
    (fun h => absurd h (lt_irrefl 0)) (fun _ => by norm_num)
  let bA : CSLast 1 0 := csLastOf 1 0 1 one_pos ⟨zero_le_one, le_rfl⟩
    (fun _ => by norm_num) (fun h => absurd h (lt_irrefl 1))
  have hbP : bP.softVal = 3 / 4 := by
    change 0 * (0 * (-1)) + (1 - 0) * (3 / 4 * 1) = (3 : ℝ) / 4; norm_num
  have hbA : bA.softVal = 0 := by
    change 1 * (0 * (-1)) + (1 - 1) * (3 / 4 * 1) = (0 : ℝ); norm_num
  let big : CSFirst 2 1 0 := ⟨0, 1, ⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩, by ring, bP, bA,
    fun h => absurd h (lt_irrefl 0), fun _ => by rw [hbP, hbA]; norm_num⟩
  let sP : CSLast 2 0 := csLastOf 2 0 1 (by norm_num) ⟨zero_le_one, le_rfl⟩
    (fun _ => by norm_num) (fun h => absurd h (lt_irrefl 1))
  have hsP : sP.softVal = 0 := by
    change 1 * (0 * (-2)) + (1 - 1) * (3 / 4 * 2) = (0 : ℝ); norm_num
  let small : CSFirst 1 2 0 := ⟨0, 0, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, by ring,
    sP, sP, fun h => absurd h (lt_irrefl 0), fun _ => by rw [hsP]; norm_num⟩
  let oB : CSLast 2 0 := sP
  let oS : CSLast 1 0 := bA
  have hb : big.entVal = 3 := by rw [(csFirst_big big).2.2.2]; norm_num
  have hs : small.entVal = 3 := by
    change 1 * csGain 0 0 + (0 + (1 - 0) * 0) * sP.entVal + (1 - 0) * (1 - 0) * sP.entVal = 3
    rw [csLast_entVal (by norm_num), csGain_zero]; norm_num
  have hoB : oB.entVal = 2 := by
    change sP.entVal = 2
    rw [csLast_entVal (by norm_num)]; norm_num
  have hoS : oS.entVal = 1 := by
    change bA.entVal = 1
    rw [csLast_entVal one_pos]; norm_num
  exact ⟨⟨0, 1, 0, 1, le_rfl, zero_le_one, le_rfl, by norm_num, ⟨zero_le_one, le_rfl⟩,
    big, small, oB, oS, fun _ => by rw [hoB, hoS]; norm_num,
    fun h => absurd h (lt_irrefl 1),
    fun h => absurd h (lt_irrefl 0),
    fun _ => ⟨by rw [hb, hs], by rw [hs, hoB, hoS]; norm_num⟩,
    fun h => absurd h (lt_irrefl 0)⟩, rfl⟩

end TIO.GameTheoryManual

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Answer 11.3: Green-Laffont and the expected-externality mechanism, bridged to MWG Ch 23

Tirole, Answer 11.3 (p. 454), cites two results after the Groves mechanism of Exercise 11.3:
Green and Laffont (1977), no dominant-strategy mechanism implements the first best with a
balanced budget "in general"; and Arrow (1979), d'Aspremont and Gérard-Varet (1979), the first
best with a balanced budget is implementable in Bayesian equilibrium. Both are proved here from
MWG Chapter 23 (`MWGMechanismDesign`).

**Encoding.** Tirole's setting (`NashEquilibriumTwo`): consumers `I` (`n = |I|`), decisions `D`,
parameters `Θ`, consumer `i`'s utility `t_i + g_i(a, θ_i)`, cost `C(a)`, government budget
`∑_i t_i = T − C(a)`. MWG's quasilinear environment (Section 23.C) has utilities
`v_i(k, θ_i) + (m̄_i + τ_i)` and budget balance `∑_i τ_i = 0`. We split the cost and the
government's endowment equally: `v_i(a, θ_i) = g_i(a, θ_i) − C(a)/n` (`tioValuation`),
`τ_i = t_i + (C(a) − T)/n` (`tioNetTransfer`), `m̄_i = T/n`. Then
* MWG utility equals Tirole utility exactly (`qlU_tio`);
* `∑_i v_i(a, θ_i) = ∑_i g_i(a, θ_i) − C(a)`, so MWG's (23.C.7) is Tirole's first best
  (`efficientProject_tio_iff`);
* `∑_i τ_i = 0` iff `∑_i t_i = T − C(a)` (`budgetBalanced_tio_iff`);
* truth-telling is dominant in Tirole's sense iff MWG strategy-proofness holds
  (`strategyProof_tio_iff`), and Tirole's Groves transfers are MWG's (23.C.8) with
  `h_i = K_i − T/n` (`tio_grovesTransfer_eq`).

The split of `C` and `T` is a bookkeeping choice: any shares summing to `C(a)` and `T` give the
same objects; equal shares keep the encoding symmetric.

**Results.**
* `answer_11_3_green_laffont` (MWG Proposition 23.C.6): with at least two consumers, at least
  two decisions and every valuation function `a ↦ g_i(a, θ_i)` possible for each consumer, no
  dominant-strategy truthful mechanism implementing the first best balances the government
  budget. This is Tirole's "in general": it fails for EVERY environment of this rich class (not
  merely for some). `answer_11_3_green_laffont_groves`: in particular Tirole's Groves mechanism,
  whatever the constants `K_i`; `answer_11_3_rich_instance`: the rich class is nonempty.
* `answer_11_3_green_laffont_differentiable` (MWG, p. 882): the differentiable form, with two
  consumers, `a ∈ ℝ`, types in nondegenerate intervals, `∂²g_i/∂a² < 0`, `C'' ≥ 0`,
  `∂²g_i/∂a∂θ_i ≠ 0` (`SmoothPublicGood`); it fails for every such environment.
* `answer_11_3_agv` (MWG `agv_exPostEfficient_bic`): with independent types the
  expected-externality mechanism `tioAGVTransfer` implements the first best, is Bayesian
  incentive compatible, and satisfies `∑_i t_i = T − C(a)` for every `T`;
  `answer_11_3_agv_finite` with finitely many types (no integrability hypotheses), and
  `answer_11_3_agv_instance` a concrete two-consumer instance.
-/

namespace TIO.GameTheoryManual

open Function Finset MeasureTheory

variable {I D Θ : Type*} [Fintype I]

/-! ### The encoding of Tirole's setting in MWG's quasilinear environment -/

/-- **Answer 11.3** (Tirole, p. 454), encoding. Consumer `i`'s MWG valuation of decision `a`:
his benefit net of an equal share of the cost, `v_i(a, θ_i) = g_i(a, θ_i) − C(a)/n`. -/
noncomputable def tioValuation (g : I → D → Θ → ℝ) (C : D → ℝ) : I → D → Θ → ℝ :=
  fun i a θi => g i a θi - C a / Fintype.card I

/-- **Answer 11.3** (Tirole, p. 454), encoding. Consumer `i`'s MWG net transfer: Tirole's
`t_i(θ)` plus his equal share of the cost of `a*(θ)` minus his share of the endowment `T`,
`τ_i(θ) = t_i(θ) + (C(a*(θ)) − T)/n`. -/
noncomputable def tioNetTransfer (C : D → ℝ) (T : ℝ) (aStar : (I → Θ) → D)
    (t : (I → Θ) → I → ℝ) : (I → Θ) → I → ℝ :=
  fun θ i => t θ i + (C (aStar θ) - T) / Fintype.card I

/-- **Answer 11.3** (Tirole, p. 454), encoding. With `m̄_i = T/n`, MWG's quasilinear utility of
the outcome `(a*(θ'), τ(θ'))` is Tirole's utility `t_i(θ') + g_i(a*(θ'), θ_i)`. -/
theorem qlU_tio (g : I → D → Θ → ℝ) (C : D → ℝ) (T : ℝ) (aStar : (I → Θ) → D)
    (t : (I → Θ) → I → ℝ) (i : I) (θ' : I → Θ) (θi : Θ) :
    MWG.MechanismDesign.qlU (Θ := fun _ : I => Θ) (tioValuation g C)
        (fun _ => T / Fintype.card I) i (aStar θ', tioNetTransfer C T aStar t θ') θi =
      t θ' i + g i (aStar θ') θi := by
  simp only [MWG.MechanismDesign.qlU, tioValuation, tioNetTransfer]
  ring

/-- **Answer 11.3** (Tirole, p. 454), encoding. The total MWG valuation is Tirole's net social
surplus: `∑_i v_i(a, θ_i) = ∑_i g_i(a, θ_i) − C(a)`. -/
theorem sum_tioValuation [Nonempty I] (g : I → D → Θ → ℝ) (C : D → ℝ) (θ : I → Θ) (a : D) :
    ∑ i, tioValuation g C i a (θ i) = grovesSurplus g C θ a := by
  have hn : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [tioValuation, grovesSurplus, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- **Answer 11.3** (Tirole, p. 454), encoding. MWG's efficient project rule (23.C.7) for the
valuations `tioValuation` is Tirole's first-best rule (Exercise 11.3 (i)). -/
theorem efficientProject_tio_iff [Nonempty I] (g : I → D → Θ → ℝ) (C : D → ℝ)
    (aStar : (I → Θ) → D) :
    MWG.MechanismDesign.EfficientProject (Θ := fun _ : I => Θ) (tioValuation g C) aStar ↔
      IsOptimalRule g C aStar := by
  simp only [MWG.MechanismDesign.EfficientProject, IsOptimalRule, sum_tioValuation]

/-- **Answer 11.3** (Tirole, p. 454), encoding. MWG's budget balance (23.C.12) for the net
transfers is Tirole's government budget constraint `∑_i t_i(θ) = T − C(a*(θ))`. -/
theorem budgetBalanced_tio_iff [Nonempty I] (C : D → ℝ) (T : ℝ) (aStar : (I → Θ) → D)
    (t : (I → Θ) → I → ℝ) :
    MWG.MechanismDesign.BudgetBalanced (Θ := fun _ : I => Θ) (tioNetTransfer C T aStar t) ↔
      ∀ θ, ∑ i, t θ i = T - C (aStar θ) := by
  have hn : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have e : ∀ θ, ∑ i, tioNetTransfer C T aStar t θ i = ∑ i, t θ i - (T - C (aStar θ)) := by
    intro θ
    simp only [tioNetTransfer, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    field_simp
    ring
  simp only [MWG.MechanismDesign.BudgetBalanced, e, sub_eq_zero]

/-- **Exercise 11.3 (ii)** (Tirole, p. 427), the dominant-strategy property for an arbitrary
mechanism `(a*, t)`: whatever the others announce, consumer `i` of parameter `θ_i` cannot gain
by announcing `x` instead of `θ_i`. -/
def TruthDominant [DecidableEq I] (g : I → D → Θ → ℝ) (aStar : (I → Θ) → D)
    (t : (I → Θ) → I → ℝ) : Prop :=
  ∀ i (θ : I → Θ) (x : Θ),
    t (update θ i x) i + g i (aStar (update θ i x)) (θ i) ≤ t θ i + g i (aStar θ) (θ i)

/-- **Answer 11.3** (Tirole, p. 454), encoding. Tirole's dominant-strategy truth-telling is MWG's
strategy-proofness (Definition 23.C.3) of the encoded social choice function. -/
theorem strategyProof_tio_iff [DecidableEq I] (g : I → D → Θ → ℝ) (C : D → ℝ) (T : ℝ)
    (aStar : (I → Θ) → D) (t : (I → Θ) → I → ℝ) :
    MWG.MechanismDesign.StrategyProof (Θ := fun _ : I => Θ)
        (MWG.MechanismDesign.qlU (tioValuation g C) (fun _ => T / Fintype.card I))
        (fun θ => (aStar θ, tioNetTransfer C T aStar t θ)) ↔ TruthDominant g aStar t := by
  simp only [MWG.MechanismDesign.StrategyProof, TruthDominant, qlU_tio]

/-- **Exercise 11.3 (ii)** and **Answer 11.3** (Tirole, pp. 427, 454), encoding. Tirole's Groves
transfers `t_i = K_i + ∑_{j≠i} g_j(a*, θ̃_j) − C(a*)` are, in net terms, MWG's Groves transfers
(23.C.8) for the valuations `tioValuation`, with `h_i(θ₋ᵢ) = K_i − T/n`. -/
theorem tio_grovesTransfer_eq [DecidableEq I] [Nonempty I] (g : I → D → Θ → ℝ) (C : D → ℝ)
    (T : ℝ) (aStar : (I → Θ) → D) (K : I → ℝ) (θ : I → Θ) (i : I) :
    tioNetTransfer C T aStar (fun θ' j => grovesTransfer g C aStar K j θ') θ i =
      MWG.MechanismDesign.grovesTransfer (Θ := fun _ : I => Θ) (tioValuation g C) aStar
        (fun j _ => K j - T / Fintype.card I) θ i := by
  have hn : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hc : ((univ.erase i).card : ℝ) = Fintype.card I - 1 := by
    rw [card_erase_of_mem (mem_univ i), card_univ,
      Nat.cast_sub (Nat.one_le_iff_ne_zero.2 Fintype.card_ne_zero), Nat.cast_one]
  simp only [tioNetTransfer, grovesTransfer, MWG.MechanismDesign.grovesTransfer, tioValuation,
    sum_sub_distrib, sum_const, nsmul_eq_mul, hc]
  field_simp
  ring

/-! ### Green-Laffont (1977): no balanced budget in dominant strategies -/

/-- **Answer 11.3** (Tirole, p. 454): Green and Laffont (1977), via MWG Proposition 23.C.6. Suppose
there are at least two consumers and two decisions `a₀ ≠ a₁`, and every valuation function
`D → ℝ` is `a ↦ g_i(a, θ_i)` for some parameter `θ_i` of consumer `i` (the class in which MWG
prove the theorem). Then no mechanism `(a*, t)` that implements the first best `a*` with
truth-telling as a dominant strategy balances the government budget `∑_i t_i = T − C(a*)`, for
any `T` and any cost function `C`. -/
theorem answer_11_3_green_laffont [DecidableEq I] (hI : 2 ≤ Fintype.card I) {a₀ a₁ : D}
    (ha : a₀ ≠ a₁) (g : I → D → Θ → ℝ) (C : D → ℝ) (T : ℝ)
    (hrich : ∀ i (w : D → ℝ), ∃ θi : Θ, ∀ a, g i a θi = w a) {aStar : (I → Θ) → D}
    (hopt : IsOptimalRule g C aStar) {t : (I → Θ) → I → ℝ} (hDS : TruthDominant g aStar t) :
    ¬∀ θ, ∑ i, t θ i = T - C (aStar θ) := by
  have : Nonempty I := Fintype.card_pos_iff.1 (by omega)
  rw [← budgetBalanced_tio_iff]
  refine MWG.MechanismDesign.proposition_23_C_6 hI ha (fun _ => T / Fintype.card I)
    (fun i w => ?_) ((efficientProject_tio_iff g C aStar).2 hopt)
    ((strategyProof_tio_iff g C T aStar t).2 hDS)
  obtain ⟨θi, hθi⟩ := hrich i fun a => w a + C a / Fintype.card I
  exact ⟨θi, fun a => by simp only [tioValuation, hθi]; ring⟩

/-- **Answer 11.3** (Tirole, p. 454), for the Groves mechanism of Exercise 11.3 (ii): in the rich
class of `answer_11_3_green_laffont`, the Groves transfers never balance the government budget,
whatever the constants `K_i` (compare `exercise_11_3_budget_not_balanced`, one example). -/
theorem answer_11_3_green_laffont_groves [DecidableEq I] (hI : 2 ≤ Fintype.card I) {a₀ a₁ : D}
    (ha : a₀ ≠ a₁) (g : I → D → Θ → ℝ) (C : D → ℝ) (T : ℝ)
    (hrich : ∀ i (w : D → ℝ), ∃ θi : Θ, ∀ a, g i a θi = w a) {aStar : (I → Θ) → D}
    (hopt : IsOptimalRule g C aStar) (K : I → ℝ) :
    ¬∀ θ, ∑ i, grovesTransfer g C aStar K i θ = T - C (aStar θ) :=
  answer_11_3_green_laffont hI ha g C T hrich hopt fun i θ x => by
    have := exercise_11_3_ii g C hopt K i (θ i) θ x
    rw [update_eq_self] at this
    simpa only [grovesUtility] using this

/-- **Answer 11.3** (Tirole, p. 454), non-vacuity of `answer_11_3_green_laffont`: with
parameters `θ_i ∈ D → ℝ` and `g_i(a, θ_i) = θ_i(a)`, the richness hypothesis holds, and with
finitely many decisions a first-best rule exists. -/
theorem answer_11_3_rich_instance [Finite D] [Nonempty D] (C : D → ℝ) :
    (∀ (i : I) (w : D → ℝ), ∃ θi : D → ℝ, ∀ a, (fun (_ : I) a (θi : D → ℝ) => θi a) i a θi = w a) ∧
      ∃ aStar : (I → D → ℝ) → D, IsOptimalRule (fun (_ : I) a (θi : D → ℝ) => θi a) C aStar :=
  ⟨fun _ w => ⟨w, fun _ => rfl⟩, exists_isOptimalRule _ C⟩

/-! ### Green-Laffont in the differentiable case -/

/-- **Answer 11.3** (Tirole, p. 454), the smooth public-good environment of MWG's differentiable
case (p. 881): `a ∈ ℝ`, `θ_i ∈ ℝ`; `g_i` has continuous partials `∂g_i/∂a`, `∂²g_i/∂a²`,
`∂²g_i/∂a∂θ_i` with `∂²g_i/∂a² < 0` and `∂²g_i/∂a∂θ_i ≠ 0`; `C` has continuous `C'`, `C''`
with `C'' ≥ 0`. -/
structure SmoothPublicGood (I : Type*) where
  /-- The benefit `g_i(a, θ_i)`. -/
  g : I → ℝ → ℝ → ℝ
  /-- `∂g_i/∂a`. -/
  ga : I → ℝ → ℝ → ℝ
  /-- `∂²g_i/∂a²`. -/
  gaa : I → ℝ → ℝ → ℝ
  /-- `∂²g_i/∂a∂θ_i`. -/
  gaθ : I → ℝ → ℝ → ℝ
  /-- The cost `C(a)`. -/
  C : ℝ → ℝ
  /-- `C'`. -/
  Ca : ℝ → ℝ
  /-- `C''`. -/
  Caa : ℝ → ℝ
  hasDerivAt_g : ∀ i x θ, HasDerivAt (fun y => g i y θ) (ga i x θ) x
  hasDerivAt_ga : ∀ i x θ, HasDerivAt (fun y => ga i y θ) (gaa i x θ) x
  hasDerivAt_gaθ : ∀ i x θ, HasDerivAt (fun s => ga i x s) (gaθ i x θ) θ
  hasDerivAt_C : ∀ x, HasDerivAt C (Ca x) x
  hasDerivAt_Ca : ∀ x, HasDerivAt Ca (Caa x) x
  continuous_ga : ∀ i, Continuous fun p : ℝ × ℝ => ga i p.1 p.2
  continuous_gaa : ∀ i, Continuous fun p : ℝ × ℝ => gaa i p.1 p.2
  continuous_gaθ : ∀ i, Continuous fun p : ℝ × ℝ => gaθ i p.1 p.2
  continuous_Ca : Continuous Ca
  continuous_Caa : Continuous Caa
  gaa_neg : ∀ i x θ, gaa i x θ < 0
  Caa_nonneg : ∀ x, 0 ≤ Caa x
  gaθ_ne : ∀ i x θ, gaθ i x θ ≠ 0

/-- **Answer 11.3** (Tirole, p. 454), encoding. A smooth public-good environment is an instance of
MWG's differentiable case (`SmallTypeEnv`) with valuations `v_i(a, θ_i) = g_i(a, θ_i) − C(a)/n`. -/
noncomputable def SmoothPublicGood.toSmallTypeEnv (P : SmoothPublicGood I) :
    MWG.MechanismDesign.SmallTypeEnv I where
  v := tioValuation P.g P.C
  vk := fun i x θ => P.ga i x θ - P.Ca x / Fintype.card I
  vkk := fun i x θ => P.gaa i x θ - P.Caa x / Fintype.card I
  vkθ := P.gaθ
  hasDerivAt_v := fun i x θ => (P.hasDerivAt_g i x θ).sub ((P.hasDerivAt_C x).div_const _)
  hasDerivAt_vk := fun i x θ => (P.hasDerivAt_ga i x θ).sub ((P.hasDerivAt_Ca x).div_const _)
  hasDerivAt_vkθ := fun i x θ => (P.hasDerivAt_gaθ i x θ).sub_const _
  continuous_vk := fun i =>
    (P.continuous_ga i).sub ((P.continuous_Ca.comp continuous_fst).div_const _)
  continuous_vkk := fun i =>
    (P.continuous_gaa i).sub ((P.continuous_Caa.comp continuous_fst).div_const _)
  continuous_vkθ := P.continuous_gaθ
  vkk_neg := fun i x θ => by
    have := P.gaa_neg i x θ
    have : 0 ≤ P.Caa x / Fintype.card I := div_nonneg (P.Caa_nonneg x) (Nat.cast_nonneg _)
    linarith
  vkθ_ne := P.gaθ_ne

/-- **Answer 11.3** (Tirole, p. 454): Green and Laffont (1977) in the differentiable case, via
MWG `differentiable_case_no_budget_balance` (p. 882). Two consumers, a smooth public-good
environment, parameters in nondegenerate intervals `θ_i ∈ [θ̲_i, θ̄_i]`. If the decision rule
`a*` is first best on the box, the mechanism `(a*, t)` makes truth-telling dominant on the box,
and `a*` and the transfers `t_i` are differentiable, then the government budget
`∑_i t_i = T − C(a*)` is not balanced on the box. (MWG need the net transfers
`t_i + (C(a*) − T)/2` to be differentiable; differentiability of `a*` gives that from that of
`t_i`.) -/
theorem answer_11_3_green_laffont_differentiable (P : SmoothPublicGood (Fin 2))
    {lo hi : Fin 2 → ℝ} (hlt : ∀ i, lo i < hi i) (T : ℝ) {aStar : (Fin 2 → ℝ) → ℝ}
    (hopt : ∀ θ, MWG.MechanismDesign.InBox lo hi θ →
      ∀ a, grovesSurplus P.g P.C θ a ≤ grovesSurplus P.g P.C θ (aStar θ))
    (ha : Differentiable ℝ aStar) {t : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (ht : ∀ i, Differentiable ℝ fun θ => t θ i)
    (hDS : ∀ i θ, MWG.MechanismDesign.InBox lo hi θ → ∀ s ∈ Set.Icc (lo i) (hi i),
      t (update θ i s) i + P.g i (aStar (update θ i s)) (θ i) ≤ t θ i + P.g i (aStar θ) (θ i)) :
    ¬∀ θ, MWG.MechanismDesign.InBox lo hi θ → ∑ i, t θ i = T - P.C (aStar θ) := by
  intro hBB
  have hC : Differentiable ℝ P.C := fun x => (P.hasDerivAt_C x).differentiableAt
  refine MWG.MechanismDesign.differentiable_case_no_budget_balance P.toSmallTypeEnv hlt
    (k := aStar) (t := tioNetTransfer P.C T aStar t) (fun θ hθ x => ?_) (fun i => ?_)
    (fun i θ hθ s hs => ?_) (fun θ hθ => ?_)
  · have e := sum_tioValuation P.g P.C θ
    simp only [SmoothPublicGood.toSmallTypeEnv]
    rw [e, e]
    exact hopt θ hθ x
  · exact (ht i).add (by fun_prop)
  · have := hDS i θ hθ s hs
    simp only [SmoothPublicGood.toSmallTypeEnv, tioValuation, tioNetTransfer]
    ring_nf
    ring_nf at this
    linarith
  · simp only [tioNetTransfer, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hBB θ hθ]
    simp only [Fintype.card_fin]
    ring

/-! ### Arrow, d'Aspremont-Gérard-Varet (1979): the expected-externality mechanism -/


variable [DecidableEq I] [MeasurableSpace Θ]

/-- **Answer 11.3** (Tirole, p. 454): the expected-externality (Arrow, d'Aspremont-Gérard-Varet)
mechanism in Tirole's terms. Consumer `i` receives the expected benefit, net of cost shares, of
the others at the first best when he announces `θ̃_i` and they tell the truth, minus
`1/(n − 1)` of the others' such terms (MWG (23.D.8)-(23.D.9)), adjusted by
`−(C(a*(θ̃)) − T)/n` so that the government budget reads `∑_i t_i = T − C(a*)`. -/
noncomputable def tioAGVTransfer (P : Measure (I → Θ)) (g : I → D → Θ → ℝ) (C : D → ℝ) (T : ℝ)
    (aStar : (I → Θ) → D) : (I → Θ) → I → ℝ :=
  fun θ i => MWG.MechanismDesign.agvTransfer (Θ := fun _ : I => Θ) P (tioValuation g C) aStar
      (MWG.MechanismDesign.agvH P (tioValuation g C) aStar) θ i -
    (C (aStar θ) - T) / Fintype.card I

omit [DecidableEq I] [MeasurableSpace Θ] in
/-- `tioNetTransfer` undoes the adjustment by `(C(a*) − T)/n`: the net transfers of any `t` of the
form `τ_i − (C(a*) − T)/n` are `τ`. -/
theorem tioNetTransfer_sub (C : D → ℝ) (T : ℝ) (aStar : (I → Θ) → D)
    (τ : (I → Θ) → I → ℝ) :
    tioNetTransfer C T aStar (fun θ i => τ θ i - (C (aStar θ) - T) / Fintype.card I) = τ := by
  funext θ i
  simp only [tioNetTransfer]
  ring

/-- **Answer 11.3** (Tirole, p. 454): Arrow (1979) and d'Aspremont-Gérard-Varet (1979), via MWG
`agv_exPostEfficient_bic` (Section 23.D, pp. 885-887). With at least two consumers and
independent parameters (`θ_i ∼ μ_i` independently; each consumer's belief about the others is
the product prior whatever his own parameter), the expected-externality mechanism
`tioAGVTransfer` with the first-best rule `a*`:
* implements the first best ex post: `a*(θ)` maximises `∑_i g_i(a, θ_i) − C(a)`;
* balances the government budget: `∑_i t_i(θ) = T − C(a*(θ))` for all `θ` (for every `T`);
* is Bayesian incentive compatible: announcing `θ_i` maximises consumer `i`'s expected utility
  `E[t_i(θ̃_i, θ₋ᵢ) + g_i(a*(θ̃_i, θ₋ᵢ), θ_i)]` when the others tell the truth.
The hypotheses `hint`, `hξ` say that the expectations defining the mechanism exist (MWG's
integrability hypotheses for the valuations `tioValuation`); they hold automatically with
finitely many parameters (`answer_11_3_agv_finite`). -/
theorem answer_11_3_agv (hI : 2 ≤ Fintype.card I) (μ : I → Measure Θ)
    [∀ i, IsProbabilityMeasure (μ i)] (g : I → D → Θ → ℝ) (C : D → ℝ) (T : ℝ)
    {aStar : (I → Θ) → D} (hopt : IsOptimalRule g C aStar)
    (hint : ∀ i (a θi : Θ) j, Integrable
      (fun θ' => tioValuation g C j (aStar (update θ' i a)) (update θ' i θi j))
      (Measure.pi μ))
    (hξ : ∀ j : I, Integrable (fun θ : I → Θ => MWG.MechanismDesign.expectedExternality
      (Θ := fun _ : I => Θ) (Measure.pi μ) (tioValuation g C) aStar j (θ j)) (Measure.pi μ)) :
    IsOptimalRule g C aStar ∧
      (∀ θ, ∑ i, tioAGVTransfer (Measure.pi μ) g C T aStar θ i = T - C (aStar θ)) ∧
      ∀ i (θi x : Θ),
        ∫ θ, (tioAGVTransfer (Measure.pi μ) g C T aStar (update θ i x) i +
            g i (aStar (update θ i x)) θi) ∂Measure.pi μ ≤
          ∫ θ, (tioAGVTransfer (Measure.pi μ) g C T aStar (update θ i θi) i +
            g i (aStar (update θ i θi)) θi) ∂Measure.pi μ := by
  have : Nonempty I := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨-, hBB, hBIC⟩ := MWG.MechanismDesign.agv_exPostEfficient_bic hI (Measure.pi μ)
    (fun _ => T / Fintype.card I) ((efficientProject_tio_iff g C aStar).2 hopt) hint hξ
  have hnet : tioNetTransfer C T aStar (tioAGVTransfer (Measure.pi μ) g C T aStar) =
      MWG.MechanismDesign.agvTransfer (Θ := fun _ : I => Θ) (Measure.pi μ) (tioValuation g C)
        aStar (MWG.MechanismDesign.agvH (Measure.pi μ) (tioValuation g C) aStar) :=
    tioNetTransfer_sub C T aStar _
  refine ⟨hopt, (budgetBalanced_tio_iff C T aStar _).1 ?_, fun i θi x => ?_⟩
  · rw [hnet]; exact hBB
  · have h := hBIC i θi x
    simp only [MWG.MechanismDesign.indepBeliefs] at h
    have e : ∀ θ' : I → Θ, MWG.MechanismDesign.qlU (Θ := fun _ : I => Θ) (tioValuation g C)
        (fun _ => T / Fintype.card I) i (aStar θ',
          MWG.MechanismDesign.agvTransfer (Θ := fun _ : I => Θ) (Measure.pi μ)
            (tioValuation g C) aStar
            (MWG.MechanismDesign.agvH (Measure.pi μ) (tioValuation g C) aStar) θ') θi =
        tioAGVTransfer (Measure.pi μ) g C T aStar θ' i + g i (aStar θ') θi := by
      intro θ'
      have := qlU_tio g C T aStar (tioAGVTransfer (Measure.pi μ) g C T aStar) i θ' θi
      rwa [hnet] at this
    simpa only [e] using h

/-- **Answer 11.3** (Tirole, p. 454), the finite case (MWG `agv_finite`, p. 887). With finitely
many parameters and at least two consumers, independent parameters, and the first-best rule
`a*`, the expected-externality mechanism implements the first best, balances the government
budget `∑_i t_i = T − C(a*)` and is Bayesian incentive compatible; no integrability hypotheses
are needed. -/
theorem answer_11_3_agv_finite [Finite Θ] [MeasurableSingletonClass Θ]
    (hI : 2 ≤ Fintype.card I) (μ : I → Measure Θ) [∀ i, IsProbabilityMeasure (μ i)]
    (g : I → D → Θ → ℝ) (C : D → ℝ) (T : ℝ) {aStar : (I → Θ) → D}
    (hopt : IsOptimalRule g C aStar) :
    IsOptimalRule g C aStar ∧
      (∀ θ, ∑ i, tioAGVTransfer (Measure.pi μ) g C T aStar θ i = T - C (aStar θ)) ∧
      ∀ i (θi x : Θ),
        ∫ θ, (tioAGVTransfer (Measure.pi μ) g C T aStar (update θ i x) i +
            g i (aStar (update θ i x)) θi) ∂Measure.pi μ ≤
          ∫ θ, (tioAGVTransfer (Measure.pi μ) g C T aStar (update θ i θi) i +
            g i (aStar (update θ i θi)) θi) ∂Measure.pi μ :=
  answer_11_3_agv hI μ g C T hopt (fun _ _ _ _ => Integrable.of_finite)
    fun _ => Integrable.of_finite


/-- **Answer 11.3** (Tirole, p. 454), a concrete instance of `answer_11_3_agv_finite`: two
consumers, a project `a ∈ {no, yes}` (`Bool`) of cost `C(yes) = 3/2`, `C(no) = 0`, each consumer
valuing the project `1` if his parameter is high and `0` if low (`θ_i ∈ Bool`), parameters
independent and uniform, `T = 0`. A first-best rule exists, and for it the expected-externality
mechanism balances the budget `∑_i t_i = −C(a*)` and is Bayesian incentive compatible. -/
theorem answer_11_3_agv_instance :
    let g : Fin 2 → Bool → Bool → ℝ := fun _ a θi => if a && θi then 1 else 0
    let C : Bool → ℝ := fun a => if a then 3 / 2 else 0
    let μ : Fin 2 → Measure Bool := fun _ => (PMF.uniformOfFintype Bool).toMeasure
    ∃ aStar : (Fin 2 → Bool) → Bool, IsOptimalRule g C aStar ∧
      (∀ θ, ∑ i, tioAGVTransfer (Measure.pi μ) g C 0 aStar θ i = 0 - C (aStar θ)) ∧
      ∀ i (θi x : Bool),
        ∫ θ, (tioAGVTransfer (Measure.pi μ) g C 0 aStar (update θ i x) i +
            g i (aStar (update θ i x)) θi) ∂Measure.pi μ ≤
          ∫ θ, (tioAGVTransfer (Measure.pi μ) g C 0 aStar (update θ i θi) i +
            g i (aStar (update θ i θi)) θi) ∂Measure.pi μ := by
  intro g C μ
  obtain ⟨aStar, hopt⟩ := exists_isOptimalRule g C
  exact ⟨aStar, answer_11_3_agv_finite (by simp) μ g C 0 hopt⟩

end TIO.GameTheoryManual

set_option linter.style.longLine false
#print axioms TIO.GameTheoryManual.g1Out
#print axioms TIO.GameTheoryManual.g1React
#print axioms TIO.GameTheoryManual.g1U₁
#print axioms TIO.GameTheoryManual.g1U₂
#print axioms TIO.GameTheoryManual.figure_11_3_game1
#print axioms TIO.GameTheoryManual.game1
#print axioms TIO.GameTheoryManual.g2U₁
#print axioms TIO.GameTheoryManual.g2U₂
#print axioms TIO.GameTheoryManual.figure_11_3_game2
#print axioms TIO.GameTheoryManual.game2
#print axioms TIO.GameTheoryManual.claim_11_1_a
#print axioms TIO.GameTheoryManual.claim_11_1_game2_strategies
#print axioms TIO.GameTheoryManual.g1TermPay
#print axioms TIO.GameTheoryManual.game1Tree
#print axioms TIO.GameTheoryManual.game2Tree
#print axioms TIO.GameTheoryManual.game2TreeReversed
#print axioms TIO.GameTheoryManual.claim_11_1_information_sets
#print axioms TIO.GameTheoryManual.claim_11_1_same_actions
#print axioms TIO.GameTheoryManual.claim_11_1_strategy_counts
#print axioms TIO.GameTheoryManual.game1Tree_no_nature
#print axioms TIO.GameTheoryManual.game1Tree_root_player
#print axioms TIO.GameTheoryManual.game1Tree_second_player
#print axioms TIO.GameTheoryManual.game1Tree_terminals
#print axioms TIO.GameTheoryManual.game1Tree_payoff
#print axioms TIO.GameTheoryManual.g1Profile
#print axioms TIO.GameTheoryManual.claim_11_1_b_game1
#print axioms TIO.GameTheoryManual.game2Tree_terminals
#print axioms TIO.GameTheoryManual.claim_11_1_b_game2
#print axioms TIO.GameTheoryManual.game2TreeReversed_terminals
#print axioms TIO.GameTheoryManual.footnote_11_3
#print axioms TIO.GameTheoryManual.g3Out
#print axioms TIO.GameTheoryManual.g3React
#print axioms TIO.GameTheoryManual.g3U₁
#print axioms TIO.GameTheoryManual.g3U₂
#print axioms TIO.GameTheoryManual.game3
#print axioms TIO.GameTheoryManual.g3Nodes
#print axioms TIO.GameTheoryManual.g3Info
#print axioms TIO.GameTheoryManual.g3TermPay
#print axioms TIO.GameTheoryManual.game3Tree
#print axioms TIO.GameTheoryManual.exercise_11_1_i
#print axioms TIO.GameTheoryManual.game3Tree_terminals
#print axioms TIO.GameTheoryManual.game3Tree_root_player
#print axioms TIO.GameTheoryManual.game3Tree_second_player
#print axioms TIO.GameTheoryManual.game3Tree_payoff
#print axioms TIO.GameTheoryManual.exercise_11_1_ii
#print axioms TIO.GameTheoryManual.g3Profile
#print axioms TIO.GameTheoryManual.g3TermPay_cell
#print axioms TIO.GameTheoryManual.exercise_11_1_ii_bridge
#print axioms TIO.GameTheoryManual.claim_11_1_mixed
#print axioms TIO.GameTheoryManual.footnote_11_6
#print axioms TIO.GameTheoryManual.game3Tree_perfectRecall
#print axioms TIO.GameTheoryManual.footnote_11_6_games
#print axioms TIO.GameTheoryManual.IsTNash
#print axioms TIO.GameTheoryManual.isTNash_iff
#print axioms TIO.GameTheoryManual.IsTMixedNash
#print axioms TIO.GameTheoryManual.isTMixedNash_iff
#print axioms TIO.GameTheoryManual.claim_11_2_g
#print axioms TIO.GameTheoryManual.IsTDominated
#print axioms TIO.GameTheoryManual.isTDominated_iff
#print axioms TIO.GameTheoryManual.claim_11_2_a
#print axioms TIO.GameTheoryManual.claim_11_2_b
#print axioms TIO.GameTheoryManual.claim_11_2_c
#print axioms TIO.GameTheoryManual.tpdU₁
#print axioms TIO.GameTheoryManual.tpdU₂
#print axioms TIO.GameTheoryManual.claim_11_2_d
#print axioms TIO.GameTheoryManual.claim_11_2_e
#print axioms TIO.GameTheoryManual.claim_11_2_m_game2
#print axioms TIO.GameTheoryManual.claim_11_2_m_game1
#print axioms TIO.GameTheoryManual.footnote_11_9
#print axioms TIO.GameTheoryManual.exercise_11_4
#print axioms TIO.GameTheoryManual.tmpU₁
#print axioms TIO.GameTheoryManual.tmpU₂
#print axioms TIO.GameTheoryManual.halfHalf
#print axioms TIO.GameTheoryManual.isMixedStrategy_halfHalf
#print axioms TIO.GameTheoryManual.claim_11_2_f_no_pure
#print axioms TIO.GameTheoryManual.claim_11_2_f
#print axioms TIO.GameTheoryManual.claim_11_2_f_unique
#print axioms TIO.GameTheoryManual.bosU₁
#print axioms TIO.GameTheoryManual.bosU₂
#print axioms TIO.GameTheoryManual.bosX
#print axioms TIO.GameTheoryManual.bosY
#print axioms TIO.GameTheoryManual.claim_11_2_h
#print axioms TIO.GameTheoryManual.bos_cases
#print axioms TIO.GameTheoryManual.ne_vec_two_eq_iff
#print axioms TIO.GameTheoryManual.claim_11_2_h_all
#print axioms TIO.GameTheoryManual.claim_11_2_h_no_superior
#print axioms TIO.GameTheoryManual.ne_concave_isMax_iff_deriv_eq_zero
#print axioms TIO.GameTheoryManual.claim_11_2_i
#print axioms TIO.GameTheoryManual.claim_11_2_i_counterexample
#print axioms TIO.GameTheoryManual.dbProfit
#print axioms TIO.GameTheoryManual.dbGame
#print axioms TIO.GameTheoryManual.claim_11_2_j
#print axioms TIO.GameTheoryManual.claim_11_2_k
#print axioms TIO.GameTheoryManual.claim_11_2_l
#print axioms TIO.GameTheoryManual.claim_11_2_l_b_zero
#print axioms TIO.GameTheoryManual.maxOther
#print axioms TIO.GameTheoryManual.IsHighestBidderRule
#print axioms TIO.GameTheoryManual.exists_highestBidderRule
#print axioms TIO.GameTheoryManual.spaPayoff
#print axioms TIO.GameTheoryManual.spaGame
#print axioms TIO.GameTheoryManual.spa_nonempty_ne
#print axioms TIO.GameTheoryManual.le_maxOther
#print axioms TIO.GameTheoryManual.exists_eq_maxOther
#print axioms TIO.GameTheoryManual.maxOther_update
#print axioms TIO.GameTheoryManual.maxOther_const
#print axioms TIO.GameTheoryManual.spaPayoff_le
#print axioms TIO.GameTheoryManual.spaPayoff_truthful
#print axioms TIO.GameTheoryManual.exercise_11_2_i
#print axioms TIO.GameTheoryManual.exercise_11_2_i_weaklyDominant
#print axioms TIO.GameTheoryManual.exercise_11_2_ii
#print axioms TIO.GameTheoryManual.exercise_11_2_iii
#print axioms TIO.GameTheoryManual.grovesSurplus
#print axioms TIO.GameTheoryManual.exercise_11_3_i
#print axioms TIO.GameTheoryManual.IsOptimalRule
#print axioms TIO.GameTheoryManual.exists_isOptimalRule
#print axioms TIO.GameTheoryManual.grovesTransfer
#print axioms TIO.GameTheoryManual.grovesUtility
#print axioms TIO.GameTheoryManual.grovesUtility_eq
#print axioms TIO.GameTheoryManual.exercise_11_3_ii
#print axioms TIO.GameTheoryManual.exercise_11_3_ii_firstBest
#print axioms TIO.GameTheoryManual.exercise_11_3_budget_not_balanced
#print axioms TIO.GameTheoryManual.ne_chord_gt_of_strictAnti
#print axioms TIO.GameTheoryManual.ne_chord_lt_of_strictAnti
#print axioms TIO.GameTheoryManual.PGHyp
#print axioms TIO.GameTheoryManual.PGHyp.mk
#print axioms TIO.GameTheoryManual.PGHyp.zero
#print axioms TIO.GameTheoryManual.PGHyp.deriv
#print axioms TIO.GameTheoryManual.PGHyp.deriv2
#print axioms TIO.GameTheoryManual.PGHyp.dg_pos
#print axioms TIO.GameTheoryManual.PGHyp.ddg_neg
#print axioms TIO.GameTheoryManual.PGHyp.dg_zero
#print axioms TIO.GameTheoryManual.PGHyp.limit
#print axioms TIO.GameTheoryManual.PGHyp.strictAnti
#print axioms TIO.GameTheoryManual.PGHyp.continuous
#print axioms TIO.GameTheoryManual.PGHyp.exists_lt
#print axioms TIO.GameTheoryManual.PGHyp.existsUnique_root
#print axioms TIO.GameTheoryManual.PGHyp.sub_id_lt
#print axioms TIO.GameTheoryManual.PGHyp.bestReply_iff
#print axioms TIO.GameTheoryManual.pgGame
#print axioms TIO.GameTheoryManual.pg_sum_update_coe
#print axioms TIO.GameTheoryManual.exercise_11_6
#print axioms TIO.GameTheoryManual.exercise_11_6_multiplicity
#print axioms TIO.GameTheoryManual.pgWelfare
#print axioms TIO.GameTheoryManual.PGHyp.welfare_increases
#print axioms TIO.GameTheoryManual.exercise_11_6_too_little
#print axioms TIO.GameTheoryManual.answer_11_6_optimum
#print axioms TIO.GameTheoryManual.answer_11_6_no_optimum
#print axioms TIO.GameTheoryManual.ne_kkt_halfLine
#print axioms TIO.GameTheoryManual.fcGame
#print axioms TIO.GameTheoryManual.IsSupply
#print axioms TIO.GameTheoryManual.isSupply_unique
#print axioms TIO.GameTheoryManual.footnote_11_39_i
#print axioms TIO.GameTheoryManual.footnote_11_39_i_unique
#print axioms TIO.GameTheoryManual.fc_sum_update
#print axioms TIO.GameTheoryManual.footnote_11_39_i_exists
#print axioms TIO.GameTheoryManual.footnote_11_39_i_exists_instance
#print axioms TIO.GameTheoryManual.hvGame
#print axioms TIO.GameTheoryManual.footnote_11_39_ii
#print axioms TIO.GameTheoryManual.footnote_11_39_ii_total
#print axioms TIO.GameTheoryManual.leftNb
#print axioms TIO.GameTheoryManual.rightNb
#print axioms TIO.GameTheoryManual.coLocated
#print axioms TIO.GameTheoryManual.hotShare
#print axioms TIO.GameTheoryManual.nearer_iff_of_lt
#print axioms TIO.GameTheoryManual.hotShare_area
#print axioms TIO.GameTheoryManual.hot_sup'_univ_eq
#print axioms TIO.GameTheoryManual.hot_inf'_univ_eq
#print axioms TIO.GameTheoryManual.hotShare_leftmost
#print axioms TIO.GameTheoryManual.hotShare_rightmost
#print axioms TIO.GameTheoryManual.hotShare_cluster
#print axioms TIO.GameTheoryManual.hotGame
#print axioms TIO.GameTheoryManual.hot_coe_update_icc
#print axioms TIO.GameTheoryManual.hot_leftmost_deviation
#print axioms TIO.GameTheoryManual.hot_rightmost_deviation
#print axioms TIO.GameTheoryManual.hot_leave_cluster
#print axioms TIO.GameTheoryManual.hot_two_share
#print axioms TIO.GameTheoryManual.exercise_11_5_i
#print axioms TIO.GameTheoryManual.hot_fin3_third
#print axioms TIO.GameTheoryManual.exercise_11_5_ii
#print axioms TIO.GameTheoryManual.peTree
#print axioms TIO.GameTheoryManual.game1Tree_eq_peTree
#print axioms TIO.GameTheoryManual.peTree_perfectInformation
#print axioms TIO.GameTheoryManual.peTree_decisionNodes
#print axioms TIO.GameTheoryManual.peTree_player
#print axioms TIO.GameTheoryManual.peTree_cont
#print axioms TIO.GameTheoryManual.peTree_assemble
#print axioms TIO.GameTheoryManual.peTree_cont_terminal
#print axioms TIO.GameTheoryManual.pe_binary_opt
#print axioms TIO.GameTheoryManual.peTree_isSPNE_iff
#print axioms TIO.GameTheoryManual.peTree_beh
#print axioms TIO.GameTheoryManual.claim_11_3_a
#print axioms TIO.GameTheoryManual.game1_pureMoves_isSPNE_iff
#print axioms TIO.GameTheoryManual.claim_11_3_a_threat
#print axioms TIO.GameTheoryManual.figure_11_7
#print axioms TIO.GameTheoryManual.kuhn_algorithm
#print axioms TIO.GameTheoryManual.definition_subgame
#print axioms TIO.GameTheoryManual.claim_11_3_b
#print axioms TIO.GameTheoryManual.definition_perfect_equilibrium
#print axioms TIO.GameTheoryManual.claim_11_3_c
#print axioms TIO.GameTheoryManual.claim_11_3_c_game1
#print axioms TIO.GameTheoryManual.definition_perfect_information
#print axioms TIO.GameTheoryManual.claim_11_3_d
#print axioms TIO.GameTheoryManual.claim_11_3_d_game1
#print axioms TIO.GameTheoryManual.g1ModOut
#print axioms TIO.GameTheoryManual.g1ModTermPay
#print axioms TIO.GameTheoryManual.g1mU₁
#print axioms TIO.GameTheoryManual.g1mU₂
#print axioms TIO.GameTheoryManual.g1mU_table
#print axioms TIO.GameTheoryManual.claim_11_3_e
#print axioms TIO.GameTheoryManual.g1AgentPay
#print axioms TIO.GameTheoryManual.g1AgentNF
#print axioms TIO.GameTheoryManual.claim_11_3_f
#print axioms TIO.GameTheoryManual.stR2
#print axioms TIO.GameTheoryManual.stProfit1
#print axioms TIO.GameTheoryManual.stP1
#print axioms TIO.GameTheoryManual.stR2_gap
#print axioms TIO.GameTheoryManual.claim_11_3_g
#print axioms TIO.GameTheoryManual.st_den_pos
#print axioms TIO.GameTheoryManual.stP1_mul
#print axioms TIO.GameTheoryManual.stProfit1_gap_any
#print axioms TIO.GameTheoryManual.stP1_gap
#print axioms TIO.GameTheoryManual.claim_11_3_h
#print axioms TIO.GameTheoryManual.IsStackelbergPE
#print axioms TIO.GameTheoryManual.example_11_3_1
#print axioms TIO.GameTheoryManual.stPN
#print axioms TIO.GameTheoryManual.st_price_gaps
#print axioms TIO.GameTheoryManual.claim_11_3_i
#print axioms TIO.GameTheoryManual.tirBargain
#print axioms TIO.GameTheoryManual.tirBargain_share
#print axioms TIO.GameTheoryManual.claim_11_3_j
#print axioms TIO.GameTheoryManual.finP_one_eq
#print axioms TIO.GameTheoryManual.exercise_11_7
#print axioms TIO.GameTheoryManual.rubStat
#print axioms TIO.GameTheoryManual.claim_11_3_k
#print axioms TIO.GameTheoryManual.claim_11_3_l
#print axioms TIO.GameTheoryManual.claim_11_3_m
#print axioms TIO.GameTheoryManual.claim_11_3_n
#print axioms TIO.GameTheoryManual.exercise_11_8
#print axioms TIO.GameTheoryManual.tirVbar
#print axioms TIO.GameTheoryManual.tirVlow
#print axioms TIO.GameTheoryManual.tirWset
#print axioms TIO.GameTheoryManual.tir_spnePayoffs_bdd
#print axioms TIO.GameTheoryManual.tir_lo
#print axioms TIO.GameTheoryManual.tir_hi
#print axioms TIO.GameTheoryManual.eq_11_24
#print axioms TIO.GameTheoryManual.eq_11_25
#print axioms TIO.GameTheoryManual.eq_11_26
#print axioms TIO.GameTheoryManual.eq_11_27
#print axioms TIO.GameTheoryManual.eq_11_28
#print axioms TIO.GameTheoryManual.eq_11_29
#print axioms TIO.GameTheoryManual.answer_11_8
#print axioms TIO.GameTheoryManual.inspOut
#print axioms TIO.GameTheoryManual.inspTermPay
#print axioms TIO.GameTheoryManual.exercise_11_9_i
#print axioms TIO.GameTheoryManual.inspTreeII
#print axioms TIO.GameTheoryManual.exercise_11_9_ii_tree
#print axioms TIO.GameTheoryManual.inspU₁
#print axioms TIO.GameTheoryManual.inspU₂
#print axioms TIO.GameTheoryManual.inspU_eq
#print axioms TIO.GameTheoryManual.inspMix
#print axioms TIO.GameTheoryManual.exercise_11_9_ii
#print axioms TIO.GameTheoryManual.exercise_11_9_ii_penalty
#print axioms TIO.GameTheoryManual.scaleNF
#print axioms TIO.GameTheoryManual.mixedPayoff_scaleNF
#print axioms TIO.GameTheoryManual.isMixedNash_scaleNF
#print axioms TIO.GameTheoryManual.claim_11_3_p
#print axioms TIO.GameTheoryManual.tpd_unique_mixed_nash
#print axioms TIO.GameTheoryManual.claim_11_3_o
#print axioms TIO.GameTheoryManual.seqU
#print axioms TIO.GameTheoryManual.seqProfile
#print axioms TIO.GameTheoryManual.osValue_seqProfile
#print axioms TIO.GameTheoryManual.footnote_11_12
#print axioms TIO.GameTheoryManual.tbkU
#print axioms TIO.GameTheoryManual.tbkStage
#print axioms TIO.GameTheoryManual.tbkW
#print axioms TIO.GameTheoryManual.tbkPlay
#print axioms TIO.GameTheoryManual.tbkProfile
#print axioms TIO.GameTheoryManual.tbkW_bound
#print axioms TIO.GameTheoryManual.footnote_11_12_stage
#print axioms TIO.GameTheoryManual.tbk_hu
#print axioms TIO.GameTheoryManual.tbk_value_long
#print axioms TIO.GameTheoryManual.tbk_value_one
#print axioms TIO.GameTheoryManual.footnote_11_12_many
#print axioms TIO.GameTheoryManual.tpdG
#print axioms TIO.GameTheoryManual.tpdU_bound
#print axioms TIO.GameTheoryManual.tpdG_bound
#print axioms TIO.GameTheoryManual.tFink
#print axioms TIO.GameTheoryManual.tFinkForever
#print axioms TIO.GameTheoryManual.claim_11_3_q_a
#print axioms TIO.GameTheoryManual.tClean
#print axioms TIO.GameTheoryManual.tGrim
#print axioms TIO.GameTheoryManual.tGrim_play_clean
#print axioms TIO.GameTheoryManual.tGrim_play_dirty
#print axioms TIO.GameTheoryManual.tClean_cons
#print axioms TIO.GameTheoryManual.tGrim_value_clean
#print axioms TIO.GameTheoryManual.tGrim_value_dirty
#print axioms TIO.GameTheoryManual.tGrim_spe_iff
#print axioms TIO.GameTheoryManual.claim_11_3_q_b
#print axioms TIO.GameTheoryManual.footnote_11_10
#print axioms TIO.GameTheoryManual.claim_11_3_r
#print axioms TIO.GameTheoryManual.footnote_11_13_minimax
#print axioms TIO.GameTheoryManual.footnote_11_13
#print axioms TIO.GameTheoryManual.footnote_11_13_pd
#print axioms TIO.GameTheoryManual.footnote_11_13_pd_ir
#print axioms TIO.GameTheoryManual.footnote_11_13_counterexample
#print axioms TIO.GameTheoryManual.tCondProb
#print axioms TIO.GameTheoryManual.condPayoff_eq_tCondProb
#print axioms TIO.GameTheoryManual.IsTBayesEq
#print axioms TIO.GameTheoryManual.isTBayesEq_iff
#print axioms TIO.GameTheoryManual.bePlay_update_update
#print axioms TIO.GameTheoryManual.typeGain_update_self
#print axioms TIO.GameTheoryManual.isBNE_iff_typeGain
#print axioms TIO.GameTheoryManual.bayesAgentForm
#print axioms TIO.GameTheoryManual.agentForm_curry_update
#print axioms TIO.GameTheoryManual.claim_11_4_a
#print axioms TIO.GameTheoryManual.claim_11_4_exists
#print axioms TIO.GameTheoryManual.T4
#print axioms TIO.GameTheoryManual.t4θ
#print axioms TIO.GameTheoryManual.t4_sum
#print axioms TIO.GameTheoryManual.g4Pay
#print axioms TIO.GameTheoryManual.figure_11_8
#print axioms TIO.GameTheoryManual.figure_11_8_player1
#print axioms TIO.GameTheoryManual.game4
#print axioms TIO.GameTheoryManual.game4_isPrior
#print axioms TIO.GameTheoryManual.game4_typeGain_zero
#print axioms TIO.GameTheoryManual.game4_typeGain_one
#print axioms TIO.GameTheoryManual.claim_11_4_b
#print axioms TIO.GameTheoryManual.claim_11_4_b_unique
#print axioms TIO.GameTheoryManual.c2t
#print axioms TIO.GameTheoryManual.c2par
#print axioms TIO.GameTheoryManual.cournot2
#print axioms TIO.GameTheoryManual.cournot2_isPrior
#print axioms TIO.GameTheoryManual.cournot2_typeGain_zero
#print axioms TIO.GameTheoryManual.cournot2_typeGain_one
#print axioms TIO.GameTheoryManual.be_quad_br
#print axioms TIO.GameTheoryManual.claim_11_4_c
#print axioms TIO.GameTheoryManual.claim_11_4_d
#print axioms TIO.GameTheoryManual.claim_11_4_d_threePlayer
#print axioms TIO.GameTheoryManual.IsTSymBayesEq
#print axioms TIO.GameTheoryManual.be_integral_congr_off
#print axioms TIO.GameTheoryManual.be_step_integral
#print axioms TIO.GameTheoryManual.be_step_integral_nonpos
#print axioms TIO.GameTheoryManual.be_step_integral_ge
#print axioms TIO.GameTheoryManual.be_unif_step
#print axioms TIO.GameTheoryManual.fbWin
#print axioms TIO.GameTheoryManual.fbPay
#print axioms TIO.GameTheoryManual.claim_11_4_e
#print axioms TIO.GameTheoryManual.claim_11_4_f
#print axioms TIO.GameTheoryManual.fbPay_half
#print axioms TIO.GameTheoryManual.claim_11_4_g
#print axioms TIO.GameTheoryManual.claim_11_4_g_mwg
#print axioms TIO.GameTheoryManual.claim_11_4_g_linear_unique
#print axioms TIO.GameTheoryManual.powDens
#print axioms TIO.GameTheoryManual.powDens_cdf
#print axioms TIO.GameTheoryManual.powDens_intervalIntegrable
#print axioms TIO.GameTheoryManual.fbBelow
#print axioms TIO.GameTheoryManual.fbTie
#print axioms TIO.GameTheoryManual.fbTie_eq_zero
#print axioms TIO.GameTheoryManual.fbPayN
#print axioms TIO.GameTheoryManual.fbBidN
#print axioms TIO.GameTheoryManual.fbBelow_linear
#print axioms TIO.GameTheoryManual.fb_core
#print axioms TIO.GameTheoryManual.exercise_11_10
#print axioms TIO.GameTheoryManual.exercise_11_10_limit
#print axioms TIO.GameTheoryManual.answer_11_10_foc
#print axioms TIO.GameTheoryManual.answer_11_10
#print axioms TIO.GameTheoryManual.fb_ode_unique
#print axioms TIO.GameTheoryManual.footnote_11_18_unique
#print axioms TIO.GameTheoryManual.footnote_11_18_unique_instance
#print axioms TIO.GameTheoryManual.exercise_11_10_unique
#print axioms TIO.GameTheoryManual.exercise_11_10_unique_instance
#print axioms TIO.GameTheoryManual.cvPay
#print axioms TIO.GameTheoryManual.cvCondMean
#print axioms TIO.GameTheoryManual.cvCondMean_eq
#print axioms TIO.GameTheoryManual.cv_integral_affine
#print axioms TIO.GameTheoryManual.cvPay_range
#print axioms TIO.GameTheoryManual.exercise_11_11_ii
#print axioms TIO.GameTheoryManual.exercise_11_11_i
#print axioms TIO.GameTheoryManual.exercise_11_11_i_not_strict
#print axioms TIO.GameTheoryManual.cvPay_id
#print axioms TIO.GameTheoryManual.exercise_11_11_iii
#print axioms TIO.GameTheoryManual.answer_11_11_iii
#print axioms TIO.GameTheoryManual.footnote_11_40
#print axioms TIO.GameTheoryManual.cvWinProb
#print axioms TIO.GameTheoryManual.fbWin_antitone
#print axioms TIO.GameTheoryManual.footnote_11_40_auction
#print axioms TIO.GameTheoryManual.gdU₁
#print axioms TIO.GameTheoryManual.gdU₂
#print axioms TIO.GameTheoryManual.figure_11_9
#print axioms TIO.GameTheoryManual.claim_11_4_h
#print axioms TIO.GameTheoryManual.gdInvProb
#print axioms TIO.GameTheoryManual.gdPay
#print axioms TIO.GameTheoryManual.gdStar
#print axioms TIO.GameTheoryManual.gdInvProb_star
#print axioms TIO.GameTheoryManual.claim_11_4_i
#print axioms TIO.GameTheoryManual.claim_11_4_j
#print axioms TIO.GameTheoryManual.fbWinN
#print axioms TIO.GameTheoryManual.fbWinN_zero
#print axioms TIO.GameTheoryManual.fbWinN_ge
#print axioms TIO.GameTheoryManual.fbWinN_pos
#print axioms TIO.GameTheoryManual.fbWinN_lt
#print axioms TIO.GameTheoryManual.fbWinN_one
#print axioms TIO.GameTheoryManual.powDens_nonneg
#print axioms TIO.GameTheoryManual.fb_indic_integrable
#print axioms TIO.GameTheoryManual.fbBelow_nonneg
#print axioms TIO.GameTheoryManual.fbTie_nonneg
#print axioms TIO.GameTheoryManual.fbBelow_add_tie_le
#print axioms TIO.GameTheoryManual.fbBelow_mono
#print axioms TIO.GameTheoryManual.fbTie_witness
#print axioms TIO.GameTheoryManual.fbBelow_congr
#print axioms TIO.GameTheoryManual.fbTie_congr
#print axioms TIO.GameTheoryManual.fbBelow_eq_of_iff
#print axioms TIO.GameTheoryManual.fbTie_ge
#print axioms TIO.GameTheoryManual.fbBelow_eq_zero_of_lt
#print axioms TIO.GameTheoryManual.fbBelow_exists_pos
#print axioms TIO.GameTheoryManual.fb_envelope
#print axioms TIO.GameTheoryManual.fbBelow_add_tie_ge
#print axioms TIO.GameTheoryManual.fb_unique_core
#print axioms TIO.GameTheoryManual.fbPayNR
#print axioms TIO.GameTheoryManual.fbPayNR_of_strictMono
#print axioms TIO.GameTheoryManual.exercise_11_10_random_ties
#print axioms TIO.GameTheoryManual.exercise_11_10_unique_general
#print axioms TIO.GameTheoryManual.exercise_11_10_general_suff
#print axioms TIO.GameTheoryManual.exercise_11_10_unique_general_iff
#print axioms TIO.GameTheoryManual.exercise_11_10_bottom_type
#print axioms TIO.GameTheoryManual.exercise_11_10_ties_lose_pooling
#print axioms TIO.GameTheoryManual.fbPay_eq_fbPayNR
#print axioms TIO.GameTheoryManual.footnote_11_18_unique_general
#print axioms TIO.GameTheoryManual.footnote_11_18_unique_general_iff
#print axioms TIO.GameTheoryManual.footnote_11_18_bottom_type
#print axioms TIO.GameTheoryManual.BidDist
#print axioms TIO.GameTheoryManual.BidDist.mk
#print axioms TIO.GameTheoryManual.BidDist.nonneg_G
#print axioms TIO.GameTheoryManual.BidDist.nonneg_T
#print axioms TIO.GameTheoryManual.BidDist.le_one
#print axioms TIO.GameTheoryManual.BidDist.add_le
#print axioms TIO.GameTheoryManual.BidDist.witness
#print axioms TIO.GameTheoryManual.BidDist.tie_ge
#print axioms TIO.GameTheoryManual.BidDist.rank
#print axioms TIO.GameTheoryManual.BidDist.below_ge
#print axioms TIO.GameTheoryManual.BidDist.below_ge_lt
#print axioms TIO.GameTheoryManual.BidDist.below_union
#print axioms TIO.GameTheoryManual.BidDist.zero_of_ge
#print axioms TIO.GameTheoryManual.BidDist.gap
#print axioms TIO.GameTheoryManual.BidDist.left_lim
#print axioms TIO.GameTheoryManual.BidDist.right_lim
#print axioms TIO.GameTheoryManual.BidDist.exists_pos
#print axioms TIO.GameTheoryManual.fbBelowK
#print axioms TIO.GameTheoryManual.fbTieK
#print axioms TIO.GameTheoryManual.fbK_integrable
#print axioms TIO.GameTheoryManual.fb_real_eq_one
#print axioms TIO.GameTheoryManual.fb_real_eq_zero
#print axioms TIO.GameTheoryManual.fb_real_Iic
#print axioms TIO.GameTheoryManual.fbK_tendsto
#print axioms TIO.GameTheoryManual.bidDist_kernel
#print axioms TIO.GameTheoryManual.bidDist_pure
#print axioms TIO.GameTheoryManual.BidDist.mono
#print axioms TIO.GameTheoryManual.BidDist.left_cont
#print axioms TIO.GameTheoryManual.BidDist.continuous_of_noatom
#print axioms TIO.GameTheoryManual.fb_unique_core_rel
#print axioms TIO.GameTheoryManual.fb_eq_dirac
#print axioms TIO.GameTheoryManual.fbPayK
#print axioms TIO.GameTheoryManual.IsTSymMixedEq
#print axioms TIO.GameTheoryManual.exercise_11_10_mixed
#print axioms TIO.GameTheoryManual.footnote_11_18_mixed
#print axioms TIO.GameTheoryManual.exercise_11_10_mixed_instance
#print axioms TIO.GameTheoryManual.BidRel
#print axioms TIO.GameTheoryManual.AsymEq2
#print axioms TIO.GameTheoryManual.AsymEq2.mk
#print axioms TIO.GameTheoryManual.AsymEq2.dist
#print axioms TIO.GameTheoryManual.AsymEq2.dist'
#print axioms TIO.GameTheoryManual.AsymEq2.uses
#print axioms TIO.GameTheoryManual.AsymEq2.uses'
#print axioms TIO.GameTheoryManual.AsymEq2.best
#print axioms TIO.GameTheoryManual.AsymEq2.best'
#print axioms TIO.GameTheoryManual.AsymEq2.swap
#print axioms TIO.GameTheoryManual.fb_overbid
#print axioms TIO.GameTheoryManual.fb_asym_noatom
#print axioms TIO.GameTheoryManual.fb_asym_best
#print axioms TIO.GameTheoryManual.fb_asym_mono
#print axioms TIO.GameTheoryManual.fb_asym_flat
#print axioms TIO.GameTheoryManual.fb_asym_pos
#print axioms TIO.GameTheoryManual.fb_asym_order
#print axioms TIO.GameTheoryManual.fb_asym_rank
#print axioms TIO.GameTheoryManual.fb_asym_below
#print axioms TIO.GameTheoryManual.fb_asym_top
#print axioms TIO.GameTheoryManual.fb_asym_nogapL
#print axioms TIO.GameTheoryManual.fb_asym_nogapR
#print axioms TIO.GameTheoryManual.fb_asym_range
#print axioms TIO.GameTheoryManual.fb_asym_compare
#print axioms TIO.GameTheoryManual.fb_asym_not_lt
#print axioms TIO.GameTheoryManual.fb_asym_core
#print axioms TIO.GameTheoryManual.IsTAsymBayesEq2
#print axioms TIO.GameTheoryManual.IsTAsymMixedEq2
#print axioms TIO.GameTheoryManual.fbBidN_two
#print axioms TIO.GameTheoryManual.exercise_11_10_asym_two
#print axioms TIO.GameTheoryManual.footnote_11_18_asym
#print axioms TIO.GameTheoryManual.exercise_11_10_asym_two_instance
#print axioms TIO.GameTheoryManual.exercise_11_10_mixed_asym_two
#print axioms TIO.GameTheoryManual.footnote_11_18_mixed_asym
#print axioms TIO.GameTheoryManual.fbWinAsym
#print axioms TIO.GameTheoryManual.fbWinAsym_ge
#print axioms TIO.GameTheoryManual.fbWinAsym_le
#print axioms TIO.GameTheoryManual.fbWinAsym_nonneg
#print axioms TIO.GameTheoryManual.fbWinAsym_eq
#print axioms TIO.GameTheoryManual.fbWinAsym_term_pos
#print axioms TIO.GameTheoryManual.fbWinAsym_pos
#print axioms TIO.GameTheoryManual.fbWinAsym_lt
#print axioms TIO.GameTheoryManual.AsymEqN
#print axioms TIO.GameTheoryManual.AsymEqN.mk
#print axioms TIO.GameTheoryManual.AsymEqN.dist
#print axioms TIO.GameTheoryManual.AsymEqN.uses
#print axioms TIO.GameTheoryManual.AsymEqN.best
#print axioms TIO.GameTheoryManual.AsymEqN.jump
#print axioms TIO.GameTheoryManual.AsymEqN.below
#print axioms TIO.GameTheoryManual.AsymEqN.mono
#print axioms TIO.GameTheoryManual.fb_prod_zero_pigeon
#print axioms TIO.GameTheoryManual.fb_prod_pos_factor
#print axioms TIO.GameTheoryManual.fb_asymN_pos
#print axioms TIO.GameTheoryManual.fb_asymN_le
#print axioms TIO.GameTheoryManual.fb_asymN_noatom
#print axioms TIO.GameTheoryManual.fb_asymN_best
#print axioms TIO.GameTheoryManual.fb_asymN_Hmono
#print axioms TIO.GameTheoryManual.fb_asymN_Hpos
#print axioms TIO.GameTheoryManual.fb_asymN_mono
#print axioms TIO.GameTheoryManual.fb_asymN_flat
#print axioms TIO.GameTheoryManual.fb_asymN_order
#print axioms TIO.GameTheoryManual.fb_asymN_rank
#print axioms TIO.GameTheoryManual.fb_asymN_lt
#print axioms TIO.GameTheoryManual.fb_prod_split
#print axioms TIO.GameTheoryManual.fb_asymN_cmp
#print axioms TIO.GameTheoryManual.fb_asymN_flatk
#print axioms TIO.GameTheoryManual.fb_asymN_prop
#print axioms TIO.GameTheoryManual.fb_asymN_top
#print axioms TIO.GameTheoryManual.fb_asymN_zero
#print axioms TIO.GameTheoryManual.fb_asymN_equal
#print axioms TIO.GameTheoryManual.fb_asymN_core
#print axioms TIO.GameTheoryManual.fbPayAsym
#print axioms TIO.GameTheoryManual.fbPayAsymK
#print axioms TIO.GameTheoryManual.IsTAsymBayesEq
#print axioms TIO.GameTheoryManual.IsTAsymMixedEq
#print axioms TIO.GameTheoryManual.fbWinAsym_const
#print axioms TIO.GameTheoryManual.fbPayAsym_const
#print axioms TIO.GameTheoryManual.exercise_11_10_asym
#print axioms TIO.GameTheoryManual.exercise_11_10_asym_instance
#print axioms TIO.GameTheoryManual.exercise_11_10_mixed_asym
#print axioms TIO.GameTheoryManual.tStratOpt
#print axioms TIO.GameTheoryManual.tBayesBeliefs
#print axioms TIO.GameTheoryManual.IsTPBE
#print axioms TIO.GameTheoryManual.eq_11_1
#print axioms TIO.GameTheoryManual.eq_11_2
#print axioms TIO.GameTheoryManual.claim_11_5_fixedPoint
#print axioms TIO.GameTheoryManual.isTPBE_iff_isWeakPBE
#print axioms TIO.GameTheoryManual.remark_11_5_sequential
#print axioms TIO.GameTheoryManual.remark_11_5_spne
#print axioms TIO.GameTheoryManual.game6
#print axioms TIO.GameTheoryManual.figure_11_11
#print axioms TIO.GameTheoryManual.claim_11_5_c_dominant
#print axioms TIO.GameTheoryManual.claim_11_5_c
#print axioms TIO.GameTheoryManual.g5Pay
#print axioms TIO.GameTheoryManual.g5Info
#print axioms TIO.GameTheoryManual.game5Tree
#print axioms TIO.GameTheoryManual.figure_11_10
#print axioms TIO.GameTheoryManual.game5_assemble
#print axioms TIO.GameTheoryManual.game5_infoSet
#print axioms TIO.GameTheoryManual.game5_cont
#print axioms TIO.GameTheoryManual.game5_reach
#print axioms TIO.GameTheoryManual.game5_condPayoff
#print axioms TIO.GameTheoryManual.game5_beh
#print axioms TIO.GameTheoryManual.game5_dirac_beh
#print axioms TIO.GameTheoryManual.claim_11_5_a
#print axioms TIO.GameTheoryManual.footnote_11_21
#print axioms TIO.GameTheoryManual.footnote_11_21_printed_false
#print axioms TIO.GameTheoryManual.g5Belief
#print axioms TIO.GameTheoryManual.claim_11_5_b
#print axioms TIO.GameTheoryManual.claim_11_5_c_game5
#print axioms TIO.GameTheoryManual.RepParams
#print axioms TIO.GameTheoryManual.RepParams.mk
#print axioms TIO.GameTheoryManual.RepParams.D1
#print axioms TIO.GameTheoryManual.RepParams.P1
#print axioms TIO.GameTheoryManual.RepParams.M1
#print axioms TIO.GameTheoryManual.RepParams.D2
#print axioms TIO.GameTheoryManual.RepParams.P2
#print axioms TIO.GameTheoryManual.RepParams.δ
#print axioms TIO.GameTheoryManual.RepParams.p1
#print axioms TIO.GameTheoryManual.RepParams.hD2
#print axioms TIO.GameTheoryManual.RepParams.hP2
#print axioms TIO.GameTheoryManual.RepParams.hD1
#print axioms TIO.GameTheoryManual.RepParams.hM1
#print axioms TIO.GameTheoryManual.RepParams.hδ
#print axioms TIO.GameTheoryManual.RepParams.hp0
#print axioms TIO.GameTheoryManual.RepParams.hp1
#print axioms TIO.GameTheoryManual.repExample
#print axioms TIO.GameTheoryManual.repPrey
#print axioms TIO.GameTheoryManual.repAcc
#print axioms TIO.GameTheoryManual.repStay
#print axioms TIO.GameTheoryManual.IsRepPBE
#print axioms TIO.GameTheoryManual.repPBE_xA_zero
#print axioms TIO.GameTheoryManual.repPBE_separating_beliefs
#print axioms TIO.GameTheoryManual.eq_11_3
#print axioms TIO.GameTheoryManual.repPBE_pooling_beliefs
#print axioms TIO.GameTheoryManual.eq_11_4
#print axioms TIO.GameTheoryManual.claim_11_5_d
#print axioms TIO.GameTheoryManual.eq_11_4_iff
#print axioms TIO.GameTheoryManual.claim_11_5_e
#print axioms TIO.GameTheoryManual.repMuStar
#print axioms TIO.GameTheoryManual.repExit
#print axioms TIO.GameTheoryManual.repSigma
#print axioms TIO.GameTheoryManual.repPBE_hybrid_beliefs
#print axioms TIO.GameTheoryManual.claim_11_5_f
#print axioms TIO.GameTheoryManual.claim_11_5_f_exists
#print axioms TIO.GameTheoryManual.repExample_separating
#print axioms TIO.GameTheoryManual.csGain
#print axioms TIO.GameTheoryManual.CSStage
#print axioms TIO.GameTheoryManual.CSStage.mk
#print axioms TIO.GameTheoryManual.CSStage.e
#print axioms TIO.GameTheoryManual.CSStage.y
#print axioms TIO.GameTheoryManual.CSStage.q
#print axioms TIO.GameTheoryManual.CSStage.wP
#print axioms TIO.GameTheoryManual.CSStage.wA
#print axioms TIO.GameTheoryManual.CSStage.wO
#print axioms TIO.GameTheoryManual.CSStage.he
#print axioms TIO.GameTheoryManual.CSStage.hy
#print axioms TIO.GameTheoryManual.CSStage.hq
#print axioms TIO.GameTheoryManual.CSStage.bayes
#print axioms TIO.GameTheoryManual.CSStage.memP
#print axioms TIO.GameTheoryManual.CSStage.memA
#print axioms TIO.GameTheoryManual.CSStage.memO
#print axioms TIO.GameTheoryManual.CSStage.entPos
#print axioms TIO.GameTheoryManual.CSStage.entLt
#print axioms TIO.GameTheoryManual.CSStage.softPos
#print axioms TIO.GameTheoryManual.CSStage.softLt
#print axioms TIO.GameTheoryManual.CSStage.value
#print axioms TIO.GameTheoryManual.csVals
#print axioms TIO.GameTheoryManual.csVals_zero
#print axioms TIO.GameTheoryManual.mem_csVals_succ
#print axioms TIO.GameTheoryManual.exercise_11_12_i
#print axioms TIO.GameTheoryManual.zero_mem_csVals
#print axioms TIO.GameTheoryManual.CSBounds
#print axioms TIO.GameTheoryManual.csBounds_zero
#print axioms TIO.GameTheoryManual.csStage_wA
#print axioms TIO.GameTheoryManual.two_pow_ge_one
#print axioms TIO.GameTheoryManual.mul_two_pow_mono
#print axioms TIO.GameTheoryManual.csStage_gain_pos
#print axioms TIO.GameTheoryManual.csStage_gain_neg
#print axioms TIO.GameTheoryManual.csStage_entryVal
#print axioms TIO.GameTheoryManual.csBounds_succ
#print axioms TIO.GameTheoryManual.csBounds
#print axioms TIO.GameTheoryManual.exercise_11_12_ii
#print axioms TIO.GameTheoryManual.answer_11_12_soft_acquiesce
#print axioms TIO.GameTheoryManual.exercise_11_12_ii_one
#print axioms TIO.GameTheoryManual.answer_11_12_soft_prey
#print axioms TIO.GameTheoryManual.answer_11_12_soft_target
#print axioms TIO.GameTheoryManual.answer_11_12_algebra
#print axioms TIO.GameTheoryManual.answer_11_12_date_n_minus_2
#print axioms TIO.GameTheoryManual.figure_11_12
#print axioms TIO.GameTheoryManual.mem_csVals_of
#print axioms TIO.GameTheoryManual.cs_mem_1_1
#print axioms TIO.GameTheoryManual.cs_mem_1_half
#print axioms TIO.GameTheoryManual.cs_mem_1_c
#print axioms TIO.GameTheoryManual.cs_mem_2_half_one
#print axioms TIO.GameTheoryManual.cs_mem_2_half_quarter
#print axioms TIO.GameTheoryManual.cs_mem_2_c
#print axioms TIO.GameTheoryManual.cs_mem_3_half
#print axioms TIO.GameTheoryManual.cs_mem_3_c
#print axioms TIO.GameTheoryManual.csStage4
#print axioms TIO.GameTheoryManual.answer_11_12_false
#print axioms TIO.GameTheoryManual.answer_11_12_counterexample
#print axioms TIO.GameTheoryManual.csStage1
#print axioms TIO.GameTheoryManual.answer_11_12_false_one
#print axioms TIO.GameTheoryManual.answer_11_12_correct_n23
#print axioms TIO.GameTheoryManual.pb_if_pos
#print axioms TIO.GameTheoryManual.pb_if_neg
#print axioms TIO.GameTheoryManual.BargParams
#print axioms TIO.GameTheoryManual.BargParams.mk
#print axioms TIO.GameTheoryManual.BargParams.s
#print axioms TIO.GameTheoryManual.BargParams.bl
#print axioms TIO.GameTheoryManual.BargParams.bh
#print axioms TIO.GameTheoryManual.BargParams.δs
#print axioms TIO.GameTheoryManual.BargParams.δb
#print axioms TIO.GameTheoryManual.BargParams.hs
#print axioms TIO.GameTheoryManual.BargParams.hb
#print axioms TIO.GameTheoryManual.BargParams.hhalf
#print axioms TIO.GameTheoryManual.BargParams.hbl
#print axioms TIO.GameTheoryManual.BargParams.hδs0
#print axioms TIO.GameTheoryManual.BargParams.hδs1
#print axioms TIO.GameTheoryManual.BargParams.hδb0
#print axioms TIO.GameTheoryManual.BargParams.hδb1
#print axioms TIO.GameTheoryManual.bargExample
#print axioms TIO.GameTheoryManual.BargParams.bt
#print axioms TIO.GameTheoryManual.bAcc
#print axioms TIO.GameTheoryManual.secRev
#print axioms TIO.GameTheoryManual.bargU
#print axioms TIO.GameTheoryManual.BargBayes
#print axioms TIO.GameTheoryManual.IsBargPBE
#print axioms TIO.GameTheoryManual.claim_11_5_g
#print axioms TIO.GameTheoryManual.eq_11_5
#print axioms TIO.GameTheoryManual.claim_11_5_h
#print axioms TIO.GameTheoryManual.claim_11_5_i
#print axioms TIO.GameTheoryManual.secRev_bl
#print axioms TIO.GameTheoryManual.claim_11_5_j
#print axioms TIO.GameTheoryManual.claim_11_5_k
#print axioms TIO.GameTheoryManual.bt_gt
#print axioms TIO.GameTheoryManual.bargUstar
#print axioms TIO.GameTheoryManual.eq_11_6
#print axioms TIO.GameTheoryManual.bargPBE_p2_ge
#print axioms TIO.GameTheoryManual.bargPBE_p2_eq
#print axioms TIO.GameTheoryManual.bargPBE_U
#print axioms TIO.GameTheoryManual.claim_11_5_l
#print axioms TIO.GameTheoryManual.bargMu
#print axioms TIO.GameTheoryManual.bargPBE_of
#print axioms TIO.GameTheoryManual.claim_11_5_l_exists
#print axioms TIO.GameTheoryManual.claim_11_5_l_not_unique
#print axioms TIO.GameTheoryManual.claim_11_5_l_tie
#print axioms TIO.GameTheoryManual.bargTie
#print axioms TIO.GameTheoryManual.bargTie_tie
#print axioms TIO.GameTheoryManual.bargExample_offer
#print axioms TIO.GameTheoryManual.WarrParams
#print axioms TIO.GameTheoryManual.WarrParams.mk
#print axioms TIO.GameTheoryManual.WarrParams.u
#print axioms TIO.GameTheoryManual.WarrParams.I1
#print axioms TIO.GameTheoryManual.WarrParams.I2
#print axioms TIO.GameTheoryManual.WarrParams.ub
#print axioms TIO.GameTheoryManual.WarrParams.p0
#print axioms TIO.GameTheoryManual.WarrParams.Pl
#print axioms TIO.GameTheoryManual.WarrParams.Ph
#print axioms TIO.GameTheoryManual.WarrParams.mean
#print axioms TIO.GameTheoryManual.WarrParams.hconc
#print axioms TIO.GameTheoryManual.WarrParams.hmono
#print axioms TIO.GameTheoryManual.WarrParams.hI
#print axioms TIO.GameTheoryManual.WarrParams.hp0
#print axioms TIO.GameTheoryManual.WarrParams.hPl
#print axioms TIO.GameTheoryManual.WarrParams.hPlh
#print axioms TIO.GameTheoryManual.WarrParams.hPh
#print axioms TIO.GameTheoryManual.WarrParams.hmean
#print axioms TIO.GameTheoryManual.WarrParams.hprof
#print axioms TIO.GameTheoryManual.WarrParams.g0
#print axioms TIO.GameTheoryManual.WarrParams.c0
#print axioms TIO.GameTheoryManual.warrEU
#print axioms TIO.GameTheoryManual.warrProfit
#print axioms TIO.GameTheoryManual.warrPayoff
#print axioms TIO.GameTheoryManual.WarrBayes
#print axioms TIO.GameTheoryManual.IsWarrPBE
#print axioms TIO.GameTheoryManual.warrEU_mean
#print axioms TIO.GameTheoryManual.warrBayes_of_weights
#print axioms TIO.GameTheoryManual.warr_g0_pos
#print axioms TIO.GameTheoryManual.warr_cert
#print axioms TIO.GameTheoryManual.warr_jensen
#print axioms TIO.GameTheoryManual.warr_jensen_strict
#print axioms TIO.GameTheoryManual.warr_accept_bound
#print axioms TIO.GameTheoryManual.warr_accept_bound_strict
#print axioms TIO.GameTheoryManual.footnote_11_24
#print axioms TIO.GameTheoryManual.claim_11_5_n
#print axioms TIO.GameTheoryManual.WarrParetoOpt
#print axioms TIO.GameTheoryManual.claim_11_5_m
#print axioms TIO.GameTheoryManual.claim_11_5_o
#print axioms TIO.GameTheoryManual.claim_11_5_o_negative
#print axioms TIO.GameTheoryManual.warrPBE_accept
#print axioms TIO.GameTheoryManual.eq_11_7
#print axioms TIO.GameTheoryManual.eq_11_8
#print axioms TIO.GameTheoryManual.eq_11_9
#print axioms TIO.GameTheoryManual.eq_11_10
#print axioms TIO.GameTheoryManual.claim_11_5_p
#print axioms TIO.GameTheoryManual.claim_11_5_p_pbe
#print axioms TIO.GameTheoryManual.warrBeliefs
#print axioms TIO.GameTheoryManual.warrWorst
#print axioms TIO.GameTheoryManual.warrDecide
#print axioms TIO.GameTheoryManual.warrBeliefs_mem
#print axioms TIO.GameTheoryManual.warrBeliefs_sign
#print axioms TIO.GameTheoryManual.warrDecide_opt
#print axioms TIO.GameTheoryManual.warrDecide_c0
#print axioms TIO.GameTheoryManual.claim_11_5_q
#print axioms TIO.GameTheoryManual.footnote_11_25
#print axioms TIO.GameTheoryManual.warrExample
#print axioms TIO.GameTheoryManual.claim_11_5_q_printed_false
#print axioms TIO.GameTheoryManual.warr_type_one
#print axioms TIO.GameTheoryManual.claim_11_5_u
#print axioms TIO.GameTheoryManual.claim_11_5_u_beliefs
#print axioms TIO.GameTheoryManual.warrExample_lt
#print axioms TIO.GameTheoryManual.SJParams
#print axioms TIO.GameTheoryManual.SJParams.mk
#print axioms TIO.GameTheoryManual.SJParams.H
#print axioms TIO.GameTheoryManual.SJParams.L
#print axioms TIO.GameTheoryManual.SJParams.α
#print axioms TIO.GameTheoryManual.SJParams.c
#print axioms TIO.GameTheoryManual.SJParams.g
#print axioms TIO.GameTheoryManual.SJParams.hH
#print axioms TIO.GameTheoryManual.SJParams.hL
#print axioms TIO.GameTheoryManual.SJParams.hα0
#print axioms TIO.GameTheoryManual.SJParams.hα1
#print axioms TIO.GameTheoryManual.SJParams.hc
#print axioms TIO.GameTheoryManual.SJParams.hcg
#print axioms TIO.GameTheoryManual.sjPayS
#print axioms TIO.GameTheoryManual.sjPayT
#print axioms TIO.GameTheoryManual.sjPost
#print axioms TIO.GameTheoryManual.sjStayL
#print axioms TIO.GameTheoryManual.sjNum
#print axioms TIO.GameTheoryManual.IsSJEq
#print axioms TIO.GameTheoryManual.sj_stays_after_H
#print axioms TIO.GameTheoryManual.sj_den_pos
#print axioms TIO.GameTheoryManual.sjStayL_eq
#print axioms TIO.GameTheoryManual.sj_gain
#print axioms TIO.GameTheoryManual.sjEq_iff
#print axioms TIO.GameTheoryManual.sjNum_zero
#print axioms TIO.GameTheoryManual.sjNum_one
#print axioms TIO.GameTheoryManual.sjNum_le_one
#print axioms TIO.GameTheoryManual.sj_agz_le
#print axioms TIO.GameTheoryManual.eq_11_11_exit
#print axioms TIO.GameTheoryManual.eq_11_11
#print axioms TIO.GameTheoryManual.eq_11_12
#print axioms TIO.GameTheoryManual.eq_11_12_satisfied
#print axioms TIO.GameTheoryManual.eq_11_12_violated
#print axioms TIO.GameTheoryManual.sjEx1
#print axioms TIO.GameTheoryManual.sjEx2
#print axioms TIO.GameTheoryManual.eq_11_12_printed_false
#print axioms TIO.GameTheoryManual.claim_11_5_r
#print axioms TIO.GameTheoryManual.claim_11_5_r_boundary
#print axioms TIO.GameTheoryManual.eq_11_13
#print axioms TIO.GameTheoryManual.eq_11_13_unique
#print axioms TIO.GameTheoryManual.claim_11_5_s
#print axioms TIO.GameTheoryManual.eq_11_14
#print axioms TIO.GameTheoryManual.sjYstar
#print axioms TIO.GameTheoryManual.eq_11_14_unique
#print axioms TIO.GameTheoryManual.claim_11_5_t_S
#print axioms TIO.GameTheoryManual.claim_11_5_t_T
#print axioms TIO.GameTheoryManual.claim_11_5_t_mixed_exists
#print axioms TIO.GameTheoryManual.claim_11_5_t_mixed
#print axioms TIO.GameTheoryManual.sj_exists
#print axioms TIO.GameTheoryManual.claim_11_5_t
#print axioms TIO.GameTheoryManual.claim_11_5_t_not_unique_c
#print axioms TIO.GameTheoryManual.claim_11_5_t_not_unique_num
#print axioms TIO.GameTheoryManual.sjEx1_boundary
#print axioms TIO.GameTheoryManual.footnote_11_27_sj
#print axioms TIO.GameTheoryManual.footnote_11_27_warranty
#print axioms TIO.GameTheoryManual.footnote_11_27_predation
#print axioms TIO.GameTheoryManual.repPool
#print axioms TIO.GameTheoryManual.footnote_11_27_predation_leeway
#print axioms TIO.GameTheoryManual.claim_11_6_a
#print axioms TIO.GameTheoryManual.claim_11_6_a_needs_nonempty
#print axioms TIO.GameTheoryManual.claim_11_6_b
#print axioms TIO.GameTheoryManual.claim_11_6_c
#print axioms TIO.GameTheoryManual.claim_11_6_d
#print axioms TIO.GameTheoryManual.claim_11_6_thp_sequential_pbe
#print axioms TIO.GameTheoryManual.claim_11_6_pbe_exists
#print axioms TIO.GameTheoryManual.tTotallyMixed
#print axioms TIO.GameTheoryManual.mem_tTotallyMixed_iff
#print axioms TIO.GameTheoryManual.IsEq1115
#print axioms TIO.GameTheoryManual.IsEpsPerfect
#print axioms TIO.GameTheoryManual.IsTTHP
#print axioms TIO.GameTheoryManual.eq_11_15
#print axioms TIO.GameTheoryManual.claim_11_6_e
#print axioms TIO.GameTheoryManual.claim_11_6_e_needs_sum
#print axioms TIO.GameTheoryManual.claim_11_6_f_nash
#print axioms TIO.GameTheoryManual.isTTHP_iff_isTHP
#print axioms TIO.GameTheoryManual.claim_11_6_f
#print axioms TIO.GameTheoryManual.remark_11_6_1
#print axioms TIO.GameTheoryManual.remark_11_6_2
#print axioms TIO.GameTheoryManual.mixedWeaklyDominated_pureMixed
#print axioms TIO.GameTheoryManual.claim_11_6_g_tremble
#print axioms TIO.GameTheoryManual.claim_11_6_g
#print axioms TIO.GameTheoryManual.claim_11_6_g_tirole
#print axioms TIO.GameTheoryManual.TSigGame
#print axioms TIO.GameTheoryManual.TSigGame.mk
#print axioms TIO.GameTheoryManual.TSigGame.pay1
#print axioms TIO.GameTheoryManual.TSigGame.pay2
#print axioms TIO.GameTheoryManual.TSigGame.toMWG
#print axioms TIO.GameTheoryManual.TSigGame.WeakDomBy
#print axioms TIO.GameTheoryManual.TSigGame.WeakDom
#print axioms TIO.GameTheoryManual.TSigGame.domTypes
#print axioms TIO.GameTheoryManual.TSigGame.eqPay
#print axioms TIO.GameTheoryManual.TSigGame.expPay2
#print axioms TIO.GameTheoryManual.TSigGame.BR
#print axioms TIO.GameTheoryManual.TSigGame.BRon
#print axioms TIO.GameTheoryManual.isBeliefOn_iff_mass
#print axioms TIO.GameTheoryManual.toMWG_nash_iff
#print axioms TIO.GameTheoryManual.mem_eqResponses_iff
#print axioms TIO.GameTheoryManual.sigBayesAt
#print axioms TIO.GameTheoryManual.TSigGame.IsSigPBE
#print axioms TIO.GameTheoryManual.isSigPBE_iff_mwg
#print axioms TIO.GameTheoryManual.TSigGame.IsSigPBE.mem_BRon
#print axioms TIO.GameTheoryManual.claim_11_6_offpath
#print axioms TIO.GameTheoryManual.claim_11_6_onpath
#print axioms TIO.GameTheoryManual.TSigGame.IsSigHybridPBE
#print axioms TIO.GameTheoryManual.isSigHybridPBE_of_pure
#print axioms TIO.GameTheoryManual.IsSigConsistent
#print axioms TIO.GameTheoryManual.remark_11_6_3
#print axioms TIO.GameTheoryManual.eq_11_16_strict
#print axioms TIO.GameTheoryManual.eq_11_16
#print axioms TIO.GameTheoryManual.exSig
#print axioms TIO.GameTheoryManual.exSig_mem_BRon
#print axioms TIO.GameTheoryManual.exSig_false_mem_BRon
#print axioms TIO.GameTheoryManual.eq_11_16_not_strict
#print axioms TIO.GameTheoryManual.sig_reasonable_iff
#print axioms TIO.GameTheoryManual.claim_11_6_reasonable_empty
#print axioms TIO.GameTheoryManual.TSigGame.WeakDomByBR
#print axioms TIO.GameTheoryManual.claim_11_6_stronger
#print axioms TIO.GameTheoryManual.claim_11_6_stronger_printed_false
#print axioms TIO.GameTheoryManual.TSigGame.EqWeakDom
#print axioms TIO.GameTheoryManual.eq_11_16_prime
#print axioms TIO.GameTheoryManual.eq_11_16_prime_of_mwg
#print axioms TIO.GameTheoryManual.claim_11_6_h
#print axioms TIO.GameTheoryManual.claim_11_6_h_strict
#print axioms TIO.GameTheoryManual.claim_11_6_h_printed_false
#print axioms TIO.GameTheoryManual.TSigGame.CKCond
#print axioms TIO.GameTheoryManual.TSigGame.FailsICPrinted
#print axioms TIO.GameTheoryManual.TSigGame.FailsIC
#print axioms TIO.GameTheoryManual.TSigGame.FailsICHybrid
#print axioms TIO.GameTheoryManual.TSigGame.IsSigHybridPBE.exists_eqPay
#print axioms TIO.GameTheoryManual.failsICHybrid_pure_iff
#print axioms TIO.GameTheoryManual.eq_11_17_vacuous
#print axioms TIO.GameTheoryManual.exTriv
#print axioms TIO.GameTheoryManual.exTriv_mem_BRon
#print axioms TIO.GameTheoryManual.claim_11_6_ic_printed_false
#print axioms TIO.GameTheoryManual.eq_11_17
#print axioms TIO.GameTheoryManual.exCK
#print axioms TIO.GameTheoryManual.exCKBelief
#print axioms TIO.GameTheoryManual.exCK_expPay2
#print axioms TIO.GameTheoryManual.exCK_isSigPBE
#print axioms TIO.GameTheoryManual.eq_11_17_example
#print axioms TIO.GameTheoryManual.exSig_isSigHybridPBE
#print axioms TIO.GameTheoryManual.exSig_isSigConsistent
#print axioms TIO.GameTheoryManual.spTy
#print axioms TIO.GameTheoryManual.spPrior
#print axioms TIO.GameTheoryManual.spBelief
#print axioms TIO.GameTheoryManual.spence
#print axioms TIO.GameTheoryManual.spMean
#print axioms TIO.GameTheoryManual.spS
#print axioms TIO.GameTheoryManual.spR
#print axioms TIO.GameTheoryManual.spV
#print axioms TIO.GameTheoryManual.spResp
#print axioms TIO.GameTheoryManual.spence_pay1_true
#print axioms TIO.GameTheoryManual.spence_pay1_false
#print axioms TIO.GameTheoryManual.spTy_pos
#print axioms TIO.GameTheoryManual.spence_pay1_false_nonpos
#print axioms TIO.GameTheoryManual.spence_expPay2
#print axioms TIO.GameTheoryManual.claim_11_6_k_BR
#print axioms TIO.GameTheoryManual.spence_mean_mem
#print axioms TIO.GameTheoryManual.spence_pointBelief
#print axioms TIO.GameTheoryManual.spence_true_mem_BRon_H
#print axioms TIO.GameTheoryManual.spence_false_mem_BRon_L
#print axioms TIO.GameTheoryManual.spence_true_mem_BRon_L
#print axioms TIO.GameTheoryManual.claim_11_6_k
#print axioms TIO.GameTheoryManual.spence_BRon_bounds
#print axioms TIO.GameTheoryManual.spence_BRon_H_eq
#print axioms TIO.GameTheoryManual.spence_exists_BRon_lt
#print axioms TIO.GameTheoryManual.spence_pbe_accept
#print axioms TIO.GameTheoryManual.spence_pbe_eqPay_ge
#print axioms TIO.GameTheoryManual.spence_pbe_onpath_accept
#print axioms TIO.GameTheoryManual.spence_pbe_eqPay
#print axioms TIO.GameTheoryManual.spence_false_mem_BRon_H
#print axioms TIO.GameTheoryManual.spResp_mem_BR
#print axioms TIO.GameTheoryManual.spBelief_isBelief
#print axioms TIO.GameTheoryManual.spence_pay_resp_one
#print axioms TIO.GameTheoryManual.spResp_zero
#print axioms TIO.GameTheoryManual.spence_isSigPBE_of
#print axioms TIO.GameTheoryManual.spence_bayes_sep
#print axioms TIO.GameTheoryManual.spence_bayes_pool
#print axioms TIO.GameTheoryManual.spence_pbe_sep_beliefs
#print axioms TIO.GameTheoryManual.spence_pbe_pool_beliefs
#print axioms TIO.GameTheoryManual.spSep
#print axioms TIO.GameTheoryManual.spSepη
#print axioms TIO.GameTheoryManual.spSep_ne
#print axioms TIO.GameTheoryManual.spS_spR
#print axioms TIO.GameTheoryManual.claim_11_6_l
#print axioms TIO.GameTheoryManual.claim_11_6_m_IC
#print axioms TIO.GameTheoryManual.claim_11_6_m
#print axioms TIO.GameTheoryManual.spSep_isSigPBE
#print axioms TIO.GameTheoryManual.claim_11_6_m_converse
#print axioms TIO.GameTheoryManual.TSigGame.WeakDomBR
#print axioms TIO.GameTheoryManual.sigRespectsDom
#print axioms TIO.GameTheoryManual.TSigGame.SurvivesDom
#print axioms TIO.GameTheoryManual.spence_weakDom_iff
#print axioms TIO.GameTheoryManual.spence_weakDomBR_bound
#print axioms TIO.GameTheoryManual.spence_weakDomBR_of
#print axioms TIO.GameTheoryManual.spence_BR_bound_H
#print axioms TIO.GameTheoryManual.spence_lit_bound_H
#print axioms TIO.GameTheoryManual.spSurvη
#print axioms TIO.GameTheoryManual.spence_survives_of
#print axioms TIO.GameTheoryManual.spence_not_survives_of
#print axioms TIO.GameTheoryManual.spence_pay1_mk
#print axioms TIO.GameTheoryManual.spSepη_mem
#print axioms TIO.GameTheoryManual.spSep_payoffs
#print axioms TIO.GameTheoryManual.claim_11_6_n
#print axioms TIO.GameTheoryManual.spence_lit_dev
#print axioms TIO.GameTheoryManual.claim_11_6_n_literal
#print axioms TIO.GameTheoryManual.claim_11_6_n_printed_false
#print axioms TIO.GameTheoryManual.spPool
#print axioms TIO.GameTheoryManual.spPoolη
#print axioms TIO.GameTheoryManual.spPoolη_mem
#print axioms TIO.GameTheoryManual.spPool_payoff
#print axioms TIO.GameTheoryManual.claim_11_6_o_iff
#print axioms TIO.GameTheoryManual.claim_11_6_o
#print axioms TIO.GameTheoryManual.spPool_isSigPBE
#print axioms TIO.GameTheoryManual.claim_11_6_p_BR
#print axioms TIO.GameTheoryManual.claim_11_6_p_literal
#print axioms TIO.GameTheoryManual.claim_11_6_p_BR_M
#print axioms TIO.GameTheoryManual.claim_11_6_p_printed_false
#print axioms TIO.GameTheoryManual.claim_11_6_p
#print axioms TIO.GameTheoryManual.claim_11_6_p_literal_false
#print axioms TIO.GameTheoryManual.spence_failsIC_of_dev
#print axioms TIO.GameTheoryManual.claim_11_6_q
#print axioms TIO.GameTheoryManual.spence_failsICHybrid_of_dev
#print axioms TIO.GameTheoryManual.footnote_11_35
#print axioms TIO.GameTheoryManual.spence_sep_eqPayH_le
#print axioms TIO.GameTheoryManual.claim_11_6_s
#print axioms TIO.GameTheoryManual.footnote_11_31
#print axioms TIO.GameTheoryManual.footnote_11_34
#print axioms TIO.GameTheoryManual.claim_11_6_j
#print axioms TIO.GameTheoryManual.figure_11_13
#print axioms TIO.GameTheoryManual.spenceMWG
#print axioms TIO.GameTheoryManual.spenceMWG_valid
#print axioms TIO.GameTheoryManual.claim_11_6_m_mwg
#print axioms TIO.GameTheoryManual.claim_11_6_o_mwg
#print axioms TIO.GameTheoryManual.claim_11_6_n_mwg
#print axioms TIO.GameTheoryManual.galOr
#print axioms TIO.GameTheoryManual.galResp
#print axioms TIO.GameTheoryManual.galOr_expPay2
#print axioms TIO.GameTheoryManual.claim_11_6_u
#print axioms TIO.GameTheoryManual.claim_11_6_u_mono
#print axioms TIO.GameTheoryManual.claim_11_6_t
#print axioms TIO.GameTheoryManual.galOr_pay_E
#print axioms TIO.GameTheoryManual.galOr_BRon_univ
#print axioms TIO.GameTheoryManual.galOr_BRon_L
#print axioms TIO.GameTheoryManual.galOr_mem_BRon
#print axioms TIO.GameTheoryManual.galOr_isSigPBE_of
#print axioms TIO.GameTheoryManual.galOr_pay_resp
#print axioms TIO.GameTheoryManual.galOr_pbe_resp
#print axioms TIO.GameTheoryManual.galOr_pbe_dev
#print axioms TIO.GameTheoryManual.galOr_sep_eqPay
#print axioms TIO.GameTheoryManual.claim_11_6_v
#print axioms TIO.GameTheoryManual.claim_11_6_v_pbe
#print axioms TIO.GameTheoryManual.footnote_11_36
#print axioms TIO.GameTheoryManual.footnote_11_37
#print axioms TIO.GameTheoryManual.claim_11_6_w
#print axioms TIO.GameTheoryManual.eq_11_18
#print axioms TIO.GameTheoryManual.claim_11_6_x
#print axioms TIO.GameTheoryManual.eq_11_19
#print axioms TIO.GameTheoryManual.galS
#print axioms TIO.GameTheoryManual.galS'
#print axioms TIO.GameTheoryManual.galS_factor
#print axioms TIO.GameTheoryManual.galS_props
#print axioms TIO.GameTheoryManual.claim_11_6_y
#print axioms TIO.GameTheoryManual.eq_11_20_max
#print axioms TIO.GameTheoryManual.eq_11_20
#print axioms TIO.GameTheoryManual.galR
#print axioms TIO.GameTheoryManual.galR'
#print axioms TIO.GameTheoryManual.galR_factor
#print axioms TIO.GameTheoryManual.claim_11_6_z
#print axioms TIO.GameTheoryManual.galSep
#print axioms TIO.GameTheoryManual.galSepη
#print axioms TIO.GameTheoryManual.claim_11_6_aa
#print axioms TIO.GameTheoryManual.galOr_domBR_H_of
#print axioms TIO.GameTheoryManual.galOr_not_domBR_L
#print axioms TIO.GameTheoryManual.galOr_domBR_H_bound
#print axioms TIO.GameTheoryManual.galOr_L_le_s
#print axioms TIO.GameTheoryManual.galSurvη
#print axioms TIO.GameTheoryManual.claim_11_6_bb
#print axioms TIO.GameTheoryManual.galOr_not_weakDom
#print axioms TIO.GameTheoryManual.claim_11_6_bb_literal
#print axioms TIO.GameTheoryManual.claim_11_6_bb_printed_false
#print axioms TIO.GameTheoryManual.galPool
#print axioms TIO.GameTheoryManual.galPoolη
#print axioms TIO.GameTheoryManual.galOr_pool_payoff
#print axioms TIO.GameTheoryManual.eq_11_21_22
#print axioms TIO.GameTheoryManual.claim_11_6_cc
#print axioms TIO.GameTheoryManual.claim_11_6_cc_example
#print axioms TIO.GameTheoryManual.galOr_failsIC_of_dev
#print axioms TIO.GameTheoryManual.galQ'
#print axioms TIO.GameTheoryManual.galOr_pool_facts
#print axioms TIO.GameTheoryManual.eq_11_23
#print axioms TIO.GameTheoryManual.claim_11_6_dd
#print axioms TIO.GameTheoryManual.ex13Pay
#print axioms TIO.GameTheoryManual.answer_11_13_i
#print axioms TIO.GameTheoryManual.ex13Pay_hasDerivAt
#print axioms TIO.GameTheoryManual.exercise_11_13_i
#print axioms TIO.GameTheoryManual.exT
#print axioms TIO.GameTheoryManual.exercise_11_13_ii
#print axioms TIO.GameTheoryManual.exT_mono
#print axioms TIO.GameTheoryManual.answer_11_13_soc
#print axioms TIO.GameTheoryManual.exercise_11_13_i_example
#print axioms TIO.GameTheoryManual.log_ge_two_mul_div
#print axioms TIO.GameTheoryManual.galS_lt_half
#print axioms TIO.GameTheoryManual.exercise_11_13_iii
#print axioms TIO.GameTheoryManual.answer_11_13_iii
#print axioms TIO.GameTheoryManual.exercise_11_14_retail
#print axioms TIO.GameTheoryManual.exercise_11_14_i
#print axioms TIO.GameTheoryManual.exFr
#print axioms TIO.GameTheoryManual.exFrV
#print axioms TIO.GameTheoryManual.exFr_BR
#print axioms TIO.GameTheoryManual.exFrResp
#print axioms TIO.GameTheoryManual.exFrResp_mem_BR
#print axioms TIO.GameTheoryManual.exFr_mem_BRon
#print axioms TIO.GameTheoryManual.exFr_BRon_H
#print axioms TIO.GameTheoryManual.exFr_pbe_facts
#print axioms TIO.GameTheoryManual.exercise_11_14_ii_mono
#print axioms TIO.GameTheoryManual.exercise_11_14_ii_sep
#print axioms TIO.GameTheoryManual.exFr_failsIC_of_dev
#print axioms TIO.GameTheoryManual.exercise_11_14_ii_pool
#print axioms TIO.GameTheoryManual.exXs
#print axioms TIO.GameTheoryManual.exXs_props
#print axioms TIO.GameTheoryManual.exLCS
#print axioms TIO.GameTheoryManual.exLCSη
#print axioms TIO.GameTheoryManual.exLCS_isSigPBE
#print axioms TIO.GameTheoryManual.exercise_11_14_ii
#print axioms TIO.GameTheoryManual.spHybA
#print axioms TIO.GameTheoryManual.spHybB
#print axioms TIO.GameTheoryManual.spHybσ
#print axioms TIO.GameTheoryManual.spHybη
#print axioms TIO.GameTheoryManual.spHybA_ne_B
#print axioms TIO.GameTheoryManual.footnote_11_35_instance
#print axioms TIO.GameTheoryManual.LendModel
#print axioms TIO.GameTheoryManual.LendModel.mk
#print axioms TIO.GameTheoryManual.LendModel.C
#print axioms TIO.GameTheoryManual.LendModel.C'
#print axioms TIO.GameTheoryManual.LendModel.C''
#print axioms TIO.GameTheoryManual.LendModel.x₁
#print axioms TIO.GameTheoryManual.LendModel.δ
#print axioms TIO.GameTheoryManual.LendModel.Astar
#print axioms TIO.GameTheoryManual.LendModel.Astar2
#print axioms TIO.GameTheoryManual.LendModel.C_zero
#print axioms TIO.GameTheoryManual.LendModel.C'_zero
#print axioms TIO.GameTheoryManual.LendModel.hasDeriv
#print axioms TIO.GameTheoryManual.LendModel.hasDeriv'
#print axioms TIO.GameTheoryManual.LendModel.C'_pos
#print axioms TIO.GameTheoryManual.LendModel.C''_pos
#print axioms TIO.GameTheoryManual.LendModel.x₁_pos
#print axioms TIO.GameTheoryManual.LendModel.x₁_lt
#print axioms TIO.GameTheoryManual.LendModel.δ_pos
#print axioms TIO.GameTheoryManual.LendModel.δ_lt
#print axioms TIO.GameTheoryManual.LendModel.Astar_nonneg
#print axioms TIO.GameTheoryManual.LendModel.Astar2_nonneg
#print axioms TIO.GameTheoryManual.LendModel.C'_Astar
#print axioms TIO.GameTheoryManual.LendModel.C'_Astar2
#print axioms TIO.GameTheoryManual.lend_C'_lt
#print axioms TIO.GameTheoryManual.lend_C'_le_iff
#print axioms TIO.GameTheoryManual.lend_C'_inj
#print axioms TIO.GameTheoryManual.lend_tangent
#print axioms TIO.GameTheoryManual.lend_argmax
#print axioms TIO.GameTheoryManual.lend_argmax_le
#print axioms TIO.GameTheoryManual.lend_Astar2_pos
#print axioms TIO.GameTheoryManual.lend_Astar2_lt
#print axioms TIO.GameTheoryManual.review_exercise_39_i
#print axioms TIO.GameTheoryManual.LastLoan
#print axioms TIO.GameTheoryManual.LastLoan.mk
#print axioms TIO.GameTheoryManual.LastLoan.A
#print axioms TIO.GameTheoryManual.LastLoan.σ
#print axioms TIO.GameTheoryManual.LastLoan.A_nonneg
#print axioms TIO.GameTheoryManual.LastLoan.σ_mem
#print axioms TIO.GameTheoryManual.LastLoan.dishOpt
#print axioms TIO.GameTheoryManual.LastLoan.lendOpt
#print axioms TIO.GameTheoryManual.LastLoan.payB
#print axioms TIO.GameTheoryManual.LastLoan.payL
#print axioms TIO.GameTheoryManual.lastLoan_σ
#print axioms TIO.GameTheoryManual.lastLoan_obj
#print axioms TIO.GameTheoryManual.lastLoan_max
#print axioms TIO.GameTheoryManual.lastLoan_eq
#print axioms TIO.GameTheoryManual.lastLoan_payB
#print axioms TIO.GameTheoryManual.lastLoan_payL
#print axioms TIO.GameTheoryManual.lastLoanOf
#print axioms TIO.GameTheoryManual.review_exercise_39_i_oneshot
#print axioms TIO.GameTheoryManual.lend_exists_C'
#print axioms TIO.GameTheoryManual.LoanCont
#print axioms TIO.GameTheoryManual.LoanCont.mk
#print axioms TIO.GameTheoryManual.LoanCont.ρ
#print axioms TIO.GameTheoryManual.LoanCont.x₂
#print axioms TIO.GameTheoryManual.LoanCont.R
#print axioms TIO.GameTheoryManual.LoanCont.D
#print axioms TIO.GameTheoryManual.LoanCont.ρ_mem
#print axioms TIO.GameTheoryManual.LoanCont.bayes
#print axioms TIO.GameTheoryManual.LoanCont.reimbOpt
#print axioms TIO.GameTheoryManual.LoanCont.defOpt
#print axioms TIO.GameTheoryManual.loanCont_spec
#print axioms TIO.GameTheoryManual.review_exercise_39_ii_low
#print axioms TIO.GameTheoryManual.review_exercise_39_ii_high
#print axioms TIO.GameTheoryManual.review_exercise_39_ii_mid
#print axioms TIO.GameTheoryManual.review_exercise_39_ii
#print axioms TIO.GameTheoryManual.review_exercise_39_ii_iff
#print axioms TIO.GameTheoryManual.review_exercise_39_ii_exists
#print axioms TIO.GameTheoryManual.LoanCont.lenderVal
#print axioms TIO.GameTheoryManual.LoanPBE
#print axioms TIO.GameTheoryManual.LoanPBE.mk
#print axioms TIO.GameTheoryManual.LoanPBE.A₁
#print axioms TIO.GameTheoryManual.LoanPBE.A₁_nonneg
#print axioms TIO.GameTheoryManual.LoanPBE.cont
#print axioms TIO.GameTheoryManual.LoanPBE.lendOpt
#print axioms TIO.GameTheoryManual.lendExample
#print axioms TIO.GameTheoryManual.lendExample_val
#print axioms TIO.GameTheoryManual.review_exercise_39_ii_false
#print axioms TIO.GameTheoryManual.review_exercise_39_ii_false_subgame
#print axioms TIO.GameTheoryManual.csGain_zero
#print axioms TIO.GameTheoryManual.CSLast
#print axioms TIO.GameTheoryManual.CSLast.mk
#print axioms TIO.GameTheoryManual.CSLast.e
#print axioms TIO.GameTheoryManual.CSLast.y
#print axioms TIO.GameTheoryManual.CSLast.he
#print axioms TIO.GameTheoryManual.CSLast.hy
#print axioms TIO.GameTheoryManual.CSLast.entPos
#print axioms TIO.GameTheoryManual.CSLast.entLt
#print axioms TIO.GameTheoryManual.CSLast.softPos
#print axioms TIO.GameTheoryManual.CSLast.softLt
#print axioms TIO.GameTheoryManual.CSLast.softVal
#print axioms TIO.GameTheoryManual.CSLast.entVal
#print axioms TIO.GameTheoryManual.csLast_y
#print axioms TIO.GameTheoryManual.csLast_e_one
#print axioms TIO.GameTheoryManual.csLast_e_zero
#print axioms TIO.GameTheoryManual.csLast_softVal
#print axioms TIO.GameTheoryManual.csLast_entVal
#print axioms TIO.GameTheoryManual.csLast_bridge
#print axioms TIO.GameTheoryManual.csLastOf
#print axioms TIO.GameTheoryManual.CSFirst
#print axioms TIO.GameTheoryManual.CSFirst.mk
#print axioms TIO.GameTheoryManual.CSFirst.y
#print axioms TIO.GameTheoryManual.CSFirst.q
#print axioms TIO.GameTheoryManual.CSFirst.hy
#print axioms TIO.GameTheoryManual.CSFirst.hq
#print axioms TIO.GameTheoryManual.CSFirst.bayes
#print axioms TIO.GameTheoryManual.CSFirst.sP
#print axioms TIO.GameTheoryManual.CSFirst.sA
#print axioms TIO.GameTheoryManual.CSFirst.softPos
#print axioms TIO.GameTheoryManual.CSFirst.softLt
#print axioms TIO.GameTheoryManual.CSFirst.entVal
#print axioms TIO.GameTheoryManual.csFirst_big
#print axioms TIO.GameTheoryManual.csFirst_small
#print axioms TIO.GameTheoryManual.CSChain
#print axioms TIO.GameTheoryManual.CSChain.mk
#print axioms TIO.GameTheoryManual.CSChain.pB
#print axioms TIO.GameTheoryManual.CSChain.pS
#print axioms TIO.GameTheoryManual.CSChain.pO
#print axioms TIO.GameTheoryManual.CSChain.r
#print axioms TIO.GameTheoryManual.CSChain.pB_nonneg
#print axioms TIO.GameTheoryManual.CSChain.pS_nonneg
#print axioms TIO.GameTheoryManual.CSChain.pO_nonneg
#print axioms TIO.GameTheoryManual.CSChain.sum_one
#print axioms TIO.GameTheoryManual.CSChain.hr
#print axioms TIO.GameTheoryManual.CSChain.big
#print axioms TIO.GameTheoryManual.CSChain.small
#print axioms TIO.GameTheoryManual.CSChain.outB
#print axioms TIO.GameTheoryManual.CSChain.outS
#print axioms TIO.GameTheoryManual.CSChain.rPos
#print axioms TIO.GameTheoryManual.CSChain.rLt
#print axioms TIO.GameTheoryManual.CSChain.optB
#print axioms TIO.GameTheoryManual.CSChain.optS
#print axioms TIO.GameTheoryManual.CSChain.optO
#print axioms TIO.GameTheoryManual.review_exercise_39_iii_values
#print axioms TIO.GameTheoryManual.review_exercise_39_iii
#print axioms TIO.GameTheoryManual.review_exercise_39_iii_exists
#print axioms TIO.GameTheoryManual.review_exercise_39_iii_zero
#print axioms TIO.GameTheoryManual.tioValuation
#print axioms TIO.GameTheoryManual.tioNetTransfer
#print axioms TIO.GameTheoryManual.qlU_tio
#print axioms TIO.GameTheoryManual.sum_tioValuation
#print axioms TIO.GameTheoryManual.efficientProject_tio_iff
#print axioms TIO.GameTheoryManual.budgetBalanced_tio_iff
#print axioms TIO.GameTheoryManual.TruthDominant
#print axioms TIO.GameTheoryManual.strategyProof_tio_iff
#print axioms TIO.GameTheoryManual.tio_grovesTransfer_eq
#print axioms TIO.GameTheoryManual.answer_11_3_green_laffont
#print axioms TIO.GameTheoryManual.answer_11_3_green_laffont_groves
#print axioms TIO.GameTheoryManual.answer_11_3_rich_instance
#print axioms TIO.GameTheoryManual.SmoothPublicGood
#print axioms TIO.GameTheoryManual.SmoothPublicGood.mk
#print axioms TIO.GameTheoryManual.SmoothPublicGood.g
#print axioms TIO.GameTheoryManual.SmoothPublicGood.ga
#print axioms TIO.GameTheoryManual.SmoothPublicGood.gaa
#print axioms TIO.GameTheoryManual.SmoothPublicGood.gaθ
#print axioms TIO.GameTheoryManual.SmoothPublicGood.C
#print axioms TIO.GameTheoryManual.SmoothPublicGood.Ca
#print axioms TIO.GameTheoryManual.SmoothPublicGood.Caa
#print axioms TIO.GameTheoryManual.SmoothPublicGood.hasDerivAt_g
#print axioms TIO.GameTheoryManual.SmoothPublicGood.hasDerivAt_ga
#print axioms TIO.GameTheoryManual.SmoothPublicGood.hasDerivAt_gaθ
#print axioms TIO.GameTheoryManual.SmoothPublicGood.hasDerivAt_C
#print axioms TIO.GameTheoryManual.SmoothPublicGood.hasDerivAt_Ca
#print axioms TIO.GameTheoryManual.SmoothPublicGood.continuous_ga
#print axioms TIO.GameTheoryManual.SmoothPublicGood.continuous_gaa
#print axioms TIO.GameTheoryManual.SmoothPublicGood.continuous_gaθ
#print axioms TIO.GameTheoryManual.SmoothPublicGood.continuous_Ca
#print axioms TIO.GameTheoryManual.SmoothPublicGood.continuous_Caa
#print axioms TIO.GameTheoryManual.SmoothPublicGood.gaa_neg
#print axioms TIO.GameTheoryManual.SmoothPublicGood.Caa_nonneg
#print axioms TIO.GameTheoryManual.SmoothPublicGood.gaθ_ne
#print axioms TIO.GameTheoryManual.SmoothPublicGood.toSmallTypeEnv
#print axioms TIO.GameTheoryManual.answer_11_3_green_laffont_differentiable
#print axioms TIO.GameTheoryManual.tioAGVTransfer
#print axioms TIO.GameTheoryManual.tioNetTransfer_sub
#print axioms TIO.GameTheoryManual.answer_11_3_agv
#print axioms TIO.GameTheoryManual.answer_11_3_agv_finite
#print axioms TIO.GameTheoryManual.answer_11_3_agv_instance
