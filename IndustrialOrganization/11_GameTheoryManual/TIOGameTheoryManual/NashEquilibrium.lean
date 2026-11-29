/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import MWGSimultaneousMoveGames.Examples8B
import MWGSimultaneousMoveGames.Existence
import MWGNoncooperativeGames.MatchingPennies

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
