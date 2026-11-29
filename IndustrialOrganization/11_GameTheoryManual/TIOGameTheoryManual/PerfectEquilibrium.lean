/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOGameTheoryManual.NashEquilibrium
import MWGDynamicGames.Entry
import MWGDynamicGames.DominanceBI
import MWGDynamicGames.Rubinstein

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
