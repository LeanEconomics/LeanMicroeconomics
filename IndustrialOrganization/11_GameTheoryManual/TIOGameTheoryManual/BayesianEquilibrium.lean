/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOGameTheoryManual.NashEquilibrium
import MWGSimultaneousMoveGames.Bayesian
import MWGSimultaneousMoveGames.FirstPriceUniform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Calculus.LocalExtr.Basic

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
