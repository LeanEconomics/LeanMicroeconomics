/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import MWGDynamicGames.EntryTwo
import MWGDynamicGames.Beliefs
import Mathlib.Tactic.LinearCombination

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
