/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORSequentialEquilibrium.Assessment

/-!
# Examples of §12.1-§12.2: Figures 219.1 and 220.1 (O&R, pp. 219-225)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, the examples of §12.1 (pp.
219-221) and the Figure 220.1 example of §12.2 (p. 225), on the games of `Assessment`.

## The common game form

Figures 219.1, 220.1, 226.1 and the top game of Figure 227.1 share one game form, `triForm`:
player 1 (`0`) chooses `L = 0` (ending the game), `M = 1` or `R = 2`; player 2 (`1`), at the
information set `{M, R}` (`triS1`), chooses `L = 0` or `R = 1`. The payoffs are a table
`w` on the terminal histories (`triPay w`). For every table:

* `tri_behavPayoff`, `tri_condExpPayoff1`: expected payoffs, and those conditional on `{M, R}`;
* `tri_isBehavNE_iff`, `tri_isSeqRational_iff`: Nash equilibrium and sequential rationality
  reduce to pure deviations (payoffs are linear in a player's own strategy);
* `tri_isConsistent_iff`: an assessment is consistent iff Bayes' rule holds at `{M, R}` when
  `{M, R}` is reached (`β₁(M) + β₁(R) > 0`); when it is not reached every belief is consistent,
  through the sequence `triSeq` (`(1 - ε) β + ε c(ε)` with trembles to `M`, `R` in the ratio
  `aₑ : 1 - aₑ`, `aₑ → μ(M)`);
* `tri_isSeqEquilibrium_iff`: the sequential equilibria, combining the three.

General facts used later: `condOutcome_root`, `condExpPayoff_root`, `bayesBeliefs_root` and
`IsBeliefs.root` (the information set `{∅}`), `tendsto_coord`, and the trembles `seqEps`.

## Results

* Figure 219.1 (`w219`): `claim_12_1_b` (`(L, R)` is a Nash equilibrium in which player 2's
  information set is not reached), `claim_12_1_c` (`R` is worse than `L` for every belief, so
  `(L, R)` is not sequentially rational with any belief system; `(M, L)` is a Nash equilibrium and,
  with `μ(M) = 1`, a sequential equilibrium).
* Figure 220.1 (`w220`): `claim_12_1_e` (`(L, R)` is a Nash equilibrium, `{M, R}` unreached),
  `claim_12_1_f` (`R` optimal iff `μ(M) ≥ 1/2`, `L` iff `μ(M) ≤ 1/2`), `claim_12_1_g` (Bayes'
  rule gives no belief at `{M, R}` under `(L, R)`), `claim_12_1_k` (Bayes' rule when `{M, R}` is
  reached; `(M, L)` cannot be supported by the belief `R`), `claim_12_2_n` (`((L, R), μ(M) = α)`
  is consistent for every `α ∈ [0, 1]`), `claim_12_2_o` (sequentially rational, hence a
  sequential equilibrium, iff `α ≥ 1/2`).

## Departures

* `claim_12_2_n_printed_false`: the book's sequence `β₁ᵉ = (1 - ε, αε, (1 - α)ε)` is not
  completely mixed for `α ∈ {0, 1}` (and `α = 1` lies in the range `α ≥ 1/2` of the claim); the
  proof uses the corrected sequence `triSeq`. For `0 < α < 1` the printed sequence works
  (`claim_12_2_n_printed_interior`).
-/

namespace OR.SequentialEquilibrium

open OR.ImperfectInformation OR.PerfectInformation Function Filter Topology

/-! ### Two general facts: the information set of the initial history -/

variable {N A : Type*} (F : ImperfectGameForm N A) (hfin : F.base.form.H.Finite)
  [DecidableEq A] [Fintype A] (h0 : F.base.form.IsNonterminal [])
  (u : N → F.base.form.Terminal → ℝ)

/-- At the information set `{∅}`, `O(β, μ | {∅})(z) = μ({∅})(∅) · O(β)(z)` (for any `μ`). -/
theorem condOutcome_root (β : (j : N) → F.InfoSet j → A → ℝ)
    (μ : (j : N) → F.InfoSet j → List A → ℝ) {i : N} (S : F.InfoSet i) (hS : S.1 = {[]})
    (z : List A) :
    condOutcome F hfin h0 u β μ S z = μ i S [] * F.behavOutcome hfin h0 u β z := by
  classical
  have e : infoFinset F hfin S.1 = {[]} := by
    ext h
    rw [mem_infoFinset, hS, Finset.mem_singleton, Set.mem_singleton_iff]
  unfold condOutcome
  rw [e, Finset.sum_singleton]
  simp only [List.nil_prefix, ↓reduceIte, pathProb, List.reverse_nil,
    MWG.DynamicGames.reachFrom_nil]
  rfl

/-- At the information set `{∅}` the conditional expected payoff is `μ({∅})(∅)` times the
expected payoff. -/
theorem condExpPayoff_root (β : (j : N) → F.InfoSet j → A → ℝ)
    (μ : (j : N) → F.InfoSet j → List A → ℝ) {i : N} (S : F.InfoSet i) (hS : S.1 = {[]})
    (j : N) :
    condExpPayoff F hfin h0 u β μ S j = μ i S [] * F.behavPayoff hfin h0 u β j := by
  unfold condExpPayoff ImperfectGameForm.behavPayoff
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [condOutcome_root F hfin h0 u β μ S hS z]
  ring

/-- The Bayes belief at the information set `{∅}` is `1`. -/
theorem bayesBeliefs_root (β : (j : N) → F.InfoSet j → A → ℝ) {i : N} (S : F.InfoSet i)
    (hS : S.1 = {[]}) : bayesBeliefs F hfin h0 u β i S [] = 1 := by
  have e : infoFinset F hfin S.1 = {[]} := by
    ext h
    rw [mem_infoFinset, hS, Finset.mem_singleton, Set.mem_singleton_iff]
  rw [bayesBeliefs, e, Finset.sum_singleton, ImperfectGameForm.behavOutcome_nil, div_one]

omit [DecidableEq A] [Fintype A] in
/-- A belief system puts probability one on the initial history at `{∅}`. -/
theorem IsBeliefs.root {μ : (j : N) → F.InfoSet j → List A → ℝ} (hμ : IsBeliefs F hfin μ)
    {i : N} (S : F.InfoSet i) (hS : S.1 = {[]}) : μ i S [] = 1 := by
  have e : infoFinset F hfin S.1 = {[]} := by
    ext h
    rw [mem_infoFinset, hS, Finset.mem_singleton, Set.mem_singleton_iff]
  have := (hμ i S).2
  rwa [e, Finset.sum_singleton] at this

/-! ### The game form of Figures 219.1, 220.1, 226.1 and the top game of Figure 227.1

Player 1 (`0`) chooses `L = 0`, `M = 1` or `R = 2`; `L` ends the game; after `M` and `R`
player 2 (`1`) chooses `L = 0` or `R = 1` at the information set `{M, R}`. -/

/-- The histories of the game form of Figures 219.1, 220.1, 226.1 and 227.1 (top). -/
def triHist : List (List (Fin 3)) := [[], [0], [1], [2], [1, 0], [1, 1], [2, 0], [2, 1]]

/-- Player 1 (`0`) moves at the initial history, player 2 (`1`) after `M` and `R`. -/
def triPlayer : List (Fin 3) → Fin 2
  | [] => 0
  | _ => 1

/-- The histories and player function (no chance moves). -/
noncomputable abbrev triBase : ChanceGameForm (Fin 2) (Fin 3) :=
  ofListNoChance triHist (by decide) (by decide) triPlayer

/-- The information sets: `{∅}` and `{M, R}`. -/
def triInfo : List (Fin 3) → List (List (Fin 3))
  | [] => [[]]
  | [1] => [[1], [2]]
  | [2] => [[1], [2]]
  | _ => []

/-- **Figures 219.1, 220.1, 226.1, 227.1 (top)** (O&R, pp. 219-227), the common game form:
player 1 chooses `L`, `M` or `R`; after `M` or `R` player 2, not knowing which, chooses `L` or
`R`. -/
noncomputable abbrev triForm : ImperfectGameForm (Fin 2) (Fin 3) :=
  ofLists triBase triHist (fun h => some (triPlayer h)) (fun _ => Iff.rfl) (fun _ => rfl)
    triInfo (by decide)

/-- Payoffs given by a table `w` on the terminal histories. -/
def triPay (w : List (Fin 3) → Fin 2 → ℝ) : Fin 2 → triForm.base.form.Terminal → ℝ :=
  fun i z => Sum.elim (fun l => w l i) (fun _ => 0) z.1

theorem tri_mem_H {h : List (Fin 3)} : h ∈ triForm.base.form.H ↔ h ∈ triHist :=
  ExtensiveGameForm.mem_ofList (hL := by decide)

theorem tri_finite : triForm.base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite triHist (by decide) (by decide) _)

theorem tri_movesAt_iff {i : Fin 2} {h : List (Fin 3)} :
    MovesAt triForm.base i h ↔ (h = [] ∧ i = 0) ∨ ((h = [1] ∨ h = [2]) ∧ i = 1) := by
  rw [movesAt_iff_list (L := triHist) (P := fun h => some (triPlayer h))
    (fun _ => Iff.rfl) (fun _ => rfl)]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, ha, hp⟩
    revert h
    revert i
    decide
  · rintro (⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩) <;> decide

theorem tri_hm0 : MovesAt triForm.base 0 [] := tri_movesAt_iff.mpr (Or.inl ⟨rfl, rfl⟩)

theorem tri_hm1 : MovesAt triForm.base 1 [1] := tri_movesAt_iff.mpr (Or.inr ⟨Or.inl rfl, rfl⟩)

theorem tri_hm2 : MovesAt triForm.base 1 [2] := tri_movesAt_iff.mpr (Or.inr ⟨Or.inr rfl, rfl⟩)

theorem tri_h0 : triForm.base.form.IsNonterminal [] := tri_hm0.1

/-- Player 1's information set `{∅}`. -/
noncomputable abbrev triS0 : triForm.InfoSet 0 := triForm.infoOf tri_hm0

/-- Player 2's information set `{M, R}`. -/
noncomputable abbrev triS1 : triForm.InfoSet 1 := triForm.infoOf tri_hm1

theorem tri_infoOf2 : triForm.infoOf tri_hm2 = triS1 := Subtype.ext rfl

theorem tri_infoSet0 (S : triForm.InfoSet 0) : S = triS0 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases tri_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨-, h1⟩
  · rfl
  · exact absurd h1 (by decide)

theorem tri_infoSet1 (S : triForm.InfoSet 1) : S = triS1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases tri_movesAt_iff.mp hm with ⟨-, h1⟩ | ⟨rfl | rfl, -⟩
  · exact absurd h1 (by decide)
  · rfl
  · exact Subtype.ext rfl

theorem tri_S0_eq : triS0.1 = {[]} := by
  ext h
  change h ∈ triInfo [] ↔ _
  simp [triInfo]

theorem tri_mem_S1 {h : List (Fin 3)} : h ∈ triS1.1 ↔ h = [1] ∨ h = [2] := by
  change h ∈ triInfo [1] ↔ _
  simp [triInfo]

theorem tri_infoFinset1 : infoFinset triForm tri_finite triS1.1 = {[1], [2]} := by
  ext h
  rw [mem_infoFinset, tri_mem_S1]
  simp

theorem tri_terminal_iff {z : List (Fin 3)} :
    triForm.base.form.IsFiniteTerminal z ↔
      z = [0] ∨ z = [1, 0] ∨ z = [1, 1] ∨ z = [2, 0] ∨ z = [2, 1] := by
  unfold ExtensiveGameForm.IsFiniteTerminal
  simp only [tri_mem_H]
  constructor
  · rintro ⟨hz, ht⟩
    have key : ∀ z ∈ triHist, (∀ a : Fin 3, z ++ [a] ∉ triHist) →
        z = [0] ∨ z = [1, 0] ∨ z = [1, 1] ∨ z = [2, 0] ∨ z = [2, 1] := by decide
    exact key z hz ht
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> decide

theorem tri_termSet : triForm.termSet tri_finite = {[0], [1, 0], [1, 1], [2, 0], [2, 1]} := by
  ext z
  rw [ImperfectGameForm.mem_termSet, tri_terminal_iff]
  simp

theorem tri_actionsAt0 (a : Fin 3) : a ∈ triForm.actionsAt triS0.1 := by
  change a ∈ triForm.actionsAt (triForm.info [])
  rw [triForm.actionsAt_info tri_hm0, ExtensiveGameForm.mem_actionSet, tri_mem_H]
  revert a
  decide

theorem tri_actionsAt1 (a : Fin 3) : a ∈ triForm.actionsAt triS1.1 ↔ a ≠ 2 := by
  change a ∈ triForm.actionsAt (triForm.info [1]) ↔ _
  rw [triForm.actionsAt_info tri_hm1, ExtensiveGameForm.mem_actionSet, tri_mem_H]
  revert a
  decide

theorem tri_liftPayoff (w : List (Fin 3) → Fin 2 → ℝ) (i : Fin 2) {z : List (Fin 3)}
    (hz : triForm.base.form.IsFiniteTerminal z) :
    triForm.base.liftPayoff (triPay w i) z = w z i := by
  simp only [ChanceGameForm.liftPayoff, hz, ↓reduceDIte, triPay, Sum.elim_inl]

/-! #### Outcomes and payoffs -/

variable (w : List (Fin 3) → Fin 2 → ℝ)

/-- `O(β)(a) = β₁(a)` after player 1's move. -/
theorem tri_bo1 (β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ) (a : Fin 3) :
    triForm.behavOutcome tri_finite tri_h0 (triPay w) β [a] = β 0 triS0 a := by
  have e := triForm.behavOutcome_append_movesAt tri_finite tri_h0 (triPay w) β tri_hm0 a
  simpa only [List.nil_append, ImperfectGameForm.behavOutcome_nil, one_mul,
    ImperfectGameForm.behavAt] using e

/-- `O(β)(M, x) = β₁(M) β₂(x)`. -/
theorem tri_bo2M (β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ) (x : Fin 3) :
    triForm.behavOutcome tri_finite tri_h0 (triPay w) β [1, x] = β 0 triS0 1 * β 1 triS1 x := by
  have e := triForm.behavOutcome_append_movesAt tri_finite tri_h0 (triPay w) β tri_hm1 x
  simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at e
  rw [e, tri_bo1]

/-- `O(β)(R, x) = β₁(R) β₂(x)`. -/
theorem tri_bo2R (β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ) (x : Fin 3) :
    triForm.behavOutcome tri_finite tri_h0 (triPay w) β [2, x] = β 0 triS0 2 * β 1 triS1 x := by
  have e := triForm.behavOutcome_append_movesAt tri_finite tri_h0 (triPay w) β tri_hm2 x
  simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt, tri_infoOf2] at e
  rw [e, tri_bo1]

/-- The expected payoff of player `i` in the game with payoff table `w`. -/
theorem tri_behavPayoff (β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ) (i : Fin 2) :
    triForm.behavPayoff tri_finite tri_h0 (triPay w) β i =
      β 0 triS0 0 * w [0] i +
        β 0 triS0 1 * (β 1 triS1 0 * w [1, 0] i + β 1 triS1 1 * w [1, 1] i) +
        β 0 triS0 2 * (β 1 triS1 0 * w [2, 0] i + β 1 triS1 1 * w [2, 1] i) := by
  unfold ImperfectGameForm.behavPayoff
  rw [tri_termSet, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [tri_liftPayoff w i (tri_terminal_iff.mpr (Or.inl rfl)),
    tri_liftPayoff w i (tri_terminal_iff.mpr (Or.inr (Or.inl rfl))),
    tri_liftPayoff w i (tri_terminal_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))),
    tri_liftPayoff w i (tri_terminal_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
    tri_liftPayoff w i (tri_terminal_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))),
    tri_bo1, tri_bo2M, tri_bo2M, tri_bo2R, tri_bo2R]
  ring

/-- The expected payoff of player `i` conditional on player 2's information set `{M, R}`:
`μ(M) (β₂(L) wᵢ(M, L) + β₂(R) wᵢ(M, R)) + μ(R) (β₂(L) wᵢ(R, L) + β₂(R) wᵢ(R, R))`. -/
theorem tri_condExpPayoff1 (β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ)
    (μ : (j : Fin 2) → triForm.InfoSet j → List (Fin 3) → ℝ) (i : Fin 2) :
    condExpPayoff triForm tri_finite tri_h0 (triPay w) β μ triS1 i =
      μ 1 triS1 [1] * (β 1 triS1 0 * w [1, 0] i + β 1 triS1 1 * w [1, 1] i) +
        μ 1 triS1 [2] * (β 1 triS1 0 * w [2, 0] i + β 1 triS1 1 * w [2, 1] i) := by
  have pM : ∀ x : Fin 3, pathProb triForm tri_finite tri_h0 (triPay w) β [1] [1, x] =
      β 1 triS1 x := by
    intro x
    have e := pathProb_append_movesAt triForm tri_finite tri_h0 (triPay w) β
      (List.prefix_refl [1]) tri_hm1 x
    simpa only [List.cons_append, List.nil_append, pathProb_self, one_mul,
      ImperfectGameForm.behavAt] using e
  have pR : ∀ x : Fin 3, pathProb triForm tri_finite tri_h0 (triPay w) β [2] [2, x] =
      β 1 triS1 x := by
    intro x
    have e := pathProb_append_movesAt triForm tri_finite tri_h0 (triPay w) β
      (List.prefix_refl [2]) tri_hm2 x
    simpa only [List.cons_append, List.nil_append, pathProb_self, one_mul,
      ImperfectGameForm.behavAt, tri_infoOf2] using e
  have hc : ∀ z : List (Fin 3), condOutcome triForm tri_finite tri_h0 (triPay w) β μ triS1 z =
      (if [1] <+: z then μ 1 triS1 [1] *
          pathProb triForm tri_finite tri_h0 (triPay w) β [1] z else 0) +
        (if [2] <+: z then μ 1 triS1 [2] *
          pathProb triForm tri_finite tri_h0 (triPay w) β [2] z else 0) := by
    intro z
    unfold condOutcome
    rw [tri_infoFinset1, Finset.sum_pair (by decide)]
  unfold condExpPayoff
  rw [tri_termSet, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [hc]
  have d1 : ¬ ([1] : List (Fin 3)) <+: [0] := by decide
  have d2 : ¬ ([2] : List (Fin 3)) <+: [0] := by decide
  have d3 : ([1] : List (Fin 3)) <+: [1, 0] := by decide
  have d4 : ¬ ([2] : List (Fin 3)) <+: [1, 0] := by decide
  have d5 : ([1] : List (Fin 3)) <+: [1, 1] := by decide
  have d6 : ¬ ([2] : List (Fin 3)) <+: [1, 1] := by decide
  have d7 : ¬ ([1] : List (Fin 3)) <+: [2, 0] := by decide
  have d8 : ([2] : List (Fin 3)) <+: [2, 0] := by decide
  have d9 : ¬ ([1] : List (Fin 3)) <+: [2, 1] := by decide
  have d10 : ([2] : List (Fin 3)) <+: [2, 1] := by decide
  simp only [d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, ↓reduceIte, pM, pR]
  rw [tri_liftPayoff w i (tri_terminal_iff.mpr (Or.inr (Or.inl rfl))),
    tri_liftPayoff w i (tri_terminal_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))),
    tri_liftPayoff w i (tri_terminal_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
    tri_liftPayoff w i (tri_terminal_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))]
  ring


/-! #### Nash equilibrium and sequential rationality reduce to pure deviations -/

/-- The point mass on the action `a`. -/
def triDirac (a : Fin 3) : Fin 3 → ℝ := fun b => if b = a then 1 else 0

/-- Player 1's payoff from the action `a` against player 2's strategy in `β`. -/
noncomputable def triV1 (β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ) (a : Fin 3) : ℝ :=
  if a = 0 then w [0] 0 else β 1 triS1 0 * w [a, 0] 0 + β 1 triS1 1 * w [a, 1] 0

/-- Player 2's expected payoff from the action `x` against player 1's strategy in `β`. -/
noncomputable def triV2N (β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ) (x : Fin 3) : ℝ :=
  β 0 triS0 0 * w [0] 1 + β 0 triS0 1 * w [1, x] 1 + β 0 triS0 2 * w [2, x] 1

/-- Player 2's expected payoff from the action `x` given his belief `μ` at `{M, R}`. -/
noncomputable def triV2 (μ : (j : Fin 2) → triForm.InfoSet j → List (Fin 3) → ℝ) (x : Fin 3) :
    ℝ :=
  μ 1 triS1 [1] * w [1, x] 1 + μ 1 triS1 [2] * w [2, x] 1

theorem tri_beh1_two {β : triForm.InfoSet 1 → Fin 3 → ℝ} (hβ : triForm.IsBehavioral 1 β) :
    β triS1 2 = 0 :=
  (hβ triS1).2.1 2 fun h => (tri_actionsAt1 2).mp h rfl

theorem tri_beh1_sum {β : triForm.InfoSet 1 → Fin 3 → ℝ} (hβ : triForm.IsBehavioral 1 β) :
    β triS1 0 + β triS1 1 = 1 := by
  have h := (hβ triS1).2.2
  rw [Fin.sum_univ_three, tri_beh1_two hβ] at h
  linarith

theorem tri_beh0_sum {β : triForm.InfoSet 0 → Fin 3 → ℝ} (hβ : triForm.IsBehavioral 0 β) :
    β triS0 0 + β triS0 1 + β triS0 2 = 1 := by
  have h := (hβ triS0).2.2
  rwa [Fin.sum_univ_three] at h

theorem tri_isBehavioral0_dirac (a : Fin 3) :
    triForm.IsBehavioral 0 (fun _ => triDirac a) := by
  intro S
  refine ⟨fun b => ?_, fun b hb => ?_, ?_⟩
  · dsimp only
    unfold triDirac
    split_ifs <;> norm_num
  · rw [tri_infoSet0 S] at hb
    exact absurd (tri_actionsAt0 b) hb
  · simp [triDirac]

theorem tri_isBehavioral1_dirac {x : Fin 3} (hx : x ≠ 2) :
    triForm.IsBehavioral 1 (fun _ => triDirac x) := by
  intro S
  refine ⟨fun b => ?_, fun b hb => ?_, ?_⟩
  · dsimp only
    unfold triDirac
    split_ifs <;> norm_num
  · rw [tri_infoSet1 S, tri_actionsAt1, not_not] at hb
    subst hb
    simp only [triDirac, ite_eq_right_iff, one_ne_zero, imp_false]
    exact fun h => hx h.symm
  · simp [triDirac]

/-- Player 1's payoff is linear in her strategy, with coefficients `triV1`. -/
theorem tri_payoff0_update (β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ)
    (β' : triForm.InfoSet 0 → Fin 3 → ℝ) :
    triForm.behavPayoff tri_finite tri_h0 (triPay w) (update β 0 β') 0 =
      β' triS0 0 * triV1 w β 0 + β' triS0 1 * triV1 w β 1 + β' triS0 2 * triV1 w β 2 := by
  rw [tri_behavPayoff, update_self, update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  simp only [triV1, Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq]

/-- Player 2's payoff is linear in his strategy, with coefficients `triV2N`. -/
theorem tri_payoff1_update (β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ)
    {β' : triForm.InfoSet 1 → Fin 3 → ℝ} (hβ' : triForm.IsBehavioral 1 β') :
    triForm.behavPayoff tri_finite tri_h0 (triPay w) (update β 1 β') 1 =
      β' triS1 0 * triV2N w β 0 + β' triS1 1 * triV2N w β 1 := by
  rw [tri_behavPayoff, update_self, update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  have hs := tri_beh1_sum hβ'
  simp only [triV2N]
  linear_combination (-(β 0 triS0 0 * w [0] 1)) * hs

/-- Player 2's conditional payoff at `{M, R}` is linear in his strategy, with coefficients
`triV2`. -/
theorem tri_cond1_update (β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ)
    (μ : (j : Fin 2) → triForm.InfoSet j → List (Fin 3) → ℝ) (β' : triForm.InfoSet 1 → Fin 3 → ℝ) :
    condExpPayoff triForm tri_finite tri_h0 (triPay w) (update β 1 β') μ triS1 1 =
      β' triS1 0 * triV2 w μ 0 + β' triS1 1 * triV2 w μ 1 := by
  rw [tri_condExpPayoff1, update_self]
  simp only [triV2]
  ring

theorem tri_payoff0_eq (β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ) :
    triForm.behavPayoff tri_finite tri_h0 (triPay w) β 0 =
      β 0 triS0 0 * triV1 w β 0 + β 0 triS0 1 * triV1 w β 1 + β 0 triS0 2 * triV1 w β 2 := by
  have e := tri_payoff0_update w β (β 0)
  rwa [update_eq_self] at e

theorem tri_payoff1_eq {β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ}
    (hβ : triForm.IsBehavioral 1 (β 1)) :
    triForm.behavPayoff tri_finite tri_h0 (triPay w) β 1 =
      β 1 triS1 0 * triV2N w β 0 + β 1 triS1 1 * triV2N w β 1 := by
  have e := tri_payoff1_update w β hβ
  rwa [update_eq_self] at e

theorem tri_cond1_eq (β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ)
    (μ : (j : Fin 2) → triForm.InfoSet j → List (Fin 3) → ℝ) :
    condExpPayoff triForm tri_finite tri_h0 (triPay w) β μ triS1 1 =
      β 1 triS1 0 * triV2 w μ 0 + β 1 triS1 1 * triV2 w μ 1 := by
  have e := tri_cond1_update w β μ (β 1)
  rwa [update_eq_self] at e

/-- A behavioral strategy of player 1 cannot beat the best action. -/
theorem tri_le_of_pure0 {β' : triForm.InfoSet 0 → Fin 3 → ℝ} (hβ' : triForm.IsBehavioral 0 β')
    {v : Fin 3 → ℝ} {P : ℝ} (hv : ∀ a, v a ≤ P) :
    β' triS0 0 * v 0 + β' triS0 1 * v 1 + β' triS0 2 * v 2 ≤ P := by
  have hs := tri_beh0_sum hβ'
  have h0 := mul_le_mul_of_nonneg_left (hv 0) ((hβ' triS0).1 0)
  have h1 := mul_le_mul_of_nonneg_left (hv 1) ((hβ' triS0).1 1)
  have h2 := mul_le_mul_of_nonneg_left (hv 2) ((hβ' triS0).1 2)
  have e : P = (β' triS0 0 + β' triS0 1 + β' triS0 2) * P := by rw [hs, one_mul]
  linarith

/-- A behavioral strategy of player 2 cannot beat the best action. -/
theorem tri_le_of_pure1 {β' : triForm.InfoSet 1 → Fin 3 → ℝ} (hβ' : triForm.IsBehavioral 1 β')
    {v0 v1 P : ℝ} (h0 : v0 ≤ P) (h1 : v1 ≤ P) : β' triS1 0 * v0 + β' triS1 1 * v1 ≤ P := by
  have hs := tri_beh1_sum hβ'
  have e0 := mul_le_mul_of_nonneg_left h0 ((hβ' triS1).1 0)
  have e1 := mul_le_mul_of_nonneg_left h1 ((hβ' triS1).1 1)
  have e : P = (β' triS1 0 + β' triS1 1) * P := by rw [hs, one_mul]
  linarith

theorem tri_dirac_sum0 (a : Fin 3) (v : Fin 3 → ℝ) :
    triDirac a 0 * v 0 + triDirac a 1 * v 1 + triDirac a 2 * v 2 = v a := by
  fin_cases a <;> simp [triDirac]

/-- **Nash equilibria of the game form with payoffs `w`**: a behavioral profile is a Nash
equilibrium iff no pure action of either player does better. -/
theorem tri_isBehavNE_iff {β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ}
    (hβ : ∀ j, triForm.IsBehavioral j (β j)) :
    triForm.IsBehavNE tri_finite tri_h0 (triPay w) β ↔
      (∀ a, triV1 w β a ≤ triForm.behavPayoff tri_finite tri_h0 (triPay w) β 0) ∧
      (∀ x, x ≠ 2 → triV2N w β x ≤ triForm.behavPayoff tri_finite tri_h0 (triPay w) β 1) := by
  constructor
  · rintro ⟨-, h⟩
    refine ⟨fun a => ?_, fun x hx => ?_⟩
    · have := h 0 _ (tri_isBehavioral0_dirac a)
      rwa [tri_payoff0_update, tri_dirac_sum0] at this
    · have := h 1 _ (tri_isBehavioral1_dirac hx)
      rw [tri_payoff1_update w β (tri_isBehavioral1_dirac hx)] at this
      have e : triDirac x 0 * triV2N w β 0 + triDirac x 1 * triV2N w β 1 = triV2N w β x := by
        fin_cases x
        · simp [triDirac]
        · simp [triDirac]
        · exact absurd rfl hx
      rwa [e] at this
  · rintro ⟨h0, h1⟩
    refine ⟨hβ, fun i β' hβ' => ?_⟩
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rw [tri_payoff0_update]
      exact tri_le_of_pure0 hβ' h0
    · rw [tri_payoff1_update w β hβ']
      exact tri_le_of_pure1 hβ' (h1 0 (by decide)) (h1 1 (by decide))

/-- **Sequential rationality in the game form with payoffs `w`**: an assessment is sequentially
rational iff no pure action of player 1 does better at `{∅}` and no pure action of player 2
does better at `{M, R}` given his belief. -/
theorem tri_isSeqRational_iff {β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ}
    {μ : (j : Fin 2) → triForm.InfoSet j → List (Fin 3) → ℝ}
    (hA : IsAssessment triForm tri_finite β μ) :
    IsSeqRational triForm tri_finite tri_h0 (triPay w) β μ ↔
      (∀ a, triV1 w β a ≤ triForm.behavPayoff tri_finite tri_h0 (triPay w) β 0) ∧
      (∀ x, x ≠ 2 → triV2 w μ x ≤ β 1 triS1 0 * triV2 w μ 0 + β 1 triS1 1 * triV2 w μ 1) := by
  have hroot : μ 0 triS0 [] = 1 := hA.2.root triForm tri_finite triS0 tri_S0_eq
  have c0 : ∀ β'', condExpPayoff triForm tri_finite tri_h0 (triPay w) β'' μ triS0 0 =
      triForm.behavPayoff tri_finite tri_h0 (triPay w) β'' 0 := fun β'' => by
    rw [condExpPayoff_root triForm tri_finite tri_h0 _ β'' μ triS0 tri_S0_eq, hroot, one_mul]
  constructor
  · intro h
    refine ⟨fun a => ?_, fun x hx => ?_⟩
    · have := h 0 triS0 _ (tri_isBehavioral0_dirac a)
      rwa [c0, c0, tri_payoff0_update, tri_dirac_sum0] at this
    · have := h 1 triS1 _ (tri_isBehavioral1_dirac hx)
      rw [tri_cond1_update, tri_cond1_eq] at this
      have e : triDirac x 0 * triV2 w μ 0 + triDirac x 1 * triV2 w μ 1 = triV2 w μ x := by
        fin_cases x
        · simp [triDirac]
        · simp [triDirac]
        · exact absurd rfl hx
      rwa [e] at this
  · rintro ⟨h0, h1⟩ i S β' hβ'
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rw [tri_infoSet0 S, c0, c0, tri_payoff0_update]
      exact tri_le_of_pure0 hβ' h0
    · rw [tri_infoSet1 S, tri_cond1_update, tri_cond1_eq]
      exact tri_le_of_pure1 hβ' (h1 0 (by decide)) (h1 1 (by decide))

/-! #### Consistency -/

omit [DecidableEq A] [Fintype A] in
/-- Coordinates of a convergent sequence of behavioral profiles converge. -/
theorem tendsto_coord {βs : ℕ → (j : N) → F.InfoSet j → A → ℝ}
    {β : (j : N) → F.InfoSet j → A → ℝ} (h : Tendsto βs atTop (𝓝 β)) (j : N) (S : F.InfoSet j)
    (a : A) : Tendsto (fun n => βs n j S a) atTop (𝓝 (β j S a)) :=
  tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h j) S) a

/-- The trembles `εₙ = 1 / (2 (n + 1))` used in the consistency sequences of this module. -/
noncomputable def seqEps (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) / 2

theorem seqEps_pos (n : ℕ) : 0 < seqEps n := by
  unfold seqEps
  positivity

theorem seqEps_le_half (n : ℕ) : seqEps n ≤ 1 / 2 := by
  unfold seqEps
  have : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [n.cast_nonneg (α := ℝ)]
  linarith

theorem tendsto_seqEps : Tendsto seqEps atTop (𝓝 0) := by
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2
  rw [zero_div] at this
  exact this

theorem tendsto_comp_seqEps {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun n => g (seqEps n)) atTop (𝓝 (g 0)) :=
  (hg.tendsto 0).comp tendsto_seqEps

/-- Bayes' rule at `{M, R}`: `μ(M) = β₁(M) / (β₁(M) + β₁(R))`. -/
theorem tri_bayesM (β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ) :
    bayesBeliefs triForm tri_finite tri_h0 (triPay w) β 1 triS1 [1] =
      β 0 triS0 1 / (β 0 triS0 1 + β 0 triS0 2) := by
  simp only [bayesBeliefs, tri_infoFinset1]
  rw [Finset.sum_pair (by decide), tri_bo1, tri_bo1]

/-- Bayes' rule at `{M, R}`: `μ(R) = β₁(R) / (β₁(M) + β₁(R))`. -/
theorem tri_bayesR (β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ) :
    bayesBeliefs triForm tri_finite tri_h0 (triPay w) β 1 triS1 [2] =
      β 0 triS0 2 / (β 0 triS0 1 + β 0 triS0 2) := by
  simp only [bayesBeliefs, tri_infoFinset1]
  rw [Finset.sum_pair (by decide), tri_bo1, tri_bo1]

/-- The trembles of the consistency sequence: player 1 trembles to `L, M, R` with weights
`1/3, (2/3) aₑ, (2/3) (1 - aₑ)` where `aₑ = (1 - ε) α + ε / 2` (strictly between `0` and `1`,
tending to `α`); player 2 trembles to `L, R` with weights `1/2, 1/2`. -/
noncomputable def triC (j : Fin 2) (e α : ℝ) (a : Fin 3) : ℝ :=
  if j = 0 then
    (if a = 0 then 1 / 3 else if a = 1 then 2 / 3 * ((1 - e) * α + e / 2)
      else 2 / 3 * (1 - ((1 - e) * α + e / 2)))
  else if a = 2 then 0 else 1 / 2

/-- The consistency sequence `βⁿ = (1 - εₙ) β + εₙ c(εₙ)` (completely mixed, `→ β`, with Bayes
belief `μⁿ(M) → α` when `{M, R}` is not reached). -/
noncomputable def triSeq (β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ) (α : ℝ) (n : ℕ) :
    (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ :=
  fun j S a => (1 - seqEps n) * β j S a + seqEps n * triC j (seqEps n) α a

theorem continuous_triC (j : Fin 2) (α : ℝ) (a : Fin 3) : Continuous fun e => triC j e α a := by
  unfold triC
  split_ifs <;> fun_prop

theorem triC_sum (j : Fin 2) (e α : ℝ) : ∑ a, triC j e α a = 1 := by
  rw [Fin.sum_univ_three]
  rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · simp only [triC, ↓reduceIte, Fin.isValue, one_ne_zero, Fin.reduceEq]
    ring
  · simp only [triC, Fin.isValue, one_ne_zero, ↓reduceIte, Fin.reduceEq]
    norm_num

theorem triC_nonneg (j : Fin 2) {e α : ℝ} (he0 : 0 < e) (he1 : e ≤ 1 / 2) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (a : Fin 3) : 0 ≤ triC j e α a := by
  unfold triC
  split_ifs <;> nlinarith

theorem triC_pos {j : Fin 2} {e α : ℝ} (he0 : 0 < e) (he1 : e ≤ 1 / 2) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {a : Fin 3} (ha : j = 0 ∨ a ≠ 2) : 0 < triC j e α a := by
  unfold triC
  split_ifs with h1 h2 h3 h4
  · norm_num
  · nlinarith
  · nlinarith
  · rcases ha with ha | ha
    · exact absurd ha h1
    · exact absurd h4 ha
  · norm_num

theorem tri_triSeq_completelyMixed {β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ}
    (hβ : ∀ j, triForm.IsBehavioral j (β j)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (n : ℕ) :
    IsCompletelyMixed triForm (triSeq β α n) := by
  have he0 := seqEps_pos n
  have he1 := seqEps_le_half n
  refine ⟨fun j S => ⟨fun a => ?_, fun a ha => ?_, ?_⟩, fun j S a ha => ?_⟩
  · exact add_nonneg (mul_nonneg (by linarith) ((hβ j S).1 a))
      (mul_nonneg he0.le (triC_nonneg j he0 he1 hα0 hα1 a))
  · rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · obtain rfl := tri_infoSet0 S
      exact absurd (tri_actionsAt0 a) ha
    · obtain rfl := tri_infoSet1 S
      have h2 : a = 2 := by
        by_contra h
        exact ha ((tri_actionsAt1 a).mpr h)
      subst h2
      simp only [triSeq, triC, tri_beh1_two (hβ 1), Fin.isValue, one_ne_zero, ↓reduceIte,
        mul_zero, add_zero]
  · simp only [triSeq]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, (hβ j S).2.2, triC_sum]
    ring
  · refine add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) ((hβ j S).1 a))
      (mul_pos he0 (triC_pos he0 he1 hα0 hα1 ?_))
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · exact Or.inl rfl
    · obtain rfl := tri_infoSet1 S
      exact Or.inr ((tri_actionsAt1 a).mp ha)

theorem tri_triSeq_tendsto (β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ) (α : ℝ) :
    Tendsto (triSeq β α) atTop (𝓝 β) := by
  refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun S => tendsto_pi_nhds.mpr
    fun a => ?_
  have := tendsto_comp_seqEps (g := fun e => (1 - e) * β j S a + e * triC j e α a)
    (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul (continuous_triC j α a)))
  simp only [sub_zero, one_mul, zero_mul, add_zero] at this
  exact this

/-- **Consistency in the game form of Figures 219.1-227.1.** An assessment is consistent iff,
when player 2's information set is reached (`β₁(M) + β₁(R) > 0`), his belief is given by
Bayes' rule, `μ(M) = β₁(M) / (β₁(M) + β₁(R))`; when it is not reached every belief is
consistent (the sequence `triSeq`). -/
theorem tri_isConsistent_iff {β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ}
    {μ : (j : Fin 2) → triForm.InfoSet j → List (Fin 3) → ℝ}
    (hA : IsAssessment triForm tri_finite β μ) :
    IsConsistentAssessment triForm tri_finite tri_h0 (triPay w) β μ ↔
      (0 < β 0 triS0 1 + β 0 triS0 2 →
        μ 1 triS1 [1] * (β 0 triS0 1 + β 0 triS0 2) = β 0 triS0 1) := by
  have hsum : μ 1 triS1 [1] + μ 1 triS1 [2] = 1 := by
    have := (hA.2 1 triS1).2
    rwa [tri_infoFinset1, Finset.sum_pair (by decide)] at this
  constructor
  · rintro ⟨βs, -, hT, hB⟩ hpos
    have h1 := hB 1 triS1 [1] (tri_mem_S1.mpr (Or.inl rfl))
    simp only [tri_bayesM] at h1
    have hlim := (tendsto_coord triForm hT 0 triS0 1).div
      ((tendsto_coord triForm hT 0 triS0 1).add (tendsto_coord triForm hT 0 triS0 2)) hpos.ne'
    rw [tendsto_nhds_unique h1 hlim]
    field_simp
  · intro hcons
    have hα0 : 0 ≤ μ 1 triS1 [1] := (hA.2 1 triS1).1 [1] (tri_mem_S1.mpr (Or.inl rfl))
    have hα1 : μ 1 triS1 [1] ≤ 1 := by
      have := (hA.2 1 triS1).1 [2] (tri_mem_S1.mpr (Or.inr rfl))
      linarith
    refine ⟨triSeq β (μ 1 triS1 [1]), tri_triSeq_completelyMixed hA.1 hα0 hα1,
      tri_triSeq_tendsto β _, fun j S h hh => ?_⟩
    have hT := tri_triSeq_tendsto β (μ 1 triS1 [1])
    have hb1 := (hA.1 0 triS0).1 1
    have hb2 := (hA.1 0 triS0).1 2
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · obtain rfl := tri_infoSet0 S
      rw [tri_S0_eq, Set.mem_singleton_iff] at hh
      subst hh
      simp only [bayesBeliefs_root triForm tri_finite tri_h0 _ _ triS0 tri_S0_eq,
        hA.2.root triForm tri_finite triS0 tri_S0_eq]
      exact tendsto_const_nhds
    · obtain rfl := tri_infoSet1 S
      by_cases hpos : 0 < β 0 triS0 1 + β 0 triS0 2
      · have hα : μ 1 triS1 [1] = β 0 triS0 1 / (β 0 triS0 1 + β 0 triS0 2) := by
          rw [eq_div_iff hpos.ne']
          exact hcons hpos
        have hden := (tendsto_coord triForm hT 0 triS0 1).add (tendsto_coord triForm hT 0 triS0 2)
        rcases tri_mem_S1.mp hh with rfl | rfl
        · simp only [tri_bayesM]
          have key := (tendsto_coord triForm hT 0 triS0 1).div hden hpos.ne'
          rw [← hα] at key
          exact key
        · simp only [tri_bayesR]
          have hβ' : μ 1 triS1 [2] = β 0 triS0 2 / (β 0 triS0 1 + β 0 triS0 2) := by
            rw [eq_div_iff hpos.ne']
            rw [eq_div_iff hpos.ne'] at hα
            linear_combination (-1 : ℝ) * hα + (β 0 triS0 1 + β 0 triS0 2) * hsum
          have key := (tendsto_coord triForm hT 0 triS0 2).div hden hpos.ne'
          rw [← hβ'] at key
          exact key
      · have e1 : β 0 triS0 1 = 0 := by linarith
        have e2 : β 0 triS0 2 = 0 := by linarith
        have ha := tendsto_comp_seqEps (g := fun e => (1 - e) * μ 1 triS1 [1] + e / 2)
          (by fun_prop)
        simp only [sub_zero, one_mul, zero_div, add_zero] at ha
        rcases tri_mem_S1.mp hh with rfl | rfl
        · simp only [tri_bayesM]
          refine ha.congr fun n => ?_
          have he := (seqEps_pos n).ne'
          simp only [triSeq, triC, e1, e2, Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq,
            mul_zero, zero_add]
          field_simp
          ring
        · simp only [tri_bayesR]
          have ha' := ha.const_sub 1
          rw [show (1 : ℝ) - μ 1 triS1 [1] = μ 1 triS1 [2] by linarith] at ha'
          refine ha'.congr fun n => ?_
          have he := (seqEps_pos n).ne'
          simp only [triSeq, triC, e1, e2, Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq,
            mul_zero, zero_add]
          field_simp
          ring

/-- **Sequential equilibria of the game form of Figures 219.1-227.1**: an assessment is a
sequential equilibrium iff it is sequentially rational (no profitable pure deviation, at `{∅}`
and at `{M, R}`) and Bayes' rule holds at `{M, R}` when it is reached. -/
theorem tri_isSeqEquilibrium_iff (β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ)
    (μ : (j : Fin 2) → triForm.InfoSet j → List (Fin 3) → ℝ) :
    IsSeqEquilibrium triForm tri_finite tri_h0 (triPay w) β μ ↔
      IsAssessment triForm tri_finite β μ ∧
      ((∀ a, triV1 w β a ≤ triForm.behavPayoff tri_finite tri_h0 (triPay w) β 0) ∧
        (∀ x, x ≠ 2 → triV2 w μ x ≤ β 1 triS1 0 * triV2 w μ 0 + β 1 triS1 1 * triV2 w μ 1)) ∧
      (0 < β 0 triS0 1 + β 0 triS0 2 →
        μ 1 triS1 [1] * (β 0 triS0 1 + β 0 triS0 2) = β 0 triS0 1) :=
  ⟨fun h => ⟨h.1, (tri_isSeqRational_iff w h.1).mp h.2.1, (tri_isConsistent_iff w h.1).mp h.2.2⟩,
    fun ⟨hA, h1, h2⟩ => ⟨hA, (tri_isSeqRational_iff w hA).mpr h1,
      (tri_isConsistent_iff w hA).mpr h2⟩⟩

/-! #### Profiles and beliefs given by vectors -/

/-- The behavioral profile in which player 1 uses `p` and player 2 uses `q`. -/
noncomputable def triProf (p q : Fin 3 → ℝ) : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ :=
  fun j _ a => if j = 0 then p a else q a

/-- The belief system in which player 2 assigns probability `α` to `M` (and `1 - α` to `R`). -/
noncomputable def triBel (α : ℝ) : (j : Fin 2) → triForm.InfoSet j → List (Fin 3) → ℝ :=
  fun j _ h => if j = 0 then 1 else if h = [1] then α else 1 - α

theorem tri_infoFinset0 : infoFinset triForm tri_finite triS0.1 = {[]} := by
  ext h
  rw [mem_infoFinset, tri_S0_eq]
  simp

theorem triDirac_nonneg (a b : Fin 3) : 0 ≤ triDirac a b := by
  unfold triDirac
  split_ifs <;> norm_num

theorem triDirac_sum (a : Fin 3) : triDirac a 0 + triDirac a 1 + triDirac a 2 = 1 := by
  fin_cases a <;> simp [triDirac]

theorem tri_isBehavioral_prof {p q : Fin 3 → ℝ} (hp : ∀ a, 0 ≤ p a)
    (hps : p 0 + p 1 + p 2 = 1) (hq : ∀ a, 0 ≤ q a) (hq2 : q 2 = 0) (hqs : q 0 + q 1 = 1) :
    ∀ j, triForm.IsBehavioral j (triProf p q j) := by
  intro j S
  rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · refine ⟨fun a => hp a, fun a ha => ?_, ?_⟩
    · rw [tri_infoSet0 S] at ha
      exact absurd (tri_actionsAt0 a) ha
    · simp only [triProf, ↓reduceIte, Fin.sum_univ_three]
      exact hps
  · refine ⟨fun a => hq a, fun a ha => ?_, ?_⟩
    · rw [tri_infoSet1 S, tri_actionsAt1, not_not] at ha
      subst ha
      simpa [triProf] using hq2
    · simp only [triProf, Fin.isValue, one_ne_zero, ↓reduceIte, Fin.sum_univ_three, hq2,
        add_zero]
      exact hqs

theorem tri_isBeliefs_bel {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsBeliefs triForm tri_finite (triBel α) := by
  intro j S
  rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · obtain rfl := tri_infoSet0 S
    refine ⟨fun h _ => by simp [triBel], ?_⟩
    rw [tri_infoFinset0, Finset.sum_singleton]
    simp [triBel]
  · obtain rfl := tri_infoSet1 S
    refine ⟨fun h hh => ?_, ?_⟩
    · rcases tri_mem_S1.mp hh with rfl | rfl
      · simpa [triBel] using hα0
      · simp [triBel]
        linarith
    · rw [tri_infoFinset1, Finset.sum_pair (by decide)]
      simp [triBel]

theorem tri_isAssessment_prof {p q : Fin 3 → ℝ} {α : ℝ} (hp : ∀ a, 0 ≤ p a)
    (hps : p 0 + p 1 + p 2 = 1) (hq : ∀ a, 0 ≤ q a) (hq2 : q 2 = 0) (hqs : q 0 + q 1 = 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsAssessment triForm tri_finite (triProf p q) (triBel α) :=
  ⟨tri_isBehavioral_prof hp hps hq hq2 hqs, tri_isBeliefs_bel hα0 hα1⟩

theorem tri_isCompletelyMixed_prof {p q : Fin 3 → ℝ} (hp : ∀ a, 0 < p a)
    (hps : p 0 + p 1 + p 2 = 1) (hq0 : 0 < q 0) (hq1 : 0 < q 1) (hq2 : q 2 = 0)
    (hqs : q 0 + q 1 = 1) : IsCompletelyMixed triForm (triProf p q) := by
  have hq : ∀ a, 0 ≤ q a := fun a => by
    fin_cases a
    · exact hq0.le
    · exact hq1.le
    · exact hq2.ge
  refine ⟨tri_isBehavioral_prof (fun a => (hp a).le) hps hq hq2 hqs, fun j S a ha => ?_⟩
  rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · simpa [triProf] using hp a
  · rw [tri_infoSet1 S, tri_actionsAt1] at ha
    simp only [triProf, Fin.isValue, one_ne_zero, ↓reduceIte]
    fin_cases a
    · exact hq0
    · exact hq1
    · exact absurd rfl ha

theorem tri_tendsto_prof {p q : ℕ → Fin 3 → ℝ} {p₀ q₀ : Fin 3 → ℝ}
    (hp : ∀ a, Tendsto (fun n => p n a) atTop (𝓝 (p₀ a)))
    (hq : ∀ a, Tendsto (fun n => q n a) atTop (𝓝 (q₀ a))) :
    Tendsto (fun n => triProf (p n) (q n)) atTop (𝓝 (triProf p₀ q₀)) := by
  refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun S => tendsto_pi_nhds.mpr
    fun a => ?_
  rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · simpa [triProf] using hp a
  · simpa [triProf] using hq a

theorem tri_beliefs_sum {μ : (j : Fin 2) → triForm.InfoSet j → List (Fin 3) → ℝ}
    (hμ : IsBeliefs triForm tri_finite μ) : μ 1 triS1 [1] + μ 1 triS1 [2] = 1 := by
  have := (hμ 1 triS1).2
  rwa [tri_infoFinset1, Finset.sum_pair (by decide)] at this

theorem tri_beliefs_nonneg {μ : (j : Fin 2) → triForm.InfoSet j → List (Fin 3) → ℝ}
    (hμ : IsBeliefs triForm tri_finite μ) :
    0 ≤ μ 1 triS1 [1] ∧ 0 ≤ μ 1 triS1 [2] :=
  ⟨(hμ 1 triS1).1 _ (tri_mem_S1.mpr (Or.inl rfl)), (hμ 1 triS1).1 _ (tri_mem_S1.mpr (Or.inr rfl))⟩

/-! ### Figure 219.1 -/

/-- The payoffs of Figure 219.1: `L` gives `(2, 2)`; `(M, L)` `(3, 1)`, `(M, R)` `(0, 0)`,
`(R, L)` `(0, 2)`, `(R, R)` `(1, 1)`. -/
def w219 : List (Fin 3) → Fin 2 → ℝ
  | [0] => fun _ => 2
  | [1, 0] => fun i => if i = 0 then 3 else 1
  | [2, 0] => fun i => if i = 0 then 0 else 2
  | [2, 1] => fun _ => 1
  | _ => fun _ => 0

/-- The profile `(L, R)`: player 1 chooses `L`, player 2 chooses `R`. -/
noncomputable abbrev triLR : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ :=
  triProf (triDirac 0) (triDirac 1)

/-- The profile `(M, L)`. -/
noncomputable abbrev triML : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ :=
  triProf (triDirac 1) (triDirac 0)

theorem triLR_isBehavioral : ∀ j, triForm.IsBehavioral j (triLR j) :=
  tri_isBehavioral_prof (triDirac_nonneg 0) (triDirac_sum 0) (triDirac_nonneg 1)
    (by simp [triDirac]) (by simp [triDirac])

theorem triML_isBehavioral : ∀ j, triForm.IsBehavioral j (triML j) :=
  tri_isBehavioral_prof (triDirac_nonneg 1) (triDirac_sum 1) (triDirac_nonneg 0)
    (by simp [triDirac]) (by simp [triDirac])

/-- Under `(L, R)` player 2's information set `{M, R}` is reached with probability zero (for any
payoffs). -/
theorem triLR_unreached (w' : List (Fin 3) → Fin 2 → ℝ) :
    ∀ h ∈ triS1.1, triForm.behavOutcome tri_finite tri_h0 (triPay w') triLR h = 0 := by
  intro h hh
  rcases tri_mem_S1.mp hh with rfl | rfl <;> simp [tri_bo1, triProf, triDirac]

/-- **Claim** (O&R, §12.1, p. 219). In the game of Figure 219.1, `(L, R)` is a Nash equilibrium
and, if player 1 adheres to it, player 2's information set is not reached. -/
theorem claim_12_1_b :
    triForm.IsBehavNE tri_finite tri_h0 (triPay w219) triLR ∧
      ∀ h ∈ triS1.1, triForm.behavOutcome tri_finite tri_h0 (triPay w219) triLR h = 0 := by
  refine ⟨(tri_isBehavNE_iff w219 triLR_isBehavioral).mpr ⟨fun a => ?_, fun x hx => ?_⟩,
    triLR_unreached w219⟩
  · rw [tri_behavPayoff]
    fin_cases a <;> norm_num [triV1, triProf, triDirac, w219]
  · rw [tri_behavPayoff]
    fin_cases x <;> first | exact absurd rfl hx | norm_num [triV2N, triProf, triDirac, w219]

/-- **Claim** (O&R, §12.1, p. 220). In Figure 219.1, at player 2's information set `R` is worse
than `L` whatever player 2 believes (`L` is better after `M` and after `R`); hence `(L, R)` with
any belief system is not sequentially rational (it fails optimality at player 2's information
set), while the Nash equilibrium `(M, L)`, with the belief `μ(M) = 1` derived from it, is
sequentially rational, indeed a sequential equilibrium. -/
theorem claim_12_1_c :
    (∀ μ, IsBeliefs triForm tri_finite μ → triV2 w219 μ 1 < triV2 w219 μ 0) ∧
    (∀ μ, IsAssessment triForm tri_finite triLR μ →
      ¬ IsSeqRational triForm tri_finite tri_h0 (triPay w219) triLR μ) ∧
    triForm.IsBehavNE tri_finite tri_h0 (triPay w219) triML ∧
    IsSeqEquilibrium triForm tri_finite tri_h0 (triPay w219) triML (triBel 1) := by
  have hlt : ∀ μ, IsBeliefs triForm tri_finite μ → triV2 w219 μ 1 < triV2 w219 μ 0 := by
    intro μ hμ
    have hs := tri_beliefs_sum hμ
    have hn := tri_beliefs_nonneg hμ
    simp only [triV2, w219]
    norm_num
    linarith
  refine ⟨hlt, fun μ hA hSR => ?_, ?_, ?_⟩
  · have h := ((tri_isSeqRational_iff w219 hA).mp hSR).2 0 (by decide)
    have := hlt μ hA.2
    simp only [triProf, triDirac, Fin.isValue, one_ne_zero, ↓reduceIte, zero_mul,
      zero_add, one_mul, zero_ne_one] at h
    linarith
  · refine (tri_isBehavNE_iff w219 triML_isBehavioral).mpr ⟨fun a => ?_, fun x hx => ?_⟩
    · rw [tri_behavPayoff]
      fin_cases a <;> norm_num [triV1, triProf, triDirac, w219]
    · rw [tri_behavPayoff]
      fin_cases x <;> first | exact absurd rfl hx | norm_num [triV2N, triProf, triDirac, w219]
  · refine (tri_isSeqEquilibrium_iff w219 _ _).mpr ⟨tri_isAssessment_prof (triDirac_nonneg 1)
      (triDirac_sum 1) (triDirac_nonneg 0) (by simp [triDirac]) (by simp [triDirac]) zero_le_one
      le_rfl, ⟨fun a => ?_, fun x hx => ?_⟩, fun _ => ?_⟩
    · rw [tri_behavPayoff]
      fin_cases a <;> norm_num [triV1, triProf, triDirac, w219]
    · fin_cases x <;> first | exact absurd rfl hx |
        norm_num [triV2, triProf, triDirac, triBel, w219]
    · norm_num [triProf, triDirac, triBel]

/-! ### Figure 220.1 -/

/-- Player 2's optimality at `{M, R}` (against all his behavioral strategies) reduces to his two
actions. -/
theorem tri_opt1_iff (β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ)
    (μ : (j : Fin 2) → triForm.InfoSet j → List (Fin 3) → ℝ) :
    (∀ β', triForm.IsBehavioral 1 β' →
      condExpPayoff triForm tri_finite tri_h0 (triPay w) (update β 1 β') μ triS1 1 ≤
        condExpPayoff triForm tri_finite tri_h0 (triPay w) β μ triS1 1) ↔
      triV2 w μ 0 ≤ condExpPayoff triForm tri_finite tri_h0 (triPay w) β μ triS1 1 ∧
        triV2 w μ 1 ≤ condExpPayoff triForm tri_finite tri_h0 (triPay w) β μ triS1 1 := by
  constructor
  · intro h
    have h0 := h _ (tri_isBehavioral1_dirac (by decide : (0 : Fin 3) ≠ 2))
    have h1 := h _ (tri_isBehavioral1_dirac (by decide : (1 : Fin 3) ≠ 2))
    rw [tri_cond1_update] at h0 h1
    simp only [triDirac, Fin.isValue, ↓reduceIte, one_mul, zero_ne_one, zero_mul, add_zero,
      one_ne_zero, zero_add] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩ β' hβ'
    rw [tri_cond1_update]
    exact tri_le_of_pure1 hβ' h0 h1

/-- The payoffs of Figure 220.1: as in Figure 219.1 except `(M, R)`, which gives `(0, 2)`. -/
def w220 : List (Fin 3) → Fin 2 → ℝ
  | [0] => fun _ => 2
  | [1, 0] => fun i => if i = 0 then 3 else 1
  | [1, 1] => fun i => if i = 0 then 0 else 2
  | [2, 0] => fun i => if i = 0 then 0 else 2
  | [2, 1] => fun _ => 1
  | _ => fun _ => 0

/-- **Claim** (O&R, §12.1, p. 220). In the game of Figure 220.1, `(L, R)` is a Nash equilibrium
in which player 2's information set is not reached. -/
theorem claim_12_1_e :
    triForm.IsBehavNE tri_finite tri_h0 (triPay w220) triLR ∧
      ∀ h ∈ triS1.1, triForm.behavOutcome tri_finite tri_h0 (triPay w220) triLR h = 0 := by
  refine ⟨(tri_isBehavNE_iff w220 triLR_isBehavioral).mpr ⟨fun a => ?_, fun x hx => ?_⟩,
    triLR_unreached w220⟩
  · rw [tri_behavPayoff]
    fin_cases a <;> norm_num [triV1, triProf, triDirac, w220]
  · rw [tri_behavPayoff]
    fin_cases x <;> first | exact absurd rfl hx | norm_num [triV2N, triProf, triDirac, w220]

/-- **Claim** (O&R, §12.1, p. 220). In Figure 220.1, player 2's optimal action at his
information set depends on his belief: `R` is optimal (among all his behavioral strategies) iff
he assigns probability at least `1/2` to `M`, and `L` is optimal iff he assigns probability at
most `1/2` to `M` (his expected payoffs are `1 + μ(M)` and `2 - μ(M)`). -/
theorem claim_12_1_f {β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ}
    (hβ : triForm.IsBehavioral 1 (β 1)) {μ : (j : Fin 2) → triForm.InfoSet j → List (Fin 3) → ℝ}
    (hμ : IsBeliefs triForm tri_finite μ) :
    (β 1 triS1 1 = 1 →
      ((∀ β', triForm.IsBehavioral 1 β' →
        condExpPayoff triForm tri_finite tri_h0 (triPay w220) (update β 1 β') μ triS1 1 ≤
          condExpPayoff triForm tri_finite tri_h0 (triPay w220) β μ triS1 1) ↔
        1 / 2 ≤ μ 1 triS1 [1])) ∧
    (β 1 triS1 0 = 1 →
      ((∀ β', triForm.IsBehavioral 1 β' →
        condExpPayoff triForm tri_finite tri_h0 (triPay w220) (update β 1 β') μ triS1 1 ≤
          condExpPayoff triForm tri_finite tri_h0 (triPay w220) β μ triS1 1) ↔
        μ 1 triS1 [1] ≤ 1 / 2)) := by
  have hs := tri_beliefs_sum hμ
  have hb := tri_beh1_sum hβ
  have v0 : triV2 w220 μ 0 = 2 - μ 1 triS1 [1] := by
    simp only [triV2, w220]
    norm_num
    linarith
  have v1 : triV2 w220 μ 1 = 1 + μ 1 triS1 [1] := by
    simp only [triV2, w220]
    norm_num
    linarith
  refine ⟨fun hR => ?_, fun hL => ?_⟩
  · rw [tri_opt1_iff, tri_cond1_eq, v0, v1, hR, show β 1 triS1 0 = 0 by linarith]
    constructor
    · rintro ⟨h0, -⟩
      linarith
    · intro h
      constructor <;> linarith
  · rw [tri_opt1_iff, tri_cond1_eq, v0, v1, hL, show β 1 triS1 1 = 0 by linarith]
    constructor
    · rintro ⟨-, h1⟩
      linarith
    · intro h
      constructor <;> linarith

/-- **Claim** (O&R, §12.1, p. 220). In Figure 220.1 player 2's belief cannot be derived from
`(L, R)`: his information set has probability zero, and Bayes' rule (with `0/0 = 0`) gives no
probability distribution on it. -/
theorem claim_12_1_g :
    (∀ h ∈ triS1.1, triForm.behavOutcome tri_finite tri_h0 (triPay w220) triLR h = 0) ∧
      ¬ IsBeliefs triForm tri_finite
        (bayesBeliefs triForm tri_finite tri_h0 (triPay w220) triLR) := by
  refine ⟨triLR_unreached w220, fun h => ?_⟩
  have := (h 1 triS1).2
  rw [tri_infoFinset1, Finset.sum_pair (by decide), tri_bayesM, tri_bayesR] at this
  norm_num [triProf, triDirac] at this

/-- **Claim** (O&R, §12.1, p. 221). Consistency with strategies in Figure 220.1: if player 1's
strategy gives positive probability to `M` or `R`, Bayes' rule gives player 2's belief
`μ(M) = β₁(M) / (β₁(M) + β₁(R))`; so `(M, L)` is not supported by the belief that `R` occurred:
every consistent assessment with profile `(M, L)` has `μ(M) = 1`, although `(M, L)` with the
belief `μ(R) = 1` is sequentially rational. -/
theorem claim_12_1_k :
    (∀ β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ, 0 < β 0 triS0 1 + β 0 triS0 2 →
      bayesBeliefs triForm tri_finite tri_h0 (triPay w220) β 1 triS1 [1] =
        β 0 triS0 1 / (β 0 triS0 1 + β 0 triS0 2)) ∧
    (∀ μ, IsAssessment triForm tri_finite triML μ →
      IsConsistentAssessment triForm tri_finite tri_h0 (triPay w220) triML μ →
        μ 1 triS1 [1] = 1) ∧
    IsSeqRational triForm tri_finite tri_h0 (triPay w220) triML (triBel 0) ∧
    ¬ IsConsistentAssessment triForm tri_finite tri_h0 (triPay w220) triML (triBel 0) := by
  have hA0 : IsAssessment triForm tri_finite triML (triBel 0) :=
    tri_isAssessment_prof (triDirac_nonneg 1) (triDirac_sum 1) (triDirac_nonneg 0)
      (by simp [triDirac]) (by simp [triDirac]) le_rfl zero_le_one
  have key : ∀ μ, IsAssessment triForm tri_finite triML μ →
      IsConsistentAssessment triForm tri_finite tri_h0 (triPay w220) triML μ →
        μ 1 triS1 [1] = 1 := by
    intro μ hA hC
    have := (tri_isConsistent_iff w220 hA).mp hC (by norm_num [triProf, triDirac])
    norm_num [triProf, triDirac] at this
    exact this
  refine ⟨fun β _ => tri_bayesM w220 β, key, ?_, fun hC => ?_⟩
  · refine (tri_isSeqRational_iff w220 hA0).mpr ⟨fun a => ?_, fun x hx => ?_⟩
    · rw [tri_behavPayoff]
      fin_cases a <;> norm_num [triV1, triProf, triDirac, w220]
    · fin_cases x <;> first | exact absurd rfl hx |
        norm_num [triV2, triProf, triDirac, triBel, w220]
  · have := key _ hA0 hC
    norm_num [triBel] at this

/-- **Claim** (O&R, §12.2, p. 225). In Figure 220.1 the assessment `(β, μ)` with `β₁(L) = 1`,
`β₂(R) = 1` and `μ({M, R})(M) = α` is consistent for every `α ∈ [0, 1]`. (The book's sequence
is not completely mixed for `α ∈ {0, 1}`, `claim_12_2_n_printed_false`; the proof uses the
corrected sequence `triSeq`, player 1 trembling to `M` and `R` with weights `(2/3) aₑ` and
`(2/3) (1 - aₑ)`, `aₑ = (1 - ε) α + ε / 2 ∈ (0, 1)`, through `tri_isConsistent_iff`.) -/
theorem claim_12_2_n {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsConsistentAssessment triForm tri_finite tri_h0 (triPay w220) triLR (triBel α) :=
  (tri_isConsistent_iff w220 (tri_isAssessment_prof (triDirac_nonneg 0) (triDirac_sum 0)
    (triDirac_nonneg 1) (by simp [triDirac]) (by simp [triDirac]) hα0 hα1)).mpr
    fun h => absurd h (by norm_num [triProf, triDirac])

/-- The book's sequence for Figure 220.1 (p. 225): `β₁ᵉ = (1 - ε, αε, (1 - α)ε)`,
`β₂ᵉ = (ε, 1 - ε)`. -/
noncomputable def fig220Printed (α ε : ℝ) : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ :=
  triProf (fun a => if a = 0 then 1 - ε else if a = 1 then α * ε else (1 - α) * ε)
    (fun a => if a = 0 then ε else if a = 1 then 1 - ε else 0)

/-- **Claim** (O&R, §12.2, p. 225), the printed sequence. For `α = 1` (in the range `α ≥ 1/2`
of the claim) and for `α = 0` the book's `β₁ᵉ = (1 - ε, αε, (1 - α)ε)` gives probability zero
to `R`, resp. `M`, so it is not completely mixed for any `ε`. -/
theorem claim_12_2_n_printed_false :
    ((1 : ℝ) ∈ Set.Icc (1 / 2) 1 ∧ ∀ ε, ¬ IsCompletelyMixed triForm (fig220Printed 1 ε)) ∧
      ∀ ε, ¬ IsCompletelyMixed triForm (fig220Printed 0 ε) := by
  refine ⟨⟨⟨by norm_num, le_rfl⟩, fun ε h => ?_⟩, fun ε h => ?_⟩
  · have := h.2 0 triS0 2 (tri_actionsAt0 2)
    norm_num [fig220Printed, triProf] at this
  · have := h.2 0 triS0 1 (tri_actionsAt0 1)
    norm_num [fig220Printed, triProf] at this

/-- **Claim** (O&R, §12.2, p. 225), the printed sequence for `0 < α < 1`: there it is
completely mixed (for `0 < ε < 1`) and Bayes' rule gives exactly `μᵉ(M) = α`. -/
theorem claim_12_2_n_printed_interior {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    IsCompletelyMixed triForm (fig220Printed α ε) ∧
      bayesBeliefs triForm tri_finite tri_h0 (triPay w220) (fig220Printed α ε) 1 triS1 [1] =
        α := by
  refine ⟨tri_isCompletelyMixed_prof (fun a => ?_) ?_ (by simpa using hε0) ?_ (by simp)
    (by simp), ?_⟩
  · fin_cases a
    · simpa using hε1
    · simpa using mul_pos hα0 hε0
    · simpa using mul_pos (sub_pos.mpr hα1) hε0
  · simp
    ring
  · simpa using hε1
  · rw [tri_bayesM]
    simp only [fig220Printed, triProf, Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq]
    field_simp
    ring

/-- **Claim** (O&R, §12.2, p. 225). In Figure 220.1 the consistent assessment `((L, R), μ)` with
`μ(M) = α ∈ [0, 1]` is sequentially rational iff `α ≥ 1/2`; so it is a sequential equilibrium
iff `α ≥ 1/2` (the book: "for `α ≥ 1/2`"). -/
theorem claim_12_2_o {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (IsSeqRational triForm tri_finite tri_h0 (triPay w220) triLR (triBel α) ↔ 1 / 2 ≤ α) ∧
    (IsSeqEquilibrium triForm tri_finite tri_h0 (triPay w220) triLR (triBel α) ↔ 1 / 2 ≤ α) := by
  have hA : IsAssessment triForm tri_finite triLR (triBel α) :=
    tri_isAssessment_prof (triDirac_nonneg 0) (triDirac_sum 0) (triDirac_nonneg 1)
      (by simp [triDirac]) (by simp [triDirac]) hα0 hα1
  have hSR : IsSeqRational triForm tri_finite tri_h0 (triPay w220) triLR (triBel α) ↔
      1 / 2 ≤ α := by
    rw [tri_isSeqRational_iff w220 hA]
    constructor
    · rintro ⟨-, h⟩
      have := h 0 (by decide)
      norm_num [triV2, triProf, triDirac, triBel, w220] at this
      linarith
    · intro h
      refine ⟨fun a => ?_, fun x hx => ?_⟩
      · rw [tri_behavPayoff]
        fin_cases a <;> norm_num [triV1, triProf, triDirac, w220]
      · fin_cases x
        · norm_num [triV2, triProf, triDirac, triBel, w220]
          linarith
        · norm_num [triV2, triProf, triDirac, triBel, w220]
        · exact absurd rfl hx
  exact ⟨hSR, ⟨fun h => hSR.mp h.2.1, fun h => ⟨hA, hSR.mpr h, claim_12_2_n hα0 hα1⟩⟩⟩
end OR.SequentialEquilibrium
