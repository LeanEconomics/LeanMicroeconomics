/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORSequentialEquilibrium.Examples

/-!
# Structural consistency; Example 228.2 (O&R §12.2, pp. 228-229)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.2, pp. 228-229.

* **Definition 228.1** (`IsStructurallyConsistent`, `definition_228_1`): `μ` is structurally
  consistent if for every information set `I` some profile `β` of behavioral strategies reaches
  `I` with positive probability (`infoReachProb`) and gives `μ(I)` by Bayes' rule (different
  profiles for different information sets: `claim_12_2_r`, in `StructuralConsistency3`).
* General facts: `tendsto_behavOutcome` (outcomes are continuous in the profile) and
  `bayesBeliefs_of_consistent` (a consistent assessment satisfies Bayes' rule at every
  information set reached with positive probability).
* **Example 228.2** (Figure 228.1, `g228Form`): `example_228_2` (the Nash equilibria are exactly
  `β₁(R) = β₂(R) = 1`, `β₃(R) ∈ [1/3, 2/3]`; `example_228_2_outcome`: the unique Nash equilibrium
  outcome is `(R, R)`), `example_228_2_seqRational` (sequential rationality forces
  `μ(I₃)(L, R) = μ(I₃)(R, L)`), `example_228_2_consistent` (with such a belief the assessment is
  consistent iff `γ = 1/2`, and `μ(I₂)(R) = 1`), `example_228_2_seqEquilibrium` (the sequential
  equilibria, completely), `example_228_2_not_structurallyConsistent` (the belief `(0, 1/2, 1/2)`
  is not structurally consistent) and `claim_12_2_s` (a sequential equilibrium whose belief
  system is not structurally consistent).

## Departures

* "`I` is reached with positive probability under `β`" is `0 < ∑_{h ∈ I} O(β)(h)`; the profile
  `β` ranges over profiles of behavioral strategies. The definition is stated for every game
  form (O&R assume perfect recall; the definition does not use it).
* Example 228.2: "consistent iff `γ = 1/2`" also needs player 2's belief `μ(I₂)(R) = 1` (forced by
  Bayes' rule, since `I₂` is reached); `example_228_2_consistent` states both.
-/

namespace OR.SequentialEquilibrium

open OR.ImperfectInformation OR.PerfectInformation Function Filter Topology

/-! ### Definition 228.1 -/

variable {N A : Type*} (F : ImperfectGameForm N A) (hfin : F.base.form.H.Finite)
  [DecidableEq A] [Fintype A] (h0 : F.base.form.IsNonterminal [])
  (u : N → F.base.form.Terminal → ℝ)

/-- The probability `∑_{h ∈ I} O(β)(h)` that the information set `I` is reached under `β`. -/
noncomputable def infoReachProb (β : (j : N) → F.InfoSet j → A → ℝ) {j : N} (S : F.InfoSet j) :
    ℝ :=
  ∑ h ∈ infoFinset F hfin S.1, F.behavOutcome hfin h0 u β h

/-- **Definition 228.1** (O&R, p. 228). The belief system `μ` is *structurally consistent* if
for each information set `I` there is a profile `β` of behavioral strategies under which `I` is
reached with positive probability and `μ(I)` is derived from `β` by Bayes' rule. -/
def IsStructurallyConsistent (μ : (j : N) → F.InfoSet j → List A → ℝ) : Prop :=
  ∀ j (S : F.InfoSet j), ∃ β : (k : N) → F.InfoSet k → A → ℝ,
    (∀ k, F.IsBehavioral k (β k)) ∧ 0 < infoReachProb F hfin h0 u β S ∧
      ∀ h ∈ S.1, μ j S h = bayesBeliefs F hfin h0 u β j S h

/-- **Definition 228.1** (O&R, p. 228), unfolded: for every information set `I` of every player
there is a behavioral profile `β` with `∑_{h ∈ I} O(β)(h) > 0` and
`μ(I)(h) = O(β)(h) / ∑_{h' ∈ I} O(β)(h')` for `h ∈ I`. -/
theorem definition_228_1 (μ : (j : N) → F.InfoSet j → List A → ℝ) :
    IsStructurallyConsistent F hfin h0 u μ ↔
      ∀ j (S : F.InfoSet j), ∃ β : (k : N) → F.InfoSet k → A → ℝ,
        (∀ k, F.IsBehavioral k (β k)) ∧
          0 < ∑ h ∈ infoFinset F hfin S.1, F.behavOutcome hfin h0 u β h ∧
          ∀ h ∈ S.1, μ j S h = F.behavOutcome hfin h0 u β h /
            ∑ h' ∈ infoFinset F hfin S.1, F.behavOutcome hfin h0 u β h' :=
  Iff.rfl

/-- If one profile `β` reaches every information set and gives `μ` by Bayes' rule everywhere,
`μ` is structurally consistent (Definition 228.1 allows one profile per information set). -/
theorem isStructurallyConsistent_of_bayes {β : (k : N) → F.InfoSet k → A → ℝ}
    (hβ : ∀ k, F.IsBehavioral k (β k))
    (hpos : ∀ j (S : F.InfoSet j), 0 < infoReachProb F hfin h0 u β S)
    {μ : (j : N) → F.InfoSet j → List A → ℝ}
    (hμ : ∀ j (S : F.InfoSet j), ∀ h ∈ S.1, μ j S h = bayesBeliefs F hfin h0 u β j S h) :
    IsStructurallyConsistent F hfin h0 u μ :=
  fun j S => ⟨β, hβ, hpos j S, hμ j S⟩

/-- Outcomes are continuous in the profile: if `βₙ → β` then `O(βₙ)(z) → O(β)(z)`. -/
theorem tendsto_behavOutcome {βs : ℕ → (j : N) → F.InfoSet j → A → ℝ}
    {β : (j : N) → F.InfoSet j → A → ℝ} (h : Tendsto βs atTop (𝓝 β)) (z : List A) :
    Tendsto (fun n => F.behavOutcome hfin h0 u (βs n) z) atTop
      (𝓝 (F.behavOutcome hfin h0 u β z)) :=
  MWG.DynamicGames.tendsto_reach _ (tendsto_toMWGBeh F hfin h0 u h) z.reverse

/-- At an information set that `β` reaches with positive probability, the Bayes beliefs are
continuous: if `βₙ → β` then `μ_{βₙ}(I)(h) → μ_β(I)(h)`. -/
theorem tendsto_bayesBeliefs {βs : ℕ → (j : N) → F.InfoSet j → A → ℝ}
    {β : (j : N) → F.InfoSet j → A → ℝ} (hlim : Tendsto βs atTop (𝓝 β)) {j : N}
    (S : F.InfoSet j) (hpos : infoReachProb F hfin h0 u β S ≠ 0) (h : List A) :
    Tendsto (fun n => bayesBeliefs F hfin h0 u (βs n) j S h) atTop
      (𝓝 (bayesBeliefs F hfin h0 u β j S h)) :=
  (tendsto_behavOutcome F hfin h0 u hlim h).div
    (tendsto_finsetSum _ fun y _ => tendsto_behavOutcome F hfin h0 u hlim y) hpos

/-- A consistent assessment satisfies Bayes' rule at every information set that `β` reaches
with positive probability. -/
theorem bayesBeliefs_of_consistent {β : (j : N) → F.InfoSet j → A → ℝ}
    {μ : (j : N) → F.InfoSet j → List A → ℝ} (hc : IsConsistentAssessment F hfin h0 u β μ)
    {j : N} (S : F.InfoSet j) (hpos : infoReachProb F hfin h0 u β S ≠ 0) {h : List A}
    (hh : h ∈ S.1) : μ j S h = bayesBeliefs F hfin h0 u β j S h := by
  obtain ⟨βs, -, hlim, hbel⟩ := hc
  exact tendsto_nhds_unique (hbel j S h hh) (tendsto_bayesBeliefs F hfin h0 u hlim S hpos h)

/-- Bayes' rule: `μ(I)(h) = O(β)(h) / Pr_β(I)`. -/
theorem bayesBeliefs_eq_div (β : (j : N) → F.InfoSet j → A → ℝ) {j : N} (S : F.InfoSet j)
    (h : List A) :
    bayesBeliefs F hfin h0 u β j S h =
      F.behavOutcome hfin h0 u β h / infoReachProb F hfin h0 u β S :=
  rfl

/-- `x₀ a + x₁ b ≤ P` for a probability vector `(x₀, x₁)` when `a, b ≤ P`. -/
theorem sc_two_le {x0 x1 a b P : ℝ} (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (hs : x0 + x1 = 1)
    (ha : a ≤ P) (hb : b ≤ P) : x0 * a + x1 * b ≤ P := by
  have e0 := mul_le_mul_of_nonneg_left ha h0
  have e1 := mul_le_mul_of_nonneg_left hb h1
  have e : P = (x0 + x1) * P := by rw [hs, one_mul]
  linarith

/-! ### Figure 228.1

Player 1 (`0`) chooses `L = 0` or `R = 1`; player 2 (`1`), not observing her choice, chooses
`L = 0` or `R = 1`; after `(R, R)` the game ends with `(3, 3, 1)`; otherwise player 3 (`2`), at
the information set `I₃ = {(L, L), (L, R), (R, L)}`, chooses `L = 0` or `R = 1`. -/

/-- The histories of Figure 228.1. -/
def g228Hist : List (List (Fin 2)) :=
  [[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1],
    [1, 0, 0], [1, 0, 1]]

/-- Player 1 moves at the start, player 2 after `L` and `R`, player 3 after `(L, L)`, `(L, R)`
and `(R, L)`. -/
def g228Player : List (Fin 2) → Fin 3
  | [0] => 1
  | [1] => 1
  | [0, 0] => 2
  | [0, 1] => 2
  | [1, 0] => 2
  | _ => 0

/-- The histories and player function of Figure 228.1 (no chance moves). -/
noncomputable abbrev g228Base : ChanceGameForm (Fin 3) (Fin 2) :=
  ofListNoChance g228Hist (by decide) (by decide) g228Player

/-- The information sets: `{∅}`, `I₂ = {L, R}` and `I₃ = {(L, L), (L, R), (R, L)}`. -/
def g228Info : List (Fin 2) → List (List (Fin 2))
  | [] => [[]]
  | [0] => [[0], [1]]
  | [1] => [[0], [1]]
  | [0, 0] => [[0, 0], [0, 1], [1, 0]]
  | [0, 1] => [[0, 0], [0, 1], [1, 0]]
  | [1, 0] => [[0, 0], [0, 1], [1, 0]]
  | _ => []

/-- **Figure 228.1** (O&R, p. 228): the game form of Example 228.2. -/
noncomputable abbrev g228Form : ImperfectGameForm (Fin 3) (Fin 2) :=
  ofLists g228Base g228Hist (fun h => some (g228Player h)) (fun _ => Iff.rfl)
    (fun _ => rfl) g228Info (by decide)

/-- The payoffs of Figure 228.1: `(L, L, ·)` `(0, 0, 0)`, `(L, R, L)` `(4, 1, 1)`, `(L, R, R)`
`(1, 1, 2)`, `(R, L, L)` `(1, 1, 2)`, `(R, L, R)` `(1, 4, 1)`, `(R, R)` `(3, 3, 1)`. -/
def g228W : List (Fin 2) → Fin 3 → ℝ
  | [1, 1] => fun i => if i = 2 then 1 else 3
  | [0, 1, 0] => fun i => if i = 0 then 4 else 1
  | [0, 1, 1] => fun i => if i = 2 then 2 else 1
  | [1, 0, 0] => fun i => if i = 2 then 2 else 1
  | [1, 0, 1] => fun i => if i = 1 then 4 else 1
  | _ => fun _ => 0

/-- The payoff functions of Figure 228.1. -/
def g228Pay : Fin 3 → g228Form.base.form.Terminal → ℝ :=
  fun i z => Sum.elim (fun l => g228W l i) (fun _ => 0) z.1

theorem g228_mem_H {h : List (Fin 2)} : h ∈ g228Form.base.form.H ↔ h ∈ g228Hist :=
  ExtensiveGameForm.mem_ofList (hL := by decide)

theorem g228_finite : g228Form.base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite g228Hist (by decide) (by decide) _)

theorem g228_movesAt_iff {i : Fin 3} {h : List (Fin 2)} :
    MovesAt g228Form.base i h ↔
      (h = [] ∧ i = 0) ∨ ((h = [0] ∨ h = [1]) ∧ i = 1) ∨
        ((h = [0, 0] ∨ h = [0, 1] ∨ h = [1, 0]) ∧ i = 2) := by
  rw [movesAt_iff_list (L := g228Hist) (P := fun h => some (g228Player h))
    (fun _ => Iff.rfl) (fun _ => rfl)]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, ha, hp⟩
    revert h
    revert i
    decide
  · rintro (⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl | rfl, rfl⟩) <;> decide

theorem g228_hm0 : MovesAt g228Form.base 0 [] := g228_movesAt_iff.mpr (Or.inl ⟨rfl, rfl⟩)

theorem g228_hmL : MovesAt g228Form.base 1 [0] :=
  g228_movesAt_iff.mpr (Or.inr (Or.inl ⟨Or.inl rfl, rfl⟩))

theorem g228_hmR : MovesAt g228Form.base 1 [1] :=
  g228_movesAt_iff.mpr (Or.inr (Or.inl ⟨Or.inr rfl, rfl⟩))

theorem g228_hmLL : MovesAt g228Form.base 2 [0, 0] :=
  g228_movesAt_iff.mpr (Or.inr (Or.inr ⟨Or.inl rfl, rfl⟩))

theorem g228_hmLR : MovesAt g228Form.base 2 [0, 1] :=
  g228_movesAt_iff.mpr (Or.inr (Or.inr ⟨Or.inr (Or.inl rfl), rfl⟩))

theorem g228_hmRL : MovesAt g228Form.base 2 [1, 0] :=
  g228_movesAt_iff.mpr (Or.inr (Or.inr ⟨Or.inr (Or.inr rfl), rfl⟩))

theorem g228_h0 : g228Form.base.form.IsNonterminal [] := g228_hm0.1

/-- Player 1's information set `{∅}`. -/
noncomputable abbrev g228S0 : g228Form.InfoSet 0 := g228Form.infoOf g228_hm0

/-- Player 2's information set `I₂ = {L, R}`. -/
noncomputable abbrev g228S1 : g228Form.InfoSet 1 := g228Form.infoOf g228_hmL

/-- Player 3's information set `I₃ = {(L, L), (L, R), (R, L)}`. -/
noncomputable abbrev g228S2 : g228Form.InfoSet 2 := g228Form.infoOf g228_hmLL

theorem g228_infoOfR : g228Form.infoOf g228_hmR = g228S1 := Subtype.ext rfl

theorem g228_infoOfLR : g228Form.infoOf g228_hmLR = g228S2 := Subtype.ext rfl

theorem g228_infoOfRL : g228Form.infoOf g228_hmRL = g228S2 := Subtype.ext rfl

theorem g228_infoSet0 (S : g228Form.InfoSet 0) : S = g228S0 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases g228_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨-, h1⟩ | ⟨-, h1⟩
  · rfl
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)

theorem g228_infoSet1 (S : g228Form.InfoSet 1) : S = g228S1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases g228_movesAt_iff.mp hm with ⟨-, h1⟩ | ⟨rfl | rfl, -⟩ | ⟨-, h1⟩
  · exact absurd h1 (by decide)
  · rfl
  · exact Subtype.ext rfl
  · exact absurd h1 (by decide)

theorem g228_infoSet2 (S : g228Form.InfoSet 2) : S = g228S2 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases g228_movesAt_iff.mp hm with ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨rfl | rfl | rfl, -⟩
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)
  · rfl
  · exact Subtype.ext rfl
  · exact Subtype.ext rfl

theorem g228_S0_eq : g228S0.1 = {[]} := by
  ext h
  change h ∈ g228Info [] ↔ _
  simp [g228Info]

theorem g228_mem_S1 {h : List (Fin 2)} : h ∈ g228S1.1 ↔ h = [0] ∨ h = [1] := by
  change h ∈ g228Info [0] ↔ _
  simp [g228Info]

theorem g228_mem_S2 {h : List (Fin 2)} :
    h ∈ g228S2.1 ↔ h = [0, 0] ∨ h = [0, 1] ∨ h = [1, 0] := by
  change h ∈ g228Info [0, 0] ↔ _
  simp [g228Info]

theorem g228_infoFinset1 : infoFinset g228Form g228_finite g228S1.1 = {[0], [1]} := by
  ext h
  rw [mem_infoFinset, g228_mem_S1]
  simp

theorem g228_infoFinset2 :
    infoFinset g228Form g228_finite g228S2.1 = {[0, 0], [0, 1], [1, 0]} := by
  ext h
  rw [mem_infoFinset, g228_mem_S2]
  simp

theorem g228_terminal_iff {z : List (Fin 2)} :
    g228Form.base.form.IsFiniteTerminal z ↔
      z = [1, 1] ∨ z = [0, 0, 0] ∨ z = [0, 0, 1] ∨ z = [0, 1, 0] ∨ z = [0, 1, 1] ∨
        z = [1, 0, 0] ∨ z = [1, 0, 1] := by
  unfold ExtensiveGameForm.IsFiniteTerminal
  simp only [g228_mem_H]
  constructor
  · rintro ⟨hz, ht⟩
    have key : ∀ z ∈ g228Hist, (∀ a : Fin 2, z ++ [a] ∉ g228Hist) →
        z = [1, 1] ∨ z = [0, 0, 0] ∨ z = [0, 0, 1] ∨ z = [0, 1, 0] ∨ z = [0, 1, 1] ∨
          z = [1, 0, 0] ∨ z = [1, 0, 1] := by decide
    exact key z hz ht
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

theorem g228_termSet : g228Form.termSet g228_finite =
    {[1, 1], [0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1], [1, 0, 0], [1, 0, 1]} := by
  ext z
  rw [ImperfectGameForm.mem_termSet, g228_terminal_iff]
  simp

theorem g228_actionsAt {j : Fin 3} (S : g228Form.InfoSet j) (a : Fin 2) :
    a ∈ g228Form.actionsAt S.1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rw [g228Form.actionsAt_info hm, ExtensiveGameForm.mem_actionSet, g228_mem_H]
  rcases g228_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨rfl | rfl, -⟩ | ⟨rfl | rfl | rfl, -⟩ <;>
    · revert a
      decide

theorem g228_liftPayoff (i : Fin 3) {z : List (Fin 2)}
    (hz : g228Form.base.form.IsFiniteTerminal z) :
    g228Form.base.liftPayoff (g228Pay i) z = g228W z i := by
  simp only [ChanceGameForm.liftPayoff, hz, ↓reduceDIte, g228Pay, Sum.elim_inl]

/-- The payoffs at the seven terminal histories. -/
theorem g228_lifts (i : Fin 3) :
    g228Form.base.liftPayoff (g228Pay i) [1, 1] = g228W [1, 1] i ∧
    g228Form.base.liftPayoff (g228Pay i) [0, 0, 0] = g228W [0, 0, 0] i ∧
    g228Form.base.liftPayoff (g228Pay i) [0, 0, 1] = g228W [0, 0, 1] i ∧
    g228Form.base.liftPayoff (g228Pay i) [0, 1, 0] = g228W [0, 1, 0] i ∧
    g228Form.base.liftPayoff (g228Pay i) [0, 1, 1] = g228W [0, 1, 1] i ∧
    g228Form.base.liftPayoff (g228Pay i) [1, 0, 0] = g228W [1, 0, 0] i ∧
    g228Form.base.liftPayoff (g228Pay i) [1, 0, 1] = g228W [1, 0, 1] i :=
  ⟨g228_liftPayoff i (g228_terminal_iff.mpr (by simp)),
    g228_liftPayoff i (g228_terminal_iff.mpr (by simp)),
    g228_liftPayoff i (g228_terminal_iff.mpr (by simp)),
    g228_liftPayoff i (g228_terminal_iff.mpr (by simp)),
    g228_liftPayoff i (g228_terminal_iff.mpr (by simp)),
    g228_liftPayoff i (g228_terminal_iff.mpr (by simp)),
    g228_liftPayoff i (g228_terminal_iff.mpr (by simp))⟩

theorem g228_beh_sum {j : Fin 3} {β : g228Form.InfoSet j → Fin 2 → ℝ}
    (hβ : g228Form.IsBehavioral j β) (S : g228Form.InfoSet j) : β S 0 + β S 1 = 1 := by
  have h := (hβ S).2.2
  rwa [Fin.sum_univ_two] at h

/-- The outcome of a behavioral profile in Figure 228.1. -/
theorem g228_bo (β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ) :
    (∀ a, g228Form.behavOutcome g228_finite g228_h0 g228Pay β [a] = β 0 g228S0 a) ∧
    (∀ a b, g228Form.behavOutcome g228_finite g228_h0 g228Pay β [a, b] =
      β 0 g228S0 a * β 1 g228S1 b) ∧
    (∀ c, g228Form.behavOutcome g228_finite g228_h0 g228Pay β [0, 0, c] =
      β 0 g228S0 0 * β 1 g228S1 0 * β 2 g228S2 c) ∧
    (∀ c, g228Form.behavOutcome g228_finite g228_h0 g228Pay β [0, 1, c] =
      β 0 g228S0 0 * β 1 g228S1 1 * β 2 g228S2 c) ∧
    ∀ c, g228Form.behavOutcome g228_finite g228_h0 g228Pay β [1, 0, c] =
      β 0 g228S0 1 * β 1 g228S1 0 * β 2 g228S2 c := by
  have e1 : ∀ a, g228Form.behavOutcome g228_finite g228_h0 g228Pay β [a] =
      β 0 g228S0 a := fun a => by
    have e := g228Form.behavOutcome_append_movesAt g228_finite g228_h0 g228Pay β g228_hm0 a
    simpa only [List.nil_append, ImperfectGameForm.behavOutcome_nil, one_mul,
      ImperfectGameForm.behavAt] using e
  have e2 : ∀ a b, g228Form.behavOutcome g228_finite g228_h0 g228Pay β [a, b] =
      β 0 g228S0 a * β 1 g228S1 b := fun a b => by
    obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    · have e := g228Form.behavOutcome_append_movesAt g228_finite g228_h0 g228Pay β g228_hmL b
      simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at e
      rw [e, e1]
    · have e := g228Form.behavOutcome_append_movesAt g228_finite g228_h0 g228Pay β g228_hmR b
      simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt,
        g228_infoOfR] at e
      rw [e, e1]
  refine ⟨e1, e2, fun c => ?_, fun c => ?_, fun c => ?_⟩
  · have e := g228Form.behavOutcome_append_movesAt g228_finite g228_h0 g228Pay β g228_hmLL c
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at e
    rw [e, e2]
  · have e := g228Form.behavOutcome_append_movesAt g228_finite g228_h0 g228Pay β g228_hmLR c
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt,
      g228_infoOfLR] at e
    rw [e, e2]
  · have e := g228Form.behavOutcome_append_movesAt g228_finite g228_h0 g228Pay β g228_hmRL c
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt,
      g228_infoOfRL] at e
    rw [e, e2]

/-- Player `i`'s payoff after `(a, b) ≠ (R, R)` (player 3's choice). -/
noncomputable def g228X (β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ) (a b : Fin 2)
    (i : Fin 3) : ℝ :=
  β 2 g228S2 0 * g228W [a, b, 0] i + β 2 g228S2 1 * g228W [a, b, 1] i

theorem g228_behavPayoff (β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ) (i : Fin 3) :
    g228Form.behavPayoff g228_finite g228_h0 g228Pay β i =
      β 0 g228S0 0 * β 1 g228S1 0 * g228X β 0 0 i +
        β 0 g228S0 0 * β 1 g228S1 1 * g228X β 0 1 i +
        β 0 g228S0 1 * β 1 g228S1 0 * g228X β 1 0 i +
        β 0 g228S0 1 * β 1 g228S1 1 * g228W [1, 1] i := by
  obtain ⟨-, b2, b3, b4, b5⟩ := g228_bo β
  unfold ImperfectGameForm.behavPayoff g228X
  rw [g228_termSet]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := g228_lifts i
  simp only [l1, l2, l3, l4, l5, l6, l7, b2, b3, b4, b5]
  ring

/-- The expected payoff conditional on player 2's information set `I₂ = {L, R}`. -/
theorem g228_cond1 (β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ)
    (μ : (j : Fin 3) → g228Form.InfoSet j → List (Fin 2) → ℝ) (i : Fin 3) :
    condExpPayoff g228Form g228_finite g228_h0 g228Pay β μ g228S1 i =
      μ 1 g228S1 [0] * (β 1 g228S1 0 * g228X β 0 0 i + β 1 g228S1 1 * g228X β 0 1 i) +
        μ 1 g228S1 [1] * (β 1 g228S1 0 * g228X β 1 0 i + β 1 g228S1 1 * g228W [1, 1] i) := by
  have p1 : ∀ a b, pathProb g228Form g228_finite g228_h0 g228Pay β [a] [a, b] =
      β 1 g228S1 b := fun a b => by
    obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    · have e := pathProb_append_movesAt g228Form g228_finite g228_h0 g228Pay β
        (List.prefix_refl [0]) g228_hmL b
      simpa only [List.cons_append, List.nil_append, pathProb_self, one_mul,
        ImperfectGameForm.behavAt] using e
    · have e := pathProb_append_movesAt g228Form g228_finite g228_h0 g228Pay β
        (List.prefix_refl [1]) g228_hmR b
      simpa only [List.cons_append, List.nil_append, pathProb_self, one_mul,
        ImperfectGameForm.behavAt, g228_infoOfR] using e
  have p2 : ∀ b c, pathProb g228Form g228_finite g228_h0 g228Pay β [0] [0, b, c] =
      β 1 g228S1 b * β 2 g228S2 c := fun b c => by
    obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    · have e := pathProb_append_movesAt g228Form g228_finite g228_h0 g228Pay β
        (h := [0]) (by decide) g228_hmLL c
      simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at e
      rw [e, p1]
    · have e := pathProb_append_movesAt g228Form g228_finite g228_h0 g228Pay β
        (h := [0]) (by decide) g228_hmLR c
      simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt,
        g228_infoOfLR] at e
      rw [e, p1]
  have p3 : ∀ c, pathProb g228Form g228_finite g228_h0 g228Pay β [1] [1, 0, c] =
      β 1 g228S1 0 * β 2 g228S2 c := fun c => by
    have e := pathProb_append_movesAt g228Form g228_finite g228_h0 g228Pay β
      (h := [1]) (by decide) g228_hmRL c
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt,
      g228_infoOfRL] at e
    rw [e, p1]
  have hc : ∀ z, condOutcome g228Form g228_finite g228_h0 g228Pay β μ g228S1 z =
      (if [0] <+: z then μ 1 g228S1 [0] *
          pathProb g228Form g228_finite g228_h0 g228Pay β [0] z else 0) +
        (if [1] <+: z then μ 1 g228S1 [1] *
          pathProb g228Form g228_finite g228_h0 g228Pay β [1] z else 0) := by
    intro z
    unfold condOutcome
    rw [g228_infoFinset1, Finset.sum_pair (by decide)]
  unfold condExpPayoff g228X
  rw [g228_termSet]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [hc]
  simp only [show ¬ ([0] : List (Fin 2)) <+: [1, 1] by decide,
    show ([1] : List (Fin 2)) <+: [1, 1] by decide,
    show ∀ b c, ([0] : List (Fin 2)) <+: [0, b, c] from fun b c => by simp,
    show ∀ b c, ¬ ([1] : List (Fin 2)) <+: [0, b, c] from fun b c => by simp,
    show ∀ b c, ¬ ([0] : List (Fin 2)) <+: [1, b, c] from fun b c => by simp,
    show ∀ b c, ([1] : List (Fin 2)) <+: [1, b, c] from fun b c => by simp,
    ↓reduceIte, p1, p2, p3, zero_add, add_zero]
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := g228_lifts i
  simp only [l1, l2, l3, l4, l5, l6, l7]
  ring

/-- The expected payoff conditional on player 3's information set `I₃`. -/
theorem g228_cond2 (β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ)
    (μ : (j : Fin 3) → g228Form.InfoSet j → List (Fin 2) → ℝ) (i : Fin 3) :
    condExpPayoff g228Form g228_finite g228_h0 g228Pay β μ g228S2 i =
      μ 2 g228S2 [0, 0] * g228X β 0 0 i + μ 2 g228S2 [0, 1] * g228X β 0 1 i +
        μ 2 g228S2 [1, 0] * g228X β 1 0 i := by
  have pp : ∀ (h : List (Fin 2)) (hm : MovesAt g228Form.base 2 h),
      g228Form.infoOf hm = g228S2 → ∀ c,
        pathProb g228Form g228_finite g228_h0 g228Pay β h (h ++ [c]) = β 2 g228S2 c := by
    intro h hm he c
    have e := pathProb_append_movesAt g228Form g228_finite g228_h0 g228Pay β
      (List.prefix_refl h) hm c
    simpa only [pathProb_self, one_mul, ImperfectGameForm.behavAt, he] using e
  have q1 := pp [0, 0] g228_hmLL rfl
  have q2 := pp [0, 1] g228_hmLR g228_infoOfLR
  have q3 := pp [1, 0] g228_hmRL g228_infoOfRL
  simp only [List.cons_append, List.nil_append] at q1 q2 q3
  have hc : ∀ z, condOutcome g228Form g228_finite g228_h0 g228Pay β μ g228S2 z =
      (if [0, 0] <+: z then μ 2 g228S2 [0, 0] *
          pathProb g228Form g228_finite g228_h0 g228Pay β [0, 0] z else 0) +
        ((if [0, 1] <+: z then μ 2 g228S2 [0, 1] *
          pathProb g228Form g228_finite g228_h0 g228Pay β [0, 1] z else 0) +
        (if [1, 0] <+: z then μ 2 g228S2 [1, 0] *
          pathProb g228Form g228_finite g228_h0 g228Pay β [1, 0] z else 0)) := by
    intro z
    unfold condOutcome
    rw [g228_infoFinset2, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  unfold condExpPayoff g228X
  rw [g228_termSet]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [hc]
  simp only [List.cons_prefix_cons, List.nil_prefix, and_true, Fin.isValue,
    Fin.reduceEq, and_false, ↓reduceIte, List.prefix_nil, zero_add, add_zero, q1, q2, q3]
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := g228_lifts i
  simp only [l1, l2, l3, l4, l5, l6, l7]
  ring

theorem g228_reach1 (β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ) :
    infoReachProb g228Form g228_finite g228_h0 g228Pay β g228S1 =
      β 0 g228S0 0 + β 0 g228S0 1 := by
  obtain ⟨b1, -⟩ := g228_bo β
  unfold infoReachProb
  rw [g228_infoFinset1, Finset.sum_pair (by decide), b1, b1]

theorem g228_reach2 (β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ) :
    infoReachProb g228Form g228_finite g228_h0 g228Pay β g228S2 =
      β 0 g228S0 0 * β 1 g228S1 0 + β 0 g228S0 0 * β 1 g228S1 1 +
        β 0 g228S0 1 * β 1 g228S1 0 := by
  obtain ⟨-, b2, -⟩ := g228_bo β
  unfold infoReachProb
  rw [g228_infoFinset2, Finset.sum_insert (by decide), Finset.sum_pair (by decide), b2, b2, b2]
  ring

/-- Bayes' rule at `I₂`. -/
theorem g228_bayes1 (β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ) (a : Fin 2) :
    bayesBeliefs g228Form g228_finite g228_h0 g228Pay β 1 g228S1 [a] =
      β 0 g228S0 a / (β 0 g228S0 0 + β 0 g228S0 1) := by
  rw [bayesBeliefs_eq_div, g228_reach1, (g228_bo β).1]

/-- Bayes' rule at `I₃`. -/
theorem g228_bayes2 (β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ) (a b : Fin 2) :
    bayesBeliefs g228Form g228_finite g228_h0 g228Pay β 2 g228S2 [a, b] =
      β 0 g228S0 a * β 1 g228S1 b / (β 0 g228S0 0 * β 1 g228S1 0 +
        β 0 g228S0 0 * β 1 g228S1 1 + β 0 g228S0 1 * β 1 g228S1 0) := by
  rw [bayesBeliefs_eq_div, g228_reach2, (g228_bo β).2.1]

/-- The pure behavioral strategy taking the action `a`. -/
def g228Pure {j : Fin 3} (a : Fin 2) : g228Form.InfoSet j → Fin 2 → ℝ :=
  fun _ b => if b = a then 1 else 0

theorem g228Pure_isBehavioral {j : Fin 3} (a : Fin 2) :
    g228Form.IsBehavioral j (g228Pure a) := by
  intro S
  refine ⟨fun b => ?_, fun b hb => absurd (g228_actionsAt S b) hb, ?_⟩
  · unfold g228Pure
    split_ifs <;> norm_num
  · simp [g228Pure]

theorem g228_u01 (β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ)
    (β' : g228Form.InfoSet 0 → Fin 2 → ℝ) : update β 0 β' 1 = β 1 :=
  update_of_ne (by decide) _ _

theorem g228_u02 (β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ)
    (β' : g228Form.InfoSet 0 → Fin 2 → ℝ) : update β 0 β' 2 = β 2 :=
  update_of_ne (by decide) _ _

theorem g228_u10 (β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ)
    (β' : g228Form.InfoSet 1 → Fin 2 → ℝ) : update β 1 β' 0 = β 0 :=
  update_of_ne (by decide) _ _

theorem g228_u12 (β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ)
    (β' : g228Form.InfoSet 1 → Fin 2 → ℝ) : update β 1 β' 2 = β 2 :=
  update_of_ne (by decide) _ _

theorem g228_u20 (β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ)
    (β' : g228Form.InfoSet 2 → Fin 2 → ℝ) : update β 2 β' 0 = β 0 :=
  update_of_ne (by decide) _ _

theorem g228_u21 (β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ)
    (β' : g228Form.InfoSet 2 → Fin 2 → ℝ) : update β 2 β' 1 = β 1 :=
  update_of_ne (by decide) _ _

/-- Payoffs are linear in a player's own strategy (each player has one information set). -/
theorem g228_lin (β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ) {j : Fin 3}
    {β' : g228Form.InfoSet j → Fin 2 → ℝ} (hβ' : g228Form.IsBehavioral j β')
    (S : g228Form.InfoSet j) (i : Fin 3) :
    g228Form.behavPayoff g228_finite g228_h0 g228Pay (update β j β') i =
      β' S 0 * g228Form.behavPayoff g228_finite g228_h0 g228Pay (update β j (g228Pure 0)) i +
        β' S 1 * g228Form.behavPayoff g228_finite g228_h0 g228Pay
          (update β j (g228Pure 1)) i := by
  have hs := g228_beh_sum hβ' S
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  · obtain rfl := g228_infoSet0 S
    simp only [g228_behavPayoff, g228X, update_self, g228_u01, g228_u02, g228Pure]
    simp
    ring
  · obtain rfl := g228_infoSet1 S
    simp only [g228_behavPayoff, g228X, update_self, g228_u10, g228_u12, g228Pure]
    simp
    ring
  · obtain rfl := g228_infoSet2 S
    simp only [g228_behavPayoff, g228X, update_self, g228_u20, g228_u21, g228Pure]
    simp
    linear_combination (-(β 0 g228S0 1 * β 1 g228S1 1 * g228W [1, 1] i)) * hs

/-- **Nash equilibria of Figure 228.1 by pure deviations.** -/
theorem g228_isBehavNE_iff {β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ}
    (hβ : ∀ j, g228Form.IsBehavioral j (β j)) :
    g228Form.IsBehavNE g228_finite g228_h0 g228Pay β ↔
      ∀ i (a : Fin 2), g228Form.behavPayoff g228_finite g228_h0 g228Pay
        (update β i (g228Pure a)) i ≤ g228Form.behavPayoff g228_finite g228_h0 g228Pay β i := by
  constructor
  · rintro ⟨-, h⟩ i a
    exact h i _ (g228Pure_isBehavioral a)
  · intro h
    refine ⟨hβ, fun i β' hβ' => ?_⟩
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    · rw [g228_lin β hβ' g228S0]
      exact sc_two_le ((hβ' _).1 0) ((hβ' _).1 1) (g228_beh_sum hβ' _) (h 0 0) (h 0 1)
    · rw [g228_lin β hβ' g228S1]
      exact sc_two_le ((hβ' _).1 0) ((hβ' _).1 1) (g228_beh_sum hβ' _) (h 1 0) (h 1 1)
    · rw [g228_lin β hβ' g228S2]
      exact sc_two_le ((hβ' _).1 0) ((hβ' _).1 1) (g228_beh_sum hβ' _) (h 2 0) (h 2 1)

/-- The algebra of Example 228.2, with `p = β₁(R)`, `q = β₂(R)`, `r = β₃(R)`: the six
pure-deviation conditions hold iff `p = q = 1` and `1/3 ≤ r ≤ 2/3` (the book's two cases
`r ≤ 1/2` and `r ≥ 1/2`). -/
theorem g228_alg {p q r : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (q * (4 - 3 * r) ≤ (1 - p) * q * (4 - 3 * r) + p * (1 + 2 * q) ∧
      1 + 2 * q ≤ (1 - p) * q * (4 - 3 * r) + p * (1 + 2 * q) ∧
      p * (1 + 3 * r) ≤ (1 - q) * p * (1 + 3 * r) + q * (1 + 2 * p) ∧
      1 + 2 * p ≤ (1 - q) * p * (1 + 3 * r) + q * (1 + 2 * p) ∧
      0 ≤ r * (q - p) ∧ 0 ≤ (1 - r) * (p - q)) ↔
      p = 1 ∧ q = 1 ∧ 1 / 3 ≤ r ∧ r ≤ 2 / 3 := by
  constructor
  · rintro ⟨a1, a2, b1, b2, c1, c2⟩
    have hpq : p = 1 ∧ q = 1 := by
      rcases le_or_gt r (1 / 2) with hr | hr
      · -- player 2 strictly prefers `R`
        have hpos : 0 < 1 + p - 3 * p * r := by nlinarith
        have hq : q = 1 := by
          have hb : (1 - q) * (1 + p - 3 * p * r) ≤ 0 := by linarith
          by_contra hne
          have : 0 < 1 - q := by
            rcases lt_or_eq_of_le hq1 with h | h
            · linarith
            · exact absurd h hne
          nlinarith [mul_pos this hpos]
        subst hq
        have : 0 ≤ (1 - r) * (p - 1) := c2
        have hp : p = 1 := by nlinarith
        exact ⟨hp, rfl⟩
      · -- player 1 strictly prefers `R`
        have hpos : 0 < 1 - 2 * q + 3 * q * r := by nlinarith
        have hp : p = 1 := by
          have ha : (1 - p) * (1 - 2 * q + 3 * q * r) ≤ 0 := by linarith
          by_contra hne
          have : 0 < 1 - p := by
            rcases lt_or_eq_of_le hp1 with h | h
            · linarith
            · exact absurd h hne
          nlinarith [mul_pos this hpos]
        subst hp
        have hq : q = 1 := by nlinarith
        exact ⟨rfl, hq⟩
    obtain ⟨rfl, rfl⟩ := hpq
    exact ⟨rfl, rfl, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, h1, h2⟩
    refine ⟨by linarith, by linarith, by linarith, by linarith, by simp, by simp⟩

/-- **Example 228.2** (O&R, pp. 228-229), Figure 228.1. A profile of behavioral strategies is a
Nash equilibrium iff players 1 and 2 choose `R` (`β₁(R) = β₂(R) = 1`) and
`β₃(I₃)(R) ∈ [1/3, 2/3]`. -/
theorem example_228_2 {β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ}
    (hβ : ∀ j, g228Form.IsBehavioral j (β j)) :
    g228Form.IsBehavNE g228_finite g228_h0 g228Pay β ↔
      β 0 g228S0 1 = 1 ∧ β 1 g228S1 1 = 1 ∧ 1 / 3 ≤ β 2 g228S2 1 ∧
        β 2 g228S2 1 ≤ 2 / 3 := by
  rw [g228_isBehavNE_iff hβ]
  have s0 := g228_beh_sum (hβ 0) g228S0
  have s1 := g228_beh_sum (hβ 1) g228S1
  have s2 := g228_beh_sum (hβ 2) g228S2
  have hp := (hβ 0 g228S0).1 1
  have hp' := (hβ 0 g228S0).1 0
  have hq := (hβ 1 g228S1).1 1
  have hq' := (hβ 1 g228S1).1 0
  have hr := (hβ 2 g228S2).1 1
  have hr' := (hβ 2 g228S2).1 0
  have key := g228_alg (r := β 2 g228S2 1) hp (by linarith) hq (by linarith)
  constructor
  · intro h
    have a0 := h 0 0
    have a1 := h 0 1
    have b0 := h 1 0
    have b1 := h 1 1
    have c0 := h 2 0
    have c1 := h 2 1
    simp only [g228_behavPayoff, g228X, update_self, g228_u01, g228_u02, g228_u10, g228_u12,
      g228_u20, g228_u21, g228Pure, g228W] at a0 a1 b0 b1 c0 c1
    norm_num at a0 a1 b0 b1 c0 c1
    rw [show β 0 g228S0 0 = 1 - β 0 g228S0 1 by linarith,
      show β 1 g228S1 0 = 1 - β 1 g228S1 1 by linarith,
      show β 2 g228S2 0 = 1 - β 2 g228S2 1 by linarith] at a0 a1 b0 b1 c0 c1
    exact key.mp ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith⟩
  · rintro ⟨hp1, hq1, hr1, hr2⟩ i a
    have hp0 : β 0 g228S0 0 = 0 := by linarith
    have hq0 : β 1 g228S1 0 = 0 := by linarith
    have hr0e : β 2 g228S2 0 = 1 - β 2 g228S2 1 := by linarith
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    all_goals obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    all_goals simp only [g228_behavPayoff, g228X, update_self, g228_u01, g228_u02, g228_u10,
      g228_u12, g228_u20, g228_u21, g228Pure, g228W, hp0, hp1, hq0, hq1, hr0e]
    all_goals norm_num
    all_goals linarith

/-- **Example 228.2** (O&R, p. 228): the unique Nash equilibrium outcome is `(R, R)`, and in every
Nash equilibrium player 3's information set is reached with probability zero. -/
theorem example_228_2_outcome {β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ}
    (hβ : ∀ j, g228Form.IsBehavioral j (β j))
    (hNE : g228Form.IsBehavNE g228_finite g228_h0 g228Pay β) :
    g228Form.behavOutcome g228_finite g228_h0 g228Pay β [1, 1] = 1 ∧
      infoReachProb g228Form g228_finite g228_h0 g228Pay β g228S2 = 0 := by
  obtain ⟨hp, hq, -, -⟩ := (example_228_2 hβ).mp hNE
  have hp0 : β 0 g228S0 0 = 0 := by linarith [g228_beh_sum (hβ 0) g228S0]
  have hq0 : β 1 g228S1 0 = 0 := by linarith [g228_beh_sum (hβ 1) g228S1]
  rw [(g228_bo β).2.1, g228_reach2, hp, hq, hp0, hq0]
  norm_num

/-- **Example 228.2** (O&R, p. 229). If `β` is a Nash equilibrium and `(β, μ)` is sequentially
rational, player 3's belief gives equal probabilities to `(L, R)` and `(R, L)` (so it has the
form `(1 - 2γ, γ, γ)`): she mixes, `β₃(R) ∈ [1/3, 2/3]`. -/
theorem example_228_2_seqRational {β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ}
    {μ : (j : Fin 3) → g228Form.InfoSet j → List (Fin 2) → ℝ}
    (hA : IsAssessment g228Form g228_finite β μ)
    (hNE : g228Form.IsBehavNE g228_finite g228_h0 g228Pay β)
    (hSR : IsSeqRational g228Form g228_finite g228_h0 g228Pay β μ) :
    μ 2 g228S2 [0, 1] = μ 2 g228S2 [1, 0] := by
  obtain ⟨-, -, hr1, hr2⟩ := (example_228_2 hA.1).mp hNE
  have hr0 : β 2 g228S2 0 = 1 - β 2 g228S2 1 := by linarith [g228_beh_sum (hA.1 2) g228S2]
  have hL := hSR 2 g228S2 _ (g228Pure_isBehavioral 0)
  have hR := hSR 2 g228S2 _ (g228Pure_isBehavioral 1)
  rw [g228_cond2, g228_cond2] at hL hR
  simp only [g228X, update_self, g228Pure, g228W, hr0] at hL hR
  norm_num at hL hR
  have h1 : 0 ≤ β 2 g228S2 1 * (μ 2 g228S2 [0, 1] - μ 2 g228S2 [1, 0]) := by linarith
  have h2 : 0 ≤ (1 - β 2 g228S2 1) * (μ 2 g228S2 [1, 0] - μ 2 g228S2 [0, 1]) := by linarith
  have e1 := (mul_nonneg_iff_of_pos_left (by linarith)).mp h1
  have e2 := (mul_nonneg_iff_of_pos_left (by linarith)).mp h2
  linarith

/-- If `βⁿ → β` with `βⁿ` completely mixed and `β₂(L) = 0`, the Bayes belief at `(L, L)` tends
to `0`: `μⁿ(I₃)(L, L) ≤ βⁿ₂(L)`. So a consistent assessment with `β₂(L) = 0` has
`μ(I₃)(L, L) = 0`. -/
theorem g228_LL_of_consistent {β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ}
    {μ : (j : Fin 3) → g228Form.InfoSet j → List (Fin 2) → ℝ} (hq0 : β 1 g228S1 0 = 0)
    (hc : IsConsistentAssessment g228Form g228_finite g228_h0 g228Pay β μ) :
    μ 2 g228S2 [0, 0] = 0 := by
  obtain ⟨βs, hmix, hlim, hbel⟩ := hc
  have h := hbel 2 g228S2 [0, 0] (g228_mem_S2.mpr (Or.inl rfl))
  have hq' := tendsto_coord g228Form hlim 1 g228S1 0
  rw [hq0] at hq'
  have hlow : ∀ n, 0 ≤ bayesBeliefs g228Form g228_finite g228_h0 g228Pay (βs n) 2 g228S2 [0, 0] :=
    fun n => by
      have p0 := (hmix n).2 0 g228S0 0 (g228_actionsAt _ _)
      have p1 := (hmix n).2 0 g228S0 1 (g228_actionsAt _ _)
      have q0 := (hmix n).2 1 g228S1 0 (g228_actionsAt _ _)
      have q1 := (hmix n).2 1 g228S1 1 (g228_actionsAt _ _)
      rw [g228_bayes2]
      positivity
  have hup : ∀ n, bayesBeliefs g228Form g228_finite g228_h0 g228Pay (βs n) 2 g228S2 [0, 0] ≤
      βs n 1 g228S1 0 := fun n => by
    have p0 := (hmix n).2 0 g228S0 0 (g228_actionsAt _ _)
    have p1 := (hmix n).2 0 g228S0 1 (g228_actionsAt _ _)
    have q0 := (hmix n).2 1 g228S1 0 (g228_actionsAt _ _)
    have q1 := (hmix n).2 1 g228S1 1 (g228_actionsAt _ _)
    have hs := g228_beh_sum ((hmix n).1 1) g228S1
    have hD : βs n 0 g228S0 0 ≤ βs n 0 g228S0 0 * βs n 1 g228S1 0 +
        βs n 0 g228S0 0 * βs n 1 g228S1 1 + βs n 0 g228S0 1 * βs n 1 g228S1 0 := by
      have e : βs n 0 g228S0 0 * βs n 1 g228S1 0 + βs n 0 g228S0 0 * βs n 1 g228S1 1 =
          βs n 0 g228S0 0 := by rw [← mul_add, hs, mul_one]
      nlinarith [mul_pos p1 q0]
    rw [g228_bayes2, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hD q0.le]
  have hz := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hq' hlow hup
  exact tendsto_nhds_unique h hz

/-- The consistency sequence of Example 228.2: `βⁿ₁(R) = βⁿ₂(R) = 1 - εₙ`, `βⁿ₃ = β₃`. -/
noncomputable def g228Seq (β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ) (n : ℕ) :
    (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ :=
  fun j S a => if j = 2 then β j S a else (if a = 0 then seqEps n else 1 - seqEps n)

theorem g228_infoFinset0 : infoFinset g228Form g228_finite g228S0.1 = {[]} := by
  ext h
  rw [mem_infoFinset, g228_S0_eq]
  simp

/-- **Example 228.2** (O&R, p. 229). Let `β` be a Nash equilibrium and let player 3's belief have
the form `(1 - 2γ, γ, γ)`. The assessment is consistent iff `γ = 1/2` (and player 2's belief,
forced by Bayes' rule, is `μ(I₂)(R) = 1`). The sequence `βⁿ₁(R) = βⁿ₂(R) = 1 - εₙ`,
`βⁿ₃(R) = β₃(R)` (`g228Seq`) demonstrates consistency. -/
theorem example_228_2_consistent {β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ}
    {μ : (j : Fin 3) → g228Form.InfoSet j → List (Fin 2) → ℝ}
    (hA : IsAssessment g228Form g228_finite β μ)
    (hNE : g228Form.IsBehavNE g228_finite g228_h0 g228Pay β)
    (hγ : μ 2 g228S2 [0, 1] = μ 2 g228S2 [1, 0]) :
    IsConsistentAssessment g228Form g228_finite g228_h0 g228Pay β μ ↔
      μ 2 g228S2 [0, 1] = 1 / 2 ∧ μ 1 g228S1 [1] = 1 := by
  obtain ⟨hp1, hq1, hr1, hr2⟩ := (example_228_2 hA.1).mp hNE
  have hp0 : β 0 g228S0 0 = 0 := by linarith [g228_beh_sum (hA.1 0) g228S0]
  have hq0 : β 1 g228S1 0 = 0 := by linarith [g228_beh_sum (hA.1 1) g228S1]
  have hsum2 : μ 2 g228S2 [0, 0] + μ 2 g228S2 [0, 1] + μ 2 g228S2 [1, 0] = 1 := by
    have := (hA.2 2 g228S2).2
    rwa [g228_infoFinset2, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      ← add_assoc] at this
  have hsum1 : μ 1 g228S1 [0] + μ 1 g228S1 [1] = 1 := by
    have := (hA.2 1 g228S1).2
    rwa [g228_infoFinset1, Finset.sum_pair (by decide)] at this
  constructor
  · intro hc
    have h00 := g228_LL_of_consistent hq0 hc
    have hR := bayesBeliefs_of_consistent g228Form g228_finite g228_h0 g228Pay hc g228S1
      (by rw [g228_reach1, hp0, hp1]; norm_num) (g228_mem_S1.mpr (Or.inr rfl))
    rw [g228_bayes1, hp0, hp1] at hR
    norm_num at hR
    exact ⟨by linarith, hR⟩
  · rintro ⟨h01, h1⟩
    have h00 : μ 2 g228S2 [0, 0] = 0 := by linarith
    have h0 : μ 1 g228S1 [0] = 0 := by linarith
    have hT : Tendsto (g228Seq β) atTop (𝓝 β) := by
      refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun S => tendsto_pi_nhds.mpr
        fun a => ?_
      obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
      · obtain rfl := g228_infoSet0 S
        obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
        · simpa [g228Seq, hp0] using tendsto_seqEps
        · simpa [g228Seq, hp1] using tendsto_seqEps.const_sub 1
      · obtain rfl := g228_infoSet1 S
        obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
        · simpa [g228Seq, hq0] using tendsto_seqEps
        · simpa [g228Seq, hq1] using tendsto_seqEps.const_sub 1
      · simp [g228Seq]
    refine ⟨g228Seq β, fun n => ?_, hT, fun j S h hh => ?_⟩
    · have e0 := seqEps_pos n
      have e1 := seqEps_le_half n
      refine ⟨fun j S => ⟨fun a => ?_, fun a ha => absurd (g228_actionsAt S a) ha, ?_⟩,
        fun j S a _ => ?_⟩
      · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
        · simp only [g228Seq, Fin.isValue, Fin.reduceEq, ↓reduceIte]
          split_ifs <;> linarith
        · simp only [g228Seq, Fin.isValue, Fin.reduceEq, ↓reduceIte]
          split_ifs <;> linarith
        · simp only [g228Seq, Fin.isValue, ↓reduceIte]
          exact (hA.1 2 S).1 a
      · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
        · simp [g228Seq, Fin.sum_univ_two]
        · simp [g228Seq, Fin.sum_univ_two]
        · simp only [g228Seq, Fin.isValue, ↓reduceIte]
          exact (hA.1 2 S).2.2
      · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
        · simp only [g228Seq, Fin.isValue, Fin.reduceEq, ↓reduceIte]
          split_ifs <;> linarith
        · simp only [g228Seq, Fin.isValue, Fin.reduceEq, ↓reduceIte]
          split_ifs <;> linarith
        · obtain rfl := g228_infoSet2 S
          simp only [g228Seq, Fin.isValue, ↓reduceIte]
          obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
          · linarith [g228_beh_sum (hA.1 2) g228S2]
          · linarith
    · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
      · obtain rfl := g228_infoSet0 S
        rw [g228_S0_eq, Set.mem_singleton_iff] at hh
        subst hh
        simp only [bayesBeliefs_root g228Form g228_finite g228_h0 _ _ g228S0 g228_S0_eq,
          hA.2.root g228Form g228_finite g228S0 g228_S0_eq]
        exact tendsto_const_nhds
      · obtain rfl := g228_infoSet1 S
        have e : ∀ n a, bayesBeliefs g228Form g228_finite g228_h0 g228Pay (g228Seq β n) 1
            g228S1 [a] = g228Seq β n 0 g228S0 a := fun n a => by
          rw [g228_bayes1]
          simp [g228Seq]
        rcases g228_mem_S1.mp hh with rfl | rfl
        · simp only [e, h0]
          simpa [g228Seq] using tendsto_seqEps
        · simp only [e, h1]
          simpa [g228Seq] using tendsto_seqEps.const_sub 1
      · obtain rfl := g228_infoSet2 S
        have hD : ∀ n, seqEps n * seqEps n + seqEps n * (1 - seqEps n) +
            (1 - seqEps n) * seqEps n ≠ 0 := fun n => by
          have := seqEps_pos n
          have := seqEps_le_half n
          nlinarith
        have h2e : ∀ n, 2 - seqEps n ≠ 0 := fun n => by
          have := seqEps_le_half n
          linarith
        rcases g228_mem_S2.mp hh with rfl | rfl | rfl
        · have e : ∀ n, bayesBeliefs g228Form g228_finite g228_h0 g228Pay (g228Seq β n) 2
              g228S2 [0, 0] = seqEps n / (2 - seqEps n) := fun n => by
            rw [g228_bayes2]
            simp only [g228Seq, Fin.isValue, Fin.reduceEq, ↓reduceIte, one_ne_zero]
            rw [div_eq_div_iff (hD n) (h2e n)]
            ring
          simp only [e, h00]
          have := tendsto_seqEps.div (tendsto_seqEps.const_sub 2)
            (by norm_num : (2 : ℝ) - 0 ≠ 0)
          rw [zero_div] at this
          exact this
        · have e : ∀ n, bayesBeliefs g228Form g228_finite g228_h0 g228Pay (g228Seq β n) 2
              g228S2 [0, 1] = (1 - seqEps n) / (2 - seqEps n) := fun n => by
            have := seqEps_pos n
            rw [g228_bayes2]
            simp only [g228Seq, Fin.isValue, Fin.reduceEq, ↓reduceIte, one_ne_zero]
            rw [div_eq_div_iff (hD n) (h2e n)]
            ring
          simp only [e, h01]
          have := (tendsto_seqEps.const_sub 1).div (tendsto_seqEps.const_sub 2) (by norm_num)
          norm_num at this
          exact this
        · have e : ∀ n, bayesBeliefs g228Form g228_finite g228_h0 g228Pay (g228Seq β n) 2
              g228S2 [1, 0] = (1 - seqEps n) / (2 - seqEps n) := fun n => by
            have := seqEps_pos n
            rw [g228_bayes2]
            simp only [g228Seq, Fin.isValue, Fin.reduceEq, ↓reduceIte, one_ne_zero]
            rw [div_eq_div_iff (hD n) (h2e n)]
            ring
          simp only [e, show μ 2 g228S2 [1, 0] = 1 / 2 by linarith]
          have := (tendsto_seqEps.const_sub 1).div (tendsto_seqEps.const_sub 2) (by norm_num)
          norm_num at this
          exact this

/-- In Figure 228.1 a consistent, sequentially rational assessment is a Nash equilibrium (each
player's information set is reached, or her choice does not matter; consistency gives Bayes'
rule where it is reached). -/
theorem g228_isBehavNE_of_seq {β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ}
    {μ : (j : Fin 3) → g228Form.InfoSet j → List (Fin 2) → ℝ}
    (hA : IsAssessment g228Form g228_finite β μ)
    (hSR : IsSeqRational g228Form g228_finite g228_h0 g228Pay β μ)
    (hc : IsConsistentAssessment g228Form g228_finite g228_h0 g228Pay β μ) :
    g228Form.IsBehavNE g228_finite g228_h0 g228Pay β := by
  rw [g228_isBehavNE_iff hA.1]
  have s0 := g228_beh_sum (hA.1 0) g228S0
  intro i a
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  · have h := hSR 0 g228S0 _ (g228Pure_isBehavioral a)
    rw [condExpPayoff_root g228Form g228_finite g228_h0 _ _ _ g228S0 g228_S0_eq,
      condExpPayoff_root g228Form g228_finite g228_h0 _ _ _ g228S0 g228_S0_eq,
      hA.2.root g228Form g228_finite g228S0 g228_S0_eq, one_mul, one_mul] at h
    exact h
  · have hμ : ∀ b, μ 1 g228S1 [b] = β 0 g228S0 b := fun b => by
      have hb : [b] ∈ g228S1.1 := by
        obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
        · exact g228_mem_S1.mpr (Or.inl rfl)
        · exact g228_mem_S1.mpr (Or.inr rfl)
      rw [bayesBeliefs_of_consistent g228Form g228_finite g228_h0 g228Pay hc g228S1
        (by rw [g228_reach1, s0]; norm_num) hb, g228_bayes1, s0, div_one]
    have key : ∀ β'' : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ, β'' 0 = β 0 →
        β'' 2 = β 2 →
        condExpPayoff g228Form g228_finite g228_h0 g228Pay β'' μ g228S1 1 =
          g228Form.behavPayoff g228_finite g228_h0 g228Pay β'' 1 := by
      intro β'' e0 e2
      rw [g228_cond1, g228_behavPayoff, hμ, hμ, e0]
      simp only [g228X, e2]
      ring
    have h := hSR 1 g228S1 _ (g228Pure_isBehavioral a)
    rwa [key _ (g228_u10 _ _) (g228_u12 _ _), key β rfl rfl] at h
  · have n0 := (hA.1 0 g228S0).1
    have n1 := (hA.1 1 g228S1).1
    by_cases hD : infoReachProb g228Form g228_finite g228_h0 g228Pay β g228S2 = 0
    · rw [g228_reach2] at hD
      have z1 : β 0 g228S0 0 * β 1 g228S1 0 = 0 := by
        nlinarith [mul_nonneg (n0 0) (n1 0), mul_nonneg (n0 0) (n1 1), mul_nonneg (n0 1) (n1 0)]
      have z2 : β 0 g228S0 0 * β 1 g228S1 1 = 0 := by
        nlinarith [mul_nonneg (n0 0) (n1 0), mul_nonneg (n0 0) (n1 1), mul_nonneg (n0 1) (n1 0)]
      have z3 : β 0 g228S0 1 * β 1 g228S1 0 = 0 := by
        nlinarith [mul_nonneg (n0 0) (n1 0), mul_nonneg (n0 0) (n1 1), mul_nonneg (n0 1) (n1 0)]
      rw [g228_behavPayoff, g228_behavPayoff]
      simp only [g228_u20, g228_u21, z1, z2, z3, zero_mul, zero_add, le_refl]
    · have hDn : 0 ≤ infoReachProb g228Form g228_finite g228_h0 g228Pay β g228S2 := by
        rw [g228_reach2]
        nlinarith [mul_nonneg (n0 0) (n1 0), mul_nonneg (n0 0) (n1 1), mul_nonneg (n0 1) (n1 0)]
      have hDp := lt_of_le_of_ne hDn (Ne.symm hD)
      have hμ : ∀ b c, [b, c] ∈ g228S2.1 → μ 2 g228S2 [b, c] =
          β 0 g228S0 b * β 1 g228S1 c /
            infoReachProb g228Form g228_finite g228_h0 g228Pay β g228S2 := fun b c hb => by
        rw [bayesBeliefs_of_consistent g228Form g228_finite g228_h0 g228Pay hc g228S2 hD hb,
          bayesBeliefs_eq_div, (g228_bo β).2.1]
      have m1 := hμ 0 0 (g228_mem_S2.mpr (Or.inl rfl))
      have m2 := hμ 0 1 (g228_mem_S2.mpr (Or.inr (Or.inl rfl)))
      have m3 := hμ 1 0 (g228_mem_S2.mpr (Or.inr (Or.inr rfl)))
      have key : ∀ β'' : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ, β'' 0 = β 0 →
          β'' 1 = β 1 →
          g228Form.behavPayoff g228_finite g228_h0 g228Pay β'' 2 =
            infoReachProb g228Form g228_finite g228_h0 g228Pay β g228S2 *
              condExpPayoff g228Form g228_finite g228_h0 g228Pay β'' μ g228S2 2 +
                β 0 g228S0 1 * β 1 g228S1 1 * g228W [1, 1] 2 := by
        intro β'' e0 e1
        rw [g228_cond2, g228_behavPayoff, m1, m2, m3, e0, e1]
        field_simp
      have h := mul_le_mul_of_nonneg_left (hSR 2 g228S2 _ (g228Pure_isBehavioral a)) hDn
      rw [key _ (g228_u20 _ _) (g228_u21 _ _), key β rfl rfl]
      linarith

/-- The equilibrium belief system of Example 228.2: `μ(I₂)(R) = 1`, `μ(I₃) = (0, 1/2, 1/2)` on
`((L, L), (L, R), (R, L))`. -/
noncomputable def g228Bel : (j : Fin 3) → g228Form.InfoSet j → List (Fin 2) → ℝ :=
  fun j _ h => if j = 0 then 1 else if j = 1 then (if h = [1] then 1 else 0)
    else (if h = [0, 0] then 0 else 1 / 2)

/-- **Example 228.2** (O&R, pp. 228-229), the sequential equilibria of Figure 228.1: an
assessment is a sequential equilibrium iff `β₁(R) = β₂(R) = 1`, `β₃(R) ∈ [1/3, 2/3]`,
`μ(I₂)(R) = 1` and `μ(I₃) = (0, 1/2, 1/2)` on `((L, L), (L, R), (R, L))`. -/
theorem example_228_2_seqEquilibrium {β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ}
    {μ : (j : Fin 3) → g228Form.InfoSet j → List (Fin 2) → ℝ}
    (hA : IsAssessment g228Form g228_finite β μ) :
    IsSeqEquilibrium g228Form g228_finite g228_h0 g228Pay β μ ↔
      β 0 g228S0 1 = 1 ∧ β 1 g228S1 1 = 1 ∧ 1 / 3 ≤ β 2 g228S2 1 ∧ β 2 g228S2 1 ≤ 2 / 3 ∧
        μ 1 g228S1 [1] = 1 ∧ μ 2 g228S2 [0, 1] = 1 / 2 ∧ μ 2 g228S2 [1, 0] = 1 / 2 := by
  constructor
  · rintro ⟨-, hSR, hc⟩
    have hNE := g228_isBehavNE_of_seq hA hSR hc
    have hγ := example_228_2_seqRational hA hNE hSR
    obtain ⟨h01, h1⟩ := (example_228_2_consistent hA hNE hγ).mp hc
    exact ⟨((example_228_2 hA.1).mp hNE).1, ((example_228_2 hA.1).mp hNE).2.1,
      ((example_228_2 hA.1).mp hNE).2.2.1, ((example_228_2 hA.1).mp hNE).2.2.2, h1, h01,
      by rw [← hγ, h01]⟩
  · rintro ⟨hp1, hq1, hr1, hr2, h1, h01, h10⟩
    have hNE := (example_228_2 hA.1).mpr ⟨hp1, hq1, hr1, hr2⟩
    have hsum2 : μ 2 g228S2 [0, 0] + μ 2 g228S2 [0, 1] + μ 2 g228S2 [1, 0] = 1 := by
      have := (hA.2 2 g228S2).2
      rwa [g228_infoFinset2, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
        ← add_assoc] at this
    have hsum1 : μ 1 g228S1 [0] + μ 1 g228S1 [1] = 1 := by
      have := (hA.2 1 g228S1).2
      rwa [g228_infoFinset1, Finset.sum_pair (by decide)] at this
    have h00 : μ 2 g228S2 [0, 0] = 0 := by linarith
    have h0 : μ 1 g228S1 [0] = 0 := by linarith
    have hq0 : β 1 g228S1 0 = 0 := by linarith [g228_beh_sum (hA.1 1) g228S1]
    have hr0 : β 2 g228S2 0 = 1 - β 2 g228S2 1 := by linarith [g228_beh_sum (hA.1 2) g228S2]
    refine ⟨hA, fun i S β' hβ' => ?_,
      (example_228_2_consistent hA hNE (by rw [h01, h10])).mpr ⟨h01, h1⟩⟩
    have hs := g228_beh_sum hβ' S
    have hn := (hβ' S).1
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    · obtain rfl := g228_infoSet0 S
      rw [condExpPayoff_root g228Form g228_finite g228_h0 _ _ _ g228S0 g228_S0_eq,
        condExpPayoff_root g228Form g228_finite g228_h0 _ _ _ g228S0 g228_S0_eq]
      exact mul_le_mul_of_nonneg_left (hNE.2 0 β' hβ')
        ((hA.2 0 g228S0).1 [] (by rw [g228_S0_eq]; rfl))
    · obtain rfl := g228_infoSet1 S
      rw [g228_cond1, g228_cond1, h0, h1]
      simp only [g228X, update_self, g228_u12, g228W, hq1, hq0, hr0]
      norm_num
      nlinarith [hn 0, hn 1]
    · obtain rfl := g228_infoSet2 S
      rw [g228_cond2, g228_cond2, h00, h01, h10]
      simp only [g228X, update_self, g228W, hr0]
      norm_num
      linarith

/-- **Example 228.2** (O&R, p. 229). A belief of player 3 with `μ(I₃)(L, L) = 0` and positive
probabilities on `(L, R)` and `(R, L)`, in particular `(0, 1/2, 1/2)`, is not structurally
consistent: a profile that gives `(L, L)` probability zero gives `(L, R)` or `(R, L)`
probability zero. -/
theorem example_228_2_not_structurallyConsistent
    {μ : (j : Fin 3) → g228Form.InfoSet j → List (Fin 2) → ℝ} (h00 : μ 2 g228S2 [0, 0] = 0)
    (h01 : 0 < μ 2 g228S2 [0, 1]) (h10 : 0 < μ 2 g228S2 [1, 0]) :
    ¬ IsStructurallyConsistent g228Form g228_finite g228_h0 g228Pay μ := by
  intro hSC
  obtain ⟨β, -, hpos, hμ⟩ := hSC 2 g228S2
  have e1 := hμ [0, 0] (g228_mem_S2.mpr (Or.inl rfl))
  have e2 := hμ [0, 1] (g228_mem_S2.mpr (Or.inr (Or.inl rfl)))
  have e3 := hμ [1, 0] (g228_mem_S2.mpr (Or.inr (Or.inr rfl)))
  rw [bayesBeliefs_eq_div, (g228_bo β).2.1] at e1 e2 e3
  rw [h00, eq_comm, div_eq_zero_iff] at e1
  rcases e1 with e1 | e1
  · rcases mul_eq_zero.mp e1 with e | e
    · rw [e, zero_mul, zero_div] at e2
      linarith
    · rw [e, mul_zero, zero_div] at e3
      linarith
  · linarith

/-- **Claim** (O&R, §12.2, p. 228), second half (by Example 228.2). Some games have sequential
equilibria (hence consistent assessments) whose belief system is not structurally consistent:
in Figure 228.1, `β₁ = β₂ = R`, `β₃(R) = 1/2` with `μ(I₂)(R) = 1`, `μ(I₃) = (0, 1/2, 1/2)`. The
first half ("in many games" consistency implies structural consistency) is verbal. -/
theorem claim_12_2_s :
    ∃ (β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ)
      (μ : (j : Fin 3) → g228Form.InfoSet j → List (Fin 2) → ℝ),
      IsSeqEquilibrium g228Form g228_finite g228_h0 g228Pay β μ ∧
        ¬ IsStructurallyConsistent g228Form g228_finite g228_h0 g228Pay μ := by
  let β : (j : Fin 3) → g228Form.InfoSet j → Fin 2 → ℝ :=
    fun j _ a => if j = 2 then 1 / 2 else (if a = 0 then 0 else 1)
  have hβ : ∀ j, g228Form.IsBehavioral j (β j) := fun j S =>
    ⟨fun a => by simp only [β]; split_ifs <;> norm_num,
      fun a ha => absurd (g228_actionsAt S a) ha,
      by simp only [β, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte]
         split_ifs <;> norm_num⟩
  have hμ : IsBeliefs g228Form g228_finite g228Bel := by
    intro j S
    refine ⟨fun h _ => by unfold g228Bel; split_ifs <;> norm_num, ?_⟩
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    · obtain rfl := g228_infoSet0 S
      rw [g228_infoFinset0, Finset.sum_singleton]
      simp [g228Bel]
    · obtain rfl := g228_infoSet1 S
      rw [g228_infoFinset1, Finset.sum_pair (by decide)]
      simp [g228Bel]
    · obtain rfl := g228_infoSet2 S
      rw [g228_infoFinset2, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      norm_num [g228Bel]
  refine ⟨β, g228Bel, (example_228_2_seqEquilibrium ⟨hβ, hμ⟩).mpr ?_,
    example_228_2_not_structurallyConsistent (by simp [g228Bel]) (by norm_num [g228Bel])
      (by norm_num [g228Bel])⟩
  norm_num [β, g228Bel]

end OR.SequentialEquilibrium
