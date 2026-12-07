/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORSequentialEquilibrium.StructuralConsistency

/-!
# Exercise 229.1 (O&R §12.2, p. 229)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.2, p. 229.

The game of Figure 229.1 (`g229Form`): chance chooses `a` or `b` (probability `1/2` each). After
`a`, player 1 chooses `s` (ending the game) or `c`, then player 2 chooses `ℓ`, `r` (ending the
game) or `d`, then player 3 chooses `s` or `e`. After `b` the order is 3, 2, 1. Player 1's
information set is `{(a), (b, e, d)}`, player 2's `{(a, c), (b, e)}`, player 3's
`{(a, c, d), (b)}`: the information sets are not ordered.

* **Exercise 229.1 (a)**: `exercise_229_1_a` (a pure profile with a belief system is a sequential
  equilibrium iff the profile is `(s, d, s)`, `(c, ℓ, e)` or `(c, r, e)` and
  `μ₁(a) = 1`, `μ₂(a, c) = 1/2`, `μ₃(b) = 1`), `exercise_229_1_a_three` (exactly three pure
  profiles are parts of sequential equilibria; in `(s, d, s)` players 1 and 3 both choose `s`).
* **Exercise 229.1 (b)** ("discuss the reasonableness") is verbal.

## Departures

* The text writes `S`, the figure `s`. Actions are encoded in `Fin 3`: `s = 0`, `c = e = 1` for
  players 1 and 3 (who never take `2`), `ℓ = 0`, `r = 1`, `d = 2` for player 2; chance `a = 0`,
  `b = 1`.
-/

namespace OR.SequentialEquilibrium

open OR.ImperfectInformation OR.PerfectInformation Function Filter Topology

/-! ### Figure 229.1 -/

/-- The histories of Figure 229.1. -/
def g229Hist : List (List (Fin 3)) :=
  [[], [0], [1], [0, 0], [0, 1], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 2, 0], [0, 1, 2, 1],
    [1, 0], [1, 1], [1, 1, 0], [1, 1, 1], [1, 1, 2], [1, 1, 2, 0], [1, 1, 2, 1]]

/-- Chance moves at the start; then players 1, 2, 3 after `a` and 3, 2, 1 after `b`. -/
def g229Player : List (Fin 3) → Option (Fin 3)
  | [] => none
  | [0] => some 0
  | [0, 1] => some 1
  | [0, 1, 2] => some 2
  | [1] => some 2
  | [1, 1] => some 1
  | [1, 1, 2] => some 0
  | _ => some 0

/-- The histories, player function and chance move (`a`, `b` equally likely) of
Figure 229.1. -/
noncomputable abbrev g229Base : ChanceGameForm (Fin 3) (Fin 3) where
  form := ExtensiveGameForm.ofList g229Hist (by decide) (by decide) g229Player
  chance _ _ := PMF.uniformOfFinset {0, 1} (Finset.insert_nonempty 0 {1})
  chance_mem h hc a ha := by
    obtain ⟨⟨⟨y, hy, rfl⟩, -⟩, hp⟩ := hc
    have ha' : a ∈ ({0, 1} : Finset (Fin 3)) := by
      by_contra hn
      exact ha (PMF.uniformOfFinset_apply_of_notMem _ hn)
    have key : ∀ a ∈ ({0, 1} : Finset (Fin 3)), ∀ h ∈ g229Hist, g229Player h = none →
        h ++ [a] ∈ g229Hist := by decide
    exact ExtensiveGameForm.mem_ofList.mpr (key a ha' _ hy hp)

/-- The information sets of Figure 229.1. -/
def g229Info : List (Fin 3) → List (List (Fin 3))
  | [0] => [[0], [1, 1, 2]]
  | [1, 1, 2] => [[0], [1, 1, 2]]
  | [0, 1] => [[0, 1], [1, 1]]
  | [1, 1] => [[0, 1], [1, 1]]
  | [0, 1, 2] => [[0, 1, 2], [1]]
  | [1] => [[0, 1, 2], [1]]
  | _ => []

/-- **Figure 229.1** (O&R, p. 229): the game of Exercise 229.1. -/
noncomputable abbrev g229Form : ImperfectGameForm (Fin 3) (Fin 3) :=
  ofLists g229Base g229Hist g229Player (fun _ => Iff.rfl) (fun _ => rfl) g229Info (by decide)

/-- The payoffs of Figure 229.1. -/
def g229W : List (Fin 3) → Fin 3 → ℝ
  | [0, 0] => ![2, 3, 2]
  | [0, 1, 0] => ![3, 1, 2]
  | [0, 1, 1] => ![3, 3, 2]
  | [0, 1, 2, 0] => ![2, 2, 2]
  | [0, 1, 2, 1] => ![0, 0, 2]
  | [1, 0] => ![2, 3, 2]
  | [1, 1, 0] => ![2, 3, 3]
  | [1, 1, 1] => ![2, 1, 3]
  | [1, 1, 2, 0] => ![2, 2, 2]
  | [1, 1, 2, 1] => ![2, 0, 0]
  | _ => fun _ => 0

/-- The payoff functions of Figure 229.1. -/
def g229Pay : Fin 3 → g229Form.base.form.Terminal → ℝ :=
  fun i z => Sum.elim (fun l => g229W l i) (fun _ => 0) z.1

theorem g229_mem_H {h : List (Fin 3)} : h ∈ g229Form.base.form.H ↔ h ∈ g229Hist :=
  ExtensiveGameForm.mem_ofList (hL := by decide)

theorem g229_finite : g229Form.base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite g229Hist (by decide) (by decide) _)

theorem g229_chance : g229Form.base.IsChanceHistory [] :=
  ⟨⟨g229_mem_H.mpr (by decide), 0, g229_mem_H.mpr (by decide)⟩, rfl⟩

theorem g229_h0 : g229Form.base.form.IsNonterminal [] := g229_chance.1

theorem g229_chance_half {a : Fin 3} (ha : a ≠ 2) :
    (g229Form.base.chance [] g229_chance a).toReal = 1 / 2 := by
  have hm : a ∈ ({0, 1} : Finset (Fin 3)) := by
    revert a
    decide
  change (PMF.uniformOfFinset {0, 1} (Finset.insert_nonempty 0 {1}) a).toReal = 1 / 2
  rw [PMF.uniformOfFinset_apply_of_mem _ hm]
  simp

theorem g229_movesAt_iff {i : Fin 3} {h : List (Fin 3)} :
    MovesAt g229Form.base i h ↔
      ((h = [0] ∨ h = [1, 1, 2]) ∧ i = 0) ∨ ((h = [0, 1] ∨ h = [1, 1]) ∧ i = 1) ∨
        ((h = [0, 1, 2] ∨ h = [1]) ∧ i = 2) := by
  rw [movesAt_iff_list (L := g229Hist) (P := g229Player) (fun _ => Iff.rfl) (fun _ => rfl)]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, ha, hp⟩
    revert h
    revert i
    decide
  · rintro (⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩) <;> decide

theorem g229_hmA1 : MovesAt g229Form.base 0 [0] :=
  g229_movesAt_iff.mpr (Or.inl ⟨Or.inl rfl, rfl⟩)

theorem g229_hmB1 : MovesAt g229Form.base 0 [1, 1, 2] :=
  g229_movesAt_iff.mpr (Or.inl ⟨Or.inr rfl, rfl⟩)

theorem g229_hmA2 : MovesAt g229Form.base 1 [0, 1] :=
  g229_movesAt_iff.mpr (Or.inr (Or.inl ⟨Or.inl rfl, rfl⟩))

theorem g229_hmB2 : MovesAt g229Form.base 1 [1, 1] :=
  g229_movesAt_iff.mpr (Or.inr (Or.inl ⟨Or.inr rfl, rfl⟩))

theorem g229_hmA3 : MovesAt g229Form.base 2 [0, 1, 2] :=
  g229_movesAt_iff.mpr (Or.inr (Or.inr ⟨Or.inl rfl, rfl⟩))

theorem g229_hmB3 : MovesAt g229Form.base 2 [1] :=
  g229_movesAt_iff.mpr (Or.inr (Or.inr ⟨Or.inr rfl, rfl⟩))

/-- Player 1's information set `{(a), (b, e, d)}`. -/
noncomputable abbrev g229I1 : g229Form.InfoSet 0 := g229Form.infoOf g229_hmA1

/-- Player 2's information set `{(a, c), (b, e)}`. -/
noncomputable abbrev g229I2 : g229Form.InfoSet 1 := g229Form.infoOf g229_hmA2

/-- Player 3's information set `{(a, c, d), (b)}`. -/
noncomputable abbrev g229I3 : g229Form.InfoSet 2 := g229Form.infoOf g229_hmA3

theorem g229_infoOfB1 : g229Form.infoOf g229_hmB1 = g229I1 := Subtype.ext rfl

theorem g229_infoOfB2 : g229Form.infoOf g229_hmB2 = g229I2 := Subtype.ext rfl

theorem g229_infoOfB3 : g229Form.infoOf g229_hmB3 = g229I3 := Subtype.ext rfl

theorem g229_infoSet0 (S : g229Form.InfoSet 0) : S = g229I1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases g229_movesAt_iff.mp hm with ⟨rfl | rfl, -⟩ | ⟨-, h1⟩ | ⟨-, h1⟩
  · rfl
  · exact Subtype.ext rfl
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)

theorem g229_infoSet1 (S : g229Form.InfoSet 1) : S = g229I2 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases g229_movesAt_iff.mp hm with ⟨-, h1⟩ | ⟨rfl | rfl, -⟩ | ⟨-, h1⟩
  · exact absurd h1 (by decide)
  · rfl
  · exact Subtype.ext rfl
  · exact absurd h1 (by decide)

theorem g229_infoSet2 (S : g229Form.InfoSet 2) : S = g229I3 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases g229_movesAt_iff.mp hm with ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨rfl | rfl, -⟩
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)
  · rfl
  · exact Subtype.ext rfl

theorem g229_mem_I1 {h : List (Fin 3)} : h ∈ g229I1.1 ↔ h = [0] ∨ h = [1, 1, 2] := by
  change h ∈ g229Info [0] ↔ _
  simp [g229Info]

theorem g229_mem_I2 {h : List (Fin 3)} : h ∈ g229I2.1 ↔ h = [0, 1] ∨ h = [1, 1] := by
  change h ∈ g229Info [0, 1] ↔ _
  simp [g229Info]

theorem g229_mem_I3 {h : List (Fin 3)} : h ∈ g229I3.1 ↔ h = [0, 1, 2] ∨ h = [1] := by
  change h ∈ g229Info [0, 1, 2] ↔ _
  simp [g229Info]

theorem g229_infoFinset1 : infoFinset g229Form g229_finite g229I1.1 = {[0], [1, 1, 2]} := by
  ext h
  rw [mem_infoFinset, g229_mem_I1]
  simp

theorem g229_infoFinset2 : infoFinset g229Form g229_finite g229I2.1 = {[0, 1], [1, 1]} := by
  ext h
  rw [mem_infoFinset, g229_mem_I2]
  simp

theorem g229_infoFinset3 : infoFinset g229Form g229_finite g229I3.1 = {[0, 1, 2], [1]} := by
  ext h
  rw [mem_infoFinset, g229_mem_I3]
  simp

theorem g229_terminal_iff {z : List (Fin 3)} :
    g229Form.base.form.IsFiniteTerminal z ↔
      z = [0, 0] ∨ z = [0, 1, 0] ∨ z = [0, 1, 1] ∨ z = [0, 1, 2, 0] ∨ z = [0, 1, 2, 1] ∨
        z = [1, 0] ∨ z = [1, 1, 0] ∨ z = [1, 1, 1] ∨ z = [1, 1, 2, 0] ∨ z = [1, 1, 2, 1] := by
  unfold ExtensiveGameForm.IsFiniteTerminal
  simp only [g229_mem_H]
  constructor
  · rintro ⟨hz, ht⟩
    have key : ∀ z ∈ g229Hist, (∀ a : Fin 3, z ++ [a] ∉ g229Hist) →
        z = [0, 0] ∨ z = [0, 1, 0] ∨ z = [0, 1, 1] ∨ z = [0, 1, 2, 0] ∨ z = [0, 1, 2, 1] ∨
          z = [1, 0] ∨ z = [1, 1, 0] ∨ z = [1, 1, 1] ∨ z = [1, 1, 2, 0] ∨
            z = [1, 1, 2, 1] := by decide
    exact key z hz ht
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

theorem g229_termSet : g229Form.termSet g229_finite =
    {[0, 0], [0, 1, 0], [0, 1, 1], [0, 1, 2, 0], [0, 1, 2, 1], [1, 0], [1, 1, 0], [1, 1, 1],
      [1, 1, 2, 0], [1, 1, 2, 1]} := by
  ext z
  rw [ImperfectGameForm.mem_termSet, g229_terminal_iff]
  simp

/-- Players 1 and 3 choose from `{0, 1}`, player 2 from `{0, 1, 2}`. -/
theorem g229_actionsAt {j : Fin 3} (S : g229Form.InfoSet j) (a : Fin 3) :
    a ∈ g229Form.actionsAt S.1 ↔ j = 1 ∨ a ≠ 2 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rw [g229Form.actionsAt_info hm, ExtensiveGameForm.mem_actionSet, g229_mem_H]
  rcases g229_movesAt_iff.mp hm with ⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩ <;>
    · revert a
      decide

/-- The payoffs at the ten terminal histories. -/
theorem g229_lifts (i : Fin 3) {z : List (Fin 3)} (hz : z ∈ g229Form.termSet g229_finite) :
    g229Form.base.liftPayoff (g229Pay i) z = g229W z i := by
  have hz' := (g229Form.mem_termSet g229_finite).mp hz
  simp only [ChanceGameForm.liftPayoff, hz', ↓reduceDIte, g229Pay, Sum.elim_inl]

/-- A behavioral strategy of player 1 or 3: `β(2) = 0` and `β(0) + β(1) = 1`. -/
theorem g229_beh_two {j : Fin 3} (hj : j ≠ 1) {β : g229Form.InfoSet j → Fin 3 → ℝ}
    (hβ : g229Form.IsBehavioral j β) (S : g229Form.InfoSet j) :
    β S 2 = 0 ∧ β S 0 + β S 1 = 1 := by
  have h2 : β S 2 = 0 := (hβ S).2.1 2 fun h => by
    rcases (g229_actionsAt S 2).mp h with h | h
    · exact hj h
    · exact h rfl
  refine ⟨h2, ?_⟩
  have h := (hβ S).2.2
  rw [Fin.sum_univ_three, h2, add_zero] at h
  exact h

/-- A behavioral strategy of player 2 sums to one over `ℓ, r, d`. -/
theorem g229_beh_three {β : g229Form.InfoSet 1 → Fin 3 → ℝ}
    (hβ : g229Form.IsBehavioral 1 β) (S : g229Form.InfoSet 1) : β S 0 + β S 1 + β S 2 = 1 := by
  have h := (hβ S).2.2
  rwa [Fin.sum_univ_three] at h

/-- The outcome of a behavioral profile at the histories of the information sets
(`x = β₁`, `y = β₂`, `z = β₃`): `O(a) = O(b) = 1/2`, `O(a, c) = x(c)/2`, `O(b, e) = z(e)/2`,
`O(a, c, d) = x(c) y(d)/2`, `O(b, e, d) = z(e) y(d)/2`. -/
theorem g229_bo (β : (j : Fin 3) → g229Form.InfoSet j → Fin 3 → ℝ) :
    g229Form.behavOutcome g229_finite g229_h0 g229Pay β [0] = 1 / 2 ∧
    g229Form.behavOutcome g229_finite g229_h0 g229Pay β [1] = 1 / 2 ∧
    g229Form.behavOutcome g229_finite g229_h0 g229Pay β [0, 1] = 1 / 2 * β 0 g229I1 1 ∧
    g229Form.behavOutcome g229_finite g229_h0 g229Pay β [1, 1] = 1 / 2 * β 2 g229I3 1 ∧
    g229Form.behavOutcome g229_finite g229_h0 g229Pay β [0, 1, 2] =
      1 / 2 * β 0 g229I1 1 * β 1 g229I2 2 ∧
    g229Form.behavOutcome g229_finite g229_h0 g229Pay β [1, 1, 2] =
      1 / 2 * β 2 g229I3 1 * β 1 g229I2 2 := by
  have c : ∀ a : Fin 3, a ≠ 2 →
      g229Form.behavOutcome g229_finite g229_h0 g229Pay β [a] = 1 / 2 := fun a ha => by
    have := g229Form.behavOutcome_append_chance g229_finite g229_h0 g229Pay β g229_chance a
    rw [List.nil_append, ImperfectGameForm.behavOutcome_nil, one_mul, g229_chance_half ha]
      at this
    exact this
  have e1 := g229Form.behavOutcome_append_movesAt g229_finite g229_h0 g229Pay β g229_hmA1 1
  have e2 := g229Form.behavOutcome_append_movesAt g229_finite g229_h0 g229Pay β g229_hmB3 1
  have e3 := g229Form.behavOutcome_append_movesAt g229_finite g229_h0 g229Pay β g229_hmA2 2
  have e4 := g229Form.behavOutcome_append_movesAt g229_finite g229_h0 g229Pay β g229_hmB2 2
  simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt, g229_infoOfB3,
    g229_infoOfB2] at e1 e2 e3 e4
  have c0 := c 0 (by decide)
  have c1 := c 1 (by decide)
  refine ⟨c0, c1, by rw [e1, c0], by rw [e2, c1], by rw [e3, e1, c0], by rw [e4, e2, c1]⟩

theorem g229_reach1 (β : (j : Fin 3) → g229Form.InfoSet j → Fin 3 → ℝ) :
    infoReachProb g229Form g229_finite g229_h0 g229Pay β g229I1 =
      1 / 2 + 1 / 2 * β 2 g229I3 1 * β 1 g229I2 2 := by
  obtain ⟨b0, -, -, -, -, b5⟩ := g229_bo β
  unfold infoReachProb
  rw [g229_infoFinset1, Finset.sum_pair (by decide), b0, b5]

theorem g229_reach2 (β : (j : Fin 3) → g229Form.InfoSet j → Fin 3 → ℝ) :
    infoReachProb g229Form g229_finite g229_h0 g229Pay β g229I2 =
      1 / 2 * β 0 g229I1 1 + 1 / 2 * β 2 g229I3 1 := by
  obtain ⟨-, -, b2, b3, -, -⟩ := g229_bo β
  unfold infoReachProb
  rw [g229_infoFinset2, Finset.sum_pair (by decide), b2, b3]

theorem g229_reach3 (β : (j : Fin 3) → g229Form.InfoSet j → Fin 3 → ℝ) :
    infoReachProb g229Form g229_finite g229_h0 g229Pay β g229I3 =
      1 / 2 * β 0 g229I1 1 * β 1 g229I2 2 + 1 / 2 := by
  obtain ⟨-, b1, -, -, b4, -⟩ := g229_bo β
  unfold infoReachProb
  rw [g229_infoFinset3, Finset.sum_pair (by decide), b4, b1]

/-- One step of a path probability inside Figure 229.1. -/
theorem g229_pp (β : (j : Fin 3) → g229Form.InfoSet j → Fin 3 → ℝ) {h p : List (Fin 3)}
    (hp : h <+: p) {j : Fin 3} (hm : MovesAt g229Form.base j p) (S : g229Form.InfoSet j)
    (he : g229Form.infoOf hm = S) (a : Fin 3) :
    pathProb g229Form g229_finite g229_h0 g229Pay β h (p ++ [a]) =
      pathProb g229Form g229_finite g229_h0 g229Pay β h p * β j S a := by
  rw [pathProb_append_movesAt g229Form g229_finite g229_h0 g229Pay β hp hm a]
  simp only [ImperfectGameForm.behavAt, he]

/-- Conditional expected payoffs as sums of the payoff table. -/
theorem g229_condExp (β : (j : Fin 3) → g229Form.InfoSet j → Fin 3 → ℝ)
    (μ : (j : Fin 3) → g229Form.InfoSet j → List (Fin 3) → ℝ) {k : Fin 3}
    (S : g229Form.InfoSet k) (i : Fin 3) :
    condExpPayoff g229Form g229_finite g229_h0 g229Pay β μ S i =
      ∑ z ∈ g229Form.termSet g229_finite,
        condOutcome g229Form g229_finite g229_h0 g229Pay β μ S z * g229W z i := by
  unfold condExpPayoff
  exact Finset.sum_congr rfl fun z hz => by rw [g229_lifts i hz]

/-- Player `i`'s expected payoff after `(a, c)`. -/
noncomputable def g229Ka (β : (j : Fin 3) → g229Form.InfoSet j → Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  β 1 g229I2 0 * g229W [0, 1, 0] i + β 1 g229I2 1 * g229W [0, 1, 1] i +
    β 1 g229I2 2 * (β 2 g229I3 0 * g229W [0, 1, 2, 0] i + β 2 g229I3 1 * g229W [0, 1, 2, 1] i)

/-- Player `i`'s expected payoff after `(b, e)`. -/
noncomputable def g229Kb (β : (j : Fin 3) → g229Form.InfoSet j → Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  β 1 g229I2 0 * g229W [1, 1, 0] i + β 1 g229I2 1 * g229W [1, 1, 1] i +
    β 1 g229I2 2 * (β 0 g229I1 0 * g229W [1, 1, 2, 0] i + β 0 g229I1 1 * g229W [1, 1, 2, 1] i)

/-- The expected payoff conditional on player 1's information set `{(a), (b, e, d)}`. -/
theorem g229_cond1 (β : (j : Fin 3) → g229Form.InfoSet j → Fin 3 → ℝ)
    (μ : (j : Fin 3) → g229Form.InfoSet j → List (Fin 3) → ℝ) (i : Fin 3) :
    condExpPayoff g229Form g229_finite g229_h0 g229Pay β μ g229I1 i =
      μ 0 g229I1 [0] * (β 0 g229I1 0 * g229W [0, 0] i + β 0 g229I1 1 * g229Ka β i) +
        μ 0 g229I1 [1, 1, 2] *
          (β 0 g229I1 0 * g229W [1, 1, 2, 0] i + β 0 g229I1 1 * g229W [1, 1, 2, 1] i) := by
  have a1 := fun a => g229_pp β (List.prefix_refl [0]) g229_hmA1 _ rfl a
  have a2 := fun b => g229_pp β (h := [0]) (by decide) g229_hmA2 _ rfl b
  have a3 := fun c => g229_pp β (h := [0]) (by decide) g229_hmA3 _ rfl c
  have b1 := fun c => g229_pp β (List.prefix_refl [1, 1, 2]) g229_hmB1 _ g229_infoOfB1 c
  simp only [List.cons_append, List.nil_append, pathProb_self, one_mul] at a1 a2 a3 b1
  have hc : ∀ z, condOutcome g229Form g229_finite g229_h0 g229Pay β μ g229I1 z =
      (if [0] <+: z then μ 0 g229I1 [0] *
          pathProb g229Form g229_finite g229_h0 g229Pay β [0] z else 0) +
        (if [1, 1, 2] <+: z then μ 0 g229I1 [1, 1, 2] *
          pathProb g229Form g229_finite g229_h0 g229Pay β [1, 1, 2] z else 0) := by
    intro z
    unfold condOutcome
    rw [g229_infoFinset1, Finset.sum_pair (by decide)]
  rw [g229_condExp, g229_termSet]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [hc]
  simp only [List.cons_prefix_cons, List.nil_prefix, and_true, Fin.isValue, Fin.reduceEq,
    and_false, ↓reduceIte, List.prefix_nil, zero_add, add_zero, a1, a2, a3, b1,
    reduceCtorEq, zero_mul]
  unfold g229Ka
  ring

/-- The expected payoff conditional on player 2's information set `{(a, c), (b, e)}`. -/
theorem g229_cond2 (β : (j : Fin 3) → g229Form.InfoSet j → Fin 3 → ℝ)
    (μ : (j : Fin 3) → g229Form.InfoSet j → List (Fin 3) → ℝ) (i : Fin 3) :
    condExpPayoff g229Form g229_finite g229_h0 g229Pay β μ g229I2 i =
      μ 1 g229I2 [0, 1] * g229Ka β i + μ 1 g229I2 [1, 1] * g229Kb β i := by
  have a1 := fun b => g229_pp β (List.prefix_refl [0, 1]) g229_hmA2 _ rfl b
  have a2 := fun c => g229_pp β (h := [0, 1]) (by decide) g229_hmA3 _ rfl c
  have b1 := fun b => g229_pp β (List.prefix_refl [1, 1]) g229_hmB2 _ g229_infoOfB2 b
  have b2 := fun c => g229_pp β (h := [1, 1]) (by decide) g229_hmB1 _ g229_infoOfB1 c
  simp only [List.cons_append, List.nil_append, pathProb_self, one_mul] at a1 a2 b1 b2
  have hc : ∀ z, condOutcome g229Form g229_finite g229_h0 g229Pay β μ g229I2 z =
      (if [0, 1] <+: z then μ 1 g229I2 [0, 1] *
          pathProb g229Form g229_finite g229_h0 g229Pay β [0, 1] z else 0) +
        (if [1, 1] <+: z then μ 1 g229I2 [1, 1] *
          pathProb g229Form g229_finite g229_h0 g229Pay β [1, 1] z else 0) := by
    intro z
    unfold condOutcome
    rw [g229_infoFinset2, Finset.sum_pair (by decide)]
  rw [g229_condExp, g229_termSet]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [hc]
  simp only [List.cons_prefix_cons, List.nil_prefix, and_true, Fin.isValue, Fin.reduceEq,
    and_false, ↓reduceIte, List.prefix_nil, zero_add, add_zero, a1, a2, b1, b2, zero_mul]
  unfold g229Ka g229Kb
  ring

/-- The expected payoff conditional on player 3's information set `{(a, c, d), (b)}`. -/
theorem g229_cond3 (β : (j : Fin 3) → g229Form.InfoSet j → Fin 3 → ℝ)
    (μ : (j : Fin 3) → g229Form.InfoSet j → List (Fin 3) → ℝ) (i : Fin 3) :
    condExpPayoff g229Form g229_finite g229_h0 g229Pay β μ g229I3 i =
      μ 2 g229I3 [0, 1, 2] *
          (β 2 g229I3 0 * g229W [0, 1, 2, 0] i + β 2 g229I3 1 * g229W [0, 1, 2, 1] i) +
        μ 2 g229I3 [1] * (β 2 g229I3 0 * g229W [1, 0] i + β 2 g229I3 1 * g229Kb β i) := by
  have a1 := fun c => g229_pp β (List.prefix_refl [0, 1, 2]) g229_hmA3 _ rfl c
  have b1 := fun a => g229_pp β (List.prefix_refl [1]) g229_hmB3 _ g229_infoOfB3 a
  have b2 := fun b => g229_pp β (h := [1]) (by decide) g229_hmB2 _ g229_infoOfB2 b
  have b3 := fun c => g229_pp β (h := [1]) (by decide) g229_hmB1 _ g229_infoOfB1 c
  simp only [List.cons_append, List.nil_append, pathProb_self, one_mul] at a1 b1 b2 b3
  have hc : ∀ z, condOutcome g229Form g229_finite g229_h0 g229Pay β μ g229I3 z =
      (if [0, 1, 2] <+: z then μ 2 g229I3 [0, 1, 2] *
          pathProb g229Form g229_finite g229_h0 g229Pay β [0, 1, 2] z else 0) +
        (if [1] <+: z then μ 2 g229I3 [1] *
          pathProb g229Form g229_finite g229_h0 g229Pay β [1] z else 0) := by
    intro z
    unfold condOutcome
    rw [g229_infoFinset3, Finset.sum_pair (by decide)]
  rw [g229_condExp, g229_termSet]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [hc]
  simp only [List.cons_prefix_cons, List.nil_prefix, and_true, Fin.isValue, Fin.reduceEq,
    and_false, ↓reduceIte, List.prefix_nil, zero_add, add_zero, a1, b1, b2, b3,
    reduceCtorEq, zero_mul]
  unfold g229Kb
  ring

/-! ### Pure profiles and deviations -/

/-- The pure behavioral strategy taking the action `a`. -/
def g229Dev {j : Fin 3} (a : Fin 3) : g229Form.InfoSet j → Fin 3 → ℝ :=
  fun _ b => if b = a then 1 else 0

theorem g229Dev_isBehavioral {j : Fin 3} {a : Fin 3} (ha : j = 1 ∨ a ≠ 2) :
    g229Form.IsBehavioral j (g229Dev a) := by
  intro S
  refine ⟨fun b => ?_, fun b hb => ?_, ?_⟩
  · unfold g229Dev
    split_ifs <;> norm_num
  · have hb' := mt (g229_actionsAt S b).mpr hb
    push Not at hb'
    obtain ⟨hj, rfl⟩ := hb'
    have : (2 : Fin 3) ≠ a := by
      rcases ha with h | h
      · exact absurd h hj
      · exact Ne.symm h
    simp [g229Dev, this]
  · simp [g229Dev]

/-- The pure profile in which player `j` takes the action `x j`. -/
def g229Pure (x : Fin 3 → Fin 3) : (j : Fin 3) → g229Form.InfoSet j → Fin 3 → ℝ :=
  fun j => g229Dev (x j)

theorem g229Pure_isBehavioral {x : Fin 3 → Fin 3} (hx0 : x 0 ≠ 2) (hx2 : x 2 ≠ 2) (j : Fin 3) :
    g229Form.IsBehavioral j (g229Pure x j) := by
  refine g229Dev_isBehavioral ?_
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  · exact Or.inr hx0
  · exact Or.inl rfl
  · exact Or.inr hx2

theorem g229_u01 (β : (j : Fin 3) → g229Form.InfoSet j → Fin 3 → ℝ)
    (β' : g229Form.InfoSet 0 → Fin 3 → ℝ) : update β 0 β' 1 = β 1 :=
  update_of_ne (by decide) _ _

theorem g229_u02 (β : (j : Fin 3) → g229Form.InfoSet j → Fin 3 → ℝ)
    (β' : g229Form.InfoSet 0 → Fin 3 → ℝ) : update β 0 β' 2 = β 2 :=
  update_of_ne (by decide) _ _

theorem g229_u10 (β : (j : Fin 3) → g229Form.InfoSet j → Fin 3 → ℝ)
    (β' : g229Form.InfoSet 1 → Fin 3 → ℝ) : update β 1 β' 0 = β 0 :=
  update_of_ne (by decide) _ _

theorem g229_u12 (β : (j : Fin 3) → g229Form.InfoSet j → Fin 3 → ℝ)
    (β' : g229Form.InfoSet 1 → Fin 3 → ℝ) : update β 1 β' 2 = β 2 :=
  update_of_ne (by decide) _ _

theorem g229_u20 (β : (j : Fin 3) → g229Form.InfoSet j → Fin 3 → ℝ)
    (β' : g229Form.InfoSet 2 → Fin 3 → ℝ) : update β 2 β' 0 = β 0 :=
  update_of_ne (by decide) _ _

theorem g229_u21 (β : (j : Fin 3) → g229Form.InfoSet j → Fin 3 → ℝ)
    (β' : g229Form.InfoSet 2 → Fin 3 → ℝ) : update β 2 β' 1 = β 1 :=
  update_of_ne (by decide) _ _

/-! ### Consistency -/

/-- The trembles `εₙ / 2 ≤ 1/4` of the consistency sequences of Exercise 229.1. -/
noncomputable def g229Eps (n : ℕ) : ℝ := seqEps n / 2

theorem g229Eps_pos (n : ℕ) : 0 < g229Eps n := by
  have := seqEps_pos n
  unfold g229Eps
  linarith

theorem g229Eps_le (n : ℕ) : g229Eps n ≤ 1 / 4 := by
  have := seqEps_le_half n
  unfold g229Eps
  linarith

theorem tendsto_g229Eps : Tendsto g229Eps atTop (𝓝 0) := by
  have := tendsto_seqEps.div_const 2
  rw [zero_div] at this
  exact this

/-- The consistency sequence for the pure profile `x`: each player takes `x j` with probability
`1 - ε` (player 2: `1 - 2ε`) and each other available action with probability `ε`. -/
noncomputable def g229Seq (x : Fin 3 → Fin 3) (n : ℕ) :
    (j : Fin 3) → g229Form.InfoSet j → Fin 3 → ℝ :=
  fun j _ b => if j = 1 then (if b = x 1 then 1 - 2 * g229Eps n else g229Eps n)
    else (if b = 2 then 0 else if b = x j then 1 - g229Eps n else g229Eps n)

theorem g229_fin3_cases (t : Fin 3) : t = 0 ∨ t = 1 ∨ t = 2 := by
  fin_cases t <;> simp

/-- If players 1 and 3 take the same action (`s` or `c = e`), `(β, μ)` is consistent as soon as
`μ₂(a, c) = 1/2` and `μ₁`, `μ₃` are given by Bayes' rule (their information sets are always
reached): the sequence `g229Seq` makes player 2's belief exactly `1/2`. -/
theorem g229_consistent {x : Fin 3 → Fin 3} (hx0 : x 0 ≠ 2) (hx02 : x 0 = x 2)
    {μ : (j : Fin 3) → g229Form.InfoSet j → List (Fin 3) → ℝ}
    (hμ : IsBeliefs g229Form g229_finite μ) (h2 : μ 1 g229I2 [0, 1] = 1 / 2)
    (h1 : ∀ h ∈ g229I1.1,
      μ 0 g229I1 h = bayesBeliefs g229Form g229_finite g229_h0 g229Pay (g229Pure x) 0 g229I1 h)
    (h3 : ∀ h ∈ g229I3.1,
      μ 2 g229I3 h = bayesBeliefs g229Form g229_finite g229_h0 g229Pay (g229Pure x) 2 g229I3 h) :
    IsConsistentAssessment g229Form g229_finite g229_h0 g229Pay (g229Pure x) μ := by
  have hx2 : x 2 ≠ 2 := hx02 ▸ hx0
  have hB := g229Pure_isBehavioral hx0 hx2
  have hT : Tendsto (g229Seq x) atTop (𝓝 (g229Pure x)) := by
    refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun S => tendsto_pi_nhds.mpr
      fun b => ?_
    obtain rfl | rfl | rfl := g229_fin3_cases j
    · by_cases hb2 : b = 2
      · subst hb2
        have : (2 : Fin 3) ≠ x 0 := Ne.symm hx0
        simp [g229Seq, g229Pure, g229Dev, this]
      · by_cases hb : b = x 0
        · simpa [g229Seq, g229Pure, g229Dev, hb, hx0] using tendsto_g229Eps.const_sub 1
        · simpa [g229Seq, g229Pure, g229Dev, hb, hb2] using tendsto_g229Eps
    · by_cases hb : b = x 1
      · simpa [g229Seq, g229Pure, g229Dev, hb] using (tendsto_g229Eps.const_mul 2).const_sub 1
      · simpa [g229Seq, g229Pure, g229Dev, hb] using tendsto_g229Eps
    · by_cases hb2 : b = 2
      · subst hb2
        have : (2 : Fin 3) ≠ x 2 := Ne.symm hx2
        simp [g229Seq, g229Pure, g229Dev, this]
      · by_cases hb : b = x 2
        · simpa [g229Seq, g229Pure, g229Dev, hb, hx2] using tendsto_g229Eps.const_sub 1
        · simpa [g229Seq, g229Pure, g229Dev, hb, hb2] using tendsto_g229Eps
  have hr1 : infoReachProb g229Form g229_finite g229_h0 g229Pay (g229Pure x) g229I1 ≠ 0 := by
    rw [g229_reach1]
    have := mul_nonneg ((hB 2 g229I3).1 1) ((hB 1 g229I2).1 2)
    nlinarith
  have hr3 : infoReachProb g229Form g229_finite g229_h0 g229Pay (g229Pure x) g229I3 ≠ 0 := by
    rw [g229_reach3]
    have := mul_nonneg ((hB 0 g229I1).1 1) ((hB 1 g229I2).1 2)
    nlinarith
  refine ⟨g229Seq x, fun n => ?_, hT, fun j S h hh => ?_⟩
  · have e0 := g229Eps_pos n
    have e1 := g229Eps_le n
    refine ⟨fun j S => ⟨fun b => ?_, fun b hb => ?_, ?_⟩, fun j S b hb => ?_⟩
    · simp only [g229Seq]
      split_ifs <;> linarith
    · have hb' := mt (g229_actionsAt S b).mpr hb
      push Not at hb'
      obtain ⟨hj, rfl⟩ := hb'
      simp [g229Seq, hj]
    · obtain rfl | rfl | rfl := g229_fin3_cases j
      · rcases g229_fin3_cases (x 0) with h | h | h
        · simp [g229Seq, Fin.sum_univ_three, h]
        · simp [g229Seq, Fin.sum_univ_three, h]
        · exact absurd h hx0
      · rcases g229_fin3_cases (x 1) with h | h | h <;>
        · simp [g229Seq, Fin.sum_univ_three, h]
          ring
      · rcases g229_fin3_cases (x 2) with h | h | h
        · simp [g229Seq, Fin.sum_univ_three, h]
        · simp [g229Seq, Fin.sum_univ_three, h]
        · exact absurd h hx2
    · have hb' := (g229_actionsAt S b).mp hb
      simp only [g229Seq]
      split_ifs with hj hbx hb2 hbx'
      · linarith
      · linarith
      · exact absurd ‹b = 2› (hb'.resolve_left hj)
      · linarith
      · linarith
  · obtain rfl | rfl | rfl := g229_fin3_cases j
    · obtain rfl := g229_infoSet0 S
      rw [h1 h hh]
      exact tendsto_bayesBeliefs g229Form g229_finite g229_h0 g229Pay hT g229I1 hr1 h
    · obtain rfl := g229_infoSet1 S
      have e : ∀ n, bayesBeliefs g229Form g229_finite g229_h0 g229Pay (g229Seq x n) 1 g229I2
          [0, 1] = 1 / 2 := fun n => by
        have e0 := g229Eps_pos n
        have e1 := g229Eps_le n
        rw [bayesBeliefs_eq_div, g229_reach2, (g229_bo _).2.2.1]
        simp only [g229Seq, Fin.isValue, Fin.reduceEq, ↓reduceIte, hx02]
        split_ifs
        all_goals rw [div_eq_iff (by linarith)]
        all_goals ring
      have hs := (hμ 1 g229I2).2
      rw [g229_infoFinset2, Finset.sum_pair (by decide), h2] at hs
      rcases g229_mem_I2.mp hh with rfl | rfl
      · simp only [e, h2]
        exact tendsto_const_nhds
      · have e' : ∀ n, bayesBeliefs g229Form g229_finite g229_h0 g229Pay (g229Seq x n) 1 g229I2
            [1, 1] = 1 / 2 := fun n => by
          have e0 := g229Eps_pos n
          have e1 := g229Eps_le n
          rw [bayesBeliefs_eq_div, g229_reach2, (g229_bo _).2.2.2.1]
          simp only [g229Seq, Fin.isValue, Fin.reduceEq, ↓reduceIte, hx02]
          split_ifs
          all_goals rw [div_eq_iff (by linarith)]
          all_goals ring
        simp only [e', show μ 1 g229I2 [1, 1] = 1 / 2 by linarith]
        exact tendsto_const_nhds
    · obtain rfl := g229_infoSet2 S
      rw [h3 h hh]
      exact tendsto_bayesBeliefs g229Form g229_finite g229_h0 g229Pay hT g229I3 hr3 h

/-! ### Exercise 229.1 -/

theorem g229_sums {μ : (j : Fin 3) → g229Form.InfoSet j → List (Fin 3) → ℝ}
    (hμ : IsBeliefs g229Form g229_finite μ) :
    μ 0 g229I1 [0] + μ 0 g229I1 [1, 1, 2] = 1 ∧ μ 1 g229I2 [0, 1] + μ 1 g229I2 [1, 1] = 1 ∧
      μ 2 g229I3 [0, 1, 2] + μ 2 g229I3 [1] = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have := (hμ 0 g229I1).2
    rwa [g229_infoFinset1, Finset.sum_pair (by decide)] at this
  · have := (hμ 1 g229I2).2
    rwa [g229_infoFinset2, Finset.sum_pair (by decide)] at this
  · have := (hμ 2 g229I3).2
    rwa [g229_infoFinset3, Finset.sum_pair (by decide)] at this

theorem g229_fin3_ne_two {t : Fin 3} (ht : t ≠ 2) : t = 0 ∨ t = 1 := by
  revert t
  decide

set_option maxHeartbeats 1600000 in
-- twelve pure profiles, each simplifying seven deviation inequalities and three Bayes beliefs
/-- **Exercise 229.1 (a)** (O&R, p. 229). For a pure profile `x` (player 1 and player 3 choose
`s = 0` or `c = e = 1`, player 2 chooses `ℓ = 0`, `r = 1` or `d = 2`) and a belief system `μ`,
`(x, μ)` is a sequential equilibrium iff `x` is `(s, d, s)`, `(c, ℓ, e)` or `(c, r, e)` and
`μ₁(a) = 1`, `μ₂(a, c) = 1/2`, `μ₃(b) = 1`. -/
theorem exercise_229_1_a {x : Fin 3 → Fin 3} (hx0 : x 0 ≠ 2) (hx2 : x 2 ≠ 2)
    {μ : (j : Fin 3) → g229Form.InfoSet j → List (Fin 3) → ℝ}
    (hμ : IsBeliefs g229Form g229_finite μ) :
    IsSeqEquilibrium g229Form g229_finite g229_h0 g229Pay (g229Pure x) μ ↔
      (x = ![0, 2, 0] ∨ x = ![1, 0, 1] ∨ x = ![1, 1, 1]) ∧
        μ 0 g229I1 [0] = 1 ∧ μ 1 g229I2 [0, 1] = 1 / 2 ∧ μ 2 g229I3 [1] = 1 := by
  obtain ⟨s1, s2, s3⟩ := g229_sums hμ
  have hB := g229Pure_isBehavioral hx0 hx2
  have hr1 : infoReachProb g229Form g229_finite g229_h0 g229Pay (g229Pure x) g229I1 ≠ 0 := by
    rw [g229_reach1]
    have := mul_nonneg ((hB 2 g229I3).1 1) ((hB 1 g229I2).1 2)
    nlinarith
  have hr3 : infoReachProb g229Form g229_finite g229_h0 g229Pay (g229Pure x) g229I3 ≠ 0 := by
    rw [g229_reach3]
    have := mul_nonneg ((hB 0 g229I1).1 1) ((hB 1 g229I2).1 2)
    nlinarith
  constructor
  · rintro ⟨-, hSR, hc⟩
    have hb1 := bayesBeliefs_of_consistent g229Form g229_finite g229_h0 g229Pay hc g229I1 hr1
      (g229_mem_I1.mpr (Or.inl rfl))
    have hb3 := bayesBeliefs_of_consistent g229Form g229_finite g229_h0 g229Pay hc g229I3 hr3
      (g229_mem_I3.mpr (Or.inr rfl))
    have hb2 := fun hr2 => bayesBeliefs_of_consistent g229Form g229_finite g229_h0 g229Pay hc
      g229I2 hr2 (g229_mem_I2.mpr (Or.inl rfl))
    rw [bayesBeliefs_eq_div, (g229_bo _).1, g229_reach1] at hb1
    rw [bayesBeliefs_eq_div, (g229_bo _).2.1, g229_reach3] at hb3
    simp only [bayesBeliefs_eq_div, (g229_bo _).2.2.1, g229_reach2] at hb2
    have d10 := hSR 0 g229I1 _ (g229Dev_isBehavioral (j := 0) (a := 0) (Or.inr (by decide)))
    have d11 := hSR 0 g229I1 _ (g229Dev_isBehavioral (j := 0) (a := 1) (Or.inr (by decide)))
    have d20 := hSR 1 g229I2 _ (g229Dev_isBehavioral (j := 1) (a := 0) (Or.inl rfl))
    have d21 := hSR 1 g229I2 _ (g229Dev_isBehavioral (j := 1) (a := 1) (Or.inl rfl))
    have d22 := hSR 1 g229I2 _ (g229Dev_isBehavioral (j := 1) (a := 2) (Or.inl rfl))
    have d30 := hSR 2 g229I3 _ (g229Dev_isBehavioral (j := 2) (a := 0) (Or.inr (by decide)))
    have d31 := hSR 2 g229I3 _ (g229Dev_isBehavioral (j := 2) (a := 1) (Or.inr (by decide)))
    rw [g229_cond1, g229_cond1] at d10 d11
    rw [g229_cond2, g229_cond2] at d20 d21 d22
    rw [g229_cond3, g229_cond3] at d30 d31
    simp only [g229Ka, g229Kb, update_self, g229_u01, g229_u02, g229_u10, g229_u12, g229_u20,
      g229_u21] at d10 d11 d20 d21 d22 d30 d31
    rcases g229_fin3_ne_two hx0 with h0 | h0 <;>
      rcases g229_fin3_cases (x 1) with h1 | h1 | h1 <;>
      rcases g229_fin3_ne_two hx2 with h2 | h2
    all_goals simp only [g229Pure, g229Dev, g229W, h0, h1, h2, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_one, mul_zero, one_mul, zero_mul, add_zero,
      zero_add] at d10 d11 d20 d21 d22 d30 d31 hb1 hb2 hb3
    all_goals norm_num at d10 d11 d20 d21 d22 d30 d31 hb1 hb2 hb3
    all_goals first | (exfalso; linarith) | skip
    all_goals refine ⟨?_, by linarith, by linarith, by linarith⟩
    all_goals rw [show x = ![x 0, x 1, x 2] from funext fun k => by fin_cases k <;> rfl, h0,
      h1, h2]
    all_goals decide
  · rintro ⟨hx, m1, m2, m3⟩
    have n1 : μ 0 g229I1 [1, 1, 2] = 0 := by linarith
    have n3 : μ 2 g229I3 [0, 1, 2] = 0 := by linarith
    have n2 : μ 1 g229I2 [1, 1] = 1 / 2 := by linarith
    have hx02 : x 0 = x 2 := by rcases hx with rfl | rfl | rfl <;> rfl
    have hz : g229Pure x 2 g229I3 1 * g229Pure x 1 g229I2 2 = 0 := by
      rcases hx with rfl | rfl | rfl <;> simp [g229Pure, g229Dev]
    have hz' : g229Pure x 0 g229I1 1 * g229Pure x 1 g229I2 2 = 0 := by
      rcases hx with rfl | rfl | rfl <;> simp [g229Pure, g229Dev]
    refine ⟨⟨hB, hμ⟩, ?_, g229_consistent hx0 hx02 hμ m2 (fun h hh => ?_) (fun h hh => ?_)⟩
    · intro i S β' hβ'
      have hn := (hβ' S).1
      obtain rfl | rfl | rfl := g229_fin3_cases i
      · obtain rfl := g229_infoSet0 S
        obtain ⟨e2, es⟩ := g229_beh_two (by decide) hβ' g229I1
        rw [g229_cond1, g229_cond1, m1, n1]
        simp only [g229Ka, update_self, g229_u01, g229_u02]
        rcases hx with rfl | rfl | rfl
        all_goals simp [g229Pure, g229Dev, g229W]
        all_goals nlinarith [hn 0, hn 1]
      · obtain rfl := g229_infoSet1 S
        have es := g229_beh_three hβ' g229I2
        rw [g229_cond2, g229_cond2, m2, n2]
        simp only [g229Ka, g229Kb, update_self, g229_u10, g229_u12]
        rcases hx with rfl | rfl | rfl
        all_goals simp [g229Pure, g229Dev, g229W]
        all_goals nlinarith [hn 0, hn 1, hn 2]
      · obtain rfl := g229_infoSet2 S
        obtain ⟨e2, es⟩ := g229_beh_two (by decide) hβ' g229I3
        rw [g229_cond3, g229_cond3, m3, n3]
        simp only [g229Kb, update_self, g229_u20, g229_u21]
        rcases hx with rfl | rfl | rfl
        all_goals simp [g229Pure, g229Dev, g229W]
        all_goals nlinarith [hn 0, hn 1]
    · rcases g229_mem_I1.mp hh with rfl | rfl
      · rw [bayesBeliefs_eq_div, (g229_bo _).1, g229_reach1, m1, mul_assoc, hz]
        norm_num
      · rw [bayesBeliefs_eq_div, (g229_bo _).2.2.2.2.2, g229_reach1, n1, mul_assoc, hz]
        norm_num
    · rcases g229_mem_I3.mp hh with rfl | rfl
      · rw [bayesBeliefs_eq_div, (g229_bo _).2.2.2.2.1, g229_reach3, n3, mul_assoc, hz']
        norm_num
      · rw [bayesBeliefs_eq_div, (g229_bo _).2.1, g229_reach3, m3, mul_assoc, hz']
        norm_num

/-- The beliefs of the pure sequential equilibria: `μ₁(a) = 1`, `μ₂(a, c) = μ₂(b, e) = 1/2`,
`μ₃(b) = 1`. -/
noncomputable def g229Bel : (j : Fin 3) → g229Form.InfoSet j → List (Fin 3) → ℝ :=
  fun j _ h => if j = 1 then 1 / 2 else if j = 0 then (if h = [0] then 1 else 0)
    else (if h = [1] then 1 else 0)

theorem g229Bel_isBeliefs : IsBeliefs g229Form g229_finite g229Bel := by
  intro j S
  refine ⟨fun h _ => by unfold g229Bel; split_ifs <;> norm_num, ?_⟩
  obtain rfl | rfl | rfl := g229_fin3_cases j
  · obtain rfl := g229_infoSet0 S
    rw [g229_infoFinset1, Finset.sum_pair (by decide)]
    simp [g229Bel]
  · obtain rfl := g229_infoSet1 S
    rw [g229_infoFinset2, Finset.sum_pair (by decide)]
    norm_num [g229Bel]
  · obtain rfl := g229_infoSet2 S
    rw [g229_infoFinset3, Finset.sum_pair (by decide)]
    simp [g229Bel]

/-- **Exercise 229.1 (a)** (O&R, p. 229). The game of Figure 229.1 has exactly three sequential
equilibria in pure strategies, `(s, d, s)`, `(c, ℓ, e)` and `(c, r, e)`; in the first, players
1 and 3 both choose `s`. -/
theorem exercise_229_1_a_three :
    {x : Fin 3 → Fin 3 | x 0 ≠ 2 ∧ x 2 ≠ 2 ∧
        ∃ μ, IsSeqEquilibrium g229Form g229_finite g229_h0 g229Pay (g229Pure x) μ} =
      {![0, 2, 0], ![1, 0, 1], ![1, 1, 1]} ∧
    (![0, 2, 0] : Fin 3 → Fin 3) 0 = 0 ∧ (![0, 2, 0] : Fin 3 → Fin 3) 2 = 0 := by
  refine ⟨Set.ext fun x => ⟨?_, ?_⟩, rfl, rfl⟩
  · rintro ⟨hx0, hx2, μ, hse⟩
    obtain ⟨h, -⟩ := (exercise_229_1_a hx0 hx2 hse.1.2).mp hse
    rcases h with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · intro hx
    have hx' : x = ![0, 2, 0] ∨ x = ![1, 0, 1] ∨ x = ![1, 1, 1] := by
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hx0 : x 0 ≠ 2 := by rcases hx' with rfl | rfl | rfl <;> decide
    have hx2 : x 2 ≠ 2 := by rcases hx' with rfl | rfl | rfl <;> decide
    exact ⟨hx0, hx2, g229Bel, (exercise_229_1_a hx0 hx2 g229Bel_isBeliefs).mpr
      ⟨hx', by simp [g229Bel], by norm_num [g229Bel], by simp [g229Bel]⟩⟩

end OR.SequentialEquilibrium
