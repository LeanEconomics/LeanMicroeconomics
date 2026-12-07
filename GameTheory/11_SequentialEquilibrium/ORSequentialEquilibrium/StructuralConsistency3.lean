/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORSequentialEquilibrium.StructuralConsistency

/-!
# Example 229.2 and Example 230.1 (O&R §12.2, pp. 229-231)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.2, pp. 229-231.

* **Example 229.2** (Figure 230.1, `g230Form`): `example_229_2_seqRational` (the assessment
  `β = (R, S, R)`, `μ(I₂)(R) = 1`, `μ(I₃)(L, C) = 1` is sequentially rational),
  `example_229_2_structurallyConsistent` (its belief system is structurally consistent: player 3's
  belief is supported by the profile in which player 1 chooses `L` and player 2 chooses `C`),
  `g230_consistent_beliefs` (every consistent assessment has `μ(I₂)(R) = μ(I₃)(R, C) = β₁(R)`),
  `example_229_2_not_consistent` (so the assessment is not consistent, and not a sequential
  equilibrium), `example_229_2_unique` (the only sequential equilibrium is `(R, C, L)` with
  `μ(I₂)(R) = 1`, `μ(I₃)(R, C) = 1`), `claim_12_2_t` (a profile that justifies player 3's belief
  has player 1 choosing `L`).
* **Example 230.1** (Kohlberg and Reny, `krForm`): `example_230_1_identity` (for every profile
  the three Bayes beliefs satisfy `x₁ x₂ x₃ = (1 - x₁)(1 - x₂)(1 - x₃)`: the product of the three
  likelihood ratios is `1`), `example_230_1` (the beliefs `2/3` are structurally consistent but
  no assessment with them is consistent, whatever `β` and the payoffs), `claim_12_2_r` (different
  profiles must justify the beliefs at different information sets: no single profile reaching
  them gives all three beliefs `2/3`).

## Departures

* Example 230.1 does not specify player 3's actions or the payoffs: player 3 chooses from
  `{L, M, R}` and the payoffs `u` are arbitrary (the results hold for every `u`). The book's
  argument (the three likelihood ratios tend to `2`, their product is `1`) is formalised as the
  polynomial identity `μ₁ μ₂ μ₃ = (1 - μ₁)(1 - μ₂)(1 - μ₃)` for Bayes beliefs, passed to the limit.
* `claim_12_2_t` ("structural consistency allows player 3 to revise her belief about player 1")
  is verbal; `claim_12_2_t` proves its precise content.
-/

namespace OR.SequentialEquilibrium

open OR.ImperfectInformation OR.PerfectInformation Function Filter Topology

/-! ### Figure 230.1

Player 1 (`0`) chooses `L = 0` or `R = 1`; player 2 (`1`), not observing her choice, chooses
`S = 0` (ending the game) or `C = 1`; after `C` player 3 (`2`), at `I₃ = {(L, C), (R, C)}`,
chooses `L = 0` or `R = 1`. -/

/-- The histories of Figure 230.1. -/
def g230Hist : List (List (Fin 2)) :=
  [[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [0, 1, 0], [0, 1, 1], [1, 1, 0], [1, 1, 1]]

/-- Player 1 moves at the start, player 2 after `L` and `R`, player 3 after `(L, C)` and
`(R, C)`. -/
def g230Player : List (Fin 2) → Fin 3
  | [0] => 1
  | [1] => 1
  | [0, 1] => 2
  | [1, 1] => 2
  | _ => 0

/-- The histories and player function of Figure 230.1 (no chance moves). -/
noncomputable abbrev g230Base : ChanceGameForm (Fin 3) (Fin 2) :=
  ofListNoChance g230Hist (by decide) (by decide) g230Player

/-- The information sets: `{∅}`, `I₂ = {L, R}` and `I₃ = {(L, C), (R, C)}`. -/
def g230Info : List (Fin 2) → List (List (Fin 2))
  | [] => [[]]
  | [0] => [[0], [1]]
  | [1] => [[0], [1]]
  | [0, 1] => [[0, 1], [1, 1]]
  | [1, 1] => [[0, 1], [1, 1]]
  | _ => []

/-- **Figure 230.1** (O&R, p. 230): the game of Example 229.2. -/
noncomputable abbrev g230Form : ImperfectGameForm (Fin 3) (Fin 2) :=
  ofLists g230Base g230Hist (fun h => some (g230Player h)) (fun _ => Iff.rfl)
    (fun _ => rfl) g230Info (by decide)

/-- The payoffs of Figure 230.1: `(L, S)` `(0, 0, 0)`, `(R, S)` `(1, 1, 2)`, `(L, C, L)`
`(0, 0, 0)`, `(L, C, R)` `(0, 0, 1)`, `(R, C, L)` `(1, 2, 1)`, `(R, C, R)` `(1, 0, 0)`. -/
def g230W : List (Fin 2) → Fin 3 → ℝ
  | [1, 0] => ![1, 1, 2]
  | [0, 1, 1] => ![0, 0, 1]
  | [1, 1, 0] => ![1, 2, 1]
  | [1, 1, 1] => ![1, 0, 0]
  | _ => fun _ => 0

/-- The payoff functions of Figure 230.1. -/
def g230Pay : Fin 3 → g230Form.base.form.Terminal → ℝ :=
  fun i z => Sum.elim (fun l => g230W l i) (fun _ => 0) z.1

theorem g230_mem_H {h : List (Fin 2)} : h ∈ g230Form.base.form.H ↔ h ∈ g230Hist :=
  ExtensiveGameForm.mem_ofList (hL := by decide)

theorem g230_finite : g230Form.base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite g230Hist (by decide) (by decide) _)

theorem g230_movesAt_iff {i : Fin 3} {h : List (Fin 2)} :
    MovesAt g230Form.base i h ↔
      (h = [] ∧ i = 0) ∨ ((h = [0] ∨ h = [1]) ∧ i = 1) ∨ ((h = [0, 1] ∨ h = [1, 1]) ∧ i = 2) := by
  rw [movesAt_iff_list (L := g230Hist) (P := fun h => some (g230Player h))
    (fun _ => Iff.rfl) (fun _ => rfl)]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, ha, hp⟩
    revert h
    revert i
    decide
  · rintro (⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩) <;> decide

theorem g230_hm0 : MovesAt g230Form.base 0 [] := g230_movesAt_iff.mpr (Or.inl ⟨rfl, rfl⟩)

theorem g230_hmL : MovesAt g230Form.base 1 [0] :=
  g230_movesAt_iff.mpr (Or.inr (Or.inl ⟨Or.inl rfl, rfl⟩))

theorem g230_hmR : MovesAt g230Form.base 1 [1] :=
  g230_movesAt_iff.mpr (Or.inr (Or.inl ⟨Or.inr rfl, rfl⟩))

theorem g230_hmLC : MovesAt g230Form.base 2 [0, 1] :=
  g230_movesAt_iff.mpr (Or.inr (Or.inr ⟨Or.inl rfl, rfl⟩))

theorem g230_hmRC : MovesAt g230Form.base 2 [1, 1] :=
  g230_movesAt_iff.mpr (Or.inr (Or.inr ⟨Or.inr rfl, rfl⟩))

theorem g230_h0 : g230Form.base.form.IsNonterminal [] := g230_hm0.1

/-- Player 1's information set `{∅}`. -/
noncomputable abbrev g230S0 : g230Form.InfoSet 0 := g230Form.infoOf g230_hm0

/-- Player 2's information set `I₂ = {L, R}`. -/
noncomputable abbrev g230S1 : g230Form.InfoSet 1 := g230Form.infoOf g230_hmL

/-- Player 3's information set `I₃ = {(L, C), (R, C)}`. -/
noncomputable abbrev g230S2 : g230Form.InfoSet 2 := g230Form.infoOf g230_hmLC

theorem g230_infoOfR : g230Form.infoOf g230_hmR = g230S1 := Subtype.ext rfl

theorem g230_infoOfRC : g230Form.infoOf g230_hmRC = g230S2 := Subtype.ext rfl

theorem g230_infoSet0 (S : g230Form.InfoSet 0) : S = g230S0 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases g230_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨-, h1⟩ | ⟨-, h1⟩
  · rfl
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)

theorem g230_infoSet1 (S : g230Form.InfoSet 1) : S = g230S1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases g230_movesAt_iff.mp hm with ⟨-, h1⟩ | ⟨rfl | rfl, -⟩ | ⟨-, h1⟩
  · exact absurd h1 (by decide)
  · rfl
  · exact Subtype.ext rfl
  · exact absurd h1 (by decide)

theorem g230_infoSet2 (S : g230Form.InfoSet 2) : S = g230S2 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases g230_movesAt_iff.mp hm with ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨rfl | rfl, -⟩
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)
  · rfl
  · exact Subtype.ext rfl

theorem g230_S0_eq : g230S0.1 = {[]} := by
  ext h
  change h ∈ g230Info [] ↔ _
  simp [g230Info]

theorem g230_mem_S1 {h : List (Fin 2)} : h ∈ g230S1.1 ↔ h = [0] ∨ h = [1] := by
  change h ∈ g230Info [0] ↔ _
  simp [g230Info]

theorem g230_mem_S2 {h : List (Fin 2)} : h ∈ g230S2.1 ↔ h = [0, 1] ∨ h = [1, 1] := by
  change h ∈ g230Info [0, 1] ↔ _
  simp [g230Info]

theorem g230_infoFinset0 : infoFinset g230Form g230_finite g230S0.1 = {[]} := by
  ext h
  rw [mem_infoFinset, g230_S0_eq]
  simp

theorem g230_infoFinset1 : infoFinset g230Form g230_finite g230S1.1 = {[0], [1]} := by
  ext h
  rw [mem_infoFinset, g230_mem_S1]
  simp

theorem g230_infoFinset2 : infoFinset g230Form g230_finite g230S2.1 = {[0, 1], [1, 1]} := by
  ext h
  rw [mem_infoFinset, g230_mem_S2]
  simp

theorem g230_terminal_iff {z : List (Fin 2)} :
    g230Form.base.form.IsFiniteTerminal z ↔
      z = [0, 0] ∨ z = [1, 0] ∨ z = [0, 1, 0] ∨ z = [0, 1, 1] ∨ z = [1, 1, 0] ∨
        z = [1, 1, 1] := by
  unfold ExtensiveGameForm.IsFiniteTerminal
  simp only [g230_mem_H]
  constructor
  · rintro ⟨hz, ht⟩
    have key : ∀ z ∈ g230Hist, (∀ a : Fin 2, z ++ [a] ∉ g230Hist) →
        z = [0, 0] ∨ z = [1, 0] ∨ z = [0, 1, 0] ∨ z = [0, 1, 1] ∨ z = [1, 1, 0] ∨
          z = [1, 1, 1] := by decide
    exact key z hz ht
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

theorem g230_termSet : g230Form.termSet g230_finite =
    {[0, 0], [1, 0], [0, 1, 0], [0, 1, 1], [1, 1, 0], [1, 1, 1]} := by
  ext z
  rw [ImperfectGameForm.mem_termSet, g230_terminal_iff]
  simp

theorem g230_actionsAt {j : Fin 3} (S : g230Form.InfoSet j) (a : Fin 2) :
    a ∈ g230Form.actionsAt S.1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rw [g230Form.actionsAt_info hm, ExtensiveGameForm.mem_actionSet, g230_mem_H]
  rcases g230_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨rfl | rfl, -⟩ | ⟨rfl | rfl, -⟩ <;>
    · revert a
      decide

theorem g230_lifts (i : Fin 3) {z : List (Fin 2)} (hz : z ∈ g230Form.termSet g230_finite) :
    g230Form.base.liftPayoff (g230Pay i) z = g230W z i := by
  have hz' := (g230Form.mem_termSet g230_finite).mp hz
  simp only [ChanceGameForm.liftPayoff, hz', ↓reduceDIte, g230Pay, Sum.elim_inl]

theorem g230_beh_sum {j : Fin 3} {β : g230Form.InfoSet j → Fin 2 → ℝ}
    (hβ : g230Form.IsBehavioral j β) (S : g230Form.InfoSet j) : β S 0 + β S 1 = 1 := by
  have h := (hβ S).2.2
  rwa [Fin.sum_univ_two] at h

/-- The outcome of a behavioral profile in Figure 230.1. -/
theorem g230_bo (β : (j : Fin 3) → g230Form.InfoSet j → Fin 2 → ℝ) :
    (∀ a, g230Form.behavOutcome g230_finite g230_h0 g230Pay β [a] = β 0 g230S0 a) ∧
    (∀ a b, g230Form.behavOutcome g230_finite g230_h0 g230Pay β [a, b] =
      β 0 g230S0 a * β 1 g230S1 b) ∧
    (∀ a c, g230Form.behavOutcome g230_finite g230_h0 g230Pay β [a, 1, c] =
      β 0 g230S0 a * β 1 g230S1 1 * β 2 g230S2 c) := by
  have e1 : ∀ a, g230Form.behavOutcome g230_finite g230_h0 g230Pay β [a] =
      β 0 g230S0 a := fun a => by
    have e := g230Form.behavOutcome_append_movesAt g230_finite g230_h0 g230Pay β g230_hm0 a
    simpa only [List.nil_append, ImperfectGameForm.behavOutcome_nil, one_mul,
      ImperfectGameForm.behavAt] using e
  have e2 : ∀ a b, g230Form.behavOutcome g230_finite g230_h0 g230Pay β [a, b] =
      β 0 g230S0 a * β 1 g230S1 b := fun a b => by
    obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    · have e := g230Form.behavOutcome_append_movesAt g230_finite g230_h0 g230Pay β g230_hmL b
      simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at e
      rw [e, e1]
    · have e := g230Form.behavOutcome_append_movesAt g230_finite g230_h0 g230Pay β g230_hmR b
      simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt,
        g230_infoOfR] at e
      rw [e, e1]
  refine ⟨e1, e2, fun a c => ?_⟩
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  · have e := g230Form.behavOutcome_append_movesAt g230_finite g230_h0 g230Pay β g230_hmLC c
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at e
    rw [e, e2]
  · have e := g230Form.behavOutcome_append_movesAt g230_finite g230_h0 g230Pay β g230_hmRC c
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt,
      g230_infoOfRC] at e
    rw [e, e2]

/-- Player `i`'s payoff after `(a, C)` (player 3's choice). -/
noncomputable def g230X (β : (j : Fin 3) → g230Form.InfoSet j → Fin 2 → ℝ) (a : Fin 2)
    (i : Fin 3) : ℝ :=
  β 2 g230S2 0 * g230W [a, 1, 0] i + β 2 g230S2 1 * g230W [a, 1, 1] i

theorem g230_behavPayoff (β : (j : Fin 3) → g230Form.InfoSet j → Fin 2 → ℝ) (i : Fin 3) :
    g230Form.behavPayoff g230_finite g230_h0 g230Pay β i =
      β 0 g230S0 0 * (β 1 g230S1 0 * g230W [0, 0] i + β 1 g230S1 1 * g230X β 0 i) +
        β 0 g230S0 1 * (β 1 g230S1 0 * g230W [1, 0] i + β 1 g230S1 1 * g230X β 1 i) := by
  obtain ⟨-, b2, b3⟩ := g230_bo β
  unfold ImperfectGameForm.behavPayoff
  rw [Finset.sum_congr rfl fun z hz => by rw [g230_lifts i hz], g230_termSet]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [b2, b3, g230X]
  ring

/-- The expected payoff conditional on player 2's information set `I₂ = {L, R}`. -/
theorem g230_cond1 (β : (j : Fin 3) → g230Form.InfoSet j → Fin 2 → ℝ)
    (μ : (j : Fin 3) → g230Form.InfoSet j → List (Fin 2) → ℝ) (i : Fin 3) :
    condExpPayoff g230Form g230_finite g230_h0 g230Pay β μ g230S1 i =
      μ 1 g230S1 [0] * (β 1 g230S1 0 * g230W [0, 0] i + β 1 g230S1 1 * g230X β 0 i) +
        μ 1 g230S1 [1] * (β 1 g230S1 0 * g230W [1, 0] i + β 1 g230S1 1 * g230X β 1 i) := by
  have p1 : ∀ a b, pathProb g230Form g230_finite g230_h0 g230Pay β [a] [a, b] =
      β 1 g230S1 b := fun a b => by
    obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    · have e := pathProb_append_movesAt g230Form g230_finite g230_h0 g230Pay β
        (List.prefix_refl [0]) g230_hmL b
      simpa only [List.cons_append, List.nil_append, pathProb_self, one_mul,
        ImperfectGameForm.behavAt] using e
    · have e := pathProb_append_movesAt g230Form g230_finite g230_h0 g230Pay β
        (List.prefix_refl [1]) g230_hmR b
      simpa only [List.cons_append, List.nil_append, pathProb_self, one_mul,
        ImperfectGameForm.behavAt, g230_infoOfR] using e
  have p2 : ∀ a c, pathProb g230Form g230_finite g230_h0 g230Pay β [a] [a, 1, c] =
      β 1 g230S1 1 * β 2 g230S2 c := fun a c => by
    obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    · have e := pathProb_append_movesAt g230Form g230_finite g230_h0 g230Pay β
        (h := [0]) (by decide) g230_hmLC c
      simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at e
      rw [e, p1]
    · have e := pathProb_append_movesAt g230Form g230_finite g230_h0 g230Pay β
        (h := [1]) (by decide) g230_hmRC c
      simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt,
        g230_infoOfRC] at e
      rw [e, p1]
  have hc : ∀ z, condOutcome g230Form g230_finite g230_h0 g230Pay β μ g230S1 z =
      (if [0] <+: z then μ 1 g230S1 [0] *
          pathProb g230Form g230_finite g230_h0 g230Pay β [0] z else 0) +
        (if [1] <+: z then μ 1 g230S1 [1] *
          pathProb g230Form g230_finite g230_h0 g230Pay β [1] z else 0) := by
    intro z
    unfold condOutcome
    rw [g230_infoFinset1, Finset.sum_pair (by decide)]
  unfold condExpPayoff
  rw [Finset.sum_congr rfl fun z hz => by rw [g230_lifts i hz], g230_termSet]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [hc]
  simp only [List.cons_prefix_cons, List.nil_prefix, and_true, Fin.isValue, Fin.reduceEq,
    ↓reduceIte, zero_add, add_zero, p1, p2, g230X]
  ring

/-- The expected payoff conditional on player 3's information set `I₃ = {(L, C), (R, C)}`. -/
theorem g230_cond2 (β : (j : Fin 3) → g230Form.InfoSet j → Fin 2 → ℝ)
    (μ : (j : Fin 3) → g230Form.InfoSet j → List (Fin 2) → ℝ) (i : Fin 3) :
    condExpPayoff g230Form g230_finite g230_h0 g230Pay β μ g230S2 i =
      μ 2 g230S2 [0, 1] * g230X β 0 i + μ 2 g230S2 [1, 1] * g230X β 1 i := by
  have q1 : ∀ c, pathProb g230Form g230_finite g230_h0 g230Pay β [0, 1] [0, 1, c] =
      β 2 g230S2 c := fun c => by
    have e := pathProb_append_movesAt g230Form g230_finite g230_h0 g230Pay β
      (List.prefix_refl [0, 1]) g230_hmLC c
    simpa only [List.cons_append, List.nil_append, pathProb_self, one_mul,
      ImperfectGameForm.behavAt] using e
  have q2 : ∀ c, pathProb g230Form g230_finite g230_h0 g230Pay β [1, 1] [1, 1, c] =
      β 2 g230S2 c := fun c => by
    have e := pathProb_append_movesAt g230Form g230_finite g230_h0 g230Pay β
      (List.prefix_refl [1, 1]) g230_hmRC c
    simpa only [List.cons_append, List.nil_append, pathProb_self, one_mul,
      ImperfectGameForm.behavAt, g230_infoOfRC] using e
  have hc : ∀ z, condOutcome g230Form g230_finite g230_h0 g230Pay β μ g230S2 z =
      (if [0, 1] <+: z then μ 2 g230S2 [0, 1] *
          pathProb g230Form g230_finite g230_h0 g230Pay β [0, 1] z else 0) +
        (if [1, 1] <+: z then μ 2 g230S2 [1, 1] *
          pathProb g230Form g230_finite g230_h0 g230Pay β [1, 1] z else 0) := by
    intro z
    unfold condOutcome
    rw [g230_infoFinset2, Finset.sum_pair (by decide)]
  unfold condExpPayoff
  rw [Finset.sum_congr rfl fun z hz => by rw [g230_lifts i hz], g230_termSet]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [hc]
  simp only [List.cons_prefix_cons, List.nil_prefix, and_true, Fin.isValue, Fin.reduceEq,
    and_false, ↓reduceIte, List.prefix_nil, zero_add, add_zero, q1, q2, zero_mul, g230X]
  ring

theorem g230_reach1 (β : (j : Fin 3) → g230Form.InfoSet j → Fin 2 → ℝ) :
    infoReachProb g230Form g230_finite g230_h0 g230Pay β g230S1 =
      β 0 g230S0 0 + β 0 g230S0 1 := by
  unfold infoReachProb
  rw [g230_infoFinset1, Finset.sum_pair (by decide), (g230_bo β).1, (g230_bo β).1]

theorem g230_reach2 (β : (j : Fin 3) → g230Form.InfoSet j → Fin 2 → ℝ) :
    infoReachProb g230Form g230_finite g230_h0 g230Pay β g230S2 =
      β 0 g230S0 0 * β 1 g230S1 1 + β 0 g230S0 1 * β 1 g230S1 1 := by
  unfold infoReachProb
  rw [g230_infoFinset2, Finset.sum_pair (by decide), (g230_bo β).2.1, (g230_bo β).2.1]

theorem g230_u01 (β : (j : Fin 3) → g230Form.InfoSet j → Fin 2 → ℝ)
    (β' : g230Form.InfoSet 0 → Fin 2 → ℝ) : update β 0 β' 1 = β 1 :=
  update_of_ne (by decide) _ _

theorem g230_u02 (β : (j : Fin 3) → g230Form.InfoSet j → Fin 2 → ℝ)
    (β' : g230Form.InfoSet 0 → Fin 2 → ℝ) : update β 0 β' 2 = β 2 :=
  update_of_ne (by decide) _ _

theorem g230_u12 (β : (j : Fin 3) → g230Form.InfoSet j → Fin 2 → ℝ)
    (β' : g230Form.InfoSet 1 → Fin 2 → ℝ) : update β 1 β' 2 = β 2 :=
  update_of_ne (by decide) _ _

/-- The pure behavioral strategy taking the action `a`. -/
def g230Pure {j : Fin 3} (a : Fin 2) : g230Form.InfoSet j → Fin 2 → ℝ :=
  fun _ b => if b = a then 1 else 0

theorem g230Pure_isBehavioral {j : Fin 3} (a : Fin 2) :
    g230Form.IsBehavioral j (g230Pure a) := by
  intro S
  refine ⟨fun b => ?_, fun b hb => absurd (g230_actionsAt S b) hb, ?_⟩
  · unfold g230Pure
    split_ifs <;> norm_num
  · simp [g230Pure]

/-- The pure profile in which player `j` takes the action `x j`. -/
def g230Prof (x : Fin 3 → Fin 2) : (j : Fin 3) → g230Form.InfoSet j → Fin 2 → ℝ :=
  fun j => g230Pure (x j)

/-- The belief system of Example 229.2: `μ(I₂)(R) = 1`, `μ(I₃)(L, C) = 1`. -/
noncomputable def g230BelA : (j : Fin 3) → g230Form.InfoSet j → List (Fin 2) → ℝ :=
  fun j _ h => if j = 0 then 1 else if j = 1 then (if h = [1] then 1 else 0)
    else (if h = [0, 1] then 1 else 0)

/-- **Example 229.2** (O&R, pp. 229-230). The assessment `β = (R, S, R)`, `μ(I₂)(R) = 1`,
`μ(I₃)(L, C) = 1` is sequentially rational. -/
theorem example_229_2_seqRational :
    IsSeqRational g230Form g230_finite g230_h0 g230Pay (g230Prof ![1, 0, 1]) g230BelA := by
  intro i S β' hβ'
  have hs := g230_beh_sum hβ' S
  have hn := (hβ' S).1
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  · obtain rfl := g230_infoSet0 S
    rw [condExpPayoff_root g230Form g230_finite g230_h0 _ _ _ g230S0 g230_S0_eq,
      condExpPayoff_root g230Form g230_finite g230_h0 _ _ _ g230S0 g230_S0_eq,
      g230_behavPayoff, g230_behavPayoff]
    simp only [g230X, update_self, g230_u01, g230_u02]
    simp [g230Prof, g230Pure, g230BelA, g230W]
    linarith [hn 0]
  · obtain rfl := g230_infoSet1 S
    rw [g230_cond1, g230_cond1]
    simp only [g230X, update_self, g230_u12]
    simp [g230Prof, g230Pure, g230BelA, g230W]
    linarith [hn 1]
  · obtain rfl := g230_infoSet2 S
    rw [g230_cond2, g230_cond2]
    simp only [g230X, update_self]
    simp [g230Prof, g230Pure, g230BelA, g230W]
    linarith [hn 0]

theorem g230Prof_isBehavioral (x : Fin 3 → Fin 2) (j : Fin 3) :
    g230Form.IsBehavioral j (g230Prof x j) :=
  g230Pure_isBehavioral (x j)

/-- **Example 229.2** (O&R, p. 230). The belief system `μ(I₂)(R) = 1`, `μ(I₃)(L, C) = 1` is
structurally consistent: `(R, S, R)` reaches `I₂` and gives `μ(I₂)` by Bayes' rule; the profile
`(L, C, L)`, in which player 1 chooses `L` and player 2 chooses `C`, reaches `I₃` and gives
`μ(I₃)`. -/
theorem example_229_2_structurallyConsistent :
    IsStructurallyConsistent g230Form g230_finite g230_h0 g230Pay g230BelA := by
  intro j S
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  · obtain rfl := g230_infoSet0 S
    refine ⟨g230Prof ![1, 0, 1], g230Prof_isBehavioral _, ?_, fun h hh => ?_⟩
    · unfold infoReachProb
      rw [g230_infoFinset0, Finset.sum_singleton, ImperfectGameForm.behavOutcome_nil]
      norm_num
    · rw [g230_S0_eq, Set.mem_singleton_iff] at hh
      subst hh
      rw [bayesBeliefs_root g230Form g230_finite g230_h0 _ _ g230S0 g230_S0_eq]
      simp [g230BelA]
  · obtain rfl := g230_infoSet1 S
    refine ⟨g230Prof ![1, 0, 1], g230Prof_isBehavioral _, ?_, fun h hh => ?_⟩
    · rw [g230_reach1]
      simp [g230Prof, g230Pure]
    · rw [bayesBeliefs_eq_div, g230_reach1]
      rcases g230_mem_S1.mp hh with rfl | rfl
      · rw [(g230_bo _).1]
        simp [g230Prof, g230Pure, g230BelA]
      · rw [(g230_bo _).1]
        simp [g230Prof, g230Pure, g230BelA]
  · obtain rfl := g230_infoSet2 S
    refine ⟨g230Prof ![0, 1, 0], g230Prof_isBehavioral _, ?_, fun h hh => ?_⟩
    · rw [g230_reach2]
      simp [g230Prof, g230Pure]
    · rw [bayesBeliefs_eq_div, g230_reach2]
      rcases g230_mem_S2.mp hh with rfl | rfl
      · rw [(g230_bo _).2.1]
        simp [g230Prof, g230Pure, g230BelA]
      · rw [(g230_bo _).2.1]
        simp [g230Prof, g230Pure, g230BelA]

theorem g230_mem_S1' (a : Fin 2) : [a] ∈ g230S1.1 := by
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  · exact g230_mem_S1.mpr (Or.inl rfl)
  · exact g230_mem_S1.mpr (Or.inr rfl)

theorem g230_mem_S2' (a : Fin 2) : [a, 1] ∈ g230S2.1 := by
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  · exact g230_mem_S2.mpr (Or.inl rfl)
  · exact g230_mem_S2.mpr (Or.inr rfl)

/-- **Example 229.2** (O&R, p. 230), the key step. In every consistent assessment of
Figure 230.1, player 2's belief and player 3's belief both equal player 1's strategy:
`μ(I₂)(a) = μ(I₃)(a, C) = β₁(a)` (for completely mixed `βⁿ` the Bayes belief at `I₃` is
`βⁿ₁(a) βⁿ₂(C) / βⁿ₂(C) = βⁿ₁(a)`). -/
theorem g230_consistent_beliefs {β : (j : Fin 3) → g230Form.InfoSet j → Fin 2 → ℝ}
    {μ : (j : Fin 3) → g230Form.InfoSet j → List (Fin 2) → ℝ}
    (hc : IsConsistentAssessment g230Form g230_finite g230_h0 g230Pay β μ) :
    (∀ a, μ 1 g230S1 [a] = β 0 g230S0 a) ∧ ∀ a, μ 2 g230S2 [a, 1] = β 0 g230S0 a := by
  obtain ⟨βs, hmix, hlim, hbel⟩ := hc
  refine ⟨fun a => ?_, fun a => ?_⟩
  · have e : ∀ n, bayesBeliefs g230Form g230_finite g230_h0 g230Pay (βs n) 1 g230S1 [a] =
        βs n 0 g230S0 a := fun n => by
      rw [bayesBeliefs_eq_div, g230_reach1, (g230_bo _).1, g230_beh_sum ((hmix n).1 0), div_one]
    have h := hbel 1 g230S1 [a] (g230_mem_S1' a)
    simp only [e] at h
    exact tendsto_nhds_unique h (tendsto_coord g230Form hlim 0 g230S0 a)
  · have e : ∀ n, bayesBeliefs g230Form g230_finite g230_h0 g230Pay (βs n) 2 g230S2 [a, 1] =
        βs n 0 g230S0 a := fun n => by
      have hq := (hmix n).2 1 g230S1 1 (g230_actionsAt _ _)
      rw [bayesBeliefs_eq_div, g230_reach2, (g230_bo _).2.1, ← add_mul,
        g230_beh_sum ((hmix n).1 0), one_mul, mul_div_assoc, div_self hq.ne', mul_one]
    have h := hbel 2 g230S2 [a, 1] (g230_mem_S2' a)
    simp only [e] at h
    exact tendsto_nhds_unique h (tendsto_coord g230Form hlim 0 g230S0 a)

/-- **Example 229.2** (O&R, p. 230). The structurally consistent, sequentially rational
assessment `((R, S, R), μ)` with `μ(I₃)(L, C) = 1` is not consistent (consistency forces
`μ(I₃)(R, C) = β₁(R) = 1`), hence not a sequential equilibrium. -/
theorem example_229_2_not_consistent :
    ¬ IsConsistentAssessment g230Form g230_finite g230_h0 g230Pay (g230Prof ![1, 0, 1])
      g230BelA ∧
    ¬ IsSeqEquilibrium g230Form g230_finite g230_h0 g230Pay (g230Prof ![1, 0, 1]) g230BelA := by
  have key : ¬ IsConsistentAssessment g230Form g230_finite g230_h0 g230Pay
      (g230Prof ![1, 0, 1]) g230BelA := fun hc => by
    have h := (g230_consistent_beliefs hc).2 1
    simp [g230BelA, g230Prof, g230Pure] at h
  exact ⟨key, fun h => key h.2.2⟩

/-- The consistency sequence of the sequential equilibrium `(R, C, L)`: `βⁿ₁(R) = βⁿ₂(C) =
βⁿ₃(L) = 1 - εₙ`. -/
noncomputable def g230Seq (n : ℕ) : (j : Fin 3) → g230Form.InfoSet j → Fin 2 → ℝ :=
  fun j _ a => if j = 2 then (if a = 0 then 1 - seqEps n else seqEps n)
    else (if a = 0 then seqEps n else 1 - seqEps n)

/-- **Example 229.2** (O&R, p. 230): the only sequential equilibrium of Figure 230.1 is
`(R, C, L)` with `μ(I₂)(R) = 1` and `μ(I₃)(R, C) = 1`. -/
theorem example_229_2_unique {β : (j : Fin 3) → g230Form.InfoSet j → Fin 2 → ℝ}
    {μ : (j : Fin 3) → g230Form.InfoSet j → List (Fin 2) → ℝ}
    (hA : IsAssessment g230Form g230_finite β μ) :
    IsSeqEquilibrium g230Form g230_finite g230_h0 g230Pay β μ ↔
      β 0 g230S0 1 = 1 ∧ β 1 g230S1 1 = 1 ∧ β 2 g230S2 0 = 1 ∧ μ 1 g230S1 [1] = 1 ∧
        μ 2 g230S2 [1, 1] = 1 := by
  have s0 := g230_beh_sum (hA.1 0) g230S0
  have s1 := g230_beh_sum (hA.1 1) g230S1
  have s2 := g230_beh_sum (hA.1 2) g230S2
  have n0 := (hA.1 0 g230S0).1
  have n1 := (hA.1 1 g230S1).1
  have n2 := (hA.1 2 g230S2).1
  have hroot := hA.2.root g230Form g230_finite g230S0 g230_S0_eq
  constructor
  · rintro ⟨-, hSR, hc⟩
    obtain ⟨m1, m2⟩ := g230_consistent_beliefs hc
    -- player 1 gets `1` from `R` whatever the others do, `0` from `L`
    have d0 := hSR 0 g230S0 _ (g230Pure_isBehavioral 1)
    rw [condExpPayoff_root g230Form g230_finite g230_h0 _ _ _ g230S0 g230_S0_eq,
      condExpPayoff_root g230Form g230_finite g230_h0 _ _ _ g230S0 g230_S0_eq, hroot,
      g230_behavPayoff, g230_behavPayoff] at d0
    simp only [g230X, update_self, g230_u01, g230_u02, g230Pure, g230W] at d0
    norm_num at d0
    rw [s2, mul_one, s1, mul_one] at d0
    have hp : β 0 g230S0 1 = 1 := by linarith [n0 0]
    have hp0 : β 0 g230S0 0 = 0 := by linarith
    -- player 3 then believes `(R, C)` and chooses `L`
    have d2 := hSR 2 g230S2 _ (g230Pure_isBehavioral 0)
    rw [g230_cond2, g230_cond2, m2, m2] at d2
    simp only [g230X, update_self, g230Pure, g230W, hp, hp0] at d2
    norm_num at d2
    have hr : β 2 g230S2 0 = 1 := by linarith [n2 1]
    -- player 2 believes `R` and chooses `C`
    have d1 := hSR 1 g230S1 _ (g230Pure_isBehavioral 1)
    rw [g230_cond1, g230_cond1, m1, m1] at d1
    simp only [g230X, update_self, g230_u12, g230Pure, g230W, hp, hp0, hr] at d1
    norm_num at d1
    refine ⟨hp, by linarith [n1 0], hr, by rw [m1, hp], by rw [m2, hp]⟩
  · rintro ⟨hp, hq, hr, m1, m2⟩
    have hp0 : β 0 g230S0 0 = 0 := by linarith
    have hq0 : β 1 g230S1 0 = 0 := by linarith
    have hr1 : β 2 g230S2 1 = 0 := by linarith
    have m10 : μ 1 g230S1 [0] = 0 := by
      have := (hA.2 1 g230S1).2
      rw [g230_infoFinset1, Finset.sum_pair (by decide), m1] at this
      linarith
    have m20 : μ 2 g230S2 [0, 1] = 0 := by
      have := (hA.2 2 g230S2).2
      rw [g230_infoFinset2, Finset.sum_pair (by decide), m2] at this
      linarith
    refine ⟨hA, fun i S β' hβ' => ?_, g230Seq, fun n => ?_, ?_, fun j S h hh => ?_⟩
    · have hs := g230_beh_sum hβ' S
      have hn := (hβ' S).1
      obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
      · obtain rfl := g230_infoSet0 S
        rw [condExpPayoff_root g230Form g230_finite g230_h0 _ _ _ g230S0 g230_S0_eq,
          condExpPayoff_root g230Form g230_finite g230_h0 _ _ _ g230S0 g230_S0_eq, hroot,
          g230_behavPayoff, g230_behavPayoff]
        simp only [g230X, update_self, g230_u01, g230_u02, g230W, hp, hp0, hq, hq0, hr, hr1]
        norm_num
        linarith [hn 0]
      · obtain rfl := g230_infoSet1 S
        rw [g230_cond1, g230_cond1, m1, m10]
        simp only [g230X, update_self, g230_u12, g230W, hq, hq0, hr, hr1]
        norm_num
        linarith [hn 0]
      · obtain rfl := g230_infoSet2 S
        rw [g230_cond2, g230_cond2, m2, m20]
        simp only [g230X, update_self, g230W, hr, hr1]
        norm_num
        linarith [hn 1]
    · have e0 := seqEps_pos n
      have e1 := seqEps_le_half n
      refine ⟨fun j S => ⟨fun a => ?_, fun a ha => absurd (g230_actionsAt S a) ha, ?_⟩,
        fun j S a _ => ?_⟩
      · simp only [g230Seq]
        split_ifs <;> linarith
      · simp only [g230Seq, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        split_ifs <;> ring
      · simp only [g230Seq]
        split_ifs <;> linarith
    · refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun S => tendsto_pi_nhds.mpr
        fun a => ?_
      obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
      · obtain rfl := g230_infoSet0 S
        obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
        · simpa [g230Seq, hp0] using tendsto_seqEps
        · simpa [g230Seq, hp] using tendsto_seqEps.const_sub 1
      · obtain rfl := g230_infoSet1 S
        obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
        · simpa [g230Seq, hq0] using tendsto_seqEps
        · simpa [g230Seq, hq] using tendsto_seqEps.const_sub 1
      · obtain rfl := g230_infoSet2 S
        obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
        · simpa [g230Seq, hr] using tendsto_seqEps.const_sub 1
        · simpa [g230Seq, hr1] using tendsto_seqEps
    · have e1 : ∀ n a, bayesBeliefs g230Form g230_finite g230_h0 g230Pay (g230Seq n) 1 g230S1
          [a] = g230Seq n 0 g230S0 a := fun n a => by
        rw [bayesBeliefs_eq_div, g230_reach1, (g230_bo _).1]
        simp [g230Seq]
      have e2 : ∀ n a, bayesBeliefs g230Form g230_finite g230_h0 g230Pay (g230Seq n) 2 g230S2
          [a, 1] = g230Seq n 0 g230S0 a := fun n a => by
        have := seqEps_le_half n
        have hq : g230Seq n 1 g230S1 1 ≠ 0 := by
          simp only [g230Seq]
          norm_num
          linarith
        rw [bayesBeliefs_eq_div, g230_reach2, (g230_bo _).2.1, ← add_mul, mul_div_assoc,
          div_mul_cancel_right₀ hq]
        simp [g230Seq]
      obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
      · obtain rfl := g230_infoSet0 S
        rw [g230_S0_eq, Set.mem_singleton_iff] at hh
        subst hh
        simp only [bayesBeliefs_root g230Form g230_finite g230_h0 _ _ g230S0 g230_S0_eq, hroot]
        exact tendsto_const_nhds
      · obtain rfl := g230_infoSet1 S
        rcases g230_mem_S1.mp hh with rfl | rfl
        · simp only [e1, m10]
          simpa [g230Seq] using tendsto_seqEps
        · simp only [e1, m1]
          simpa [g230Seq] using tendsto_seqEps.const_sub 1
      · obtain rfl := g230_infoSet2 S
        rcases g230_mem_S2.mp hh with rfl | rfl
        · simp only [e2, m20]
          simpa [g230Seq] using tendsto_seqEps
        · simp only [e2, m2]
          simpa [g230Seq] using tendsto_seqEps.const_sub 1

/-- **Claim** (O&R, §12.2, p. 230), in the discussion of Example 229.2 (verbal: "structural
consistency allows player 3 to revise her belief about player 1"). Precise content: any
profile that reaches `I₃` and justifies player 3's belief `μ(I₃)(L, C) = 1` by Bayes' rule has
player 1 choosing `L` for sure (a deviation from `β₁ = R`), although reaching `I₃` only requires
player 2 to choose `C`. -/
theorem claim_12_2_t {β : (j : Fin 3) → g230Form.InfoSet j → Fin 2 → ℝ}
    (hβ : ∀ j, g230Form.IsBehavioral j (β j))
    (hpos : 0 < infoReachProb g230Form g230_finite g230_h0 g230Pay β g230S2)
    (hb : bayesBeliefs g230Form g230_finite g230_h0 g230Pay β 2 g230S2 [0, 1] = 1) :
    β 0 g230S0 0 = 1 ∧ 0 < β 1 g230S1 1 := by
  have s0 := g230_beh_sum (hβ 0) g230S0
  rw [g230_reach2, ← add_mul, s0, one_mul] at hpos
  rw [bayesBeliefs_eq_div, g230_reach2, (g230_bo _).2.1, ← add_mul, s0, one_mul,
    mul_div_assoc, div_self hpos.ne', mul_one] at hb
  exact ⟨hb, hpos⟩

/-! ### Example 230.1 (Kohlberg and Reny)

Players 1 (`0`) and 2 (`1`) choose simultaneously from `{L, M, R}` (`0`, `1`, `2`); player 3
(`2`) learns how many chose `R` and how many chose `L` (the unordered pair of actions) and
chooses from `{L, M, R}`. -/

/-- The histories of Example 230.1: all sequences of at most three actions. -/
def krHist : List (List (Fin 3)) :=
  [[], [0], [1], [2], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [2, 0], [2, 1], [2, 2],
    [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 2, 0], [0, 2, 1],
    [0, 2, 2], [1, 0, 0], [1, 0, 1], [1, 0, 2], [1, 1, 0], [1, 1, 1], [1, 1, 2], [1, 2, 0],
    [1, 2, 1], [1, 2, 2], [2, 0, 0], [2, 0, 1], [2, 0, 2], [2, 1, 0], [2, 1, 1], [2, 1, 2],
    [2, 2, 0], [2, 2, 1], [2, 2, 2]]

/-- Player 1 moves first, then player 2, then player 3. -/
def krPlayer : List (Fin 3) → Fin 3
  | [_] => 1
  | [_, _] => 2
  | _ => 0

/-- The histories and player function of Example 230.1 (no chance moves). -/
noncomputable abbrev krBase : ChanceGameForm (Fin 3) (Fin 3) :=
  ofListNoChance krHist (by decide) (by decide) krPlayer

/-- The information sets: `{∅}`, player 2's `{L, M, R}` (the moves are simultaneous), and
player 3's six sets `{(a, b), (b, a)}` (she learns the unordered pair of actions). -/
def krInfo : List (Fin 3) → List (List (Fin 3))
  | [] => [[]]
  | [_] => [[0], [1], [2]]
  | [a, b] => if a = b then [[a, b]] else if a < b then [[a, b], [b, a]] else [[b, a], [a, b]]
  | _ => []

/-- **Example 230.1** (O&R, pp. 230-231): the game form of Kohlberg and Reny. -/
noncomputable abbrev krForm : ImperfectGameForm (Fin 3) (Fin 3) :=
  ofLists krBase krHist (fun h => some (krPlayer h)) (fun _ => Iff.rfl) (fun _ => rfl) krInfo
    (by decide)

theorem kr_mem_H {h : List (Fin 3)} : h ∈ krForm.base.form.H ↔ h ∈ krHist :=
  ExtensiveGameForm.mem_ofList (hL := by decide)

theorem kr_finite : krForm.base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite krHist (by decide) (by decide) _)

theorem kr_movesAt_iff {i : Fin 3} {h : List (Fin 3)} :
    MovesAt krForm.base i h ↔
      (h = [] ∧ i = 0) ∨ (∃ a, h = [a] ∧ i = 1) ∨ (∃ a b, h = [a, b] ∧ i = 2) := by
  rw [movesAt_iff_list (L := krHist) (P := fun h => some (krPlayer h))
    (fun _ => Iff.rfl) (fun _ => rfl)]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, ha, hp⟩
    revert h
    revert i
    decide
  · rintro (⟨rfl, rfl⟩ | ⟨a, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩)
    · decide
    · revert a
      decide
    · revert a b
      decide

theorem kr_hm0 : MovesAt krForm.base 0 [] := kr_movesAt_iff.mpr (Or.inl ⟨rfl, rfl⟩)

theorem kr_hm1 (a : Fin 3) : MovesAt krForm.base 1 [a] :=
  kr_movesAt_iff.mpr (Or.inr (Or.inl ⟨a, rfl, rfl⟩))

theorem kr_hm2 (a b : Fin 3) : MovesAt krForm.base 2 [a, b] :=
  kr_movesAt_iff.mpr (Or.inr (Or.inr ⟨a, b, rfl, rfl⟩))

theorem kr_h0 : krForm.base.form.IsNonterminal [] := kr_hm0.1

/-- Player 1's information set `{∅}`. -/
noncomputable abbrev krS0 : krForm.InfoSet 0 := krForm.infoOf kr_hm0

/-- Player 2's information set `{L, M, R}`. -/
noncomputable abbrev krS1 : krForm.InfoSet 1 := krForm.infoOf (kr_hm1 0)

/-- Player 3's information set `{(a, b), (b, a)}`. -/
noncomputable abbrev krS2 (a b : Fin 3) : krForm.InfoSet 2 := krForm.infoOf (kr_hm2 a b)

theorem kr_infoOf1 (a : Fin 3) : krForm.infoOf (kr_hm1 a) = krS1 := Subtype.ext rfl

theorem kr_infoSet0 (S : krForm.InfoSet 0) : S = krS0 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases kr_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨-, -, h1⟩ | ⟨-, -, -, h1⟩
  · rfl
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)

theorem kr_infoSet1 (S : krForm.InfoSet 1) : S = krS1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases kr_movesAt_iff.mp hm with ⟨-, h1⟩ | ⟨a, rfl, -⟩ | ⟨-, -, -, h1⟩
  · exact absurd h1 (by decide)
  · exact kr_infoOf1 a
  · exact absurd h1 (by decide)

theorem kr_infoSet2 (S : krForm.InfoSet 2) : ∃ a b, S = krS2 a b := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases kr_movesAt_iff.mp hm with ⟨-, h1⟩ | ⟨-, -, h1⟩ | ⟨a, b, rfl, -⟩
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)
  · exact ⟨a, b, rfl⟩

theorem kr_S0_eq : krS0.1 = {[]} := by
  ext h
  change h ∈ krInfo [] ↔ _
  simp [krInfo]

theorem kr_mem_S1 {h : List (Fin 3)} : h ∈ krS1.1 ↔ h = [0] ∨ h = [1] ∨ h = [2] := by
  change h ∈ krInfo [0] ↔ _
  simp [krInfo]

theorem kr_mem_S2 (a b : Fin 3) {h : List (Fin 3)} :
    h ∈ (krS2 a b).1 ↔ h = [a, b] ∨ h = [b, a] := by
  change h ∈ krInfo [a, b] ↔ _
  fin_cases a <;> fin_cases b <;> simp [krInfo] <;> tauto

theorem kr_infoFinset0 : infoFinset krForm kr_finite krS0.1 = {[]} := by
  ext h
  rw [mem_infoFinset, kr_S0_eq]
  simp

theorem kr_infoFinset1 : infoFinset krForm kr_finite krS1.1 = {[0], [1], [2]} := by
  ext h
  rw [mem_infoFinset, kr_mem_S1]
  simp

theorem kr_infoFinset2 (a b : Fin 3) :
    infoFinset krForm kr_finite (krS2 a b).1 = {[a, b], [b, a]} := by
  ext h
  rw [mem_infoFinset, kr_mem_S2]
  simp

theorem kr_actionsAt {j : Fin 3} (S : krForm.InfoSet j) (c : Fin 3) :
    c ∈ krForm.actionsAt S.1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rw [krForm.actionsAt_info hm, ExtensiveGameForm.mem_actionSet, kr_mem_H]
  rcases kr_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨a, rfl, -⟩ | ⟨a, b, rfl, -⟩ <;> clear hm
  · revert c
    decide
  · revert a c
    decide
  · revert a b c
    decide

variable (u : Fin 3 → krForm.base.form.Terminal → ℝ)

/-- Outcomes in Example 230.1: `O(β)(a, b) = β₁(a) β₂(b)`. -/
theorem kr_bo (β : (j : Fin 3) → krForm.InfoSet j → Fin 3 → ℝ) (a b : Fin 3) :
    krForm.behavOutcome kr_finite kr_h0 u β [a, b] = β 0 krS0 a * β 1 krS1 b := by
  have e1 := krForm.behavOutcome_append_movesAt kr_finite kr_h0 u β kr_hm0 a
  have e2 := krForm.behavOutcome_append_movesAt kr_finite kr_h0 u β (kr_hm1 a) b
  simp only [List.nil_append, ImperfectGameForm.behavOutcome_nil, one_mul,
    ImperfectGameForm.behavAt, List.cons_append, kr_infoOf1] at e1 e2
  rw [e2, e1]

/-- Bayes' rule at player 3's information set `{(a, b), (b, a)}` (`a ≠ b`). -/
theorem kr_bayes (β : (j : Fin 3) → krForm.InfoSet j → Fin 3 → ℝ) {a b : Fin 3} (hab : a ≠ b) :
    bayesBeliefs krForm kr_finite kr_h0 u β 2 (krS2 a b) [a, b] =
      β 0 krS0 a * β 1 krS1 b / (β 0 krS0 a * β 1 krS1 b + β 0 krS0 b * β 1 krS1 a) ∧
    bayesBeliefs krForm kr_finite kr_h0 u β 2 (krS2 a b) [b, a] =
      β 0 krS0 b * β 1 krS1 a / (β 0 krS0 a * β 1 krS1 b + β 0 krS0 b * β 1 krS1 a) := by
  have hne : [a, b] ≠ [b, a] := by simp [hab]
  unfold bayesBeliefs
  rw [kr_infoFinset2, Finset.sum_pair hne, kr_bo, kr_bo]
  exact ⟨rfl, rfl⟩

/-- **Example 230.1** (O&R, p. 231), the identity behind the argument. For every profile `β`,
the Bayes beliefs `x₁ = μ({(M, L), (L, M)})(M, L)`, `x₂ = μ({(L, R), (R, L)})(L, R)`,
`x₃ = μ({(M, R), (R, M)})(R, M)` satisfy `x₁ x₂ x₃ = (1 - x₁)(1 - x₂)(1 - x₃)` in the form
`x₁ x₂ x₃ = μ(L, M) μ(R, L) μ(M, R)`: the product of the three likelihood ratios
`β₁(M)β₂(L)/β₁(L)β₂(M)`, `β₁(L)β₂(R)/β₁(R)β₂(L)`, `β₁(R)β₂(M)/β₁(M)β₂(R)` is `1`. -/
theorem example_230_1_identity (β : (j : Fin 3) → krForm.InfoSet j → Fin 3 → ℝ) :
    bayesBeliefs krForm kr_finite kr_h0 u β 2 (krS2 1 0) [1, 0] *
        bayesBeliefs krForm kr_finite kr_h0 u β 2 (krS2 0 2) [0, 2] *
        bayesBeliefs krForm kr_finite kr_h0 u β 2 (krS2 2 1) [2, 1] =
      bayesBeliefs krForm kr_finite kr_h0 u β 2 (krS2 1 0) [0, 1] *
        bayesBeliefs krForm kr_finite kr_h0 u β 2 (krS2 0 2) [2, 0] *
        bayesBeliefs krForm kr_finite kr_h0 u β 2 (krS2 2 1) [1, 2] := by
  obtain ⟨x1, y1⟩ := kr_bayes u β (a := 1) (b := 0) (by decide)
  obtain ⟨x2, y2⟩ := kr_bayes u β (a := 0) (b := 2) (by decide)
  obtain ⟨x3, y3⟩ := kr_bayes u β (a := 2) (b := 1) (by decide)
  rw [x1, x2, x3, y1, y2, y3, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
    div_mul_div_comm]
  congr 1
  ring

/-- In a consistent assessment of Example 230.1 the identity passes to the limit:
`μ(M, L) μ(L, R) μ(R, M) = μ(L, M) μ(R, L) μ(M, R)` at player 3's three information sets. -/
theorem kr_consistent_identity {β : (j : Fin 3) → krForm.InfoSet j → Fin 3 → ℝ}
    {μ : (j : Fin 3) → krForm.InfoSet j → List (Fin 3) → ℝ}
    (hc : IsConsistentAssessment krForm kr_finite kr_h0 u β μ) :
    μ 2 (krS2 1 0) [1, 0] * μ 2 (krS2 0 2) [0, 2] * μ 2 (krS2 2 1) [2, 1] =
      μ 2 (krS2 1 0) [0, 1] * μ 2 (krS2 0 2) [2, 0] * μ 2 (krS2 2 1) [1, 2] := by
  obtain ⟨βs, -, -, hbel⟩ := hc
  have t := fun a b h (hh : h = [a, b] ∨ h = [b, a]) =>
    hbel 2 (krS2 a b) h ((kr_mem_S2 a b).mpr hh)
  have l := ((t 1 0 [1, 0] (Or.inl rfl)).mul (t 0 2 [0, 2] (Or.inl rfl))).mul
    (t 2 1 [2, 1] (Or.inl rfl))
  have r := ((t 1 0 [0, 1] (Or.inr rfl)).mul (t 0 2 [2, 0] (Or.inr rfl))).mul
    (t 2 1 [1, 2] (Or.inr rfl))
  simp only [example_230_1_identity u] at l
  exact tendsto_nhds_unique l r

/-- Player 3's beliefs in Example 230.1: `2/3` on `(M, L)`, `(L, R)`, `(R, M)`, `1/3` on the
reversed histories, `1` on `(a, a)`. -/
noncomputable def krW (a b : Fin 3) : ℝ := if a = b then 1 else if b = a + 2 then 2 / 3 else 1 / 3

/-- The belief of player 3 at a history `(a, b)`. -/
noncomputable def krBelH : List (Fin 3) → ℝ
  | [a, b] => krW a b
  | _ => 0

/-- The belief system of Example 230.1 (player 2 believes each action of player 1 equally
likely). -/
noncomputable def krBel : (j : Fin 3) → krForm.InfoSet j → List (Fin 3) → ℝ :=
  fun j _ h => if j = 0 then 1 else if j = 1 then 1 / 3 else krBelH h

theorem krW_add {a b : Fin 3} (hab : a ≠ b) : krW a b + krW b a = 1 := by
  fin_cases a <;> fin_cases b <;> simp_all [krW] <;> norm_num

theorem krW_nonneg (a b : Fin 3) : 0 ≤ krW a b := by
  unfold krW
  split_ifs <;> norm_num

theorem krBelH_nonneg (h : List (Fin 3)) : 0 ≤ krBelH h := by
  unfold krBelH
  split
  · exact krW_nonneg _ _
  · exact le_refl _

/-- `O(β)(a) = β₁(a)`. -/
theorem kr_bo1 (β : (j : Fin 3) → krForm.InfoSet j → Fin 3 → ℝ) (a : Fin 3) :
    krForm.behavOutcome kr_finite kr_h0 u β [a] = β 0 krS0 a := by
  have e1 := krForm.behavOutcome_append_movesAt kr_finite kr_h0 u β kr_hm0 a
  simpa only [List.nil_append, ImperfectGameForm.behavOutcome_nil, one_mul,
    ImperfectGameForm.behavAt] using e1

/-- The sum over player 3's information set `{(a, a)}`. -/
theorem kr_sum2_self (f : List (Fin 3) → ℝ) (a : Fin 3) :
    ∑ h ∈ infoFinset krForm kr_finite (krS2 a a).1, f h = f [a, a] := by
  rw [kr_infoFinset2, Finset.insert_eq_of_mem (Finset.mem_singleton_self _),
    Finset.sum_singleton]

/-- The sum over player 3's information set `{(a, b), (b, a)}`, `a ≠ b`. -/
theorem kr_sum2 (f : List (Fin 3) → ℝ) {a b : Fin 3} (hab : a ≠ b) :
    ∑ h ∈ infoFinset krForm kr_finite (krS2 a b).1, f h = f [a, b] + f [b, a] := by
  rw [kr_infoFinset2]
  exact Finset.sum_pair (by simp [hab])

theorem krBel_isBeliefs : IsBeliefs krForm kr_finite krBel := by
  intro j S
  refine ⟨fun h _ => ?_, ?_⟩
  · unfold krBel
    split_ifs
    · norm_num
    · norm_num
    · exact krBelH_nonneg h
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  · obtain rfl := kr_infoSet0 S
    rw [kr_infoFinset0, Finset.sum_singleton]
    simp [krBel]
  · obtain rfl := kr_infoSet1 S
    rw [kr_infoFinset1, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    norm_num [krBel]
  · obtain ⟨a, b, rfl⟩ := kr_infoSet2 S
    by_cases hab : a = b
    · subst hab
      rw [kr_sum2_self]
      simp [krBel, krBelH, krW]
    · rw [kr_sum2 _ hab]
      simpa [krBel, krBelH] using krW_add hab

/-- A profile in which players 1 and 2 play `p` and `q` (player 3 uniformly). -/
noncomputable def krProf (p q : Fin 3 → ℝ) : (j : Fin 3) → krForm.InfoSet j → Fin 3 → ℝ :=
  fun j _ c => if j = 0 then p c else if j = 1 then q c else 1 / 3

theorem krProf_isBehavioral {p q : Fin 3 → ℝ} (hp : ∀ c, 0 ≤ p c) (hq : ∀ c, 0 ≤ q c)
    (hp1 : ∑ c, p c = 1) (hq1 : ∑ c, q c = 1) (j : Fin 3) :
    krForm.IsBehavioral j (krProf p q j) := by
  intro S
  refine ⟨fun c => ?_, fun c hc => absurd (kr_actionsAt S c) hc, ?_⟩
  · unfold krProf
    split_ifs
    · exact hp c
    · exact hq c
    · norm_num
  · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    · simpa [krProf] using hp1
    · simpa [krProf] using hq1
    · simp [krProf]

/-- **Example 230.1** (O&R, p. 231), first claim: the belief system `krBel` (player 3 gives
probability `2/3` to `(M, L)`, `(L, R)` and `(R, M)` at her three information sets
`{(M, L), (L, M)}`, `{(L, R), (R, L)}`, `{(M, R), (R, M)}`) is structurally consistent: at
`{(a, b), (b, a)}` the profile `β₁ = (krW a b on a, krW b a on b)`, `β₂ = (1/2 on a, 1/2 on b)`
gives the belief by Bayes' rule. -/
theorem krBel_structurallyConsistent :
    IsStructurallyConsistent krForm kr_finite kr_h0 u krBel := by
  have hU : ∑ c : Fin 3, (fun _ => (1 : ℝ) / 3) c = 1 := by
    simp
  have hUn : ∀ c : Fin 3, 0 ≤ (fun _ => (1 : ℝ) / 3) c := fun _ => by norm_num
  intro j S
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  · obtain rfl := kr_infoSet0 S
    refine ⟨krProf (fun _ => 1 / 3) (fun _ => 1 / 3), krProf_isBehavioral hUn hUn hU hU, ?_,
      fun h hh => ?_⟩
    · unfold infoReachProb
      rw [kr_infoFinset0, Finset.sum_singleton, ImperfectGameForm.behavOutcome_nil]
      norm_num
    · rw [kr_S0_eq, Set.mem_singleton_iff] at hh
      subst hh
      rw [bayesBeliefs_root krForm kr_finite kr_h0 _ _ krS0 kr_S0_eq]
      simp [krBel]
  · obtain rfl := kr_infoSet1 S
    have hr : infoReachProb krForm kr_finite kr_h0 u
        (krProf (fun _ => 1 / 3) (fun _ => 1 / 3)) krS1 = 1 := by
      unfold infoReachProb
      rw [kr_infoFinset1, Finset.sum_insert (by decide), Finset.sum_pair (by decide), kr_bo1,
        kr_bo1, kr_bo1]
      simp [krProf]
      norm_num
    refine ⟨krProf (fun _ => 1 / 3) (fun _ => 1 / 3), krProf_isBehavioral hUn hUn hU hU,
      by rw [hr]; norm_num, fun h hh => ?_⟩
    rcases kr_mem_S1.mp hh with rfl | rfl | rfl <;>
    · rw [bayesBeliefs_eq_div, hr, div_one, kr_bo1]
      simp [krBel, krProf]
  · obtain ⟨a, b, rfl⟩ := kr_infoSet2 S
    by_cases hab : a = b
    · subst hab
      let d : Fin 3 → ℝ := fun c => if c = a then 1 else 0
      have hd : ∀ c, 0 ≤ d c := fun c => by simp only [d]; split_ifs <;> norm_num
      have hd1 : ∑ c, d c = 1 := by simp [d]
      have hr : infoReachProb krForm kr_finite kr_h0 u (krProf d d) (krS2 a a) = 1 := by
        unfold infoReachProb
        rw [kr_sum2_self, kr_bo]
        simp [krProf, d]
      refine ⟨krProf d d, krProf_isBehavioral hd hd hd1 hd1, by rw [hr]; norm_num,
        fun h hh => ?_⟩
      have hh' : h = [a, a] := by
        rcases (kr_mem_S2 a a).mp hh with h | h <;> exact h
      subst hh'
      rw [bayesBeliefs_eq_div, hr, div_one, kr_bo]
      simp [krBel, krBelH, krW, krProf, d]
    · let p : Fin 3 → ℝ := fun c => if c = a then krW a b else if c = b then krW b a else 0
      let q : Fin 3 → ℝ := fun c => if c = a ∨ c = b then 1 / 2 else 0
      have hp : ∀ c, 0 ≤ p c := fun c => by
        simp only [p]
        split_ifs
        · exact krW_nonneg _ _
        · exact krW_nonneg _ _
        · exact le_refl _
      have hq : ∀ c, 0 ≤ q c := fun c => by simp only [q]; split_ifs <;> norm_num
      have hp1 : ∑ c, p c = 1 := by
        simp only [p, Fin.sum_univ_three]
        fin_cases a <;> fin_cases b <;> simp_all [krW] <;> norm_num
      have hq1 : ∑ c, q c = 1 := by
        simp only [q, Fin.sum_univ_three]
        fin_cases a <;> fin_cases b <;> simp_all <;> norm_num
      have hpa : p a = krW a b := by simp [p]
      have hpb : p b = krW b a := by simp [p, Ne.symm hab]
      have hqa : q a = 1 / 2 := by simp [q]
      have hqb : q b = 1 / 2 := by simp [q]
      have hr : infoReachProb krForm kr_finite kr_h0 u (krProf p q) (krS2 a b) = 1 / 2 := by
        unfold infoReachProb
        rw [kr_sum2 _ hab, kr_bo, kr_bo]
        simp only [krProf, Fin.isValue, ↓reduceIte, one_ne_zero, hpa, hpb, hqa, hqb]
        linear_combination (1 / 2 : ℝ) * krW_add hab
      refine ⟨krProf p q, krProf_isBehavioral hp hq hp1 hq1, by rw [hr]; norm_num,
        fun h hh => ?_⟩
      rcases (kr_mem_S2 a b).mp hh with rfl | rfl
      · rw [bayesBeliefs_eq_div, hr, kr_bo]
        simp only [krProf, Fin.isValue, ↓reduceIte, one_ne_zero, hpa, hqb]
        simp [krBel, krBelH]
      · rw [bayesBeliefs_eq_div, hr, kr_bo]
        simp only [krProf, Fin.isValue, ↓reduceIte, one_ne_zero, hpb, hqa]
        simp [krBel, krBelH]

/-- **Example 230.1** (O&R, pp. 230-231). The beliefs `μ({(M, L), (L, M)})(M, L) =
μ({(L, R), (R, L)})(L, R) = μ({(M, R), (R, M)})(R, M) = 2/3` are structurally consistent
(`krBel`), but no assessment with these beliefs is consistent, whatever the profile `β` (and
whatever the payoffs): consistency would give `(2/3)³ = (1/3)³`
(`kr_consistent_identity`). -/
theorem example_230_1 :
    (IsStructurallyConsistent krForm kr_finite kr_h0 u krBel ∧
      krBel 2 (krS2 1 0) [1, 0] = 2 / 3 ∧ krBel 2 (krS2 0 2) [0, 2] = 2 / 3 ∧
        krBel 2 (krS2 2 1) [2, 1] = 2 / 3) ∧
    ∀ (β : (j : Fin 3) → krForm.InfoSet j → Fin 3 → ℝ)
      (μ : (j : Fin 3) → krForm.InfoSet j → List (Fin 3) → ℝ), IsBeliefs krForm kr_finite μ →
      μ 2 (krS2 1 0) [1, 0] = 2 / 3 → μ 2 (krS2 0 2) [0, 2] = 2 / 3 →
        μ 2 (krS2 2 1) [2, 1] = 2 / 3 → ¬ IsConsistentAssessment krForm kr_finite kr_h0 u β μ := by
  refine ⟨⟨krBel_structurallyConsistent u, by norm_num [krBel, krBelH, krW],
    by norm_num [krBel, krBelH, krW], by norm_num [krBel, krBelH, krW]⟩,
    fun β μ hμ h1 h2 h3 hc => ?_⟩
  have key := kr_consistent_identity u hc
  have e : ∀ a b, a ≠ b → μ 2 (krS2 a b) [a, b] + μ 2 (krS2 a b) [b, a] = 1 := fun a b hab => by
    have := (hμ 2 (krS2 a b)).2
    rwa [kr_sum2 _ hab] at this
  have e1 := e 1 0 (by decide)
  have e2 := e 0 2 (by decide)
  have e3 := e 2 1 (by decide)
  rw [h1, h2, h3, show μ 2 (krS2 1 0) [0, 1] = 1 / 3 by linarith,
    show μ 2 (krS2 0 2) [2, 0] = 1 / 3 by linarith,
    show μ 2 (krS2 2 1) [1, 2] = 1 / 3 by linarith] at key
  norm_num at key

/-- **Claim** (O&R, §12.2, p. 228; note to Definition 228.1): different profiles may justify
the beliefs at different information sets, and this is essential. In Example 230.1 the belief
system `krBel` is structurally consistent, but no single behavioral profile reaches every
information set and gives `krBel` by Bayes' rule everywhere (the three beliefs `2/3` would
violate `example_230_1_identity`). -/
theorem claim_12_2_r :
    IsStructurallyConsistent krForm kr_finite kr_h0 u krBel ∧
      ¬ ∃ β : (j : Fin 3) → krForm.InfoSet j → Fin 3 → ℝ, (∀ k, krForm.IsBehavioral k (β k)) ∧
        ∀ j (S : krForm.InfoSet j), 0 < infoReachProb krForm kr_finite kr_h0 u β S ∧
          ∀ h ∈ S.1, krBel j S h = bayesBeliefs krForm kr_finite kr_h0 u β j S h := by
  refine ⟨krBel_structurallyConsistent u, fun hex => ?_⟩
  obtain ⟨β, -, hβ⟩ := hex
  have key := example_230_1_identity u β
  have m := fun a b h (hh : h = [a, b] ∨ h = [b, a]) =>
    (hβ 2 (krS2 a b)).2 h ((kr_mem_S2 a b).mpr hh)
  rw [← m 1 0 [1, 0] (Or.inl rfl), ← m 0 2 [0, 2] (Or.inl rfl), ← m 2 1 [2, 1] (Or.inl rfl),
    ← m 1 0 [0, 1] (Or.inr rfl), ← m 0 2 [2, 0] (Or.inr rfl), ← m 2 1 [1, 2] (Or.inr rfl)]
    at key
  norm_num [krBel, krBelH, krW] at key

end OR.SequentialEquilibrium
