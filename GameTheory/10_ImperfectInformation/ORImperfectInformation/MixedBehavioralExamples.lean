/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORImperfectInformation.MixedBehavioral

/-!
# Mixed and behavioral strategies: the examples of §11.4 (O&R, pp. 213-216)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 11, §11.4.

* **Claim 11.4.a** (Figure 202.1, `claim_11_4_a`): player 1 has the two information sets `{∅}`
  and `{(L, A), (L, B)}` with actions `L, R` and `ℓ, r`, exactly one pure strategy for each pair
  of actions (four), and a behavioral strategy is a pair of distributions on `{L, R}` and
  `{ℓ, r}`.
* **Figure 214.1** (`fig214_1Form`, Basic.lean; actions `a = 0`, `b = 1`): the behavioral
  strategy `fig214_1Beh p` choosing `a` with probability `p` gives the outcomes `(a, a)`,
  `(a, b)`, `b` the probabilities `p²`, `p(1 - p)`, `1 - p`, while under every pure strategy, so
  under every mixed strategy, `(a, b)` has probability zero: no mixed strategy is
  outcome-equivalent to it when `0 < p < 1` (`claim_11_4_h`). With the payoffs `0, 1, 0` the
  behavioral payoff is `p²·0 + p(1-p)·1 + (1-p)·0 = p(1-p)` (`fig214_1_behavPayoff`; the book's
  p. 216 prints the weights `p`, `p(1-p)`, `(1-p)²`, which are not the outcome probabilities:
  `fig214_1_payoff_weights_printed_false`), and every mixed profile yields `0`
  (`fig214_1_mixedPayoff`).
* **Figure 215.1** (= the right game of Figure 203.1, `fig203_1RightForm`): the mixed strategy
  `½ LL + ½ RR` (`fig215Mixed`) has the outcome `(½, 0, 0, ½)`, which no behavioral strategy
  achieves (`claim_11_4_l`).
* **Exercise 216.1** (Figure 216.1, `fig216Form`): the behavioral strategy equivalent to
  `0.4 (B, r) + 0.1 (B, ℓ) + 0.5 (A, ℓ)` plays `A` and `B` with probability `1/2` each and `ℓ`
  with probability `1` (`exercise_216_1`), and it is the only one (`exercise_216_1_unique`, from
  the outcome against player 2's `M`).
-/

namespace OR.ImperfectInformation

open OR.StrategicGames OR.PerfectInformation Function

/-! ### Claim 11.4.a: Figure 202.1 -/

theorem fig202_1_mem_H {h : List (Fin 6)} : h ∈ fig202_1Form.base.form.H ↔ h ∈ fig202_1Hist :=
  ExtensiveGameForm.mem_ofList (hL := by decide)

theorem fig202_1_hm0 : MovesAt fig202_1Form.base 0 [] :=
  fig202_1_movesAt_iff.mpr (Or.inl ⟨rfl, rfl⟩)

theorem fig202_1_hmLA : MovesAt fig202_1Form.base 0 [0, 2] :=
  fig202_1_movesAt_iff.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

theorem fig202_1_nil_mem : ([] : List (Fin 6)) ∈ (fig202_1Form.infoOf fig202_1_hm0).1 := by
  change ([] : List (Fin 6)) ∈ fig202_1Info []
  decide

theorem fig202_1_nil_not_mem : ([] : List (Fin 6)) ∉ (fig202_1Form.infoOf fig202_1_hmLA).1 :=
  fun h => absurd (show ([] : List (Fin 6)) ∈ fig202_1Info [0, 2] from h) (by decide)

/-- Player 1's information sets in Figure 202.1: `{∅}` and `{(L, A), (L, B)}`. -/
theorem fig202_1_infoSet (S : fig202_1Form.InfoSet 0) :
    S = fig202_1Form.infoOf fig202_1_hm0 ∨ S = fig202_1Form.infoOf fig202_1_hmLA := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases fig202_1_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨-, h1⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact Or.inl rfl
  · exact absurd h1 (by decide)
  · exact Or.inr rfl
  · exact Or.inr (Subtype.ext rfl)

theorem fig202_1_actionsAt0 (a : Fin 6) :
    a ∈ fig202_1Form.actionsAt (fig202_1Form.infoOf fig202_1_hm0).1 ↔ a = 0 ∨ a = 1 := by
  change a ∈ fig202_1Form.actionsAt (fig202_1Form.info []) ↔ _
  rw [fig202_1Form.actionsAt_info fig202_1_hm0, ExtensiveGameForm.mem_actionSet, fig202_1_mem_H]
  revert a
  decide

theorem fig202_1_actionsAt1 (a : Fin 6) :
    a ∈ fig202_1Form.actionsAt (fig202_1Form.infoOf fig202_1_hmLA).1 ↔ a = 4 ∨ a = 5 := by
  change a ∈ fig202_1Form.actionsAt (fig202_1Form.info [0, 2]) ↔ _
  rw [fig202_1Form.actionsAt_info fig202_1_hmLA, ExtensiveGameForm.mem_actionSet,
    fig202_1_mem_H]
  revert a
  decide

open Classical in
/-- Player 1's pure strategy taking `x ∈ {L, R}` at `{∅}` and `y ∈ {ℓ, r}` at
`{(L, A), (L, B)}`. -/
noncomputable def fig202_1Pure (x y : Fin 6) (hx : x = 0 ∨ x = 1) (hy : y = 4 ∨ y = 5) :
    fig202_1Form.PureStrategy 0 :=
  fun S => if h : [] ∈ S.1 then ⟨x, by
      rcases fig202_1_infoSet S with rfl | rfl
      · exact (fig202_1_actionsAt0 x).mpr hx
      · exact absurd h fig202_1_nil_not_mem⟩
    else ⟨y, by
      rcases fig202_1_infoSet S with rfl | rfl
      · exact absurd fig202_1_nil_mem h
      · exact (fig202_1_actionsAt1 y).mpr hy⟩

/-- **Claim** (O&R, §11.4, p. 213). In the game of Figure 202.1 player 1 has two information sets,
`{∅}` and `{(L, A), (L, B)}`, at each of which she has two actions (`L, R` and `ℓ, r`); thus she
has four pure strategies, one for each pair `(L or R, ℓ or r)`; a behavioral strategy of player 1
is a pair of probability distributions, on `{L, R}` and on `{ℓ, r}` (a mixed strategy is a
distribution over the four pure strategies, `definition_212_1_mixed`). -/
theorem claim_11_4_a :
    (∀ S : fig202_1Form.InfoSet 0,
      S = fig202_1Form.infoOf fig202_1_hm0 ∨ S = fig202_1Form.infoOf fig202_1_hmLA) ∧
    fig202_1Form.infoOf fig202_1_hm0 ≠ fig202_1Form.infoOf fig202_1_hmLA ∧
    (∀ a, a ∈ fig202_1Form.actionsAt (fig202_1Form.infoOf fig202_1_hm0).1 ↔ a = 0 ∨ a = 1) ∧
    (∀ a, a ∈ fig202_1Form.actionsAt (fig202_1Form.infoOf fig202_1_hmLA).1 ↔ a = 4 ∨ a = 5) ∧
    (∀ x y, (x = 0 ∨ x = 1) → (y = 4 ∨ y = 5) → ∃! s : fig202_1Form.PureStrategy 0,
      (s (fig202_1Form.infoOf fig202_1_hm0)).1 = x ∧
        (s (fig202_1Form.infoOf fig202_1_hmLA)).1 = y) ∧
    (∀ s : fig202_1Form.PureStrategy 0,
      ((s (fig202_1Form.infoOf fig202_1_hm0)).1 = 0 ∨ (s (fig202_1Form.infoOf fig202_1_hm0)).1 = 1)
      ∧ ((s (fig202_1Form.infoOf fig202_1_hmLA)).1 = 4 ∨
        (s (fig202_1Form.infoOf fig202_1_hmLA)).1 = 5)) ∧
    (∀ β, fig202_1Form.IsBehavioral 0 β ↔
      ((∀ a, 0 ≤ β (fig202_1Form.infoOf fig202_1_hm0) a) ∧
        (∀ a, a ≠ 0 → a ≠ 1 → β (fig202_1Form.infoOf fig202_1_hm0) a = 0) ∧
        β (fig202_1Form.infoOf fig202_1_hm0) 0 + β (fig202_1Form.infoOf fig202_1_hm0) 1 = 1) ∧
      ((∀ a, 0 ≤ β (fig202_1Form.infoOf fig202_1_hmLA) a) ∧
        (∀ a, a ≠ 4 → a ≠ 5 → β (fig202_1Form.infoOf fig202_1_hmLA) a = 0) ∧
        β (fig202_1Form.infoOf fig202_1_hmLA) 4 + β (fig202_1Form.infoOf fig202_1_hmLA) 5 = 1))
    := by
  have b0 := fig202_1_nil_mem
  have b1 := fig202_1_nil_not_mem
  refine ⟨fig202_1_infoSet, fun e => b1 (e ▸ b0), fig202_1_actionsAt0, fig202_1_actionsAt1,
    fun x y hx hy => ⟨fig202_1Pure x y hx hy, ⟨?_, ?_⟩, fun s ⟨h1, h2⟩ => ?_⟩,
    fun s => ⟨(fig202_1_actionsAt0 _).mp (s _).2, (fig202_1_actionsAt1 _).mp (s _).2⟩,
    fun β => ⟨fun hβ => ?_, fun ⟨⟨n0, z0, s0⟩, ⟨n1, z1, s1⟩⟩ S => ?_⟩⟩
  · simp [fig202_1Pure, b0]
  · simp [fig202_1Pure, b1]
  · funext S
    apply Subtype.ext
    rcases fig202_1_infoSet S with rfl | rfl
    · simp [fig202_1Pure, b0, h1]
    · simp [fig202_1Pure, b1, h2]
  · obtain ⟨n0, z0, s0⟩ := hβ (fig202_1Form.infoOf fig202_1_hm0)
    obtain ⟨n1, z1, s1⟩ := hβ (fig202_1Form.infoOf fig202_1_hmLA)
    have z0' : ∀ a, a ≠ 0 → a ≠ 1 → β (fig202_1Form.infoOf fig202_1_hm0) a = 0 :=
      fun a h0 h1 => z0 a fun h => by rcases (fig202_1_actionsAt0 a).mp h with h | h <;> simp_all
    have z1' : ∀ a, a ≠ 4 → a ≠ 5 → β (fig202_1Form.infoOf fig202_1_hmLA) a = 0 :=
      fun a h4 h5 => z1 a fun h => by rcases (fig202_1_actionsAt1 a).mp h with h | h <;> simp_all
    rw [Fin.sum_univ_six, z0' 2 (by decide) (by decide), z0' 3 (by decide) (by decide),
      z0' 4 (by decide) (by decide), z0' 5 (by decide) (by decide)] at s0
    rw [Fin.sum_univ_six, z1' 0 (by decide) (by decide), z1' 1 (by decide) (by decide),
      z1' 2 (by decide) (by decide), z1' 3 (by decide) (by decide)] at s1
    refine ⟨⟨n0, z0', ?_⟩, ⟨n1, z1', ?_⟩⟩
    · simpa using s0
    · simpa using s1
  · rcases fig202_1_infoSet S with rfl | rfl
    · refine ⟨n0, fun a ha => ?_, ?_⟩
      · rw [fig202_1_actionsAt0] at ha
        exact z0 a (fun h => ha (Or.inl h)) (fun h => ha (Or.inr h))
      · rw [Fin.sum_univ_six, z0 2 (by decide) (by decide), z0 3 (by decide) (by decide),
          z0 4 (by decide) (by decide), z0 5 (by decide) (by decide)]
        simpa using s0
    · refine ⟨n1, fun a ha => ?_, ?_⟩
      · rw [fig202_1_actionsAt1] at ha
        exact z1 a (fun h => ha (Or.inl h)) (fun h => ha (Or.inr h))
      · rw [Fin.sum_univ_six, z1 0 (by decide) (by decide), z1 1 (by decide) (by decide),
          z1 2 (by decide) (by decide), z1 3 (by decide) (by decide)]
        simpa using s1

/-! ### Figure 214.1 -/

theorem fig214_1_h0 : fig214_1Form.base.form.IsNonterminal [] :=
  (fig214_1_movesAt_iff.mpr (Or.inl rfl)).1

theorem fig214_1_mem_H {h : List (Fin 2)} : h ∈ fig214_1Form.base.form.H ↔ h ∈ fig214_1Hist :=
  ExtensiveGameForm.mem_ofList (hL := by decide)

theorem fig214_1_terminal_iff {z : List (Fin 2)} :
    fig214_1Form.base.form.IsFiniteTerminal z ↔ z = [0, 0] ∨ z = [0, 1] ∨ z = [1] := by
  unfold ExtensiveGameForm.IsFiniteTerminal
  simp only [fig214_1_mem_H]
  constructor
  · rintro ⟨hz, ht⟩
    have key : ∀ z ∈ fig214_1Hist, (∀ a : Fin 2, z ++ [a] ∉ fig214_1Hist) →
        z = [0, 0] ∨ z = [0, 1] ∨ z = [1] := by decide
    exact key z hz ht
  · rintro (rfl | rfl | rfl) <;> decide

theorem fig214_1_termSet : fig214_1Form.termSet fig214_1_H_finite = {[0, 0], [0, 1], [1]} := by
  ext z
  rw [ImperfectGameForm.mem_termSet, fig214_1_terminal_iff]
  simp

/-- Both actions are available at the single information set of Figure 214.1. -/
theorem fig214_1_actionsAt (S : fig214_1Form.InfoSet ()) (a : Fin 2) :
    a ∈ fig214_1Form.actionsAt S.1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  intro h' hh'
  rw [mem_info_ofLists] at hh'
  rw [fig214_1_mem_H]
  rcases fig214_1_movesAt_iff.mp hm with rfl | rfl
  · revert hh' h' a
    decide
  · revert hh' h' a
    decide

theorem fig214_1_hm0 : MovesAt fig214_1Form.base () [] := fig214_1_movesAt_iff.mpr (Or.inl rfl)

theorem fig214_1_hm1 : MovesAt fig214_1Form.base () [0] := fig214_1_movesAt_iff.mpr (Or.inr rfl)

/-- The root and `(a)` have the same information set. -/
theorem fig214_1_infoOf : fig214_1Form.infoOf fig214_1_hm1 = fig214_1Form.infoOf fig214_1_hm0 :=
  Subtype.ext rfl

/-- The behavioral strategy of Figure 214.1 choosing `a` with probability `p`. -/
def fig214_1Beh (p : ℝ) : fig214_1Form.InfoSet () → Fin 2 → ℝ :=
  fun _ a => if a = 0 then p else 1 - p

theorem fig214_1Beh_isBehavioral {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    fig214_1Form.IsBehavioral () (fig214_1Beh p) := by
  intro S
  refine ⟨fun a => ?_, fun a ha => absurd (fig214_1_actionsAt S a) ha, ?_⟩
  · unfold fig214_1Beh
    split_ifs <;> linarith
  · simp [fig214_1Beh, Fin.sum_univ_two]

variable (u : Unit → fig214_1Form.base.form.Terminal → ℝ)

/-- The behavioral outcome in Figure 214.1 of any behavioral strategy `β`: `(a, a)`, `(a, b)` and
`b` have probabilities `β(a)²`, `β(a)β(b)` and `β(b)`. -/
theorem fig214_1_behavOutcome (β : fig214_1Form.InfoSet () → Fin 2 → ℝ) :
    fig214_1Form.behavOutcome fig214_1_H_finite fig214_1_h0 u (fun _ => β) [0, 0] =
        β (fig214_1Form.infoOf fig214_1_hm0) 0 * β (fig214_1Form.infoOf fig214_1_hm0) 0 ∧
    fig214_1Form.behavOutcome fig214_1_H_finite fig214_1_h0 u (fun _ => β) [0, 1] =
        β (fig214_1Form.infoOf fig214_1_hm0) 0 * β (fig214_1Form.infoOf fig214_1_hm0) 1 ∧
    fig214_1Form.behavOutcome fig214_1_H_finite fig214_1_h0 u (fun _ => β) [1] =
        β (fig214_1Form.infoOf fig214_1_hm0) 1 := by
  have e0 := fig214_1Form.behavOutcome_append_movesAt fig214_1_H_finite fig214_1_h0 u
    (fun _ => β) fig214_1_hm0 0
  have e1 := fig214_1Form.behavOutcome_append_movesAt fig214_1_H_finite fig214_1_h0 u
    (fun _ => β) fig214_1_hm0 1
  have e00 := fig214_1Form.behavOutcome_append_movesAt fig214_1_H_finite fig214_1_h0 u
    (fun _ => β) fig214_1_hm1 0
  have e01 := fig214_1Form.behavOutcome_append_movesAt fig214_1_H_finite fig214_1_h0 u
    (fun _ => β) fig214_1_hm1 1
  simp only [List.nil_append, List.cons_append, ImperfectGameForm.behavOutcome_nil, one_mul,
    ImperfectGameForm.behavAt, fig214_1_infoOf] at e0 e1 e00 e01
  refine ⟨?_, ?_, e1⟩
  · rw [e00, e0]
  · rw [e01, e0]

/-- Under every pure strategy profile of Figure 214.1 the outcome `(a, b)` has probability zero
(a pure strategy takes the same action at the root and at `(a)`). -/
theorem fig214_1_outcomeProb_ab (s : Profile fig214_1Form.PureStrategy) :
    fig214_1Form.outcomeProb s [0, 1] = 0 := by
  rw [← fig214_1Form.behavOutcome_pureBehav fig214_1_H_finite fig214_1_h0 (fun _ _ => 0) s
    (fig214_1_terminal_iff.mpr (Or.inr (Or.inl rfl)))]
  have hβ : (fun j => fig214_1Form.pureBehav (s j)) = fun _ => fig214_1Form.pureBehav (s ()) := by
    funext j
    rfl
  rw [hβ, (fig214_1_behavOutcome (fun _ _ => 0) _).2.1]
  unfold ImperfectGameForm.pureBehav
  split_ifs with h1 h2 <;> simp_all

/-- A pure strategy of Figure 214.1: always `a`. -/
def fig214_1PureA : fig214_1Form.PureStrategy () := fun S => ⟨0, fig214_1_actionsAt S 0⟩

/-- **Claim** (O&R, §11.4, p. 214). In the game of Figure 214.1 (an information set contains `h`
and `(h, a)`), the behavioral strategy assigning probability `p ∈ (0, 1)` to `a` generates the
outcomes `(a, a)`, `(a, b)` and `b` with probabilities `p²`, `p(1 - p)` and `1 - p`, a
distribution that cannot be duplicated by any mixed strategy: under every mixed strategy
(indeed every weighting of the pure strategies) `(a, b)` has probability `0`, so no mixed
strategy is outcome-equivalent to it. -/
theorem claim_11_4_h {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    fig214_1Form.IsBehavioral () (fig214_1Beh p) ∧
    fig214_1Form.behavOutcome fig214_1_H_finite fig214_1_h0 u (fun _ => fig214_1Beh p) [0, 0] =
      p ^ 2 ∧
    fig214_1Form.behavOutcome fig214_1_H_finite fig214_1_h0 u (fun _ => fig214_1Beh p) [0, 1] =
      p * (1 - p) ∧
    fig214_1Form.behavOutcome fig214_1_H_finite fig214_1_h0 u (fun _ => fig214_1Beh p) [1] =
      1 - p ∧
    (∀ σ s, fig214_1Form.mixedAgainst fig214_1_H_finite fig214_1_h0 u () σ s [0, 1] = 0) ∧
    ∀ σ, ¬ fig214_1Form.OutcomeEquivalent fig214_1_H_finite fig214_1_h0 u () σ (fig214_1Beh p) := by
  obtain ⟨e00, e01, e1⟩ := fig214_1_behavOutcome u (fig214_1Beh p)
  simp only [fig214_1Beh, ↓reduceIte, one_ne_zero] at e00 e01 e1
  have hab : ∀ σ s, fig214_1Form.mixedAgainst fig214_1_H_finite fig214_1_h0 u () σ s [0, 1] = 0 :=
    fun σ s => Finset.sum_eq_zero fun t _ => by rw [fig214_1_outcomeProb_ab, mul_zero]
  refine ⟨fig214_1Beh_isBehavioral hp0.le hp1.le, by rw [e00]; ring, e01, e1, hab,
    fun σ he => ?_⟩
  have h := he (fun _ => fig214_1PureA) [0, 1] (fig214_1_terminal_iff.mpr (Or.inr (Or.inl rfl)))
  have hu : update (fun j => fig214_1Form.pureBehav ((fun _ => fig214_1PureA) j)) ()
      (fig214_1Beh p) = fun _ => fig214_1Beh p := by
    funext j
    cases j
    exact update_self _ _ _
  rw [hu, e01] at h
  have := hab σ (fun _ => fig214_1PureA)
  unfold ImperfectGameForm.mixedAgainst at this
  rw [this] at h
  have : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  linarith

open Classical in
/-- The payoffs of Figure 214.1: `1` after `(a, b)`, `0` after `(a, a)` and `b`. -/
noncomputable def fig214_1Pay : Unit → fig214_1Form.base.form.Terminal → ℝ :=
  fun _ z => if z.1 = Sum.inl [0, 1] then 1 else 0

theorem fig214_1_liftPayoff :
    fig214_1Form.base.liftPayoff (fig214_1Pay ()) [0, 0] = 0 ∧
    fig214_1Form.base.liftPayoff (fig214_1Pay ()) [0, 1] = 1 ∧
    fig214_1Form.base.liftPayoff (fig214_1Pay ()) [1] = 0 := by
  have h1 := fig214_1_terminal_iff.mpr (Or.inl rfl)
  have h2 := fig214_1_terminal_iff.mpr (Or.inr (Or.inl rfl))
  have h3 := fig214_1_terminal_iff.mpr (Or.inr (Or.inr rfl))
  refine ⟨?_, ?_, ?_⟩ <;> simp [ChanceGameForm.liftPayoff, fig214_1Pay, h1, h2, h3]

/-- **Figure 214.1, the payoff of a behavioral strategy** (O&R, p. 216, corrected). With the
payoffs `0`, `1`, `0` of `(a, a)`, `(a, b)`, `b`, the behavioral strategy assigning probability
`p` to `a` yields `p² · 0 + p(1 - p) · 1 + (1 - p) · 0 = p(1 - p)`. -/
theorem fig214_1_behavPayoff (p : ℝ) :
    fig214_1Form.behavPayoff fig214_1_H_finite fig214_1_h0 fig214_1Pay
        (fun _ => fig214_1Beh p) () = p ^ 2 * 0 + p * (1 - p) * 1 + (1 - p) * 0 ∧
    fig214_1Form.behavPayoff fig214_1_H_finite fig214_1_h0 fig214_1Pay
        (fun _ => fig214_1Beh p) () = p * (1 - p) := by
  obtain ⟨e00, e01, e1⟩ := fig214_1_behavOutcome fig214_1Pay (fig214_1Beh p)
  simp only [fig214_1Beh, ↓reduceIte, one_ne_zero] at e00 e01 e1
  obtain ⟨l00, l01, l1⟩ := fig214_1_liftPayoff
  have key : fig214_1Form.behavPayoff fig214_1_H_finite fig214_1_h0 fig214_1Pay
      (fun _ => fig214_1Beh p) () = p ^ 2 * 0 + p * (1 - p) * 1 + (1 - p) * 0 := by
    unfold ImperfectGameForm.behavPayoff
    rw [fig214_1_termSet, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, e00, e01, e1, l00, l01, l1]
    ring
  exact ⟨key, by rw [key]; ring⟩

/-- **Figure 214.1, the printed payoff formula** (O&R, p. 216): the book writes the payoff of the
behavioral strategy as `p · 0 + p · (1 - p) · 1 + (1 - p)² · 0`, but `p` and `(1 - p)²` are not
the probabilities of `(a, a)` and `b` (they are `p²` and `1 - p`, p. 214) when `0 < p < 1`. The
value `p(1 - p)` is unaffected (`fig214_1_behavPayoff`). -/
theorem fig214_1_payoff_weights_printed_false {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    fig214_1Form.behavOutcome fig214_1_H_finite fig214_1_h0 fig214_1Pay
        (fun _ => fig214_1Beh p) [0, 0] ≠ p ∧
    fig214_1Form.behavOutcome fig214_1_H_finite fig214_1_h0 fig214_1Pay
        (fun _ => fig214_1Beh p) [1] ≠ (1 - p) ^ 2 := by
  obtain ⟨e00, -, e1⟩ := fig214_1_behavOutcome fig214_1Pay (fig214_1Beh p)
  simp only [fig214_1Beh, ↓reduceIte, one_ne_zero] at e00 e1
  have hpos : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [e00] at h
    nlinarith
  · rw [e1] at h
    nlinarith

/-- In Figure 214.1 every profile of mixed strategies yields the payoff `0` (`(a, b)` has
probability zero under every pure strategy). -/
theorem fig214_1_mixedPayoff
    (σ : (j : Unit) →
      (fig214_1Form.toMWG fig214_1_H_finite fig214_1_h0 fig214_1Pay).PureStrategy j → ℝ) :
    fig214_1Form.mixedPayoff fig214_1_H_finite fig214_1_h0 fig214_1Pay σ () = 0 := by
  obtain ⟨l00, -, l1⟩ := fig214_1_liftPayoff
  have h01 : fig214_1Form.mixedOutcome fig214_1_H_finite fig214_1_h0 fig214_1Pay σ [0, 1] = 0 := by
    rw [(fig214_1Form.claim_11_4_c fig214_1_H_finite fig214_1_h0 fig214_1Pay σ).1 [0, 1]
      (fig214_1_terminal_iff.mpr (Or.inr (Or.inl rfl)))]
    exact Finset.sum_eq_zero fun t _ => by rw [fig214_1_outcomeProb_ab, mul_zero]
  unfold ImperfectGameForm.mixedPayoff
  rw [fig214_1_termSet, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, l00, l1, h01]
  ring

/-! ### Figure 215.1 (= the right game of Figure 203.1) -/

theorem fig215_mem_H {h : List (Fin 2)} :
    h ∈ fig203_1RightForm.base.form.H ↔ h ∈ fig203_1RightHist :=
  ExtensiveGameForm.mem_ofList (hL := by decide)

theorem fig215_finite : fig203_1RightForm.base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite fig203_1RightHist (by decide) (by decide) _)

theorem fig215_hm0 : MovesAt fig203_1RightForm.base () [] :=
  fig203_1Right_movesAt_iff.mpr (Or.inl rfl)

theorem fig215_hm1 : MovesAt fig203_1RightForm.base () [0] :=
  fig203_1Right_movesAt_iff.mpr (Or.inr (Or.inl rfl))

theorem fig215_hm2 : MovesAt fig203_1RightForm.base () [1] :=
  fig203_1Right_movesAt_iff.mpr (Or.inr (Or.inr rfl))

theorem fig215_h0 : fig203_1RightForm.base.form.IsNonterminal [] := fig215_hm0.1

theorem fig215_infoOf :
    fig203_1RightForm.infoOf fig215_hm2 = fig203_1RightForm.infoOf fig215_hm1 :=
  Subtype.ext rfl

theorem fig215_terminal_iff {z : List (Fin 2)} :
    fig203_1RightForm.base.form.IsFiniteTerminal z ↔
      z = [0, 0] ∨ z = [0, 1] ∨ z = [1, 0] ∨ z = [1, 1] := by
  unfold ExtensiveGameForm.IsFiniteTerminal
  simp only [fig215_mem_H]
  constructor
  · rintro ⟨hz, ht⟩
    have key : ∀ z ∈ fig203_1RightHist, (∀ a : Fin 2, z ++ [a] ∉ fig203_1RightHist) →
        z = [0, 0] ∨ z = [0, 1] ∨ z = [1, 0] ∨ z = [1, 1] := by decide
    exact key z hz ht
  · rintro (rfl | rfl | rfl | rfl) <;> decide

/-- Both actions are available at both information sets of Figure 215.1. -/
theorem fig215_actionsAt (S : fig203_1RightForm.InfoSet ()) (a : Fin 2) :
    a ∈ fig203_1RightForm.actionsAt S.1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  intro h' hh'
  rw [mem_info_ofLists] at hh'
  rw [fig215_mem_H]
  rcases fig203_1Right_movesAt_iff.mp hm with rfl | rfl | rfl <;>
  · revert hh' h' a
    decide

variable (u' : Unit → fig203_1RightForm.base.form.Terminal → ℝ)

/-- The outcome in Figure 215.1 of the behavioral strategy `β`: the history `(x, y)` has
probability `β(∅)(x) · β({L, R})(y)`. -/
theorem fig215_behavOutcome (β : fig203_1RightForm.InfoSet () → Fin 2 → ℝ) (x y : Fin 2) :
    fig203_1RightForm.behavOutcome fig215_finite fig215_h0 u' (fun _ => β) [x, y] =
      β (fig203_1RightForm.infoOf fig215_hm0) x * β (fig203_1RightForm.infoOf fig215_hm1) y := by
  have ex := fig203_1RightForm.behavOutcome_append_movesAt fig215_finite fig215_h0 u'
    (fun _ => β) fig215_hm0 x
  simp only [List.nil_append, ImperfectGameForm.behavOutcome_nil, one_mul,
    ImperfectGameForm.behavAt] at ex
  fin_cases x
  · have e := fig203_1RightForm.behavOutcome_append_movesAt fig215_finite fig215_h0 u'
      (fun _ => β) fig215_hm1 y
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at e
    simp only [Fin.zero_eta, Fin.isValue] at ex ⊢
    rw [e, ex]
  · have e := fig203_1RightForm.behavOutcome_append_movesAt fig215_finite fig215_h0 u'
      (fun _ => β) fig215_hm2 y
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt, fig215_infoOf] at e
    simp only [Fin.mk_one, Fin.isValue] at ex ⊢
    rw [e, ex]

/-- The pure strategy of Figure 215.1 taking the action `c` at both information sets (`LL` for
`c = 0`, `RR` for `c = 1`). -/
def fig215Const (c : Fin 2) : fig203_1RightForm.PureStrategy () :=
  fun S => ⟨c, fig215_actionsAt S c⟩

/-- The outcome of the pure strategy `cc`: the history `(c, c)` with probability one. -/
theorem fig215_outcomeProb_const (c x y : Fin 2) :
    fig203_1RightForm.outcomeProb (fun _ => fig215Const c) [x, y] =
      (if c = x then 1 else 0) * (if c = y then 1 else 0) := by
  rw [← fig203_1RightForm.behavOutcome_pureBehav fig215_finite fig215_h0 (fun _ _ => 0) _
    (fig215_terminal_iff.mpr (by fin_cases x <;> fin_cases y <;> simp))]
  exact fig215_behavOutcome (fun _ _ => 0) _ x y

/-- The mixed strategy of Figure 215.1 choosing `LL` and `RR` with probability `1/2` each. -/
noncomputable def fig215Mixed :
    (fig203_1RightForm.toMWG fig215_finite fig215_h0 u').PureStrategy () → ℝ :=
  fun t => 1 / 2 * MWG.NoncooperativeGames.pureMixed
      (fig203_1RightForm.toMWGStrategy fig215_finite fig215_h0 u' () (fig215Const 0)) t +
    1 / 2 * MWG.NoncooperativeGames.pureMixed
      (fig203_1RightForm.toMWGStrategy fig215_finite fig215_h0 u' () (fig215Const 1)) t

theorem fig215Mixed_isMixed : MWG.NoncooperativeGames.IsMixedStrategy (fig215Mixed u') := by
  have h0 := MWG.NoncooperativeGames.isMixedStrategy_pureMixed
    (fig203_1RightForm.toMWGStrategy fig215_finite fig215_h0 u' () (fig215Const 0))
  have h1 := MWG.NoncooperativeGames.isMixedStrategy_pureMixed
    (fig203_1RightForm.toMWGStrategy fig215_finite fig215_h0 u' () (fig215Const 1))
  refine ⟨fun t => ?_, ?_⟩
  · have := h0.1 t
    have := h1.1 t
    unfold fig215Mixed
    positivity
  · unfold fig215Mixed
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h0.2, h1.2]
    norm_num

/-- The outcome of `½ LL + ½ RR` (against the empty collection of other players' strategies). -/
theorem fig215_mixedAgainst (s : Profile fig203_1RightForm.PureStrategy) (x y : Fin 2) :
    fig203_1RightForm.mixedAgainst fig215_finite fig215_h0 u' () (fig215Mixed u') s [x, y] =
      1 / 2 * ((if 0 = x then 1 else 0) * (if 0 = y then 1 else 0)) +
        1 / 2 * ((if 1 = x then 1 else 0) * (if 1 = y then 1 else 0)) := by
  have hupd : ∀ c : fig203_1RightForm.PureStrategy (), update s () c = fun _ => c :=
    fun c => funext fun j => by cases j; exact update_self _ _ _
  unfold ImperfectGameForm.mixedAgainst fig215Mixed MWG.NoncooperativeGames.pureMixed
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Equiv.symm_apply_apply, hupd,
    fig215_outcomeProb_const]

/-- **Claim** (O&R, §11.4, pp. 215-216). In the game of Figure 215.1 (imperfect recall) the
mixed strategy choosing `LL` and `RR` with probability `1/2` each has the outcome
`(1/2, 0, 0, 1/2)` over `(LL, LR, RL, RR)`. Under a behavioral strategy `((p, 1-p), (q, 1-q))`
the probabilities are `pq`, `p(1-q)`, `(1-p)q`, `(1-p)(1-q)`; `LR` has probability zero only if
`p = 0` or `q = 1`, and then `LL` or `RR` has probability zero. So no behavioral strategy is
outcome-equivalent to the mixed strategy. -/
theorem claim_11_4_l :
    MWG.NoncooperativeGames.IsMixedStrategy (fig215Mixed u') ∧
    (∀ s, fig203_1RightForm.mixedAgainst fig215_finite fig215_h0 u' () (fig215Mixed u') s [0, 0] =
        1 / 2 ∧
      fig203_1RightForm.mixedAgainst fig215_finite fig215_h0 u' () (fig215Mixed u') s [0, 1] = 0 ∧
      fig203_1RightForm.mixedAgainst fig215_finite fig215_h0 u' () (fig215Mixed u') s [1, 0] = 0 ∧
      fig203_1RightForm.mixedAgainst fig215_finite fig215_h0 u' () (fig215Mixed u') s [1, 1] =
        1 / 2) ∧
    (∀ (β : fig203_1RightForm.InfoSet () → Fin 2 → ℝ) x y,
      fig203_1RightForm.behavOutcome fig215_finite fig215_h0 u' (fun _ => β) [x, y] =
      β (fig203_1RightForm.infoOf fig215_hm0) x * β (fig203_1RightForm.infoOf fig215_hm1) y) ∧
    (∀ β, fig203_1RightForm.IsBehavioral () β →
      fig203_1RightForm.behavOutcome fig215_finite fig215_h0 u' (fun _ => β) [0, 1] = 0 →
        fig203_1RightForm.behavOutcome fig215_finite fig215_h0 u' (fun _ => β) [0, 0] = 0 ∨
          fig203_1RightForm.behavOutcome fig215_finite fig215_h0 u' (fun _ => β) [1, 1] = 0) ∧
    ∀ β, fig203_1RightForm.IsBehavioral () β →
      ¬ fig203_1RightForm.OutcomeEquivalent fig215_finite fig215_h0 u' () (fig215Mixed u') β := by
  have hLR : ∀ β, fig203_1RightForm.IsBehavioral () β →
      fig203_1RightForm.behavOutcome fig215_finite fig215_h0 u' (fun _ => β) [0, 1] = 0 →
        fig203_1RightForm.behavOutcome fig215_finite fig215_h0 u' (fun _ => β) [0, 0] = 0 ∨
          fig203_1RightForm.behavOutcome fig215_finite fig215_h0 u' (fun _ => β) [1, 1] = 0 := by
    intro β _ h01
    rw [fig215_behavOutcome] at h01
    rw [fig215_behavOutcome, fig215_behavOutcome]
    rcases mul_eq_zero.mp h01 with h | h
    · left
      rw [h, zero_mul]
    · right
      rw [h, mul_zero]
  have hmix := fun s => fig215_mixedAgainst u' s
  refine ⟨fig215Mixed_isMixed u', fun s => ?_, fig215_behavOutcome u', hLR, fun β hβ he => ?_⟩
  · simp only [hmix]
    norm_num
  · let s0 : Profile fig203_1RightForm.PureStrategy := fun _ => fig215Const 0
    have hu : update (fun j => fig203_1RightForm.pureBehav (s0 j)) () β = fun _ => β :=
      funext fun j => by cases j; exact update_self _ _ _
    have e : ∀ x y : Fin 2,
        fig203_1RightForm.mixedAgainst fig215_finite fig215_h0 u' () (fig215Mixed u') s0 [x, y] =
          fig203_1RightForm.behavOutcome fig215_finite fig215_h0 u' (fun _ => β) [x, y] := by
      intro x y
      rw [← hu]
      exact he s0 [x, y] (fig215_terminal_iff.mpr (by fin_cases x <;> fin_cases y <;> simp))
    have e00 := e 0 0
    have e01 := e 0 1
    have e11 := e 1 1
    simp only [hmix] at e00 e01 e11
    norm_num at e00 e01 e11
    rcases hLR β hβ e01.symm with h | h
    · rw [h] at e00
      norm_num at e00
    · rw [h] at e11
      norm_num at e11

/-! ### Exercise 216.1 -/

/-- The histories of Figure 216.1 (`A = 0`, `B = 1`, `L = 2`, `M = 3`, `R = 4`, `ℓ = 5`,
`r = 6`): player 1 chooses `A` or `B` (`B` ends the game); after `A` player 2 chooses `L` (end),
`M` or `R`; after `(A, M)` and `(A, R)` player 1 chooses `ℓ` or `r`. -/
def fig216Hist : List (List (Fin 7)) :=
  [[], [0], [1], [0, 2], [0, 3], [0, 4], [0, 3, 5], [0, 3, 6], [0, 4, 5], [0, 4, 6]]

/-- The player function of Figure 216.1: player 2 (`1`) moves after `A`, player 1 (`0`)
elsewhere. -/
def fig216Player : List (Fin 7) → Fin 2
  | [0] => 1
  | _ => 0

/-- The histories and player function of Figure 216.1 (no chance moves). -/
noncomputable abbrev fig216Base : ChanceGameForm (Fin 2) (Fin 7) :=
  ofListNoChance fig216Hist (by decide) (by decide) fig216Player

/-- The information sets of Figure 216.1: `{∅}`, `{A}` and `{(A, M), (A, R)}`. -/
def fig216Info : List (Fin 7) → List (List (Fin 7))
  | [] => [[]]
  | [0] => [[0]]
  | [0, 3] => [[0, 3], [0, 4]]
  | [0, 4] => [[0, 3], [0, 4]]
  | _ => []

/-- **Figure 216.1** (O&R, p. 216): the extensive game form of Exercise 216.1. -/
noncomputable abbrev fig216Form : ImperfectGameForm (Fin 2) (Fin 7) :=
  ofLists fig216Base fig216Hist (fun h => some (fig216Player h)) (fun _ => Iff.rfl)
    (fun _ => rfl) fig216Info (by decide)

theorem fig216_mem_H {h : List (Fin 7)} : h ∈ fig216Form.base.form.H ↔ h ∈ fig216Hist :=
  ExtensiveGameForm.mem_ofList (hL := by decide)

theorem fig216_finite : fig216Form.base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite fig216Hist (by decide) (by decide) _)

theorem fig216_movesAt_iff {i : Fin 2} {h : List (Fin 7)} :
    MovesAt fig216Form.base i h ↔
      (h = [] ∧ i = 0) ∨ (h = [0] ∧ i = 1) ∨ (h = [0, 3] ∧ i = 0) ∨ (h = [0, 4] ∧ i = 0) := by
  rw [movesAt_iff_list (L := fig216Hist) (P := fun h => some (fig216Player h))
    (fun _ => Iff.rfl) (fun _ => rfl)]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, ha, hp⟩
    revert h
    revert i
    decide
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

theorem fig216_hm0 : MovesAt fig216Form.base 0 [] := fig216_movesAt_iff.mpr (Or.inl ⟨rfl, rfl⟩)

theorem fig216_hmA : MovesAt fig216Form.base 1 [0] :=
  fig216_movesAt_iff.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))

theorem fig216_hmM : MovesAt fig216Form.base 0 [0, 3] :=
  fig216_movesAt_iff.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

theorem fig216_hmR : MovesAt fig216Form.base 0 [0, 4] :=
  fig216_movesAt_iff.mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))

theorem fig216_h0 : fig216Form.base.form.IsNonterminal [] := fig216_hm0.1

theorem fig216_infoOf : fig216Form.infoOf fig216_hmR = fig216Form.infoOf fig216_hmM :=
  Subtype.ext rfl

theorem fig216_terminal_iff {z : List (Fin 7)} :
    fig216Form.base.form.IsFiniteTerminal z ↔
      z = [1] ∨ z = [0, 2] ∨ z = [0, 3, 5] ∨ z = [0, 3, 6] ∨ z = [0, 4, 5] ∨ z = [0, 4, 6] := by
  unfold ExtensiveGameForm.IsFiniteTerminal
  simp only [fig216_mem_H]
  constructor
  · rintro ⟨hz, ht⟩
    have key : ∀ z ∈ fig216Hist, (∀ a : Fin 7, z ++ [a] ∉ fig216Hist) →
        z = [1] ∨ z = [0, 2] ∨ z = [0, 3, 5] ∨ z = [0, 3, 6] ∨ z = [0, 4, 5] ∨
          z = [0, 4, 6] := by decide
    exact key z hz ht
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

theorem fig216_nil_mem : ([] : List (Fin 7)) ∈ (fig216Form.infoOf fig216_hm0).1 := by
  change ([] : List (Fin 7)) ∈ fig216Info []
  decide

theorem fig216_nil_not_mem : ([] : List (Fin 7)) ∉ (fig216Form.infoOf fig216_hmM).1 :=
  fun h => absurd (show ([] : List (Fin 7)) ∈ fig216Info [0, 3] from h) (by decide)

/-- Player 1's information sets: `{∅}` (where `A(∅) = {A, B}`) and `{(A, M), (A, R)}` (where the
actions are `ℓ` and `r`); the first contains `∅`, the second does not. -/
theorem fig216_infoSet (S : fig216Form.InfoSet 0) :
    S = fig216Form.infoOf fig216_hm0 ∨ S = fig216Form.infoOf fig216_hmM := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases fig216_movesAt_iff.mp hm with ⟨rfl, -⟩ | ⟨-, h1⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact Or.inl rfl
  · exact absurd h1 (by decide)
  · exact Or.inr rfl
  · exact Or.inr (Subtype.ext rfl)

theorem fig216_actionsAt_iff (S : fig216Form.InfoSet 0) (a : Fin 7) :
    a ∈ fig216Form.actionsAt S.1 ↔
      ([] ∈ S.1 ∧ (a = 0 ∨ a = 1)) ∨ ([] ∉ S.1 ∧ (a = 5 ∨ a = 6)) := by
  rcases fig216_infoSet S with rfl | rfl
  · have hm := fig216_nil_mem
    simp only [hm, true_and, not_true_eq_false, false_and, or_false]
    change a ∈ fig216Form.actionsAt (fig216Form.info []) ↔ _
    rw [fig216Form.actionsAt_info fig216_hm0, ExtensiveGameForm.mem_actionSet, fig216_mem_H]
    revert a
    decide
  · have hm := fig216_nil_not_mem
    simp only [hm, false_and, not_false_eq_true, true_and, false_or]
    change a ∈ fig216Form.actionsAt (fig216Form.info [0, 3]) ↔ _
    rw [fig216Form.actionsAt_info fig216_hmM, ExtensiveGameForm.mem_actionSet, fig216_mem_H]
    revert a
    decide

/-- Player 1's own factor along the terminal histories of Figure 216.1, for any behavioral
strategy `β`: `β(∅)(B)` at `B`, `β(∅)(A)` at `(A, L)`, and `β(∅)(A) · β({(A,M),(A,R)})(d)` at
`(A, M, d)` and `(A, R, d)`. -/
theorem fig216_behavWeight (u : Fin 2 → fig216Form.base.form.Terminal → ℝ)
    (β : fig216Form.InfoSet 0 → Fin 7 → ℝ) :
    fig216Form.behavWeight fig216_finite fig216_h0 u 0 β [1] =
        β (fig216Form.infoOf fig216_hm0) 1 ∧
    fig216Form.behavWeight fig216_finite fig216_h0 u 0 β [0, 2] =
        β (fig216Form.infoOf fig216_hm0) 0 ∧
    (∀ d, fig216Form.behavWeight fig216_finite fig216_h0 u 0 β [0, 3, d] =
        β (fig216Form.infoOf fig216_hm0) 0 * β (fig216Form.infoOf fig216_hmM) d) ∧
    (∀ d, fig216Form.behavWeight fig216_finite fig216_h0 u 0 β [0, 4, d] =
        β (fig216Form.infoOf fig216_hm0) 0 * β (fig216Form.infoOf fig216_hmM) d) := by
  have hn1 : ¬ MovesAt fig216Form.base 0 [0] := fun h => by
    have := (fig216_hmA.unique h)
    exact absurd this (by decide)
  have w : ∀ a, fig216Form.behavWeight fig216_finite fig216_h0 u 0 β [a] =
      β (fig216Form.infoOf fig216_hm0) a := by
    intro a
    have := fig216Form.behavWeight_append_movesAt fig216_finite fig216_h0 u β fig216_hm0 a
    simpa [ImperfectGameForm.behavWeight_nil, ImperfectGameForm.behavAt] using this
  have w0 : ∀ c, fig216Form.behavWeight fig216_finite fig216_h0 u 0 β [0, c] =
      β (fig216Form.infoOf fig216_hm0) 0 := by
    intro c
    have := fig216Form.behavWeight_append_of_not fig216_finite fig216_h0 u β fig216_hmA.1 hn1 c
    simp only [List.cons_append, List.nil_append] at this
    rw [this, w]
  refine ⟨w 1, w0 2, fun d => ?_, fun d => ?_⟩
  · have := fig216Form.behavWeight_append_movesAt fig216_finite fig216_h0 u β fig216_hmM d
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at this
    rw [this, w0]
  · have := fig216Form.behavWeight_append_movesAt fig216_finite fig216_h0 u β fig216_hmR d
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt, fig216_infoOf]
      at this
    rw [this, w0]

open Classical in
/-- Player 1's pure strategy taking `x ∈ {A, B}` at `∅` and `y ∈ {ℓ, r}` at
`{(A, M), (A, R)}`. -/
noncomputable def fig216Pure (x y : Fin 7) (hx : x = 0 ∨ x = 1) (hy : y = 5 ∨ y = 6) :
    fig216Form.PureStrategy 0 :=
  fun S => if h : [] ∈ S.1 then ⟨x, (fig216_actionsAt_iff S x).mpr (Or.inl ⟨h, hx⟩)⟩
    else ⟨y, (fig216_actionsAt_iff S y).mpr (Or.inr ⟨h, hy⟩)⟩

theorem fig216Pure_apply (x y : Fin 7) (hx : x = 0 ∨ x = 1) (hy : y = 5 ∨ y = 6) :
    (fig216Pure x y hx hy (fig216Form.infoOf fig216_hm0)).1 = x ∧
      (fig216Pure x y hx hy (fig216Form.infoOf fig216_hmM)).1 = y := by
  constructor
  · simp [fig216Pure, fig216_nil_mem]
  · simp [fig216Pure, fig216_nil_not_mem]

open Classical in
/-- The behavioral strategy of player 1 answering Exercise 216.1: `A` and `B` with probability
`1/2` each at `∅`, and `ℓ` with probability `1` at `{(A, M), (A, R)}`. -/
noncomputable def fig216Beh : fig216Form.InfoSet 0 → Fin 7 → ℝ :=
  fun S a => if [] ∈ S.1 then (if a = 0 ∨ a = 1 then 1 / 2 else 0) else (if a = 5 then 1 else 0)

theorem fig216Beh_isBehavioral : fig216Form.IsBehavioral 0 fig216Beh := by
  intro S
  refine ⟨fun a => ?_, fun a ha => ?_, ?_⟩
  · unfold fig216Beh
    split_ifs <;> norm_num
  · rw [fig216_actionsAt_iff] at ha
    unfold fig216Beh
    by_cases hS : [] ∈ S.1
    · have : ¬ (a = 0 ∨ a = 1) := fun h => ha (Or.inl ⟨hS, h⟩)
      simp only [hS, this, ↓reduceIte]
    · have : ¬ a = 5 := fun h => ha (Or.inr ⟨hS, Or.inl h⟩)
      simp only [hS, this, ↓reduceIte]
  · unfold fig216Beh
    by_cases hS : [] ∈ S.1
    · simp only [hS, ↓reduceIte]
      rw [Fin.sum_univ_seven]
      norm_num
    · simp only [hS, ↓reduceIte]
      rw [Fin.sum_univ_seven]
      norm_num

variable (u'' : Fin 2 → fig216Form.base.form.Terminal → ℝ)

/-- Player 1's mixed strategy of Exercise 216.1: `(B, r)` with probability `0.4`, `(B, ℓ)` with
probability `0.1` and `(A, ℓ)` with probability `0.5`. -/
noncomputable def fig216Mixed :
    (fig216Form.toMWG fig216_finite fig216_h0 u'').PureStrategy 0 → ℝ :=
  fun t => 2 / 5 * MWG.NoncooperativeGames.pureMixed (fig216Form.toMWGStrategy fig216_finite
      fig216_h0 u'' 0 (fig216Pure 1 6 (Or.inr rfl) (Or.inr rfl))) t +
    (1 / 10 * MWG.NoncooperativeGames.pureMixed (fig216Form.toMWGStrategy fig216_finite
      fig216_h0 u'' 0 (fig216Pure 1 5 (Or.inr rfl) (Or.inl rfl))) t +
    1 / 2 * MWG.NoncooperativeGames.pureMixed (fig216Form.toMWGStrategy fig216_finite
      fig216_h0 u'' 0 (fig216Pure 0 5 (Or.inl rfl) (Or.inl rfl))) t)

theorem fig216Mixed_isMixed : MWG.NoncooperativeGames.IsMixedStrategy (fig216Mixed u'') := by
  have h1 := MWG.NoncooperativeGames.isMixedStrategy_pureMixed (fig216Form.toMWGStrategy
    fig216_finite fig216_h0 u'' 0 (fig216Pure 1 6 (Or.inr rfl) (Or.inr rfl)))
  have h2 := MWG.NoncooperativeGames.isMixedStrategy_pureMixed (fig216Form.toMWGStrategy
    fig216_finite fig216_h0 u'' 0 (fig216Pure 1 5 (Or.inr rfl) (Or.inl rfl)))
  have h3 := MWG.NoncooperativeGames.isMixedStrategy_pureMixed (fig216Form.toMWGStrategy
    fig216_finite fig216_h0 u'' 0 (fig216Pure 0 5 (Or.inl rfl) (Or.inl rfl)))
  refine ⟨fun t => ?_, ?_⟩
  · have := h1.1 t
    have := h2.1 t
    have := h3.1 t
    unfold fig216Mixed
    positivity
  · unfold fig216Mixed
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, h1.2, h2.2, h3.2]
    norm_num

/-- The weight `π₁(z)` of the mixed strategy of Exercise 216.1. -/
theorem fig216Mixed_weight (z : List (Fin 7)) :
    fig216Form.mixedWeight fig216_finite fig216_h0 u'' (fig216Mixed u'') z =
      2 / 5 * fig216Form.behavWeight fig216_finite fig216_h0 u'' 0
          (fig216Form.pureBehav (fig216Pure 1 6 (Or.inr rfl) (Or.inr rfl))) z +
        (1 / 10 * fig216Form.behavWeight fig216_finite fig216_h0 u'' 0
          (fig216Form.pureBehav (fig216Pure 1 5 (Or.inr rfl) (Or.inl rfl))) z +
        1 / 2 * fig216Form.behavWeight fig216_finite fig216_h0 u'' 0
          (fig216Form.pureBehav (fig216Pure 0 5 (Or.inl rfl) (Or.inl rfl))) z) := by
  rw [fig216Form.mixedWeight_eq_sum]
  unfold fig216Mixed MWG.NoncooperativeGames.pureMixed
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Equiv.symm_apply_apply]

/-- **Exercise 216.1** (O&R, p. 216). In the game form of Figure 216.1, the behavioral strategy of
player 1 equivalent to her mixed strategy `0.4 (B, r) + 0.1 (B, ℓ) + 0.5 (A, ℓ)` assigns
probability `1/2` to each of `A` and `B` at the start and probability `1` to `ℓ` at her
information set `{(A, M), (A, R)}`: it is a behavioral strategy, outcome-equivalent to the mixed
strategy (the same outcome against every pure strategy of player 2). -/
theorem exercise_216_1 :
    MWG.NoncooperativeGames.IsMixedStrategy (fig216Mixed u'') ∧
    fig216Form.IsBehavioral 0 fig216Beh ∧
    fig216Form.OutcomeEquivalent fig216_finite fig216_h0 u'' 0 (fig216Mixed u'') fig216Beh ∧
    fig216Beh (fig216Form.infoOf fig216_hm0) 0 = 1 / 2 ∧
    fig216Beh (fig216Form.infoOf fig216_hm0) 1 = 1 / 2 ∧
    fig216Beh (fig216Form.infoOf fig216_hmM) 5 = 1 ∧
    fig216Beh (fig216Form.infoOf fig216_hmM) 6 = 0 := by
  have b0 := fig216_nil_mem
  have b1 := fig216_nil_not_mem
  refine ⟨fig216Mixed_isMixed u'', fig216Beh_isBehavioral,
    fig216Form.outcomeEquivalent_of_weight fig216_finite fig216_h0 u'' fun z hz => ?_,
    by simp [fig216Beh, b0], by simp [fig216Beh, b0], by simp [fig216Beh, b1],
    by simp [fig216Beh, b1]⟩
  rw [fig216Mixed_weight]
  obtain ⟨p1, p2, p3, p4⟩ := fig216_behavWeight u'' fig216Beh
  obtain ⟨a1, a2, a3, a4⟩ := fig216_behavWeight u''
    (fig216Form.pureBehav (fig216Pure 1 6 (Or.inr rfl) (Or.inr rfl)))
  obtain ⟨c1, c2, c3, c4⟩ := fig216_behavWeight u''
    (fig216Form.pureBehav (fig216Pure 1 5 (Or.inr rfl) (Or.inl rfl)))
  obtain ⟨d1, d2, d3, d4⟩ := fig216_behavWeight u''
    (fig216Form.pureBehav (fig216Pure 0 5 (Or.inl rfl) (Or.inl rfl)))
  obtain ⟨x1, y1⟩ := fig216Pure_apply 1 6 (Or.inr rfl) (Or.inr rfl)
  obtain ⟨x2, y2⟩ := fig216Pure_apply 1 5 (Or.inr rfl) (Or.inl rfl)
  obtain ⟨x3, y3⟩ := fig216Pure_apply 0 5 (Or.inl rfl) (Or.inl rfl)
  rcases fig216_terminal_iff.mp hz with rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [p1, p2, p3, p4, a1, a2, a3, a4, c1, c2, c3, c4, d1, d2, d3, d4,
    ImperfectGameForm.pureBehav, x1, y1, x2, y2, x3, y3, fig216Beh, b0, b1] <;> norm_num

/-- Player 2's pure strategy `M` in Figure 216.1. -/
def fig216P2M : fig216Form.PureStrategy 1 := fun S => ⟨3, by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases fig216_movesAt_iff.mp hm with ⟨-, h1⟩ | ⟨rfl, -⟩ | ⟨-, h1⟩ | ⟨-, h1⟩
  · exact absurd h1 (by decide)
  · intro h' hh'
    rw [mem_info_ofLists] at hh'
    rw [fig216_mem_H]
    revert hh' h'
    decide
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)⟩

/-- A profile in which player 2 plays `M`. -/
noncomputable def fig216ProfM : Profile fig216Form.PureStrategy :=
  update (fun j => fig216Form.somePure j) 1 fig216P2M

/-- Against `M`, the others' factor is `1` along `B`, `(A, M, ℓ)` and `(A, M, r)`. -/
theorem fig216_othersWeight (z : List (Fin 7)) (hz : z = [1] ∨ z = [0, 3, 5] ∨ z = [0, 3, 6]) :
    fig216Form.othersWeight fig216_finite fig216_h0 u'' 0 fig216ProfM z = 1 := by
  have hs1 : fig216ProfM 1 = fig216P2M := update_self _ _ _
  have n1 : ¬ MovesAt fig216Form.base 1 [] := fun h => absurd (fig216_hm0.unique h) (by decide)
  have n13 : ¬ MovesAt fig216Form.base 1 [0, 3] :=
    fun h => absurd (fig216_hmM.unique h) (by decide)
  have c1 := (fig216Form.chanceWeight_append fig216_finite fig216_h0 u'' (h := []) 1).2 0
    fig216_hm0
  have c0 := (fig216Form.chanceWeight_append fig216_finite fig216_h0 u'' (h := []) 0).2 0
    fig216_hm0
  have c03 := (fig216Form.chanceWeight_append fig216_finite fig216_h0 u'' (h := [0]) 3).2 1
    fig216_hmA
  have c035 := fun d => (fig216Form.chanceWeight_append fig216_finite fig216_h0 u''
    (h := [0, 3]) d).2 0 fig216_hmM
  have w1 := fig216Form.behavWeight_append_of_not fig216_finite fig216_h0 u''
    (fig216Form.pureBehav (fig216ProfM 1)) fig216_h0 n1 1
  have w0 := fig216Form.behavWeight_append_of_not fig216_finite fig216_h0 u''
    (fig216Form.pureBehav (fig216ProfM 1)) fig216_h0 n1 0
  have w03 := fig216Form.behavWeight_append_movesAt fig216_finite fig216_h0 u''
    (fig216Form.pureBehav (fig216ProfM 1)) fig216_hmA 3
  have w035 := fun d => fig216Form.behavWeight_append_of_not fig216_finite fig216_h0 u''
    (fig216Form.pureBehav (fig216ProfM 1)) fig216_hmM.1 n13 d
  simp only [List.nil_append, List.cons_append] at c1 c0 c03 c035 w1 w0 w03 w035
  have cnil : fig216Form.chanceWeight fig216_finite fig216_h0 u'' [] = 1 := rfl
  have wnil := fig216Form.behavWeight_nil fig216_finite fig216_h0 u'' 1
    (fig216Form.pureBehav (fig216ProfM 1))
  have hp : (fig216Form.pureBehav (fig216ProfM 1)) (fig216Form.infoOf fig216_hmA) 3 = 1 := by
    rw [hs1]
    simp [ImperfectGameForm.pureBehav, fig216P2M]
  unfold ImperfectGameForm.othersWeight
  rw [Fin.prod_univ_two]
  simp only [Fin.isValue, ↓reduceIte, one_mul, one_ne_zero]
  rcases hz with rfl | rfl | rfl
  · rw [c1, cnil, w1, wnil, one_mul]
  · rw [c035, c03, c0, cnil, w035, w03, w0, wnil, ImperfectGameForm.behavAt, hp]
    norm_num
  · rw [c035, c03, c0, cnil, w035, w03, w0, wnil, ImperfectGameForm.behavAt, hp]
    norm_num

/-- **Exercise 216.1** (O&R, p. 216), uniqueness: the behavioral strategy of `exercise_216_1` is
the only behavioral strategy of player 1 outcome-equivalent to the mixed strategy
`0.4 (B, r) + 0.1 (B, ℓ) + 0.5 (A, ℓ)` (already against player 2's `M`). -/
theorem exercise_216_1_unique {β : fig216Form.InfoSet 0 → Fin 7 → ℝ}
    (hβ : fig216Form.IsBehavioral 0 β)
    (he : fig216Form.OutcomeEquivalent fig216_finite fig216_h0 u'' 0 (fig216Mixed u'') β) :
    β = fig216Beh := by
  have b0 := fig216_nil_mem
  have b1 := fig216_nil_not_mem
  have key : ∀ z, (z = [1] ∨ z = [0, 3, 5] ∨ z = [0, 3, 6]) →
      fig216Form.mixedWeight fig216_finite fig216_h0 u'' (fig216Mixed u'') z =
        fig216Form.behavWeight fig216_finite fig216_h0 u'' 0 β z := by
    intro z hz
    have hz' : fig216Form.base.form.IsFiniteTerminal z := fig216_terminal_iff.mpr (by
      rcases hz with rfl | rfl | rfl <;> simp)
    have := ImperfectGameForm.OutcomeEquivalent.weight_mul _ _ _ _ he fig216ProfM hz'
    rwa [fig216_othersWeight u'' z hz, mul_one, mul_one] at this
  obtain ⟨p1, -, p3, -⟩ := fig216_behavWeight u'' β
  obtain ⟨a1, -, a3, -⟩ := fig216_behavWeight u''
    (fig216Form.pureBehav (fig216Pure 1 6 (Or.inr rfl) (Or.inr rfl)))
  obtain ⟨c1, -, c3, -⟩ := fig216_behavWeight u''
    (fig216Form.pureBehav (fig216Pure 1 5 (Or.inr rfl) (Or.inl rfl)))
  obtain ⟨d1, -, d3, -⟩ := fig216_behavWeight u''
    (fig216Form.pureBehav (fig216Pure 0 5 (Or.inl rfl) (Or.inl rfl)))
  obtain ⟨x1, y1⟩ := fig216Pure_apply 1 6 (Or.inr rfl) (Or.inr rfl)
  obtain ⟨x2, y2⟩ := fig216Pure_apply 1 5 (Or.inr rfl) (Or.inl rfl)
  obtain ⟨x3, y3⟩ := fig216Pure_apply 0 5 (Or.inl rfl) (Or.inl rfl)
  have k1 := key [1] (Or.inl rfl)
  have k5 := key [0, 3, 5] (Or.inr (Or.inl rfl))
  have k6 := key [0, 3, 6] (Or.inr (Or.inr rfl))
  rw [fig216Mixed_weight] at k1 k5 k6
  simp only [p1, p3, a1, a3, c1, c3, d1, d3, ImperfectGameForm.pureBehav, x1, y1, x2, y2, x3,
    y3] at k1 k5 k6
  norm_num at k1 k5 k6
  have z0 : ∀ a, ¬ (a = 0 ∨ a = 1) → β (fig216Form.infoOf fig216_hm0) a = 0 :=
    fun a ha => (hβ _).2.1 a fun h => ha (by
      rcases (fig216_actionsAt_iff _ a).mp h with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd b0 h)
  have z1 : ∀ a, ¬ (a = 5 ∨ a = 6) → β (fig216Form.infoOf fig216_hmM) a = 0 :=
    fun a ha => (hβ _).2.1 a fun h => ha (by
      rcases (fig216_actionsAt_iff _ a).mp h with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h b1
      · exact h)
  have sum0 := (hβ (fig216Form.infoOf fig216_hm0)).2.2
  rw [Fin.sum_univ_seven, z0 2 (by decide), z0 3 (by decide), z0 4 (by decide),
    z0 5 (by decide), z0 6 (by decide)] at sum0
  have e0 : β (fig216Form.infoOf fig216_hm0) 0 = 1 / 2 := by linarith
  rw [e0] at k5 k6
  have e5 : β (fig216Form.infoOf fig216_hmM) 5 = 1 := by linarith
  have e6 : β (fig216Form.infoOf fig216_hmM) 6 = 0 := k6.resolve_left (by norm_num)
  funext S a
  rcases fig216_infoSet S with rfl | rfl
  · simp only [fig216Beh, b0, ↓reduceIte]
    fin_cases a <;> simp [e0, z0, ← k1]
  · simp only [fig216Beh, b1, ↓reduceIte]
    fin_cases a <;> simp [e5, e6, z1]

end OR.ImperfectInformation
