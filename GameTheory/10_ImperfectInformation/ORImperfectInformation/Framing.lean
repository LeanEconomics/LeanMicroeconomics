/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORImperfectInformation.EquivalenceExamples
import ORMixedCorrelatedEvolutionary.FiniteExamples

/-!
# Framing effects and the equivalence of extensive games (O&R §11.3, pp. 209-212)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 11, §11.3 and Figure 212.1.

## The games of Figure 212.1

Actions are numbered `left = ℓ = 0`, `right = r = 1`; players 1, 2 are `0`, `1`; the letter of a
terminal history is player 1's payoff (a natural number; player 2's payoff is its negative,
`fig212Pay`).

* `fig212TopForm` (top game): chance chooses `left` or `right` with probability `1/2` each;
  after `right` player 1, informed, chooses `ℓ` or `r`; player 2, who learns nothing, chooses
  `ℓ` or `r` (one information set `{left, (right, ℓ), (right, r)}`).
* `fig212MidForm` (middle game): as the top game, but player 1 also moves after `left`, with
  the information set `{left, right}` (she is not informed of chance's move), and her move after
  `left` does not affect the outcome.
* `fig212Bottom` (bottom game): the strategic game `[[(4, -4), (0, 0)], [(3, -3), (1, -1)]]`.

## Results

* **Claim 11.3.a.** The middle game is the top game with a superfluous move added
  (`IsSuperfluous`, Equivalence.lean), so the two are equivalent according to the principles of
  §11.2 and have the same reduced strategic form; the bottom game is the strategic form of each
  (`IsIsomorphic`, strategies identified with the action at the player's single information
  set), and it is zero-sum (strictly competitive).
* **Claim 11.3.b.** In the mixed extension of the bottom game the security level of player 1's
  mixed strategy `x` is `1 - x(ℓ)`: the pure strategy `r` is the unique maxminimizer, with
  value `1`; among pure strategies too `r` is the only maxminimizer.
* **Claim 11.3.c.** In the top game, from the history `right` player 1's expected payoff is
  that of the conditional zero-sum game `[[2, 0], [0, 2]]` (`fig212Cond`), and her overall
  payoff is `½ · (6 or 0) + ½ · (conditional payoff)`. In the conditional game the security
  level of `x` is `1 - |2 x(ℓ) - 1|`: `(1/2, 1/2)` is the unique maxminimizer. This
  prescription differs from that of the strategic form: there `(1/2, 1/2)` guarantees only
  `1/2 < 1`.
* **Claim 11.3.d** (framing effects, Tversky and Kahneman) is verbal.
-/

namespace OR.ImperfectInformation

open Kreps.ChoicePreferenceUtility OR.StrategicGames OR.PerfectInformation Function

variable {N A : Type*}

/-! ### Two general facts used for explicit games -/

/-- At a history `h` of player `i` the expected value under a pure profile continues from
`(h, sᵢ(Iᵢ(h)))`. -/
theorem framing_expectFrom_movesAt (F : ImperfectGameForm N A)
    (hF : F.base.form.HasFiniteHorizon) (s : Profile F.PureStrategy) (w : List A → ℝ) {i : N}
    {h : List A} (hm : MovesAt F.base i h) :
    F.base.expectFrom (F.toHistProfile s) w h =
      F.base.expectFrom (F.toHistProfile s) w (h ++ [(s i (F.infoOf hm)).1]) := by
  rw [F.base.expectFrom_player hF _ w hm.1 (by rw [hm.2]; exact Option.some_ne_none _),
    F.act_toHistProfile s hm]

/-- The expected value of a function of the letters is computed by the recursion
`expectFrom` from the empty history. -/
theorem framing_expect_out {O : Type*} (X : LabeledForm N O) (s : Profile X.form.PureStrategy)
    (w : O → ℝ) :
    lotteryExpect (X.out s) w =
      X.form.base.expectFrom (X.form.toHistProfile s) (fun l => w (X.lab l)) [] := by
  change lotteryExpect ((X.form.base.histLottery (X.form.toHistProfile s) []).map X.lab) w = _
  rw [lotteryExpect_map (S := X.finite.toFinset) fun l hl => X.finite.mem_toFinset.mpr
    (X.form.base.mem_support_histLottery _ X.form.base.form.nil_mem hl).1]
  rfl

/-- A player with a single information set `Iᵢ(h₀)`, after which every action is available:
her pure strategies are the actions. -/
def framingStrategyEquiv (F : ImperfectGameForm N A) {i : N} {h₀ : List A}
    (hm : MovesAt F.base i h₀) (hu : ∀ h, MovesAt F.base i h → F.info h = F.info h₀)
    (hall : ∀ a, h₀ ++ [a] ∈ F.base.form.H) : F.PureStrategy i ≃ A where
  toFun s := (s (F.infoOf hm)).1
  invFun a S := ⟨a, by
    obtain ⟨S, h, hh, rfl⟩ := S
    change a ∈ F.actionsAt (F.info h)
    rw [hu h hh, F.actionsAt_info hm]
    exact hall a⟩
  left_inv s := by
    funext S
    obtain ⟨S, h, hh, rfl⟩ := S
    exact Subtype.ext (congrArg (fun S => (s S).1) (Subtype.ext (hu h hh).symm))
  right_inv _ := rfl

/-- Under `framingStrategyEquiv`, the action at any history of the player is the strategy's
image. -/
theorem framingStrategyEquiv_apply (F : ImperfectGameForm N A) {i : N} {h₀ : List A}
    (hm : MovesAt F.base i h₀) (hu : ∀ h, MovesAt F.base i h → F.info h = F.info h₀)
    (hall : ∀ a, h₀ ++ [a] ∈ F.base.form.H) (s : F.PureStrategy i) {h : List A}
    (hm' : MovesAt F.base i h) :
    (s (F.infoOf hm')).1 = framingStrategyEquiv F hm hu hall s :=
  congrArg (fun S => (s S).1) (Subtype.ext (hu h hm'))

/-! ### The top game of Figure 212.1 -/

/-- The histories of the top game of Figure 212.1 (`left = ℓ = 0`, `right = r = 1`). -/
def fig212TopHist : List (List (Fin 2)) :=
  [[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]]

/-- The player function of the top game: chance at the root, player 1 (`0`) after `right`,
player 2 (`1`) after `left`, `(right, ℓ)` and `(right, r)`. -/
def fig212TopPlayer : List (Fin 2) → Option (Fin 2)
  | [] => none
  | [1] => some 0
  | _ => some 1

/-- The top game of Figure 212.1 as a game form with chance moves: chance chooses `left` and
`right` with probability `1/2` each. -/
noncomputable abbrev fig212TopBase : ChanceGameForm (Fin 2) (Fin 2) where
  form := ExtensiveGameForm.ofList fig212TopHist (by decide) (by decide) fig212TopPlayer
  chance _ _ := PMF.uniformOfFintype (Fin 2)
  chance_mem h hc a ha := by
    clear ha
    obtain ⟨⟨⟨y, hy, rfl⟩, -⟩, hp⟩ := hc
    have key : ∀ a, ∀ h ∈ fig212TopHist, fig212TopPlayer h = none →
        h ++ [a] ∈ fig212TopHist := by decide
    exact ExtensiveGameForm.mem_ofList.mpr (key a h hy hp)

/-- The information sets of the top game: `{right}` for player 1, and
`{left, (right, ℓ), (right, r)}` for player 2. -/
def fig212TopInfo : List (Fin 2) → List (List (Fin 2))
  | [1] => [[1]]
  | [0] => [[0], [1, 0], [1, 1]]
  | [1, 0] => [[0], [1, 0], [1, 1]]
  | [1, 1] => [[0], [1, 0], [1, 1]]
  | _ => []

/-- **Figure 212.1, top** (O&R, p. 212): the game form. -/
noncomputable abbrev fig212TopForm : ImperfectGameForm (Fin 2) (Fin 2) :=
  ofLists fig212TopBase fig212TopHist fig212TopPlayer (fun _ => Iff.rfl) (fun _ => rfl)
    fig212TopInfo (by decide)

/-- The letters of the top game: player 1's payoff `6` after `(left, ℓ)`, `2` after
`(right, ℓ, ℓ)` and `(right, r, r)`, `0` otherwise. -/
def fig212TopLab : List (Fin 2) → ℕ
  | [0, 0] => 6
  | [1, 0, 0] => 2
  | [1, 1, 1] => 2
  | _ => 0

theorem fig212Top_finite : fig212TopBase.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite fig212TopHist (by decide) (by decide) _)

/-- **Figure 212.1, top** (O&R, p. 212), with its letters. -/
noncomputable abbrev fig212Top : LabeledForm (Fin 2) ℕ :=
  ⟨Fin 2, fig212TopForm, fig212TopLab, fig212Top_finite⟩

/-! ### The middle game of Figure 212.1 -/

/-- The histories of the middle game of Figure 212.1. -/
def fig212MidHist : List (List (Fin 2)) :=
  [[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1],
    [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]]

/-- The player function of the middle game: chance at the root, player 1 after each move of
chance, player 2 after each move of player 1. -/
def fig212MidPlayer : List (Fin 2) → Option (Fin 2)
  | [] => none
  | [_] => some 0
  | _ => some 1

/-- The middle game of Figure 212.1 as a game form with chance moves. -/
noncomputable abbrev fig212MidBase : ChanceGameForm (Fin 2) (Fin 2) where
  form := ExtensiveGameForm.ofList fig212MidHist (by decide) (by decide) fig212MidPlayer
  chance _ _ := PMF.uniformOfFintype (Fin 2)
  chance_mem h hc a ha := by
    clear ha
    obtain ⟨⟨⟨y, hy, rfl⟩, -⟩, hp⟩ := hc
    have key : ∀ a, ∀ h ∈ fig212MidHist, fig212MidPlayer h = none →
        h ++ [a] ∈ fig212MidHist := by decide
    exact ExtensiveGameForm.mem_ofList.mpr (key a h hy hp)

/-- The information sets of the middle game: `{left, right}` for player 1 (she is not informed
of chance's move) and all four histories of length two for player 2. -/
def fig212MidInfo : List (Fin 2) → List (List (Fin 2))
  | [_] => [[0], [1]]
  | [_, _] => [[0, 0], [0, 1], [1, 0], [1, 1]]
  | _ => []

/-- **Figure 212.1, middle** (O&R, p. 212): the game form. -/
noncomputable abbrev fig212MidForm : ImperfectGameForm (Fin 2) (Fin 2) :=
  ofLists fig212MidBase fig212MidHist fig212MidPlayer (fun _ => Iff.rfl) (fun _ => rfl)
    fig212MidInfo (by decide)

/-- The letters of the middle game: after `left` player 1's move does not matter. -/
def fig212MidLab : List (Fin 2) → ℕ
  | [0, _, 0] => 6
  | [1, 0, 0] => 2
  | [1, 1, 1] => 2
  | _ => 0

theorem fig212Mid_finite : fig212MidBase.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite fig212MidHist (by decide) (by decide) _)

/-- **Figure 212.1, middle** (O&R, p. 212), with its letters. -/
noncomputable abbrev fig212Mid : LabeledForm (Fin 2) ℕ :=
  ⟨Fin 2, fig212MidForm, fig212MidLab, fig212Mid_finite⟩

/-! ### The middle game is the top game with a superfluous move -/

/-- The middle game is obtained from the top game by adding a superfluous move of player 1
after `left` (`Γ` = middle, `Γ'` = top, `h = left`, `a = ℓ`). -/
theorem fig212_isSuperfluous :
    IsSuperfluous fig212MidForm fig212TopForm fig212MidLab fig212TopLab 0 [0] 0 := by
  have hmvM : ∀ j g, MovesAt fig212MidForm.base j g ↔ (∃ y ∈ fig212MidHist, g = y) ∧
      (∃ a, ∃ y ∈ fig212MidHist, g ++ [a] = y) ∧ fig212MidPlayer g = some j :=
    fun _ _ => movesAt_iff_list (fun _ => Iff.rfl) (fun _ => rfl)
  have hmvT : ∀ j g, MovesAt fig212TopForm.base j g ↔ (∃ y ∈ fig212TopHist, g = y) ∧
      (∃ a, ∃ y ∈ fig212TopHist, g ++ [a] = y) ∧ fig212TopPlayer g = some j :=
    fun _ _ => movesAt_iff_list (fun _ => Iff.rfl) (fun _ => rfl)
  have hHM : ∀ g, g ∈ fig212MidForm.base.form.H ↔ g ∈ fig212MidHist :=
    fun _ => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  have hHT : ∀ g, g ∈ fig212TopForm.base.form.H ↔ g ∈ fig212TopHist :=
    fun _ => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  have hc0 : ∀ t : List (Fin 2), [0] ++ (0 : Fin 2) :: t = [0, 0] ++ t := fun _ => rfl
  have hcb : ∀ (b : Fin 2) (t : List (Fin 2)), [0] ++ b :: t = [0, b] ++ t := fun _ _ => rfl
  refine ⟨(hmvM 0 [0]).mpr (by decide), (hHM _).mpr (by decide), fun b t hb => ?_,
    fun b t hb ht => ?_, fun b t j hb hm => ?_, fun b t hb hc => ?_, fun g => ?_,
    fun g hn => ?_, fun j g g' hm => ?_, fun g hc' hc => rfl, fun g hg => ?_⟩
  · rw [hHM, hHM, hc0, hcb, ← mem_contsIn, ← mem_contsIn]
    rw [hHM] at hb
    have key : ∀ b : Fin 2, [0] ++ [b] ∈ fig212MidHist → contsIn [0, 0] fig212MidHist =
        contsIn [0, b] fig212MidHist := by decide
    rw [key b hb]
  · rw [hHM] at hb
    have hmem := (hHM _).mp ht.1
    rw [hc0, ← mem_contsIn] at hmem
    rw [hc0, hcb]
    have key : ∀ t ∈ contsIn [0, 0] fig212MidHist, ∀ b : Fin 2, [0] ++ [b] ∈ fig212MidHist →
        fig212MidLab ([0, 0] ++ t) = fig212MidLab ([0, b] ++ t) := by decide
    exact key t hmem b hb
  · rw [hHM] at hb
    obtain ⟨⟨y, hy, e⟩, -, -⟩ := (hmvM j _).mp hm
    have hmem : [0, 0] ++ t ∈ fig212MidHist := by rw [← hc0, e]; exact hy
    rw [← mem_contsIn] at hmem
    rw [mem_info_ofLists, hc0, hcb]
    have key : ∀ t ∈ contsIn [0, 0] fig212MidHist, ∀ b : Fin 2, [0] ++ [b] ∈ fig212MidHist →
        (∃ a, ∃ y ∈ fig212MidHist, [0, 0] ++ t ++ [a] = y) →
          [0, b] ++ t ∈ fig212MidInfo ([0, 0] ++ t) := by decide
    exact key t hmem b hb (by simpa [hc0] using (hmvM j _).mp hm |>.2.1)
  · exfalso
    have key : ∀ y ∈ fig212MidHist, fig212MidPlayer y = none → y = [] := by decide
    have := key _ ((hHM _).mp hc.1.1) hc.2
    simp at this
  · rw [hHT, hHM]
    exact mem_iff_of_leftInv (superIns [0] 0) (superDel [0] 0) (superDel_superIns [0] 0)
      (by decide) (by decide) g
  · obtain ⟨hg, -⟩ := hn
    rw [hHT] at hg
    have key : ∀ y ∈ fig212TopHist, fig212TopPlayer y = fig212MidPlayer (superIns [0] 0 y) := by
      decide
    exact key g hg
  · obtain ⟨⟨y, hy, e⟩, ha, hp⟩ := (hmvT j g).mp hm
    rw [e] at ha hp ⊢
    rw [mem_info_ofLists, hmvT, mem_info_ofLists]
    constructor
    · intro hg'
      have k1 : ∀ y ∈ fig212TopHist, ∀ g' ∈ fig212TopInfo y,
          (∃ z ∈ fig212TopHist, g' = z) ∧ (∃ a, ∃ z ∈ fig212TopHist, g' ++ [a] = z) := by
        decide
      have k2 : ∀ y ∈ fig212TopHist, ∀ g' ∈ fig212TopInfo y,
          fig212TopPlayer g' = fig212TopPlayer y := by decide
      have k3 : ∀ y ∈ fig212TopHist, ∀ g' ∈ fig212TopInfo y,
          superIns [0] 0 g' ∈ fig212MidInfo (superIns [0] 0 y) := by decide
      exact ⟨⟨(k1 y hy g' hg').1, (k1 y hy g' hg').2, by rw [k2 y hy g' hg']; exact hp⟩,
        k3 y hy g' hg'⟩
    · rintro ⟨⟨⟨z, hz, e'⟩, ha', hp'⟩, hin⟩
      rw [e'] at ha' hp' hin ⊢
      have key : ∀ y ∈ fig212TopHist, ∀ z ∈ fig212TopHist,
          (∃ a, ∃ w ∈ fig212TopHist, y ++ [a] = w) →
          (∃ a, ∃ w ∈ fig212TopHist, z ++ [a] = w) → fig212TopPlayer z = fig212TopPlayer y →
          superIns [0] 0 z ∈ fig212MidInfo (superIns [0] 0 y) → z ∈ fig212TopInfo y := by
        decide
      exact key y hy z hz ha ha' (hp'.trans hp.symm) hin
  · obtain ⟨⟨y, hy, e⟩, hy'⟩ := hg
    have key : ∀ y ∈ fig212TopHist, (∀ a, ¬ ∃ z ∈ fig212TopHist, y ++ [a] = z) →
        fig212TopLab y = fig212MidLab (superIns [0] 0 y) := by
      decide
    rw [e] at hy' ⊢
    exact key y hy hy'

/-! ### Pure strategies of the two games -/

/-- The history at which player `i` moves first in the top game: `right` for player 1, `left`
for player 2. -/
def fig212TopRoot (i : Fin 2) : List (Fin 2) := if i = 0 then [1] else [0]

theorem fig212Top_movesAt_iff {j : Fin 2} {g : List (Fin 2)} :
    MovesAt fig212TopForm.base j g ↔ (∃ y ∈ fig212TopHist, g = y) ∧
      (∃ a, ∃ y ∈ fig212TopHist, g ++ [a] = y) ∧ fig212TopPlayer g = some j :=
  movesAt_iff_list (fun _ => Iff.rfl) (fun _ => rfl)

theorem fig212Top_hm (i : Fin 2) : MovesAt fig212TopForm.base i (fig212TopRoot i) :=
  fig212Top_movesAt_iff.mpr (by revert i; decide)

/-- Each player has a single information set in the top game. -/
theorem fig212Top_hu (i : Fin 2) (h : List (Fin 2)) (hm : MovesAt fig212TopForm.base i h) :
    fig212TopForm.info h = fig212TopForm.info (fig212TopRoot i) := by
  obtain ⟨⟨y, hy, rfl⟩, ha, hp⟩ := fig212Top_movesAt_iff.mp hm
  have key : ∀ i : Fin 2, ∀ y ∈ fig212TopHist, (∃ a, ∃ z ∈ fig212TopHist, y ++ [a] = z) →
      fig212TopPlayer y = some i → fig212TopInfo y = fig212TopInfo (fig212TopRoot i) := by
    decide
  ext x
  rw [mem_info_ofLists, mem_info_ofLists, key i _ hy ha hp]

theorem fig212Top_hall (i : Fin 2) (a : Fin 2) :
    fig212TopRoot i ++ [a] ∈ fig212TopForm.base.form.H :=
  show ∃ y ∈ fig212TopHist, fig212TopRoot i ++ [a] = y by revert i a; decide

/-- In the top game each player's pure strategies are her two actions. -/
noncomputable def fig212TopEquiv (i : Fin 2) : fig212TopForm.PureStrategy i ≃ Fin 2 :=
  framingStrategyEquiv fig212TopForm (fig212Top_hm i) (fig212Top_hu i) (fig212Top_hall i)

theorem fig212TopEquiv_apply {i : Fin 2} (s : fig212TopForm.PureStrategy i) {h : List (Fin 2)}
    (hm : MovesAt fig212TopForm.base i h) : (s (fig212TopForm.infoOf hm)).1 = fig212TopEquiv i s :=
  framingStrategyEquiv_apply fig212TopForm (fig212Top_hm i) (fig212Top_hu i) (fig212Top_hall i)
    s hm

/-- The history at which player `i` moves first in the middle game: `left` for player 1,
`(left, ℓ)` for player 2. -/
def fig212MidRoot (i : Fin 2) : List (Fin 2) := if i = 0 then [0] else [0, 0]

theorem fig212Mid_movesAt_iff {j : Fin 2} {g : List (Fin 2)} :
    MovesAt fig212MidForm.base j g ↔ (∃ y ∈ fig212MidHist, g = y) ∧
      (∃ a, ∃ y ∈ fig212MidHist, g ++ [a] = y) ∧ fig212MidPlayer g = some j :=
  movesAt_iff_list (fun _ => Iff.rfl) (fun _ => rfl)

theorem fig212Mid_hm (i : Fin 2) : MovesAt fig212MidForm.base i (fig212MidRoot i) :=
  fig212Mid_movesAt_iff.mpr (by revert i; decide)

/-- Each player has a single information set in the middle game. -/
theorem fig212Mid_hu (i : Fin 2) (h : List (Fin 2)) (hm : MovesAt fig212MidForm.base i h) :
    fig212MidForm.info h = fig212MidForm.info (fig212MidRoot i) := by
  obtain ⟨⟨y, hy, rfl⟩, ha, hp⟩ := fig212Mid_movesAt_iff.mp hm
  have key : ∀ i : Fin 2, ∀ y ∈ fig212MidHist, (∃ a, ∃ z ∈ fig212MidHist, y ++ [a] = z) →
      fig212MidPlayer y = some i → fig212MidInfo y = fig212MidInfo (fig212MidRoot i) := by
    decide
  ext x
  rw [mem_info_ofLists, mem_info_ofLists, key i _ hy ha hp]

theorem fig212Mid_hall (i : Fin 2) (a : Fin 2) :
    fig212MidRoot i ++ [a] ∈ fig212MidForm.base.form.H :=
  show ∃ y ∈ fig212MidHist, fig212MidRoot i ++ [a] = y by revert i a; decide

/-- In the middle game each player's pure strategies are her two actions. -/
noncomputable def fig212MidEquiv (i : Fin 2) : fig212MidForm.PureStrategy i ≃ Fin 2 :=
  framingStrategyEquiv fig212MidForm (fig212Mid_hm i) (fig212Mid_hu i) (fig212Mid_hall i)

theorem fig212MidEquiv_apply {i : Fin 2} (s : fig212MidForm.PureStrategy i) {h : List (Fin 2)}
    (hm : MovesAt fig212MidForm.base i h) : (s (fig212MidForm.infoOf hm)).1 = fig212MidEquiv i s :=
  framingStrategyEquiv_apply fig212MidForm (fig212Mid_hm i) (fig212Mid_hu i) (fig212Mid_hall i)
    s hm

/-! ### Expected values in the two games -/

/-- The expected value of `w` in the top game: from `right` the history `(right, a₁, a₂)` is
reached, and from the root `(left, a₂)` and `(right, a₁, a₂)` with probability `1/2` each. -/
theorem fig212Top_expect (s : Profile fig212TopForm.PureStrategy) (w : List (Fin 2) → ℝ) :
    fig212TopForm.base.expectFrom (fig212TopForm.toHistProfile s) w [1] =
      w [1, fig212TopEquiv 0 (s 0), fig212TopEquiv 1 (s 1)] ∧
    fig212TopForm.base.expectFrom (fig212TopForm.toHistProfile s) w [] =
      1 / 2 * w [0, fig212TopEquiv 1 (s 1)] +
        1 / 2 * w [1, fig212TopEquiv 0 (s 0), fig212TopEquiv 1 (s 1)] := by
  have hF : fig212TopForm.base.form.HasFiniteHorizon :=
    fig212TopForm.base.form.hasFiniteHorizon_of_isFinite
      ((ExtensiveGameForm.isFinite_iff _).mpr fig212Top_finite)
  have ht1 : ∀ c : Fin 2, ¬ fig212TopForm.base.form.IsNonterminal ([0] ++ [c]) := by
    rintro c ⟨-, b, hb⟩
    have key : ∀ c b : Fin 2, ¬ ∃ y ∈ fig212TopHist, [0] ++ [c] ++ [b] = y := by decide
    exact key c b hb
  have ht2 : ∀ c d : Fin 2, ¬ fig212TopForm.base.form.IsNonterminal ([1] ++ [c] ++ [d]) := by
    rintro c d ⟨-, b, hb⟩
    have key : ∀ c d b : Fin 2, ¬ ∃ y ∈ fig212TopHist, [1] ++ [c] ++ [d] ++ [b] = y := by
      decide
    exact key c d b hb
  have e1 : fig212TopForm.base.expectFrom (fig212TopForm.toHistProfile s) w [1] =
      w [1, fig212TopEquiv 0 (s 0), fig212TopEquiv 1 (s 1)] := by
    rw [framing_expectFrom_movesAt _ hF s w (fig212Top_movesAt_iff (j := 0).mpr (by decide)),
      fig212TopEquiv_apply (s 0)]
    generalize fig212TopEquiv 0 (s 0) = c
    have hmc : MovesAt fig212TopForm.base 1 ([1] ++ [c]) :=
      fig212Top_movesAt_iff.mpr (by revert c; decide)
    rw [framing_expectFrom_movesAt _ hF s w hmc, fig212TopEquiv_apply (s 1)]
    generalize fig212TopEquiv 1 (s 1) = d
    exact fig212TopForm.base.expectFrom_of_not_isNonterminal _ w (ht2 c d)
  refine ⟨e1, ?_⟩
  have hc : fig212TopForm.base.IsChanceHistory [] :=
    ⟨⟨fig212TopForm.base.form.nil_mem, 0,
      show ∃ y ∈ fig212TopHist, ([] : List (Fin 2)) ++ [0] = y by decide⟩, rfl⟩
  rw [fig212TopForm.base.expectFrom_chance fig212Top_finite _ w hc (S := Finset.univ)
    fun _ _ => Finset.mem_univ _, Fin.sum_univ_two]
  have hp : ∀ a, (PMF.uniformOfFintype (Fin 2) a).toReal = 1 / 2 := by
    intro a
    simp [PMF.uniformOfFintype_apply]
  change (PMF.uniformOfFintype (Fin 2) 0).toReal * _ +
    (PMF.uniformOfFintype (Fin 2) 1).toReal * _ = _
  simp only [List.nil_append]
  rw [hp, hp, e1, framing_expectFrom_movesAt _ hF s w
    (fig212Top_movesAt_iff (j := 1).mpr (by decide)),
    fig212TopEquiv_apply (s 1),
    fig212TopForm.base.expectFrom_of_not_isNonterminal _ w (ht1 _)]
  rfl

/-- The expected value of `w` in the middle game: after chance's move `c` the history
`(c, a₁, a₂)` is reached. -/
theorem fig212Mid_expect (s : Profile fig212MidForm.PureStrategy) (w : List (Fin 2) → ℝ) :
    fig212MidForm.base.expectFrom (fig212MidForm.toHistProfile s) w [] =
      1 / 2 * w [0, fig212MidEquiv 0 (s 0), fig212MidEquiv 1 (s 1)] +
        1 / 2 * w [1, fig212MidEquiv 0 (s 0), fig212MidEquiv 1 (s 1)] := by
  have hF : fig212MidForm.base.form.HasFiniteHorizon :=
    fig212MidForm.base.form.hasFiniteHorizon_of_isFinite
      ((ExtensiveGameForm.isFinite_iff _).mpr fig212Mid_finite)
  have ht : ∀ c d e : Fin 2, ¬ fig212MidForm.base.form.IsNonterminal ([c] ++ [d] ++ [e]) := by
    rintro c d e ⟨-, b, hb⟩
    have key : ∀ c d e b : Fin 2, ¬ ∃ y ∈ fig212MidHist, [c] ++ [d] ++ [e] ++ [b] = y := by
      decide
    exact key c d e b hb
  have e1 : ∀ c : Fin 2, fig212MidForm.base.expectFrom (fig212MidForm.toHistProfile s) w [c] =
      w [c, fig212MidEquiv 0 (s 0), fig212MidEquiv 1 (s 1)] := by
    intro c
    have hm : MovesAt fig212MidForm.base 0 [c] := fig212Mid_movesAt_iff.mpr (by revert c; decide)
    rw [framing_expectFrom_movesAt _ hF s w hm, fig212MidEquiv_apply (s 0)]
    generalize fig212MidEquiv 0 (s 0) = d
    have hmd : MovesAt fig212MidForm.base 1 ([c] ++ [d]) :=
      fig212Mid_movesAt_iff.mpr (by clear hm; revert c d; decide)
    rw [framing_expectFrom_movesAt _ hF s w hmd, fig212MidEquiv_apply (s 1)]
    generalize fig212MidEquiv 1 (s 1) = e
    exact fig212MidForm.base.expectFrom_of_not_isNonterminal _ w (ht c d e)
  have hc : fig212MidForm.base.IsChanceHistory [] :=
    ⟨⟨fig212MidForm.base.form.nil_mem, 0,
      show ∃ y ∈ fig212MidHist, ([] : List (Fin 2)) ++ [0] = y by decide⟩, rfl⟩
  rw [fig212MidForm.base.expectFrom_chance fig212Mid_finite _ w hc (S := Finset.univ)
    fun _ _ => Finset.mem_univ _, Fin.sum_univ_two]
  have hp : ∀ a, (PMF.uniformOfFintype (Fin 2) a).toReal = 1 / 2 := by
    intro a
    simp [PMF.uniformOfFintype_apply]
  change (PMF.uniformOfFintype (Fin 2) 0).toReal * _ +
    (PMF.uniformOfFintype (Fin 2) 1).toReal * _ = _
  rw [hp, hp]
  exact congrArg₂ (fun u v => 1 / 2 * u + 1 / 2 * v) (e1 0) (e1 1)

/-! ### The bottom game: the strategic form of both -/

/-- The payoffs on the letters: player 1 receives the letter, player 2 its negative (the games
are zero-sum). -/
def fig212Pay (i : Fin 2) (o : ℕ) : ℝ := if i = 0 then (o : ℝ) else -(o : ℝ)

/-- Player 1's payoffs in the bottom game of Figure 212.1 (rows `ℓ`, `r` of player 1, columns
`ℓ`, `r` of player 2). -/
def fig212U₁ : Fin 2 → Fin 2 → ℝ := ![![4, 0], ![3, 1]]

/-- Player 2's payoffs in the bottom game of Figure 212.1. -/
def fig212U₂ : Fin 2 → Fin 2 → ℝ := ![![-4, 0], ![-3, -1]]

/-- **Figure 212.1, bottom** (O&R, p. 212): the strategic game
`[[(4, -4), (0, 0)], [(3, -3), (1, -1)]]`. -/
def fig212Bottom : MWG.NoncooperativeGames.NormalForm (Fin 2) fun _ => Fin 2 :=
  payoffTable fig212U₁ fig212U₂

/-- The expected payoff of a pure profile of the top game is the payoff of the corresponding
action profile in the bottom game. -/
theorem fig212Top_payoff (s : Profile fig212TopForm.PureStrategy) (i : Fin 2) :
    lotteryExpect (fig212Top.out s) (fig212Pay i) =
      fig212Bottom.payoff i fun j => fig212TopEquiv j (s j) := by
  rw [framing_expect_out, (fig212Top_expect s _).2]
  change _ = if i = 0 then fig212U₁ (fig212TopEquiv 0 (s 0)) (fig212TopEquiv 1 (s 1))
    else fig212U₂ (fig212TopEquiv 0 (s 0)) (fig212TopEquiv 1 (s 1))
  generalize fig212TopEquiv 0 (s 0) = c
  generalize fig212TopEquiv 1 (s 1) = d
  fin_cases i <;> fin_cases c <;> fin_cases d <;>
    norm_num [fig212Pay, fig212TopLab, fig212U₁, fig212U₂]

/-- The expected payoff of a pure profile of the middle game is the payoff of the
corresponding action profile in the bottom game. -/
theorem fig212Mid_payoff (s : Profile fig212MidForm.PureStrategy) (i : Fin 2) :
    lotteryExpect (fig212Mid.out s) (fig212Pay i) =
      fig212Bottom.payoff i fun j => fig212MidEquiv j (s j) := by
  rw [framing_expect_out, fig212Mid_expect s _]
  change _ = if i = 0 then fig212U₁ (fig212MidEquiv 0 (s 0)) (fig212MidEquiv 1 (s 1))
    else fig212U₂ (fig212MidEquiv 0 (s 0)) (fig212MidEquiv 1 (s 1))
  generalize fig212MidEquiv 0 (s 0) = c
  generalize fig212MidEquiv 1 (s 1) = d
  fin_cases i <;> fin_cases c <;> fin_cases d <;>
    norm_num [fig212Pay, fig212MidLab, fig212U₁, fig212U₂]

/-- **Claim** (O&R, §11.3, pp. 209, 212). Figure 212.1: the middle game is obtained from the
top game by adding a superfluous move (of player 1 after `left`), so the two are equivalent
according to the principles of §11.2 and have the same reduced strategic form; the bottom game
is the strategic form of each extensive game (each player's pure strategies are identified with
her actions at her single information set); and the games are strictly competitive (zero-sum).
-/
theorem claim_11_3_a :
    IsSuperfluous fig212MidForm fig212TopForm fig212MidLab fig212TopLab 0 [0] 0 ∧
    Equivalent fig212Mid fig212Top ∧ SameReducedForm fig212Mid fig212Top ∧
    IsIsomorphic (fig212Top.sGame fig212Pay) (StrategicGame.ofPayoff fig212Bottom) ∧
    IsIsomorphic (fig212Mid.sGame fig212Pay) (StrategicGame.ofPayoff fig212Bottom) ∧
    ∀ a, fig212Bottom.payoff 0 a + fig212Bottom.payoff 1 a = 0 := by
  refine ⟨fig212_isSuperfluous, Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨Fin 2, inferInstance,
    fig212MidForm, fig212TopForm, fig212MidLab, fig212TopLab, fig212Mid_finite,
    fig212Top_finite, 0, [0], 0, fig212_isSuperfluous, rfl, rfl⟩)),
    claim_11_2_k fig212_isSuperfluous fig212Mid_finite fig212Top_finite,
    ⟨fig212TopEquiv, fun i a b => ?_⟩, ⟨fig212MidEquiv, fun i a b => ?_⟩, fun a => ?_⟩
  · rw [LabeledForm.sGame_pref, fig212Top_payoff, fig212Top_payoff]
    rfl
  · rw [LabeledForm.sGame_pref, fig212Mid_payoff, fig212Mid_payoff]
    rfl
  · change (if (0 : Fin 2) = 0 then fig212U₁ (a 0) (a 1) else fig212U₂ (a 0) (a 1)) +
      (if (1 : Fin 2) = 0 then fig212U₁ (a 0) (a 1) else fig212U₂ (a 0) (a 1)) = 0
    generalize a 0 = c
    generalize a 1 = d
    fin_cases c <;> fin_cases d <;> norm_num [fig212U₁, fig212U₂]

/-! ### Claim 11.3.b: maxminimizing in the strategic form -/

/-- Player 1's expected payoff in the bottom game when she plays `ℓ` with probability
`x(ℓ)` and player 2 plays `ℓ` with probability `y(ℓ)`: `1 - x(ℓ) + 2 y(ℓ) (1 + x(ℓ))`. -/
theorem fig212Bottom_pay2 (x : MWG.SimultaneousMoveGames.Δ₁ fun _ : Fin 2 => Fin 2)
    (y : MWG.SimultaneousMoveGames.Δ₂ fun _ : Fin 2 => Fin 2) :
    MWG.SimultaneousMoveGames.pay2 fig212Bottom 0 x y = 1 - x.1 0 + 2 * y.1 0 * (1 + x.1 0) := by
  have hx := MixedCorrelatedEvolutionary.mixedStrategy_fin_two_one ⟨x.1, x.2⟩
  have hy := MixedCorrelatedEvolutionary.mixedStrategy_fin_two_one ⟨y.1, y.2⟩
  simp only at hx hy
  simp only [MWG.SimultaneousMoveGames.pay2, MWG.SimultaneousMoveGames.mixedPayoff_fin_two,
    Fin.sum_univ_two]
  change x.1 0 * y.1 0 * fig212U₁ 0 0 + x.1 0 * y.1 1 * fig212U₁ 0 1 +
    (x.1 1 * y.1 0 * fig212U₁ 1 0 + x.1 1 * y.1 1 * fig212U₁ 1 1) = _
  simp only [fig212U₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hx, hy]
  ring

/-- In the mixed extension of the bottom game the security level of player 1's mixed strategy
`x` is `1 - x(ℓ)` (player 2's worst reply is `r`). -/
theorem fig212Bottom_securityLevel (x : MWG.SimultaneousMoveGames.Δ₁ fun _ : Fin 2 => Fin 2) :
    securityLevel₁ (mixedExt fig212Bottom) x = ((1 - x.1 0 : ℝ) : EReal) := by
  refine eInf_eq_of_isLeast ⟨?_, ?_⟩
  · refine ⟨⟨(MixedCorrelatedEvolutionary.mix2 0 le_rfl zero_le_one).1,
      (MixedCorrelatedEvolutionary.mix2 0 le_rfl zero_le_one).2⟩, ?_⟩
    simp only [game2_payoff_zero, mixedExt]
    rw [fig212Bottom_pay2]
    simp only [MixedCorrelatedEvolutionary.mix2_apply_zero]
    ring
  · rintro _ ⟨y, rfl⟩
    change 1 - x.1 0 ≤ MWG.SimultaneousMoveGames.pay2 fig212Bottom 0 x y
    rw [fig212Bottom_pay2 x y]
    have hy0 := y.2.1 0
    have hx0 := x.2.1 0
    nlinarith

/-- **Claim** (O&R, §11.3, p. 209). In the bottom game of Figure 212.1 player 1's maxminimizer
is the pure strategy `r`: in the mixed extension the security level of `x` is `1 - x(ℓ)`, so a
mixed strategy is a maxminimizer iff it plays `r` with probability one, and the maxmin value is
`1`; among pure strategies too `r` is the only maxminimizer. -/
theorem claim_11_3_b :
    (∀ x : MWG.SimultaneousMoveGames.Δ₁ fun _ : Fin 2 => Fin 2,
      securityLevel₁ (mixedExt fig212Bottom) x = ((1 - x.1 0 : ℝ) : EReal)) ∧
    (∀ x : MWG.SimultaneousMoveGames.Δ₁ fun _ : Fin 2 => Fin 2,
      IsMaxminimizer₁ (mixedExt fig212Bottom) x ↔ x.1 1 = 1) ∧
    (∀ x : MWG.SimultaneousMoveGames.Δ₁ fun _ : Fin 2 => Fin 2, x.1 1 = 1 →
      securityLevel₁ (mixedExt fig212Bottom) x = ((1 : ℝ) : EReal)) ∧
    ∀ xs : Fin 2, IsMaxminimizer₁ fig212Bottom xs ↔ xs = 1 := by
  have hone : ∀ x : MWG.SimultaneousMoveGames.Δ₁ fun _ : Fin 2 => Fin 2, x.1 1 = 1 - x.1 0 :=
    fun x => MixedCorrelatedEvolutionary.mixedStrategy_fin_two_one ⟨x.1, x.2⟩
  refine ⟨fig212Bottom_securityLevel, fun x => ?_, fun x hx => ?_, fun xs => ?_⟩
  · rw [hone x]
    constructor
    · intro h
      have := h ⟨(MixedCorrelatedEvolutionary.mix2 0 le_rfl zero_le_one).1,
        (MixedCorrelatedEvolutionary.mix2 0 le_rfl zero_le_one).2⟩
      rw [fig212Bottom_securityLevel, fig212Bottom_securityLevel, EReal.coe_le_coe_iff] at this
      have h0 : (⟨(MixedCorrelatedEvolutionary.mix2 0 le_rfl zero_le_one).1,
        (MixedCorrelatedEvolutionary.mix2 0 le_rfl zero_le_one).2⟩ :
          MWG.SimultaneousMoveGames.Δ₁ fun _ : Fin 2 => Fin 2).1 0 = 0 := rfl
      rw [h0] at this
      have := x.2.1 0
      linarith
    · intro h x'
      rw [fig212Bottom_securityLevel x', fig212Bottom_securityLevel x, EReal.coe_le_coe_iff]
      have := x'.2.1 0
      linarith
  · rw [fig212Bottom_securityLevel]
    rw [hone x] at hx
    rw [hx]
  · have hmin : ∀ x : Fin 2, ∃ y₀ : Fin 2, ∀ y : Fin 2,
        fig212Bottom.payoff 0 (prof2 x y₀) ≤ fig212Bottom.payoff 0 (prof2 x y) := by
      intro x
      refine ⟨1, fun y => ?_⟩
      fin_cases x <;> fin_cases y <;> norm_num [fig212Bottom, fig212U₁]
    rw [isMaxminimizer₁_iff_forall_exists_le _ _ hmin]
    fin_cases xs
    · simp only [Fin.zero_eta, Fin.isValue, zero_ne_one, iff_false, not_forall, not_exists,
        not_le]
      refine ⟨1, 1, fun y => ?_⟩
      fin_cases y <;> norm_num [fig212Bottom, fig212U₁]
    · simp only [Fin.mk_one, Fin.isValue, iff_true]
      intro x y'
      refine ⟨1, ?_⟩
      fin_cases x <;> fin_cases y' <;> norm_num [fig212Bottom, fig212U₁]

/-! ### Claim 11.3.c: maxminimizing after chance plays `right` -/

/-- Player 1's payoffs in the game that remains after chance plays `right` in the top game. -/
def fig212CondU₁ : Fin 2 → Fin 2 → ℝ := ![![2, 0], ![0, 2]]

/-- Player 2's payoffs in the game that remains after chance plays `right`. -/
def fig212CondU₂ : Fin 2 → Fin 2 → ℝ := ![![-2, 0], ![0, -2]]

/-- The zero-sum game that player 1 faces in the top game of Figure 212.1 once she is informed
that chance played `right`: `[[(2, -2), (0, 0)], [(0, 0), (2, -2)]]`. -/
def fig212Cond : MWG.NoncooperativeGames.NormalForm (Fin 2) fun _ => Fin 2 :=
  payoffTable fig212CondU₁ fig212CondU₂

/-- In the top game, from the history `right` the expected payoff is that of the conditional
game, and from the root it is `½ · (payoff after left) + ½ · (conditional payoff)`. -/
theorem fig212Top_payoff_cond (s : Profile fig212TopForm.PureStrategy) (i : Fin 2) :
    fig212TopForm.base.expectFrom (fig212TopForm.toHistProfile s)
        (fun l => fig212Pay i (fig212TopLab l)) [1] =
      fig212Cond.payoff i (fun j => fig212TopEquiv j (s j)) ∧
    lotteryExpect (fig212Top.out s) (fig212Pay i) =
      1 / 2 * fig212Pay i (fig212TopLab [0, fig212TopEquiv 1 (s 1)]) +
        1 / 2 * fig212Cond.payoff i (fun j => fig212TopEquiv j (s j)) := by
  have hc : fig212TopForm.base.expectFrom (fig212TopForm.toHistProfile s)
      (fun l => fig212Pay i (fig212TopLab l)) [1] =
        fig212Cond.payoff i (fun j => fig212TopEquiv j (s j)) := by
    rw [(fig212Top_expect s _).1]
    change _ = if i = 0 then fig212CondU₁ (fig212TopEquiv 0 (s 0)) (fig212TopEquiv 1 (s 1))
      else fig212CondU₂ (fig212TopEquiv 0 (s 0)) (fig212TopEquiv 1 (s 1))
    generalize fig212TopEquiv 0 (s 0) = c
    generalize fig212TopEquiv 1 (s 1) = d
    fin_cases i <;> fin_cases c <;> fin_cases d <;>
      norm_num [fig212Pay, fig212TopLab, fig212CondU₁, fig212CondU₂]
  refine ⟨hc, ?_⟩
  rw [framing_expect_out, (fig212Top_expect s _).2, ← hc, (fig212Top_expect s _).1]

/-- Player 1's expected payoff in the conditional game: `1 + (2x(ℓ) - 1)(2y(ℓ) - 1)`. -/
theorem fig212Cond_pay2 (x : MWG.SimultaneousMoveGames.Δ₁ fun _ : Fin 2 => Fin 2)
    (y : MWG.SimultaneousMoveGames.Δ₂ fun _ : Fin 2 => Fin 2) :
    MWG.SimultaneousMoveGames.pay2 fig212Cond 0 x y = 1 + (2 * x.1 0 - 1) * (2 * y.1 0 - 1) := by
  have hx := MixedCorrelatedEvolutionary.mixedStrategy_fin_two_one ⟨x.1, x.2⟩
  have hy := MixedCorrelatedEvolutionary.mixedStrategy_fin_two_one ⟨y.1, y.2⟩
  simp only at hx hy
  simp only [MWG.SimultaneousMoveGames.pay2, MWG.SimultaneousMoveGames.mixedPayoff_fin_two,
    Fin.sum_univ_two]
  change x.1 0 * y.1 0 * fig212CondU₁ 0 0 + x.1 0 * y.1 1 * fig212CondU₁ 0 1 +
    (x.1 1 * y.1 0 * fig212CondU₁ 1 0 + x.1 1 * y.1 1 * fig212CondU₁ 1 1) = _
  simp only [fig212CondU₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hx, hy]
  ring

/-- In the mixed extension of the conditional game the security level of player 1's mixed
strategy `x` is `1 - |2 x(ℓ) - 1|`. -/
theorem fig212Cond_securityLevel (x : MWG.SimultaneousMoveGames.Δ₁ fun _ : Fin 2 => Fin 2) :
    securityLevel₁ (mixedExt fig212Cond) x = ((1 - |2 * x.1 0 - 1| : ℝ) : EReal) := by
  refine eInf_eq_of_isLeast ⟨?_, ?_⟩
  · rcases le_or_gt (1 / 2) (x.1 0) with hx | hx
    · refine ⟨⟨(MixedCorrelatedEvolutionary.mix2 0 le_rfl zero_le_one).1,
        (MixedCorrelatedEvolutionary.mix2 0 le_rfl zero_le_one).2⟩, ?_⟩
      simp only [game2_payoff_zero, mixedExt]
      rw [fig212Cond_pay2, abs_of_nonneg (by linarith)]
      simp only [MixedCorrelatedEvolutionary.mix2_apply_zero]
      ring
    · refine ⟨⟨(MixedCorrelatedEvolutionary.mix2 1 zero_le_one le_rfl).1,
        (MixedCorrelatedEvolutionary.mix2 1 zero_le_one le_rfl).2⟩, ?_⟩
      simp only [game2_payoff_zero, mixedExt]
      rw [fig212Cond_pay2, abs_of_neg (by linarith)]
      simp only [MixedCorrelatedEvolutionary.mix2_apply_zero]
      ring
  · rintro _ ⟨y, rfl⟩
    change 1 - |2 * x.1 0 - 1| ≤ MWG.SimultaneousMoveGames.pay2 fig212Cond 0 x y
    rw [fig212Cond_pay2 x y]
    have hy0 := y.2.1 0
    have hy1 : y.1 0 ≤ 1 := by
      linarith [y.2.1 1, MixedCorrelatedEvolutionary.mixedStrategy_fin_two_one ⟨y.1, y.2⟩]
    rcases le_or_gt 0 (2 * x.1 0 - 1) with hx | hx
    · rw [abs_of_nonneg hx]
      nlinarith
    · rw [abs_of_neg hx]
      nlinarith

/-- **Claim** (O&R, §11.3, p. 209). In the top game of Figure 212.1, once player 1 is informed
that chance played `right`, her expected payoff is that of the conditional zero-sum game
`[[2, 0], [0, 2]]` (and her overall payoff is `½ · (payoff after left) + ½ ·` that payoff); in
that game the security level of `x` is `1 - |2 x(ℓ) - 1|`, so the logic of maxminimizing directs
her to the mixed strategy `(1/2, 1/2)`, its unique maxminimizer (value `1`). The prescription
differs from that of the strategic form (`claim_11_3_b`): there `(1/2, 1/2)` guarantees only
`1/2`, less than the `1` guaranteed by `r`, and `r` guarantees only `0` in the conditional
game. -/
theorem claim_11_3_c :
    (∀ (s : Profile fig212TopForm.PureStrategy) (i : Fin 2),
      fig212TopForm.base.expectFrom (fig212TopForm.toHistProfile s)
          (fun l => fig212Pay i (fig212TopLab l)) [1] =
        fig212Cond.payoff i (fun j => fig212TopEquiv j (s j)) ∧
      lotteryExpect (fig212Top.out s) (fig212Pay i) =
        1 / 2 * fig212Pay i (fig212TopLab [0, fig212TopEquiv 1 (s 1)]) +
          1 / 2 * fig212Cond.payoff i (fun j => fig212TopEquiv j (s j))) ∧
    (∀ x : MWG.SimultaneousMoveGames.Δ₁ fun _ : Fin 2 => Fin 2,
      securityLevel₁ (mixedExt fig212Cond) x = ((1 - |2 * x.1 0 - 1| : ℝ) : EReal)) ∧
    (∀ x : MWG.SimultaneousMoveGames.Δ₁ fun _ : Fin 2 => Fin 2,
      IsMaxminimizer₁ (mixedExt fig212Cond) x ↔ x.1 0 = 1 / 2) ∧
    (∀ x : MWG.SimultaneousMoveGames.Δ₁ fun _ : Fin 2 => Fin 2, x.1 0 = 1 / 2 →
      securityLevel₁ (mixedExt fig212Cond) x = ((1 : ℝ) : EReal) ∧
      securityLevel₁ (mixedExt fig212Bottom) x = ((1 / 2 : ℝ) : EReal) ∧
      ¬ IsMaxminimizer₁ (mixedExt fig212Bottom) x) ∧
    ∀ x : MWG.SimultaneousMoveGames.Δ₁ fun _ : Fin 2 => Fin 2, x.1 1 = 1 →
      securityLevel₁ (mixedExt fig212Cond) x = ((0 : ℝ) : EReal) ∧
      ¬ IsMaxminimizer₁ (mixedExt fig212Cond) x := by
  have hone : ∀ x : MWG.SimultaneousMoveGames.Δ₁ fun _ : Fin 2 => Fin 2, x.1 1 = 1 - x.1 0 :=
    fun x => MixedCorrelatedEvolutionary.mixedStrategy_fin_two_one ⟨x.1, x.2⟩
  have hmax : ∀ x : MWG.SimultaneousMoveGames.Δ₁ fun _ : Fin 2 => Fin 2,
      IsMaxminimizer₁ (mixedExt fig212Cond) x ↔ x.1 0 = 1 / 2 := by
    intro x
    have hhalf := (MixedCorrelatedEvolutionary.mix2 (1 / 2) (by norm_num) (by norm_num)).2
    constructor
    · intro h
      have := h ⟨_, hhalf⟩
      rw [fig212Cond_securityLevel, fig212Cond_securityLevel, EReal.coe_le_coe_iff] at this
      have h0 : (⟨_, hhalf⟩ : MWG.SimultaneousMoveGames.Δ₁ fun _ : Fin 2 => Fin 2).1 0 =
        1 / 2 := rfl
      have h4 : (2 : ℝ) * (1 / 2) - 1 = 0 := by norm_num
      rw [h0, h4, abs_zero] at this
      have := abs_nonneg (2 * x.1 0 - 1)
      have h2 : |2 * x.1 0 - 1| = 0 := by linarith
      rw [abs_eq_zero] at h2
      linarith
    · intro h x'
      rw [fig212Cond_securityLevel x', fig212Cond_securityLevel x, EReal.coe_le_coe_iff, h]
      norm_num
  refine ⟨fun s i => fig212Top_payoff_cond s i, fig212Cond_securityLevel, hmax,
    fun x hx => ⟨?_, ?_, fun h => ?_⟩, fun x hx => ⟨?_, fun h => ?_⟩⟩
  · rw [fig212Cond_securityLevel, hx]
    norm_num
  · rw [fig212Bottom_securityLevel, hx]
    norm_num
  · rw [(claim_11_3_b.2.1 x), hone x, hx] at h
    norm_num at h
  · rw [hone x] at hx
    rw [fig212Cond_securityLevel]
    have h0 : x.1 0 = 0 := by linarith
    rw [h0]
    norm_num
  · rw [hmax, (by rw [hone x] at hx; linarith : x.1 0 = 0)] at h
    norm_num at h

/-! ### Claim 11.3.d: framing effects -/

/-- **Claim** (O&R, §11.3, pp. 209, 212). The top and middle games of Figure 212.1 are
equivalent according to the principles of §11.2 and have the bottom game as their common
strategic form, yet the maxminimizing reasoning they invite differs: in the strategic form the
unique maxminimizer of player 1 is `r`, while after being informed that chance played `right`
the unique maxminimizer of the conditional game is `(1/2, 1/2)`, which is not a maxminimizer in
the strategic form. (The interpretation, framing effects in the sense of Tversky and
Kahneman, is verbal.) -/
theorem claim_11_3_d :
    Equivalent fig212Mid fig212Top ∧
    IsIsomorphic (fig212Top.sGame fig212Pay) (StrategicGame.ofPayoff fig212Bottom) ∧
    IsIsomorphic (fig212Mid.sGame fig212Pay) (StrategicGame.ofPayoff fig212Bottom) ∧
    ∃ x x' : MWG.SimultaneousMoveGames.Δ₁ fun _ : Fin 2 => Fin 2,
      IsMaxminimizer₁ (mixedExt fig212Bottom) x ∧ ¬ IsMaxminimizer₁ (mixedExt fig212Cond) x ∧
      IsMaxminimizer₁ (mixedExt fig212Cond) x' ∧ ¬ IsMaxminimizer₁ (mixedExt fig212Bottom) x' := by
  have hx := (MixedCorrelatedEvolutionary.mix2 0 le_rfl zero_le_one).2
  have hx' := (MixedCorrelatedEvolutionary.mix2 (1 / 2) (by norm_num) (by norm_num)).2
  obtain ⟨-, he, -, ht, hm, -⟩ := claim_11_3_a
  obtain ⟨-, -, -, hh, hr⟩ := claim_11_3_c
  refine ⟨he, ht, hm, ⟨_, hx⟩, ⟨_, hx'⟩, (claim_11_3_b.2.1 _).mpr ?_, (hr _ ?_).2,
    (claim_11_3_c.2.2.1 _).mpr rfl, (hh _ rfl).2.2⟩
  · change 1 - (0 : ℝ) = 1
    norm_num
  · change 1 - (0 : ℝ) = 1
    norm_num

end OR.ImperfectInformation
