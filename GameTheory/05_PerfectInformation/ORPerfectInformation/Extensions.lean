/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORPerfectInformation.SubgamePerfect
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Chance moves, simultaneous moves and the interpretation of a strategy (O&R §6.3-6.4)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 6, §6.3 "Two Extensions of the
Definition of a Game" (pp. 101-103), §6.4 "The Interpretation of a Strategy" (pp. 103-104) and
the cheap-talk game of §6.6.2 (p. 114). This module provides the two reusable extensions of the
core `ExtensiveGameForm` (histories in book order, infinite histories allowed, arbitrary action
types, no finiteness in any definition): games with CHANCE MOVES (reused with imperfect
information in later projects) and games with SIMULTANEOUS MOVES (reused by repeated games).

## Chance moves (§6.3.1)

* `ChanceGameForm N A`: an `ExtensiveGameForm (Option N) A` (`player h = none` is chance, the
  book's `c`) and `chance h hc : PMF A`, the measure `f_c(·|h)`, supported in `A(h)`.
  `IsChanceHistory`, strategies `Strategy i` (those of `some i` in the underlying form), and
  `fillChance s` (a profile of the underlying form, arbitrary at chance histories).
* Lotteries: `stepLottery` (one step of play), `playLottery s n h` (the history after `n`
  steps, chance draws independent at each step), `histLottery`, and the OUTCOME LOTTERY
  `outcomeLottery s h hh : PMF F.form.Terminal` (meaningful in finite horizon games, where
  `horizonBound` steps reach a terminal history with probability one;
  `isFiniteTerminal_of_mem_support_histLottery`, `outcomeLottery_eq_map`). Recursions:
  `histLottery_player`, `histLottery_chance`, `outcomeLottery_player`,
  `outcomeLottery_of_isFiniteTerminal`; `claim_6_3_b` collects them. (For infinite plays with
  chance a measure on infinite sequences would be needed; it is not built here.)
* `ChanceGame N A`: preferences `pref i` on LOTTERIES over terminal histories (as printed).
  `IsSubgamePerfect` (Definition 97.2 with `≿ᵢ|h` read as the push-forward along
  `z' ↦ (h, z')`), `NoProfitableOneDeviation`, `IsExpectedPayoffRep u`, `ofExpectedPayoff`.
* Expected values: `lotteryExpect` (with `_pure`, `_eq_sum`, `_bind`, `_map`, `_congr`),
  `liftPayoff`, `expectFrom` and its recursion in finite games (`expectFrom_player`,
  `expectFrom_chance`, `lotteryExpect_outcomeLottery`, `toReal_outcomeLottery_apply`);
  backward induction with chance moves `cbiChoice`, `cbiProfile`, `cbiProfile_oneShot`.
* **Exercise 102.1**: as printed (any preference relation on lotteries) both parts are FALSE:
  `exercise_102_1_1_printed_false`, `exercise_102_1_2_printed_false` (a one-player game,
  `exr102Game`, whose lottery preference `exr102Value` violates independence). Corrected, with
  expected-payoff (vNM) preferences, for finite games: the one deviation property
  `exercise_102_1_1` and Kuhn's theorem `exercise_102_1_2` (direct proofs).

## Simultaneous moves (§6.3.2)

* `SimultaneousGameForm N X B`: histories of action VECTORS `X` (stored as an
  `ExtensiveGameForm Unit X`), the set of movers `players h = P(h)`, components
  `comp i : X → B i`, with `A(h) = ×_{i ∈ P(h)} Aᵢ(h)` (`comp_inj`, `comp_prod`,
  `claim_6_3_c`; `actionSetOf i h = Aᵢ(h)`). Strategies `Strategy i`; the played vector
  `jointAct s h hh` (`comp_jointAct`, `eq_jointAct`, `jointAct_congr`, `profile_ext`);
  `jointProfile`, `outcomeFrom`, `outcome` (finite or infinite terminal histories, as in the
  core).
* `SimultaneousGame N X B`: preferences on terminal histories; `ofPayoff`, `strategicForm`,
  `IsNashEquilibrium`, `IsSubgamePerfect` ("`i ∈ P(h)`"), `NoProfitableOneDeviation`,
  `IsSubgamePerfect.noProfitableOneDeviation`.
* One deviation: the shared step `ExtensiveGameForm.rel_outcomeFrom_of_step` (it re-derives the
  perfect-information case, `ExtensiveGame.isSubgamePerfect_of_noProfitableOneDeviation_step`),
  `SimultaneousGame.isSubgamePerfect_iff_oneDeviation` (no infinite history) and
  **Exercise 103.3 [1]** `exercise_103_3_1` (finite horizon). **Exercise 103.3 [2]**:
  `exercise_103_3_2` (Matching Pennies `mpGame`, finite, no SPE).
* Perfect information as a special case: `ExtensiveGameForm.toSimultaneous`,
  `simStrategyEquiv`, `toSimProfile`, `outcomeFrom_toSimProfile`, `ExtensiveGame.toSimultaneous`,
  `claim_6_3_c_embedding` (same outcomes, same subgame perfect equilibria).
* Two-stage games (one player moves, then simultaneous moves): `twoStageH`, `twoStageTree`,
  `twoStageForm`, `twoStageProfile`. **Exercise 103.1** (`pieGame`): `exercise_103_1` (full
  characterisation of the SPE), `exercise_103_1_outcomes`. **Exercise 103.2**
  (`exr103_2Game`): `exercise_103_2`, `exercise_103_2_unique`. **Cheap talk** (§6.6.2):
  `cheapTalkGame`, `claim_6_6_n`, `claim_6_6_n_both`.

## §6.4

`claim_6_4_a` (a strategy is not a plan of action, Figure 104.1), `claim_6_4_c` (player 1
prefers `B` to every outcome after `A`); `fig104_1Game`.

## Departures

* Exercise 102.1 is false as printed; we prove it for expected-payoff preferences (see above).
  The book does not define `≿ᵢ|h` for lottery preferences; we compare the lotteries over `Z`
  reached from `h`.
* The outcome lottery is defined for finite horizon games (all of §6.3.1's uses).
* Subgame perfection is stated in the subgame-free form (terminal histories reached from `h`),
  equivalent to Definition 97.2 by `ExtensiveGame.isSubgamePerfect_iff_outcomeFrom`.
-/

namespace OR.PerfectInformation

open Kreps.ChoicePreferenceUtility OR.StrategicGames Function

variable {N A : Type*}

/-! ### Expected values of lotteries -/

/-- The expected value `∑ₓ p(x) w(x)` of `w : α → ℝ` under the lottery `p` (a `tsum`; it is a
finite sum when `p` has finite support, `lotteryExpect_eq_sum`). -/
noncomputable def lotteryExpect {α : Type*} (p : PMF α) (w : α → ℝ) : ℝ :=
  ∑' x, (p x).toReal * w x

theorem lotteryExpect_pure {α : Type*} (x : α) (w : α → ℝ) :
    lotteryExpect (PMF.pure x) w = w x := by
  classical
  unfold lotteryExpect
  rw [tsum_eq_single x]
  · simp
  · intro b hb
    simp [PMF.pure_apply, hb]

theorem lotteryExpect_eq_sum {α : Type*} {p : PMF α} {S : Finset α}
    (hS : ∀ x ∈ p.support, x ∈ S) (w : α → ℝ) :
    lotteryExpect p w = ∑ x ∈ S, (p x).toReal * w x := by
  unfold lotteryExpect
  refine tsum_eq_sum fun x hx => ?_
  rw [(p.apply_eq_zero_iff x).mpr fun h => hx (hS x h)]
  simp

theorem lotteryExpect_congr {α : Type*} {p : PMF α} {w w' : α → ℝ}
    (h : ∀ x ∈ p.support, w x = w' x) : lotteryExpect p w = lotteryExpect p w' := by
  unfold lotteryExpect
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ p.support
  · rw [h x hx]
  · rw [(p.apply_eq_zero_iff x).mpr hx]
    simp

/-- The expected value under a compound lottery `p.bind f` when `p` has finite support:
`E_{p.bind f} w = ∑ₓ p(x) E_{f x} w`. -/
theorem lotteryExpect_bind {α β : Type*} {p : PMF α} {f : α → PMF β} {S : Finset α}
    (hS : ∀ x ∈ p.support, x ∈ S) (w : β → ℝ)
    (hsum : ∀ x ∈ S, Summable fun y => ((f x) y).toReal * w y) :
    lotteryExpect (p.bind f) w = ∑ x ∈ S, (p x).toReal * lotteryExpect (f x) w := by
  unfold lotteryExpect
  have h1 : ∀ y, ((p.bind f) y).toReal = ∑ x ∈ S, (p x).toReal * ((f x) y).toReal := by
    intro y
    rw [PMF.bind_apply, tsum_eq_sum (s := S) fun x hx => by
      rw [(p.apply_eq_zero_iff x).mpr fun h => hx (hS x h), zero_mul]]
    rw [ENNReal.toReal_sum fun x _ => ENNReal.mul_ne_top (p.apply_ne_top x)
      ((f x).apply_ne_top y)]
    simp only [ENNReal.toReal_mul]
  simp_rw [h1, Finset.sum_mul]
  rw [Summable.tsum_finsetSum fun x hx => ?_]
  · refine Finset.sum_congr rfl fun x _ => ?_
    simp_rw [mul_assoc]
    rw [tsum_mul_left]
  · simp_rw [mul_assoc]
    exact (hsum x hx).mul_left _

/-- The expected value under the image lottery `p.map g` when `p` has finite support. -/
theorem lotteryExpect_map {α β : Type*} {p : PMF α} {S : Finset α}
    (hS : ∀ x ∈ p.support, x ∈ S) (g : α → β) (w : β → ℝ) :
    lotteryExpect (p.map g) w = lotteryExpect p (w ∘ g) := by
  classical
  rw [← PMF.bind_pure_comp, lotteryExpect_bind hS w fun x _ => ?_, lotteryExpect_eq_sum hS]
  · simp [lotteryExpect_pure]
  · refine summable_of_ne_finset_zero (s := {g x}) fun y hy => ?_
    have : y ≠ g x := by simpa using hy
    simp [PMF.pure_apply, this]

/-- Two compound lotteries agree if their continuations agree on the support. -/
theorem lottery_bind_congr {α β : Type*} (p : PMF α) {f g : α → PMF β}
    (h : ∀ x ∈ p.support, f x = g x) : p.bind f = p.bind g := by
  ext y
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ p.support
  · rw [h x hx]
  · rw [(p.apply_eq_zero_iff x).mpr hx, zero_mul, zero_mul]

/-- Two image lotteries agree if the maps agree on the support. -/
theorem lottery_map_congr {α β : Type*} (p : PMF α) {f g : α → β}
    (h : ∀ x ∈ p.support, f x = g x) : p.map f = p.map g := by
  rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  exact lottery_bind_congr p fun x hx => by simp [h x hx]

/-! ### §6.3.1: extensive games with perfect information and chance moves -/

/-- **Claim** (O&R, §6.3.1, pp. 101-102). An *extensive game form with perfect information and
chance moves* `⟨N, H, P, f_c⟩`: the histories of an `ExtensiveGameForm` whose player function
takes values in `Option N` (`none` is chance, the book's `c`), and for every nonterminal
history `h` with `P(h) = c` a probability measure `f_c(·|h)` on `A(h)` (a `PMF A` whose support
lies in `A(h)`). Nothing is finite: the action type is arbitrary and infinite histories are
allowed. -/
structure ChanceGameForm (N A : Type*) where
  /-- The histories and the player function `P : H \ Z → N ∪ {c}` (`none` = chance). -/
  form : ExtensiveGameForm (Option N) A
  /-- `f_c(·|h)` at the chance histories. -/
  chance : (h : List A) → form.IsNonterminal h ∧ form.player h = none → PMF A
  /-- `f_c(·|h)` is a probability measure on `A(h)`. -/
  chance_mem : ∀ h hc a, chance h hc a ≠ 0 → h ++ [a] ∈ form.H

namespace ChanceGameForm

variable (F : ChanceGameForm N A)

/-- `h` is a history after which chance moves (`P(h) = c`). -/
def IsChanceHistory (h : List A) : Prop := F.form.IsNonterminal h ∧ F.form.player h = none

/-- A strategy of player `i` (O&R, p. 102: "defined as before"): an action in `A(h)` at each
nonterminal history with `P(h) = i`. -/
abbrev Strategy (i : N) : Type _ := F.form.Strategy (some i)

/-- The profile of the underlying game form that completes `s` at the chance histories by an
arbitrary action of `A(h)` (it never matters: chance draws from `f_c` there). -/
noncomputable def fillChance (s : Profile F.Strategy) : Profile F.form.Strategy
  | none => fun g => ⟨g.2.1.2.choose, g.2.1.2.choose_spec⟩
  | some i => s i

theorem act_fillChance (s : Profile F.Strategy) {h : List A} (hh : F.form.IsNonterminal h)
    {i : N} (hp : F.form.player h = some i) :
    F.form.act (F.fillChance s) h hh = (s i ⟨h, hh, hp⟩).1 := by
  have key : ∀ (j : Option N) (hj : F.form.player h = j), j = some i →
      (F.fillChance s j ⟨h, hh, hj⟩).1 = (s i ⟨h, hh, hp⟩).1 := by
    rintro _ hj rfl
    rfl
  exact key _ rfl hp

open Classical in
/-- One step of play under `s` as a lottery over histories: at a chance history `h` the next
history is `(h, a)` with probability `f_c(a|h)`; at a player's history it is `(h, sᵢ(h))`;
any other list stays put. -/
noncomputable def stepLottery (s : Profile F.Strategy) (h : List A) : PMF (List A) :=
  if hc : F.IsChanceHistory h then (F.chance h hc).map (fun a => h ++ [a])
  else PMF.pure (F.form.step (F.fillChance s) h)

/-- The lottery over the history reached after `n` steps of play under `s` from `h` (the draws
of chance at different histories are independent: each step is drawn afresh). -/
noncomputable def playLottery (s : Profile F.Strategy) : ℕ → List A → PMF (List A)
  | 0, h => PMF.pure h
  | n + 1, h => (F.stepLottery s h).bind (playLottery s n)

theorem stepLottery_of_chance (s : Profile F.Strategy) {h : List A} (hc : F.IsChanceHistory h) :
    F.stepLottery s h = (F.chance h hc).map (fun a => h ++ [a]) := by
  simp [stepLottery, hc]

theorem stepLottery_of_not_chance (s : Profile F.Strategy) {h : List A}
    (hc : ¬F.IsChanceHistory h) :
    F.stepLottery s h = PMF.pure (F.form.step (F.fillChance s) h) := by
  simp [stepLottery, hc]

theorem playLottery_zero (s : Profile F.Strategy) (h : List A) :
    F.playLottery s 0 h = PMF.pure h := rfl

theorem playLottery_succ (s : Profile F.Strategy) (n : ℕ) (h : List A) :
    F.playLottery s (n + 1) h = (F.stepLottery s h).bind (F.playLottery s n) := rfl

/-- Play stays at a history that is not nonterminal. -/
theorem stepLottery_of_not_isNonterminal (s : Profile F.Strategy) {h : List A}
    (hh : ¬F.form.IsNonterminal h) : F.stepLottery s h = PMF.pure h := by
  rw [F.stepLottery_of_not_chance s fun hc => hh hc.1,
    F.form.step_of_not_isNonterminal _ hh]

theorem playLottery_of_not_isNonterminal (s : Profile F.Strategy) {h : List A}
    (hh : ¬F.form.IsNonterminal h) (n : ℕ) : F.playLottery s n h = PMF.pure h := by
  induction n with
  | zero => rfl
  | succ n ih => rw [playLottery_succ, F.stepLottery_of_not_isNonterminal s hh, PMF.pure_bind, ih]

/-- The last step of play: `n + 1` steps are `n` steps followed by one more. -/
theorem playLottery_succ' (s : Profile F.Strategy) (n : ℕ) (h : List A) :
    F.playLottery s (n + 1) h = (F.playLottery s n h).bind (F.stepLottery s) := by
  induction n generalizing h with
  | zero => simp [playLottery, PMF.bind_pure]
  | succ n ih =>
    rw [playLottery_succ, playLottery_succ, PMF.bind_bind]
    exact congrArg _ (funext fun g => ih g)

/-- The histories that can follow `h` in one step. -/
theorem mem_support_stepLottery (s : Profile F.Strategy) {h l : List A} (hh : h ∈ F.form.H)
    (hl : l ∈ (F.stepLottery s h).support) :
    l ∈ F.form.H ∧ h <+: l ∧ (F.form.IsNonterminal h → l.length = h.length + 1) ∧
      (¬F.form.IsNonterminal h → l = h) := by
  by_cases hc : F.IsChanceHistory h
  · rw [F.stepLottery_of_chance s hc, PMF.mem_support_map_iff] at hl
    obtain ⟨a, ha, rfl⟩ := hl
    exact ⟨F.chance_mem h hc a ha, List.prefix_append _ _, fun _ => by simp,
      fun hn => absurd hc.1 hn⟩
  · rw [F.stepLottery_of_not_chance s hc, PMF.mem_support_pure_iff] at hl
    subst hl
    refine ⟨F.form.step_mem _ hh, F.form.prefix_step _ _, fun hn => ?_, fun hn => ?_⟩
    · rw [F.form.step_of_isNonterminal _ hn]
      simp
    · rw [F.form.step_of_not_isNonterminal _ hn]

/-- The histories reached after `n` steps from a history `h`: histories extending `h`, which
are terminal or have at least `n` more actions. -/
theorem mem_support_playLottery (s : Profile F.Strategy) (n : ℕ) {h l : List A}
    (hh : h ∈ F.form.H) (hl : l ∈ (F.playLottery s n h).support) :
    l ∈ F.form.H ∧ h <+: l ∧ (¬F.form.IsNonterminal l ∨ h.length + n ≤ l.length) := by
  induction n generalizing h with
  | zero =>
    rw [playLottery_zero, PMF.mem_support_pure_iff] at hl
    subst hl
    exact ⟨hh, List.prefix_refl _, Or.inr le_rfl⟩
  | succ n ih =>
    by_cases hn : F.form.IsNonterminal h
    · rw [playLottery_succ, PMF.mem_support_bind_iff] at hl
      obtain ⟨g, hg, hlg⟩ := hl
      obtain ⟨gH, hpre, hlen, -⟩ := F.mem_support_stepLottery s hh hg
      obtain ⟨lH, hpre', hl'⟩ := ih gH hlg
      refine ⟨lH, hpre.trans hpre', hl'.imp id fun e => ?_⟩
      rw [hlen hn] at e
      omega
    · rw [F.playLottery_of_not_isNonterminal s hn, PMF.mem_support_pure_iff] at hl
      subst hl
      exact ⟨hh, List.prefix_refl _, Or.inl hn⟩

/-- Plays under two profiles that prescribe the same actions at every player's history
extending `g` have the same lotteries from `g`. -/
theorem playLottery_congr {s t : Profile F.Strategy} {g : List A}
    (hst : ∀ q (hq : F.form.IsNonterminal q), F.form.player q ≠ none → g <+: q →
      F.form.act (F.fillChance s) q hq = F.form.act (F.fillChance t) q hq) (n : ℕ) :
    F.playLottery s n g = F.playLottery t n g := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    have hstep : F.stepLottery s g = F.stepLottery t g := by
      by_cases hc : F.IsChanceHistory g
      · rw [F.stepLottery_of_chance s hc, F.stepLottery_of_chance t hc]
      · rw [F.stepLottery_of_not_chance s hc, F.stepLottery_of_not_chance t hc]
        by_cases hn : F.form.IsNonterminal g
        · rw [F.form.step_of_isNonterminal _ hn, F.form.step_of_isNonterminal _ hn,
            hst g hn (fun hp => hc ⟨hn, hp⟩) (List.prefix_refl _)]
        · rw [F.form.step_of_not_isNonterminal _ hn, F.form.step_of_not_isNonterminal _ hn]
    rw [playLottery_succ, playLottery_succ, hstep]
    refine lottery_bind_congr _ fun g' hg' => ih fun q hq hp hpre => hst q hq hp ?_
    have : g <+: g' := by
      by_cases hc : F.IsChanceHistory g
      · rw [F.stepLottery_of_chance t hc, PMF.mem_support_map_iff] at hg'
        obtain ⟨a, -, rfl⟩ := hg'
        exact List.prefix_append _ _
      · rw [F.stepLottery_of_not_chance t hc, PMF.mem_support_pure_iff] at hg'
        rw [hg']
        exact F.form.prefix_step _ _
    exact this.trans hpre

open Classical in
/-- A bound on the lengths of the histories when the game has a finite horizon (`0` otherwise):
after this many steps every play has stopped. -/
noncomputable def horizonBound : ℕ :=
  if hF : F.form.HasFiniteHorizon then hF.choose else 0

theorem length_le_horizonBound (hF : F.form.HasFiniteHorizon) {h : List A}
    (hh : h ∈ F.form.H) : h.length ≤ F.horizonBound := by
  simp only [horizonBound, hF, ↓reduceDIte]
  exact hF.choose_spec h hh

/-- In a finite horizon game, after `horizonBound` steps play has reached a (finite) terminal
history with probability one. -/
theorem isFiniteTerminal_of_mem_support (hF : F.form.HasFiniteHorizon) (s : Profile F.Strategy)
    {n : ℕ} {h l : List A} (hh : h ∈ F.form.H) (hn : F.horizonBound ≤ h.length + n)
    (hl : l ∈ (F.playLottery s n h).support) : F.form.IsFiniteTerminal l := by
  obtain ⟨lH, -, hl'⟩ := F.mem_support_playLottery s n hh hl
  refine ⟨lH, fun a ha => ?_⟩
  have h1 := F.length_le_horizonBound hF ha
  simp only [List.length_append, List.length_singleton] at h1
  rcases hl' with hnt | hlen
  · exact hnt ⟨lH, a, ha⟩
  · omega

/-- Once play has stopped with probability one, further steps change nothing. -/
theorem playLottery_eq_of_le (hF : F.form.HasFiniteHorizon) (s : Profile F.Strategy)
    {n m : ℕ} {h : List A} (hh : h ∈ F.form.H) (hn : F.horizonBound ≤ h.length + n)
    (hm : n ≤ m) : F.playLottery s m h = F.playLottery s n h := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
    rw [F.playLottery_succ', ih]
    refine (lottery_bind_congr _ fun l hl => ?_).trans (PMF.bind_pure _)
    exact F.stepLottery_of_not_isNonterminal s fun hnt =>
      (F.isFiniteTerminal_of_mem_support hF s hh hn hl).2 _ hnt.2.choose_spec

/-- The lottery over the terminal history reached from `h` under `s`, as a lottery over
histories: the play after `horizonBound` steps (meaningful in finite horizon games). -/
noncomputable def histLottery (s : Profile F.Strategy) (h : List A) : PMF (List A) :=
  F.playLottery s F.horizonBound h

theorem histLottery_eq_playLottery (hF : F.form.HasFiniteHorizon) (s : Profile F.Strategy)
    {n : ℕ} {h : List A} (hh : h ∈ F.form.H) (hn : F.horizonBound ≤ h.length + n) :
    F.histLottery s h = F.playLottery s n h := by
  unfold histLottery
  rw [← F.playLottery_eq_of_le hF s hh hn (le_max_left n F.horizonBound),
    F.playLottery_eq_of_le hF s hh (Nat.le_add_left _ _) (le_max_right n F.horizonBound)]

theorem histLottery_of_not_isNonterminal (s : Profile F.Strategy) {h : List A}
    (hh : ¬F.form.IsNonterminal h) : F.histLottery s h = PMF.pure h :=
  F.playLottery_of_not_isNonterminal s hh _

theorem isFiniteTerminal_of_mem_support_histLottery (hF : F.form.HasFiniteHorizon)
    (s : Profile F.Strategy) {h l : List A} (hh : h ∈ F.form.H)
    (hl : l ∈ (F.histLottery s h).support) : F.form.IsFiniteTerminal l :=
  F.isFiniteTerminal_of_mem_support hF s hh (Nat.le_add_left _ _) hl

theorem mem_support_histLottery (s : Profile F.Strategy) {h l : List A} (hh : h ∈ F.form.H)
    (hl : l ∈ (F.histLottery s h).support) : l ∈ F.form.H ∧ h <+: l :=
  (F.mem_support_playLottery s _ hh hl).imp_right fun h => h.1

theorem horizonBound_pos (hF : F.form.HasFiniteHorizon) {h : List A}
    (hh : F.form.IsNonterminal h) : h.length + 1 ≤ F.horizonBound := by
  have := F.length_le_horizonBound hF hh.2.choose_spec
  simpa using this

/-- At a player's history the play continues from `(h, sᵢ(h))`. -/
theorem histLottery_player (hF : F.form.HasFiniteHorizon) (s : Profile F.Strategy)
    {h : List A} (hh : F.form.IsNonterminal h) (hp : F.form.player h ≠ none) :
    F.histLottery s h = F.histLottery s (h ++ [F.form.act (F.fillChance s) h hh]) := by
  obtain ⟨k, hk⟩ : ∃ k, F.horizonBound = k + 1 :=
    Nat.exists_eq_add_of_le' (by have := F.horizonBound_pos hF hh; omega)
  have hmem := F.form.act_mem (F.fillChance s) h hh
  rw [F.histLottery_eq_playLottery hF s hmem (n := k) (by simp; omega)]
  unfold histLottery
  rw [hk, playLottery_succ, F.stepLottery_of_not_chance s fun hc => hp hc.2,
    F.form.step_of_isNonterminal _ hh, PMF.pure_bind]

/-- At a chance history the play continues from `(h, a)` with probability `f_c(a|h)`. -/
theorem histLottery_chance (hF : F.form.HasFiniteHorizon) (s : Profile F.Strategy)
    {h : List A} (hc : F.IsChanceHistory h) :
    F.histLottery s h = (F.chance h hc).bind fun a => F.histLottery s (h ++ [a]) := by
  obtain ⟨k, hk⟩ : ∃ k, F.horizonBound = k + 1 :=
    Nat.exists_eq_add_of_le' (by have := F.horizonBound_pos hF hc.1; omega)
  unfold histLottery
  rw [hk, playLottery_succ, F.stepLottery_of_chance s hc, PMF.bind_map]
  refine lottery_bind_congr _ fun a ha => ?_
  have hmem := F.chance_mem h hc a ha
  rw [← hk]
  exact (F.histLottery_eq_playLottery hF s hmem (n := k) (by simp; omega)).symm

open Classical in
/-- The terminal history `l` (or the default `z` if `l` is not a finite terminal history). -/
noncomputable def terminalOf (z : F.form.Terminal) (l : List A) : F.form.Terminal :=
  if hl : F.form.IsFiniteTerminal l then ⟨Sum.inl l, hl⟩ else z

theorem terminalOf_of_isFiniteTerminal (z : F.form.Terminal) {l : List A}
    (hl : F.form.IsFiniteTerminal l) : F.terminalOf z l = ⟨Sum.inl l, hl⟩ := by
  simp [terminalOf, hl]

/-- **Claim** (O&R, §6.3.1, p. 102). The *outcome* of a strategy profile is a probability
distribution over terminal histories: `outcomeLottery s h hh` is the lottery over the terminal
histories reached from `h` (the outcome `O(s)` is the one from `∅`, `outcomeLottery s [] _`).
It is defined through the play after `horizonBound` steps, so it is the outcome lottery in
every finite horizon game (`isFiniteTerminal_of_mem_support_histLottery`); the default
terminal history used off the support never matters (`outcomeLottery_eq_map`). -/
noncomputable def outcomeLottery (s : Profile F.Strategy) (h : List A) (hh : h ∈ F.form.H) :
    PMF F.form.Terminal :=
  (F.histLottery s h).map (F.terminalOf (F.form.outcomeFrom (F.fillChance s) h hh))

theorem outcomeLottery_eq_map (hF : F.form.HasFiniteHorizon) (s : Profile F.Strategy)
    {h : List A} (hh : h ∈ F.form.H) (z : F.form.Terminal) :
    F.outcomeLottery s h hh = (F.histLottery s h).map (F.terminalOf z) := by
  refine lottery_map_congr _ fun l hl => ?_
  have ht := F.isFiniteTerminal_of_mem_support_histLottery hF s hh hl
  rw [F.terminalOf_of_isFiniteTerminal _ ht, F.terminalOf_of_isFiniteTerminal _ ht]

/-- At a finite terminal history the outcome is that history for sure. -/
theorem outcomeLottery_of_isFiniteTerminal (s : Profile F.Strategy) {h : List A}
    (ht : F.form.IsFiniteTerminal h) :
    F.outcomeLottery s h ht.1 = PMF.pure ⟨Sum.inl h, ht⟩ := by
  unfold outcomeLottery
  rw [F.histLottery_of_not_isNonterminal s fun hn => ht.2 _ hn.2.choose_spec, PMF.pure_map,
    F.terminalOf_of_isFiniteTerminal _ ht]

/-- At a player's history the outcome is the one from `(h, sᵢ(h))`. -/
theorem outcomeLottery_player (hF : F.form.HasFiniteHorizon) (s : Profile F.Strategy)
    {h : List A} (hh : F.form.IsNonterminal h) (hp : F.form.player h ≠ none) :
    F.outcomeLottery s h hh.1 =
      F.outcomeLottery s (h ++ [F.form.act (F.fillChance s) h hh])
        (F.form.act_mem (F.fillChance s) h hh) := by
  obtain ⟨z⟩ : Nonempty F.form.Terminal := ⟨F.form.outcomeFrom (F.fillChance s) h hh.1⟩
  rw [F.outcomeLottery_eq_map hF s _ z, F.outcomeLottery_eq_map hF s _ z,
    F.histLottery_player hF s hh hp]

/-- The outcome lottery from `h` depends only on the lottery over histories from `h`. -/
theorem outcomeLottery_congr (hF : F.form.HasFiniteHorizon) {s t : Profile F.Strategy}
    {h : List A} (hh : h ∈ F.form.H) (hst : F.histLottery s h = F.histLottery t h) :
    F.outcomeLottery s h hh = F.outcomeLottery t h hh := by
  obtain ⟨z⟩ : Nonempty F.form.Terminal := ⟨F.form.outcomeFrom (F.fillChance s) h hh⟩
  rw [F.outcomeLottery_eq_map hF s _ z, F.outcomeLottery_eq_map hF t _ z, hst]

/-- **Claim** (O&R, §6.3.1, pp. 101-102). In a finite horizon game with chance moves the
outcome of a profile `s` from a history `h` is a lottery over terminal histories extending `h`,
determined recursively: at a player's history it is the outcome from `(h, sᵢ(h))`, at a chance
history it is the compound lottery that continues from `(h, a)` with probability `f_c(a|h)`
(the draws at different histories are independent), and at a terminal history it is that
history for sure. -/
theorem claim_6_3_b (hF : F.form.HasFiniteHorizon) (s : Profile F.Strategy) :
    (∀ h l, h ∈ F.form.H → l ∈ (F.histLottery s h).support →
      F.form.IsFiniteTerminal l ∧ h <+: l) ∧
    (∀ h (hh : F.form.IsNonterminal h), F.form.player h ≠ none →
      F.histLottery s h = F.histLottery s (h ++ [F.form.act (F.fillChance s) h hh])) ∧
    (∀ h (hc : F.IsChanceHistory h),
      F.histLottery s h = (F.chance h hc).bind fun a => F.histLottery s (h ++ [a])) ∧
    (∀ h (ht : F.form.IsFiniteTerminal h),
      F.outcomeLottery s h ht.1 = PMF.pure ⟨Sum.inl h, ht⟩) :=
  ⟨fun _ _ hh hl => ⟨F.isFiniteTerminal_of_mem_support_histLottery hF s hh hl,
      (F.mem_support_histLottery s hh hl).2⟩,
    fun _ hh hp => F.histLottery_player hF s hh hp, fun _ hc => F.histLottery_chance hF s hc,
    fun _ ht => F.outcomeLottery_of_isFiniteTerminal s ht⟩

theorem outcomeLottery_eq_of_eq (s : Profile F.Strategy) {h h' : List A} (e : h = h')
    (hh : h ∈ F.form.H) (hh' : h' ∈ F.form.H) :
    F.outcomeLottery s h hh = F.outcomeLottery s h' hh' := by
  subst e
  rfl

/-- If two profiles prescribe the same action at every player's history extending `g`, their
lotteries from `g` agree. -/
theorem histLottery_congr {s t : Profile F.Strategy} {g : List A}
    (hst : ∀ q (hq : F.form.IsNonterminal q), F.form.player q ≠ none → g <+: q →
      F.form.act (F.fillChance s) q hq = F.form.act (F.fillChance t) q hq) :
    F.histLottery s g = F.histLottery t g :=
  F.playLottery_congr hst _

/-- The action at a player's history depends only on the strategy of that player. -/
theorem act_fillChance_congr {s t : Profile F.Strategy} {q : List A}
    (hq : F.form.IsNonterminal q) (hp : F.form.player q ≠ none)
    (h : ∀ j (hj : F.form.player q = some j), (s j ⟨q, hq, hj⟩).1 = (t j ⟨q, hq, hj⟩).1) :
    F.form.act (F.fillChance s) q hq = F.form.act (F.fillChance t) q hq := by
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hp
  rw [F.act_fillChance s hq hj, F.act_fillChance t hq hj, h j hj]

/-! #### Finite games: expected payoffs computed recursively -/

open Classical in
/-- A payoff function on terminal histories read on lists (`0` off the finite terminal
histories). -/
noncomputable def liftPayoff (u : F.form.Terminal → ℝ) (l : List A) : ℝ :=
  if hl : F.form.IsFiniteTerminal l then u ⟨Sum.inl l, hl⟩ else 0

/-- The expected value of `w` over the terminal history reached from `h` under `s`. -/
noncomputable def expectFrom (s : Profile F.Strategy) (w : List A → ℝ) (h : List A) : ℝ :=
  lotteryExpect (F.histLottery s h) w

theorem mem_support_histLottery_or (s : Profile F.Strategy) {g l : List A}
    (hl : l ∈ (F.histLottery s g).support) : l ∈ F.form.H ∨ l = g := by
  by_cases hg : g ∈ F.form.H
  · exact Or.inl (F.mem_support_histLottery s hg hl).1
  · rw [F.histLottery_of_not_isNonterminal s fun hn => hg hn.1,
      PMF.mem_support_pure_iff] at hl
    exact Or.inr hl

theorem summable_histLottery (hfin : F.form.H.Finite) (s : Profile F.Strategy) (g : List A)
    (w : List A → ℝ) : Summable fun l => ((F.histLottery s g) l).toReal * w l := by
  classical
  refine summable_of_ne_finset_zero (s := insert g hfin.toFinset) fun l hl => ?_
  rw [((F.histLottery s g).apply_eq_zero_iff l).mpr fun h => hl ?_]
  · simp
  · rcases F.mem_support_histLottery_or s h with h' | h'
    · exact Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr h')
    · exact h' ▸ Finset.mem_insert_self _ _

theorem expectFrom_of_not_isNonterminal (s : Profile F.Strategy) (w : List A → ℝ)
    {h : List A} (hh : ¬F.form.IsNonterminal h) : F.expectFrom s w h = w h := by
  rw [expectFrom, F.histLottery_of_not_isNonterminal s hh, lotteryExpect_pure]

theorem expectFrom_player (hF : F.form.HasFiniteHorizon) (s : Profile F.Strategy)
    (w : List A → ℝ) {h : List A} (hh : F.form.IsNonterminal h) (hp : F.form.player h ≠ none) :
    F.expectFrom s w h = F.expectFrom s w (h ++ [F.form.act (F.fillChance s) h hh]) := by
  rw [expectFrom, F.histLottery_player hF s hh hp]
  rfl

theorem expectFrom_chance (hfin : F.form.H.Finite) (s : Profile F.Strategy) (w : List A → ℝ)
    {h : List A} (hc : F.IsChanceHistory h) {S : Finset A}
    (hS : ∀ a, F.chance h hc a ≠ 0 → a ∈ S) :
    F.expectFrom s w h = ∑ a ∈ S, (F.chance h hc a).toReal * F.expectFrom s w (h ++ [a]) := by
  have hF := F.form.hasFiniteHorizon_of_isFinite (F.form.isFinite_iff.mpr hfin)
  rw [expectFrom, F.histLottery_chance hF s hc]
  exact lotteryExpect_bind (fun a ha => hS a ha) w fun a _ => F.summable_histLottery hfin s _ w

/-- In a finite game the expected payoff of the outcome lottery from `h` is computed by the
recursion `expectFrom`. -/
theorem lotteryExpect_outcomeLottery (hfin : F.form.H.Finite) (s : Profile F.Strategy)
    {h : List A} (hh : h ∈ F.form.H) (u : F.form.Terminal → ℝ) :
    lotteryExpect (F.outcomeLottery s h hh) u = F.expectFrom s (F.liftPayoff u) h := by
  have hF := F.form.hasFiniteHorizon_of_isFinite (F.form.isFinite_iff.mpr hfin)
  unfold outcomeLottery
  rw [lotteryExpect_map (S := hfin.toFinset)
    (fun l hl => hfin.mem_toFinset.mpr (F.mem_support_histLottery s hh hl).1), expectFrom]
  refine lotteryExpect_congr fun l hl => ?_
  have ht := F.isFiniteTerminal_of_mem_support_histLottery hF s hh hl
  simp only [comp_apply, F.terminalOf_of_isFiniteTerminal _ ht, liftPayoff, ht, ↓reduceDIte]

/-- In a finite game the probability that the outcome from `h` is the finite terminal history
`k` is the expected value of the indicator of `k`. -/
theorem toReal_outcomeLottery_apply [DecidableEq A] (hfin : F.form.H.Finite)
    (s : Profile F.Strategy)
    {h : List A} (hh : h ∈ F.form.H) {k : List A} (hk : F.form.IsFiniteTerminal k) :
    (F.outcomeLottery s h hh ⟨Sum.inl k, hk⟩).toReal =
      F.expectFrom s (fun l => if l = k then 1 else 0) h := by
  classical
  have e1 : (F.outcomeLottery s h hh ⟨Sum.inl k, hk⟩).toReal =
      lotteryExpect (F.outcomeLottery s h hh) fun z => if z = ⟨Sum.inl k, hk⟩ then 1 else 0 := by
    unfold lotteryExpect
    rw [tsum_eq_single ⟨Sum.inl k, hk⟩ fun z hz => by simp [hz]]
    simp
  rw [e1, F.lotteryExpect_outcomeLottery hfin]
  congr 1
  funext l
  unfold liftPayoff
  by_cases hl : F.form.IsFiniteTerminal l
  · by_cases e : l = k
    · subst e
      simp [hl]
    · have hz : (⟨Sum.inl l, hl⟩ : F.form.Terminal) ≠ ⟨Sum.inl k, hk⟩ := fun hz =>
        e (by simpa using congrArg Subtype.val hz)
      simp [hl, e, hz]
  · have hne : l ≠ k := fun e => hl (e ▸ hk)
    simp [hl, hne]

/-- The payoff function of the mover `j ∈ N ∪ {c}` read on lists (`0` for chance). -/
noncomputable def moverLift (u : N → F.form.Terminal → ℝ) : Option N → List A → ℝ
  | none => fun _ => 0
  | some i => F.liftPayoff (u i)

/-- The profile of the players in a profile of the underlying game form. -/
def toChanceProfile (P : Profile F.form.Strategy) : Profile F.Strategy := fun i => P (some i)

theorem act_fillChance_choiceProfile {d : List A → A}
    (hd : ∀ g, F.form.IsNonterminal g → g ++ [d g] ∈ F.form.H) (c : List A → A) {q : List A}
    (hq : F.form.IsNonterminal q) (hp : F.form.player q ≠ none) :
    F.form.act (F.fillChance (F.toChanceProfile (F.form.choiceProfile hd c))) q hq =
      F.form.admissible d c q := by
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hp
  rw [F.act_fillChance _ hq hj]
  rfl

open Classical in
/-- The backward induction choice at `h` given the profile `s` on the longer histories: an
action maximising the mover's expected payoff from `(h, a)`, if there is one; `d h` otherwise. -/
noncomputable def cbiBest (u : N → F.form.Terminal → ℝ) (d : List A → A) (s : Profile F.Strategy)
    (h : List A) : A :=
  if hex : ∃ a, h ++ [a] ∈ F.form.H ∧ ∀ b, h ++ [b] ∈ F.form.H →
      F.expectFrom s (F.moverLift u (F.form.player h)) (h ++ [b]) ≤
        F.expectFrom s (F.moverLift u (F.form.player h)) (h ++ [a])
  then hex.choose else d h

open Classical in
/-- One step of the backward induction recursion with chance moves. -/
noncomputable def cbiStep (u : N → F.form.Terminal → ℝ) {d : List A → A}
    (hd : ∀ g, F.form.IsNonterminal g → g ++ [d g] ∈ F.form.H) (h : List A)
    (rec : (h' : List A) → F.form.LongerHistory h' h → A) : A :=
  F.cbiBest u d (F.toChanceProfile (F.form.choiceProfile hd fun g =>
    if hg : F.form.LongerHistory g h then rec g hg else d g)) h

/-- The backward induction choice function with chance moves (well-founded recursion on the
remaining length). -/
noncomputable def cbiChoice (u : N → F.form.Terminal → ℝ) (hwf : WellFounded F.form.LongerHistory)
    {d : List A → A} (hd : ∀ g, F.form.IsNonterminal g → g ++ [d g] ∈ F.form.H) : List A → A :=
  hwf.fix (F.cbiStep u hd)

/-- The backward induction profile with chance moves. -/
noncomputable def cbiProfile (u : N → F.form.Terminal → ℝ) (hwf : WellFounded F.form.LongerHistory)
    {d : List A → A} (hd : ∀ g, F.form.IsNonterminal g → g ++ [d g] ∈ F.form.H) :
    Profile F.Strategy :=
  F.toChanceProfile (F.form.choiceProfile hd (F.cbiChoice u hwf hd))

/-- **Backward induction with chance moves.** In a finite game the backward induction profile
leaves no player a profitable change of his action at any one of his histories (in expected
payoff). -/
theorem cbiProfile_oneShot (hfin : F.form.H.Finite) (u : N → F.form.Terminal → ℝ)
    (hwf : WellFounded F.form.LongerHistory) {d : List A → A}
    (hd : ∀ g, F.form.IsNonterminal g → g ++ [d g] ∈ F.form.H) {h : List A}
    (hh : F.form.IsNonterminal h) {i : N} (hp : F.form.player h = some i) {a : A}
    (ha : h ++ [a] ∈ F.form.H) :
    F.expectFrom (F.cbiProfile u hwf hd) (F.liftPayoff (u i)) (h ++ [a]) ≤
      F.expectFrom (F.cbiProfile u hwf hd) (F.liftPayoff (u i)) h := by
  classical
  have hF := F.form.hasFiniteHorizon_of_isFinite (F.form.isFinite_iff.mpr hfin)
  have hpn : F.form.player h ≠ none := by rw [hp]; exact Option.some_ne_none i
  set c := F.cbiChoice u hwf hd with hc
  set s := F.cbiProfile u hwf hd with hs
  set c' : List A → A := fun g => if hg : F.form.LongerHistory g h then c g else d g with hc'
  set s' := F.toChanceProfile (F.form.choiceProfile hd c') with hs'
  set w := F.liftPayoff (u i) with hw
  have hmw : F.moverLift u (F.form.player h) = w := by rw [hp]; rfl
  have hfix : c h = F.cbiBest u d s' h := by
    rw [hc, cbiChoice, WellFounded.fix_eq]
    rfl
  have hsame : ∀ b, h ++ [b] ∈ F.form.H →
      F.expectFrom s' w (h ++ [b]) = F.expectFrom s w (h ++ [b]) := by
    intro b _
    unfold expectFrom
    rw [F.histLottery_congr fun q hq hpq hpre => ?_]
    rw [F.act_fillChance_choiceProfile hd c' hq hpq, hs, cbiProfile,
      F.act_fillChance_choiceProfile hd _ hq hpq]
    have hlong : F.form.LongerHistory q h := by
      refine ⟨hq.1, ?_⟩
      have := hpre.length_le
      simp only [List.length_append, List.length_singleton] at this
      omega
    simp only [ExtensiveGameForm.admissible, hc', hlong, ↓reduceDIte]
    rfl
  obtain ⟨a₀, ha₀, hbest⟩ := Set.exists_max_image (F.form.actionSet h)
    (fun b => F.expectFrom s' w (h ++ [b])) (F.form.actionSet_finite hfin h) ⟨a, ha⟩
  have hex : ∃ a, h ++ [a] ∈ F.form.H ∧ ∀ b, h ++ [b] ∈ F.form.H →
      F.expectFrom s' (F.moverLift u (F.form.player h)) (h ++ [b]) ≤
        F.expectFrom s' (F.moverLift u (F.form.player h)) (h ++ [a]) := by
    rw [hmw]
    exact ⟨a₀, ha₀, fun b hb => hbest b hb⟩
  have hch : c h = hex.choose := by
    rw [hfix]
    simp only [cbiBest, hex, ↓reduceDIte]
  obtain ⟨hmem, hmax₀⟩ := hex.choose_spec
  have hmax : ∀ b, h ++ [b] ∈ F.form.H →
      F.expectFrom s' w (h ++ [b]) ≤ F.expectFrom s' w (h ++ [hex.choose]) := by
    rw [← hmw]
    exact hmax₀
  have hact : F.form.act (F.fillChance s) h hh = c h := by
    rw [hs, cbiProfile, F.act_fillChance_choiceProfile hd _ hh hpn]
    have hm : h ++ [c h] ∈ F.form.H := by rw [hch]; exact hmem
    change F.form.admissible d c h = c h
    simp only [ExtensiveGameForm.admissible, hm, ↓reduceIte]
  rw [F.expectFrom_player hF s w hh hpn, hact, hch, ← hsame _ hmem, ← hsame a ha]
  exact hmax a ha

end ChanceGameForm

/-- **Claim** (O&R, §6.3.1, pp. 101-102). An *extensive game with perfect information and
chance moves* `⟨N, H, P, f_c, (≿ᵢ)⟩`: a game form with chance moves and, for each player `i`,
a preference relation `≿ᵢ` on LOTTERIES over the set `Z` of terminal histories. -/
structure ChanceGame (N A : Type*) where
  /-- The game form `⟨N, H, P, f_c⟩`. -/
  form : ChanceGameForm N A
  /-- Player `i`'s preference over lotteries on terminal histories. -/
  pref : N → PMF form.form.Terminal → PMF form.form.Terminal → Prop
  /-- Each `≿ᵢ` is a preference relation. -/
  isPreference : ∀ i, IsPreference (pref i)

namespace ChanceGame

variable (G : ChanceGame N A)

/-- **Claim** (O&R, §6.3.1, p. 102): subgame perfect equilibrium of a game with chance moves,
"the same as before (Definition 97.2)": at every nonterminal history `h` with `P(h) = i`,
player `i` prefers the outcome lottery from `h` under `s*` to the one under any profile that
differs from `s*` only in his strategy. (The book does not define `≿ᵢ|h` on lotteries over
the terminal histories of `Γ(h)`; we use the push-forward along `z' ↦ (h, z')`, i.e. we compare
the lotteries over `Z` reached from `h`, as in `isSubgamePerfect_iff_outcomeFrom`.) -/
def IsSubgamePerfect (s : Profile G.form.Strategy) : Prop :=
  ∀ (h : List A) (hh : G.form.form.IsNonterminal h) (i : N), G.form.form.player h = some i →
    ∀ t : Profile G.form.Strategy, others t i = others s i →
      G.pref i (G.form.outcomeLottery s h hh.1) (G.form.outcomeLottery t h hh.1)

/-- The condition of the one deviation property (Lemma 98.2) for a game with chance moves: no
player gains by changing only his action at one of his histories. -/
def NoProfitableOneDeviation (s : Profile G.form.Strategy) : Prop :=
  ∀ (h : List A) (hh : G.form.form.IsNonterminal h) (i : N), G.form.form.player h = some i →
    ∀ (a : A) (ha : h ++ [a] ∈ G.form.form.H),
      G.pref i (G.form.outcomeLottery s h hh.1) (G.form.outcomeLottery s (h ++ [a]) ha)

/-- The payoff functions `u : N → Z → ℝ` represent the preferences by expected payoff (von
Neumann-Morgenstern preferences): `p ≿ᵢ q` iff `E_p uᵢ ≥ E_q uᵢ`. -/
def IsExpectedPayoffRep (u : N → G.form.form.Terminal → ℝ) : Prop :=
  ∀ i p q, G.pref i p q ↔ lotteryExpect q (u i) ≤ lotteryExpect p (u i)

/-- The game with chance moves whose players compare lotteries by the expected value of the
payoff functions `u`. -/
def ofExpectedPayoff (F : ChanceGameForm N A) (u : N → F.form.Terminal → ℝ) : ChanceGame N A where
  form := F
  pref i p q := lotteryExpect q (u i) ≤ lotteryExpect p (u i)
  isPreference i := isPreference_of_represents (u := fun p => lotteryExpect p (u i))
    fun _ _ => Iff.rfl

theorem ofExpectedPayoff_isExpectedPayoffRep (F : ChanceGameForm N A)
    (u : N → F.form.Terminal → ℝ) : (ofExpectedPayoff F u).IsExpectedPayoffRep u :=
  fun _ _ _ => Iff.rfl

/-- In a finite horizon game with chance moves a subgame perfect equilibrium has no profitable
one-shot deviation, whatever the preferences over lotteries. -/
theorem IsSubgamePerfect.noProfitableOneDeviation {G : ChanceGame N A}
    (hF : G.form.form.HasFiniteHorizon) {s : Profile G.form.Strategy} (hs : G.IsSubgamePerfect s) :
    G.NoProfitableOneDeviation s := by
  classical
  intro h hh i hp a ha
  set t := update s i (G.form.form.deviateAt (s i) h a ha) with ht
  have hpn : G.form.form.player h ≠ none := by rw [hp]; exact Option.some_ne_none i
  have := hs h hh i hp t (others_update s i _)
  have hact : G.form.form.act (G.form.fillChance t) h hh = a := by
    rw [G.form.act_fillChance t hh hp, ht, update_self]
    simp [ExtensiveGameForm.deviateAt]
  rw [G.form.outcomeLottery_player hF t hh hpn,
    G.form.outcomeLottery_eq_of_eq t (by rw [hact]) _ ha] at this
  rwa [G.form.outcomeLottery_congr hF ha (G.form.histLottery_congr fun q hq hpq hpre => ?_)]
  refine G.form.act_fillChance_congr hq hpq fun j hj => ?_
  by_cases hji : j = i
  · subst hji
    have hne : q ≠ h := by
      rintro rfl
      have := hpre.length_le
      simp at this
    simp [ht, ExtensiveGameForm.deviateAt, hne]
  · simp [ht, update_of_ne hji]

/-- **Exercise 102.1 [1]** (O&R, p. 102), corrected: the one deviation property for finite
extensive games with perfect information and chance moves when the preferences over lotteries
are represented by expected payoffs (von Neumann-Morgenstern preferences). For arbitrary
preference relations over lotteries the property fails (`exercise_102_1_1_printed_false`). -/
theorem exercise_102_1_1 (hfin : G.form.form.H.Finite) {u : N → G.form.form.Terminal → ℝ}
    (hu : G.IsExpectedPayoffRep u) (s : Profile G.form.Strategy) :
    G.IsSubgamePerfect s ↔ G.NoProfitableOneDeviation s := by
  have hF := G.form.form.hasFiniteHorizon_of_isFinite (G.form.form.isFinite_iff.mpr hfin)
  refine ⟨IsSubgamePerfect.noProfitableOneDeviation hF, fun hd => ?_⟩
  intro h hh i hp t ht
  rw [hu, G.form.lotteryExpect_outcomeLottery hfin, G.form.lotteryExpect_outcomeLottery hfin]
  set w := G.form.liftPayoff (u i)
  have key : ∀ g ∈ G.form.form.H, G.form.expectFrom t w g ≤ G.form.expectFrom s w g := by
    refine G.form.form.hasFiniteHorizon_induction hF fun g _ ih => ?_
    by_cases hn : G.form.form.IsNonterminal g
    · rcases hpg : G.form.form.player g with _ | j
      · have hc : G.form.IsChanceHistory g := ⟨hn, hpg⟩
        have hS : ∀ a, G.form.chance g hc a ≠ 0 →
            a ∈ (G.form.form.actionSet_finite hfin g).toFinset := fun a ha =>
          (Set.Finite.mem_toFinset _).mpr (G.form.chance_mem g hc a ha)
        rw [G.form.expectFrom_chance hfin t w hc hS, G.form.expectFrom_chance hfin s w hc hS]
        refine Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (ih a ?_)
          ENNReal.toReal_nonneg
        exact G.form.form.mem_actionSet.mp ((Set.Finite.mem_toFinset _).mp ha)
      · have hpn : G.form.form.player g ≠ none := by rw [hpg]; exact Option.some_ne_none j
        rw [G.form.expectFrom_player hF t w hn hpn, G.form.expectFrom_player hF s w hn hpn]
        by_cases hji : j = i
        · subst hji
          refine (ih _ (G.form.form.act_mem _ g hn)).trans ?_
          have hdg := hd g hn j hpg _ (G.form.form.act_mem (G.form.fillChance t) g hn)
          rw [hu, G.form.lotteryExpect_outcomeLottery hfin,
            G.form.lotteryExpect_outcomeLottery hfin,
            G.form.expectFrom_player hF s w hn hpn] at hdg
          exact hdg
        · have he : G.form.form.act (G.form.fillChance t) g hn =
              G.form.form.act (G.form.fillChance s) g hn :=
            G.form.act_fillChance_congr hn hpn fun k hk => by
              have hkj : k = j := Option.some_injective _ (hk.symm.trans hpg)
              subst hkj
              have := congrFun ht ⟨k, hji⟩
              simp only [others_apply] at this
              rw [this]
          rw [he]
          exact ih _ (G.form.form.act_mem _ g hn)
    · rw [G.form.expectFrom_of_not_isNonterminal t w hn,
        G.form.expectFrom_of_not_isNonterminal s w hn]
  exact key h hh.1

/-- **Exercise 102.1 [2]** (O&R, p. 102), corrected: Kuhn's theorem for finite extensive games
with perfect information and chance moves when the preferences over lotteries are represented
by expected payoffs: a subgame perfect equilibrium exists (backward induction, `cbiProfile`).
For arbitrary preference relations over lotteries it fails
(`exercise_102_1_2_printed_false`). -/
theorem exercise_102_1_2 (hfin : G.form.form.H.Finite) {u : N → G.form.form.Terminal → ℝ}
    (hu : G.IsExpectedPayoffRep u) : ∃ s, G.IsSubgamePerfect s := by
  classical
  have hF := G.form.form.hasFiniteHorizon_of_isFinite (G.form.form.isFinite_iff.mpr hfin)
  by_cases hne : Nonempty A
  · obtain ⟨a₀⟩ := hne
    let d : List A → A := fun g => if hg : G.form.form.IsNonterminal g then hg.2.choose else a₀
    have hd : ∀ g, G.form.form.IsNonterminal g → g ++ [d g] ∈ G.form.form.H := by
      intro g hg
      simp only [d, hg, ↓reduceDIte]
      exact hg.2.choose_spec
    refine ⟨G.form.cbiProfile u (G.form.form.longerHistory_wf hF) hd, ?_⟩
    refine (G.exercise_102_1_1 hfin hu _).mpr fun h hh i hp a ha => ?_
    rw [hu, G.form.lotteryExpect_outcomeLottery hfin, G.form.lotteryExpect_outcomeLottery hfin]
    exact G.form.cbiProfile_oneShot hfin u _ hd hh hp ha
  · have hno : ∀ h, ¬G.form.form.IsNonterminal h := fun h hh => hne ⟨hh.2.choose⟩
    exact ⟨fun _ g => absurd g.2.1 (hno g.1), fun h hh => absurd hh (hno h)⟩

end ChanceGame

/-! #### Exercise 102.1 as printed: a counterexample with non-expected-utility preferences -/

/-- The histories of the counterexample to Exercise 102.1 (actions `R = 0`, `L = 1`, chance
outcomes `z₀ = 2` and `X = 3`, then `a = 4`, `b = 5`): player 1 chooses `R` (terminal `z₁`) or
`L`; after `L` chance chooses `z₀` (terminal) or `X` with probability `1/2` each; at `X` player
1 chooses `a` (terminal `x_a`) or `b` (terminal `x_b`). -/
def exr102Histories : List (List (Fin 6)) :=
  [[], [0], [1], [1, 2], [1, 3], [1, 3, 4], [1, 3, 5]]

/-- The player function of the counterexample: chance (`none`) moves after `L`. -/
def exr102Player : List (Fin 6) → Option Unit
  | [1] => none
  | _ => some ()

/-- The histories and player function of the counterexample to Exercise 102.1. -/
abbrev exr102Tree : ExtensiveGameForm (Option Unit) (Fin 6) :=
  ExtensiveGameForm.ofList exr102Histories (by decide) (by decide) exr102Player

theorem exr102_isNonterminal_iff {h : List (Fin 6)} :
    exr102Tree.IsNonterminal h ↔ h = [] ∨ h = [1] ∨ h = [1, 3] := by
  rw [ExtensiveGameForm.isNonterminal_iff]
  constructor
  · rintro ⟨a, ha⟩
    have key : ∀ k ∈ exr102Histories, ∀ a, (∃ y ∈ exr102Histories, k ++ [a] = y) →
        k = [] ∨ k = [1] ∨ k = [1, 3] := by decide
    exact key h (ExtensiveGameForm.mem_ofList.mp (exr102Tree.mem_of_append_mem h [a] ha)) a ha
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨4, by decide⟩

/-- The fair coin of the counterexample: `z₀` and `X` with probability `1/2` each. -/
noncomputable def exr102Coin : PMF (Fin 6) :=
  PMF.ofFintype (fun a => if a = 2 ∨ a = 3 then 2⁻¹ else 0) (by
    simp [Fin.sum_univ_succ, ENNReal.inv_two_add_inv_two])

theorem exr102Coin_ne_zero {a : Fin 6} (ha : exr102Coin a ≠ 0) : a = 2 ∨ a = 3 := by
  revert ha
  fin_cases a <;> simp [exr102Coin]

/-- The game form with chance moves of the counterexample to Exercise 102.1. -/
noncomputable abbrev exr102Form : ChanceGameForm Unit (Fin 6) where
  form := exr102Tree
  chance _ _ := exr102Coin
  chance_mem h hc a ha := by
    obtain ⟨hn, hp⟩ := hc
    rcases exr102_isNonterminal_iff.mp hn with rfl | rfl | rfl
    · exact absurd hp (by decide)
    · rcases exr102Coin_ne_zero ha with rfl | rfl <;> decide
    · exact absurd hp (by decide)

theorem exr102_isFiniteTerminal :
    ∀ l ∈ ([[0], [1, 2], [1, 3, 4], [1, 3, 5]] : List (List (Fin 6))),
      exr102Tree.IsFiniteTerminal l := by
  intro l hl
  refine ⟨?_, fun a => ?_⟩
  · change ∃ y ∈ exr102Histories, l = y
    revert l
    decide
  · change ¬∃ y ∈ exr102Histories, l ++ [a] = y
    revert l a
    decide

/-- The terminal history `l` of the counterexample. -/
def exr102Z (l : List (Fin 6))
    (hl : l ∈ ([[0], [1, 2], [1, 3, 4], [1, 3, 5]] : List (List (Fin 6)))) :
    exr102Tree.Terminal :=
  ⟨Sum.inl l, exr102_isFiniteTerminal l hl⟩

/-- Player 1's (non-expected-utility) evaluation of lotteries over terminal histories:
`V(p) = p(x_a) + p(x_b)/2 - 2 p(x_a) p(z₀)`. It ranks `x_a ≻ x_b` for sure, but
`½ z₀ + ½ x_b ≻ ½ z₀ + ½ x_a` (a violation of the independence property of expected utility). -/
noncomputable def exr102Value (p : PMF exr102Tree.Terminal) : ℝ :=
  (p (exr102Z [1, 3, 4] (by decide))).toReal + (p (exr102Z [1, 3, 5] (by decide))).toReal / 2 -
    2 * (p (exr102Z [1, 3, 4] (by decide))).toReal * (p (exr102Z [1, 2] (by decide))).toReal

/-- The counterexample to Exercise 102.1 as printed: a finite extensive game with perfect
information and chance moves, with a preference relation (represented by `exr102Value`) on the
lotteries over terminal histories. -/
noncomputable abbrev exr102Game : ChanceGame Unit (Fin 6) where
  form := exr102Form
  pref _ p q := exr102Value q ≤ exr102Value p
  isPreference _ := isPreference_of_represents (u := exr102Value) fun _ _ => Iff.rfl

theorem exr102_finite : exr102Form.form.H.Finite := by
  have := ExtensiveGameForm.ofList_isFinite exr102Histories (by decide) (by decide) exr102Player
  exact exr102Tree.isFinite_iff.mp this

theorem exr102_nt_nil : exr102Tree.IsNonterminal [] :=
  exr102_isNonterminal_iff.mpr (Or.inl rfl)

theorem exr102_nt_13 : exr102Tree.IsNonterminal [1, 3] :=
  exr102_isNonterminal_iff.mpr (Or.inr (Or.inr rfl))

theorem exr102_nt_1 : exr102Tree.IsNonterminal [1] :=
  exr102_isNonterminal_iff.mpr (Or.inr (Or.inl rfl))

theorem exr102_not_nt {l : List (Fin 6)}
    (hl : l ∈ ([[0], [1, 2], [1, 3, 4], [1, 3, 5]] : List (List (Fin 6)))) :
    ¬exr102Tree.IsNonterminal l := fun hn =>
  (exr102_isFiniteTerminal l hl).2 _ hn.2.choose_spec

theorem exr102_act_nil (s : Profile exr102Form.Strategy) :
    exr102Form.form.act (exr102Form.fillChance s) [] exr102_nt_nil = 0 ∨
      exr102Form.form.act (exr102Form.fillChance s) [] exr102_nt_nil = 1 := by
  have key : ∀ a : Fin 6, (∃ y ∈ exr102Histories, [] ++ [a] = y) → a = 0 ∨ a = 1 := by decide
  exact key _ (exr102Form.form.act_mem _ [] exr102_nt_nil)

theorem exr102_act_13 (s : Profile exr102Form.Strategy) :
    exr102Form.form.act (exr102Form.fillChance s) [1, 3] exr102_nt_13 = 4 ∨
      exr102Form.form.act (exr102Form.fillChance s) [1, 3] exr102_nt_13 = 5 := by
  have key : ∀ a : Fin 6, (∃ y ∈ exr102Histories, [1, 3] ++ [a] = y) → a = 4 ∨ a = 5 := by
    decide
  exact key _ (exr102Form.form.act_mem _ [1, 3] exr102_nt_13)

theorem exr102_hF : exr102Form.form.HasFiniteHorizon :=
  exr102Form.form.hasFiniteHorizon_of_isFinite (exr102Form.form.isFinite_iff.mpr exr102_finite)

/-- The expected value of `w` from `(L, X)`: player 1's action there decides. -/
theorem exr102_expect_13 (s : Profile exr102Form.Strategy) (w : List (Fin 6) → ℝ) :
    exr102Form.expectFrom s w [1, 3] =
      w ([1, 3] ++ [exr102Form.form.act (exr102Form.fillChance s) [1, 3] exr102_nt_13]) := by
  rw [exr102Form.expectFrom_player exr102_hF s w exr102_nt_13 (by decide)]
  rcases exr102_act_13 s with h | h <;> rw [h] <;>
    exact exr102Form.expectFrom_of_not_isNonterminal s w (exr102_not_nt (by decide))

/-- The expected value of `w` from `L`: the fair coin. -/
theorem exr102_expect_1 (s : Profile exr102Form.Strategy) (w : List (Fin 6) → ℝ) :
    exr102Form.expectFrom s w [1] =
      1 / 2 * w [1, 2] + 1 / 2 * exr102Form.expectFrom s w [1, 3] := by
  have hc : exr102Form.IsChanceHistory [1] := ⟨exr102_nt_1, rfl⟩
  rw [exr102Form.expectFrom_chance exr102_finite s w hc (S := {2, 3})
    fun a ha => by rcases exr102Coin_ne_zero ha with rfl | rfl <;> simp,
    Finset.sum_pair (by decide),
    exr102Form.expectFrom_of_not_isNonterminal s w (exr102_not_nt (by decide))]
  change (exr102Coin 2).toReal * _ + (exr102Coin 3).toReal * _ = _
  simp [exr102Coin]

/-- The expected value of `w` from `∅`. -/
theorem exr102_expect_nil (s : Profile exr102Form.Strategy) (w : List (Fin 6) → ℝ) :
    exr102Form.expectFrom s w [] =
      if exr102Form.form.act (exr102Form.fillChance s) [] exr102_nt_nil = 0 then w [0]
      else 1 / 2 * w [1, 2] + 1 / 2 * exr102Form.expectFrom s w [1, 3] := by
  rw [exr102Form.expectFrom_player exr102_hF s w exr102_nt_nil (by decide)]
  rcases exr102_act_nil s with h | h <;> rw [h]
  · simp only [↓reduceIte]
    exact exr102Form.expectFrom_of_not_isNonterminal s w (exr102_not_nt (by decide))
  · simp only [one_ne_zero, ↓reduceIte]
    exact exr102_expect_1 s w

/-- `exr102Value` of the outcome lottery from `h`, through the probabilities of `x_a`, `x_b`
and `z₀`. -/
theorem exr102Value_outcomeLottery (s : Profile exr102Form.Strategy) {h : List (Fin 6)}
    (hh : h ∈ exr102Form.form.H) :
    exr102Value (exr102Form.outcomeLottery s h hh) =
      exr102Form.expectFrom s (fun l => if l = [1, 3, 4] then 1 else 0) h +
        exr102Form.expectFrom s (fun l => if l = [1, 3, 5] then 1 else 0) h / 2 -
        2 * exr102Form.expectFrom s (fun l => if l = [1, 3, 4] then 1 else 0) h *
          exr102Form.expectFrom s (fun l => if l = [1, 2] then 1 else 0) h := by
  unfold exr102Value exr102Z
  rw [exr102Form.toReal_outcomeLottery_apply exr102_finite s hh,
    exr102Form.toReal_outcomeLottery_apply exr102_finite s hh,
    exr102Form.toReal_outcomeLottery_apply exr102_finite s hh]

/-- Player 1's pure strategies in the counterexample: `L` at `∅` iff `x`, `a` at `X` iff `y`. -/
def exr102Prof (x y : Bool) : Profile exr102Form.Strategy := fun _ =>
  exr102Tree.ofChoice (fun h => if h = [] then (if x then 1 else 0) else (if y then 4 else 5)) (by
    intro h hh hp
    rcases exr102_isNonterminal_iff.mp hh with rfl | rfl | rfl
    · cases x <;> cases y <;> decide
    · cases hp
    · cases x <;> cases y <;> decide)

theorem exr102Prof_act_nil (x y : Bool) :
    exr102Form.form.act (exr102Form.fillChance (exr102Prof x y)) [] exr102_nt_nil =
      if x then 1 else 0 := by
  rw [exr102Form.act_fillChance _ exr102_nt_nil (i := ()) rfl]
  rfl

theorem exr102Prof_act_13 (x y : Bool) :
    exr102Form.form.act (exr102Form.fillChance (exr102Prof x y)) [1, 3] exr102_nt_13 =
      if y then 4 else 5 := by
  rw [exr102Form.act_fillChance _ exr102_nt_13 (i := ()) rfl]
  rfl

theorem exr102_others (s t : Profile exr102Form.Strategy) : others t () = others s () :=
  funext fun j => absurd rfl j.2

/-- **Exercise 102.1 [1]** (O&R, p. 102), as printed, is FALSE: with an arbitrary preference
relation over lotteries (here one violating the independence property) the one deviation property
fails in a finite game with chance moves. The profile `(R, a)` passes every one-shot test
(`R ↦ z₁` and `L ↦ ½ z₀ + ½ x_a` are both worth `0`; `a ≻ b` at `X`) but is not a subgame
perfect equilibrium: `(L, b)` yields `½ z₀ + ½ x_b`, worth `1/4 > 0`. -/
theorem exercise_102_1_1_printed_false :
    exr102Form.form.H.Finite ∧ exr102Game.NoProfitableOneDeviation (exr102Prof false true) ∧
      ¬exr102Game.IsSubgamePerfect (exr102Prof false true) := by
  refine ⟨exr102_finite, fun h hh i hp a ha => ?_, fun hs => ?_⟩
  · change exr102Value _ ≤ exr102Value _
    rw [exr102Value_outcomeLottery, exr102Value_outcomeLottery]
    rcases exr102_isNonterminal_iff.mp hh with rfl | rfl | rfl
    · have key : ∀ a : Fin 6, (∃ y ∈ exr102Histories, [] ++ [a] = y) → a = 0 ∨ a = 1 := by
        decide
      simp only [exr102_expect_nil]
      rw [exr102Prof_act_nil]
      rcases key a ha with rfl | rfl
      · simp only [List.nil_append,
          exr102Form.expectFrom_of_not_isNonterminal _ _ (exr102_not_nt (l := [0]) (by decide))]
        norm_num
      · simp only [List.nil_append, exr102_expect_1, exr102_expect_13]
        rw [exr102Prof_act_13]
        norm_num
    · cases hp
    · have key : ∀ a : Fin 6, (∃ y ∈ exr102Histories, [1, 3] ++ [a] = y) → a = 4 ∨ a = 5 := by
        decide
      simp only [exr102_expect_13]
      rw [exr102Prof_act_13]
      rcases key a ha with rfl | rfl
      · simp only [exr102Form.expectFrom_of_not_isNonterminal _ _
            (exr102_not_nt (l := [1, 3] ++ [4]) (by decide))]
        norm_num
      · simp only [exr102Form.expectFrom_of_not_isNonterminal _ _
            (exr102_not_nt (l := [1, 3] ++ [5]) (by decide))]
        norm_num
  · have := hs [] exr102_nt_nil () rfl (exr102Prof true false) (exr102_others _ _)
    change exr102Value _ ≤ exr102Value _ at this
    rw [exr102Value_outcomeLottery, exr102Value_outcomeLottery] at this
    simp only [exr102_expect_nil, exr102_expect_13] at this
    rw [exr102Prof_act_nil, exr102Prof_act_nil, exr102Prof_act_13] at this
    norm_num at this

/-- **Exercise 102.1 [2]** (O&R, p. 102), as printed, is FALSE: with an arbitrary preference
relation over lotteries a finite game with chance moves need not have a subgame perfect
equilibrium (Kuhn's theorem fails). In the counterexample `a` is forced at `X` (`x_a ≻ x_b`),
and then `(L, b)` beats both `(R, a)` and `(L, a)` at `∅`. -/
theorem exercise_102_1_2_printed_false :
    exr102Form.form.H.Finite ∧ ∀ s, ¬exr102Game.IsSubgamePerfect s := by
  refine ⟨exr102_finite, fun s hs => ?_⟩
  rcases exr102_act_13 s with h13 | h13
  · have := hs [] exr102_nt_nil () rfl (exr102Prof true false) (exr102_others _ _)
    change exr102Value _ ≤ exr102Value _ at this
    rw [exr102Value_outcomeLottery, exr102Value_outcomeLottery] at this
    simp only [exr102_expect_nil, exr102_expect_13] at this
    rw [exr102Prof_act_nil, exr102Prof_act_13, h13] at this
    rcases exr102_act_nil s with h0 | h0
    · rw [h0] at this
      norm_num at this
    · rw [h0] at this
      norm_num at this
  · have := hs [1, 3] exr102_nt_13 () rfl (exr102Prof true true) (exr102_others _ _)
    change exr102Value _ ≤ exr102Value _ at this
    rw [exr102Value_outcomeLottery, exr102Value_outcomeLottery] at this
    simp only [exr102_expect_13] at this
    rw [exr102Prof_act_13, h13] at this
    norm_num at this

/-! ### The one-deviation step, shared by Lemma 98.2 and Exercise 103.3 -/

namespace ExtensiveGameForm

/-- **The step of the one deviation argument** (general form of the induction in Lemma 98.2,
shared with simultaneous moves, Exercise 103.3). Let `r` be a preference relation on terminal
histories and `s, t` two profiles of a game form. If at every nonterminal history `h` the
terminal history reached under `s` from `h` is `r`-preferred to the one reached under `s` from
`(h, a)`, where `a` is the action `t` prescribes at `h`, then the terminal history reached by
`s` from `h` is `r`-preferred to the one reached by `t`, whenever the play of `t` from `h`
stops. -/
theorem rel_outcomeFrom_of_step {M Y : Type*} (F : ExtensiveGameForm M Y)
    {r : F.Terminal → F.Terminal → Prop} (hr : IsPreference r) {s t : Profile F.Strategy}
    (hstep : ∀ h (hh : F.IsNonterminal h),
      r (F.outcomeFrom s h hh.1) (F.outcomeFrom s (h ++ [F.act t h hh]) (F.act_mem t h hh))) :
    ∀ (n : ℕ) (h : List Y) (hh : h ∈ F.H), ¬F.IsNonterminal (F.playFrom t h n) →
      r (F.outcomeFrom s h hh) (F.outcomeFrom t h hh) := by
  intro n
  induction n with
  | zero =>
    intro h hh hn
    rw [F.outcomeFrom_of_not_isNonterminal s hh hn, F.outcomeFrom_of_not_isNonterminal t hh hn]
    exact hr.refl _
  | succ n ih =>
    intro h hh hn
    by_cases hnt : F.IsNonterminal h
    · have h1 : F.playFrom t h 1 = h ++ [F.act t h hnt] := by
        rw [F.playFrom_succ, F.playFrom_zero, F.step_of_isNonterminal t hnt]
      have hn' : ¬F.IsNonterminal (F.playFrom t (h ++ [F.act t h hnt]) n) := by
        rw [← h1, F.playFrom_add]
        exact hn
      rw [F.outcomeFrom_eq_append_act t hnt]
      exact hr.trans _ _ _ (hstep h hnt) (ih _ (F.act_mem t h hnt) hn')
    · rw [F.outcomeFrom_of_not_isNonterminal s hh hnt, F.outcomeFrom_of_not_isNonterminal t hh hnt]
      exact hr.refl _

end ExtensiveGameForm

/-- **Lemma 98.2** (O&R, p. 98) re-derived from the shared step `rel_outcomeFrom_of_step`: in a
game with perfect information and no infinite history, a profile with no profitable one-shot
deviation is a subgame perfect equilibrium. (The direct proof is
`ExtensiveGame.isSubgamePerfect_iff_oneDeviation`; this shows that the simultaneous-move
version, `SimultaneousGame.isSubgamePerfect_iff_oneDeviation`, is the same argument.) -/
theorem ExtensiveGame.isSubgamePerfect_of_noProfitableOneDeviation_step {G : ExtensiveGame N A}
    (hinf : ∀ x, ¬G.form.IsInfiniteHistory x) {s : Profile G.form.Strategy}
    (hd : G.NoProfitableOneDeviation s) : G.IsSubgamePerfect s := by
  rw [ExtensiveGame.isSubgamePerfect_iff_outcomeFrom]
  intro h hh t ht
  obtain ⟨n, hn⟩ := G.form.exists_not_isNonterminal_playFrom_of_finite hinf t hh.1
  refine G.form.rel_outcomeFrom_of_step (G.isPreference _) (fun g hg => ?_) n h hh.1 hn
  by_cases hpg : G.form.player g = G.form.player h
  · rw [← hpg]
    exact hd g hg _ _
  · have hts : t (G.form.player g) = s (G.form.player g) := congrFun ht ⟨_, hpg⟩
    have hab : G.form.act t g hg = G.form.act s g hg := by
      simp only [ExtensiveGameForm.act, hts]
    rw [G.form.outcomeFrom_congr s (h := g ++ [G.form.act t g hg]) (by rw [hab]) _
      (G.form.act_mem s g hg),
      ← G.form.outcomeFrom_eq_append_act s hg]
    exact (G.isPreference _).refl _

/-! ### §6.3.2: extensive games with perfect information and simultaneous moves -/

variable {X : Type*} {B : N → Type*}

/-- **Claim** (O&R, §6.3.2, p. 102). An *extensive game form with perfect information and
simultaneous moves* `⟨N, H, P⟩`. A history is a sequence of action VECTORS (elements of `X`,
in book order, finite or infinite, exactly as in `ExtensiveGameForm`, whose player function is
not used: the history structure is stored as an `ExtensiveGameForm Unit X`); `players h` is the
set `P(h)` of players who move after `h`, and `comp i a ∈ B i` is player `i`'s component of the
vector `a`. The condition `A(h) = ×_{i ∈ P(h)} Aᵢ(h)` is: a vector of `A(h)` is determined by
the components of the movers (`comp_inj`), and every choice of components from the sets `Aᵢ(h)`
of components (`actionSetOf`) is the vector of some member of `A(h)` (`comp_prod`); see
`claim_6_3_c` for the product form. Nothing is finite (repeated games use this structure with
`players h = N` after every history and infinite histories). -/
structure SimultaneousGameForm (N X : Type*) (B : N → Type*) where
  /-- The histories (sequences of action vectors); the player function is unused. -/
  form : ExtensiveGameForm Unit X
  /-- `P(h)`: the set of players who move (simultaneously) after the history `h`. -/
  players : List X → Set N
  /-- Player `i`'s component of an action vector. -/
  comp : (i : N) → X → B i
  /-- A vector in `A(h)` is determined by the components of the players in `P(h)`. -/
  comp_inj : ∀ h a b, h ++ [a] ∈ form.H → h ++ [b] ∈ form.H →
    (∀ i ∈ players h, comp i a = comp i b) → a = b
  /-- Every choice of components from the `Aᵢ(h)`, `i ∈ P(h)`, is the vector of some `a ∈ A(h)`. -/
  comp_prod : ∀ h, form.IsNonterminal h → ∀ x : (i : N) → i ∈ players h → B i,
    (∀ i (hi : i ∈ players h), ∃ a, h ++ [a] ∈ form.H ∧ comp i a = x i hi) →
    ∃ b, h ++ [b] ∈ form.H ∧ ∀ i (hi : i ∈ players h), comp i b = x i hi

namespace SimultaneousGameForm

variable (F : SimultaneousGameForm N X B)

/-- `Aᵢ(h)`: the actions available to player `i` after `h` (the `i`-components of `A(h)`). -/
def actionSetOf (i : N) (h : List X) : Set (B i) :=
  {x | ∃ a, h ++ [a] ∈ F.form.H ∧ F.comp i a = x}

/-- **Claim** (O&R, §6.3.2, p. 102). After every nonterminal history `h`,
`A(h) = ×_{i ∈ P(h)} Aᵢ(h)`: the map sending `a ∈ A(h)` to its components is a bijection onto
the product of the sets `Aᵢ(h)` over the movers. -/
theorem claim_6_3_c (h : List X) (hh : F.form.IsNonterminal h) :
    Bijective fun a : F.form.actionSet h =>
      (fun i : F.players h => ⟨F.comp i a.1, a.1, a.2, rfl⟩ :
        (i : F.players h) → F.actionSetOf i.1 h) := by
  refine ⟨fun a b e => Subtype.ext (F.comp_inj h a.1 b.1 a.2 b.2 fun i hi => ?_), fun x => ?_⟩
  · exact congrArg Subtype.val (congrFun e ⟨i, hi⟩)
  · obtain ⟨b, hb, hc⟩ := F.comp_prod h hh (fun i hi => (x ⟨i, hi⟩).1)
      fun i hi => (x ⟨i, hi⟩).2
    exact ⟨⟨b, hb⟩, funext fun i => Subtype.ext (hc i.1 i.2)⟩

/-- A strategy of player `i` (O&R, p. 102): an action in `Aᵢ(h)` after every nonterminal
history `h` with `i ∈ P(h)`. -/
abbrev Strategy (i : N) : Type _ :=
  (h : {h : List X // F.form.IsNonterminal h ∧ i ∈ F.players h}) →
    {x : B i // x ∈ F.actionSetOf i h.1}

/-- The action vector played after the nonterminal history `h` under the profile `s`: the
member of `A(h)` whose components are the movers' prescribed actions. -/
noncomputable def jointAct (s : Profile F.Strategy) (h : List X)
    (hh : F.form.IsNonterminal h) : X :=
  (F.comp_prod h hh (fun i hi => (s i ⟨h, hh, hi⟩).1) fun i hi => (s i ⟨h, hh, hi⟩).2).choose

theorem jointAct_mem (s : Profile F.Strategy) (h : List X) (hh : F.form.IsNonterminal h) :
    h ++ [F.jointAct s h hh] ∈ F.form.H :=
  (F.comp_prod h hh (fun i hi => (s i ⟨h, hh, hi⟩).1) fun i hi => (s i ⟨h, hh, hi⟩).2).choose_spec.1

theorem comp_jointAct (s : Profile F.Strategy) {h : List X} (hh : F.form.IsNonterminal h)
    {i : N} (hi : i ∈ F.players h) : F.comp i (F.jointAct s h hh) = (s i ⟨h, hh, hi⟩).1 :=
  (F.comp_prod h hh (fun i hi => (s i ⟨h, hh, hi⟩).1)
    fun i hi => (s i ⟨h, hh, hi⟩).2).choose_spec.2 i hi

/-- The vector of `A(h)` with the prescribed components is the played one. -/
theorem eq_jointAct (s : Profile F.Strategy) {h : List X} (hh : F.form.IsNonterminal h) {b : X}
    (hb : h ++ [b] ∈ F.form.H) (hc : ∀ i (hi : i ∈ F.players h), F.comp i b = (s i ⟨h, hh, hi⟩).1) :
    b = F.jointAct s h hh :=
  F.comp_inj h _ _ hb (F.jointAct_mem s h hh) fun i hi => by rw [hc i hi, F.comp_jointAct s hh hi]

theorem jointAct_congr {s t : Profile F.Strategy} {h : List X} (hh : F.form.IsNonterminal h)
    (hst : ∀ i (hi : i ∈ F.players h), (s i ⟨h, hh, hi⟩).1 = (t i ⟨h, hh, hi⟩).1) :
    F.jointAct s h hh = F.jointAct t h hh :=
  F.eq_jointAct t hh (F.jointAct_mem s h hh) fun i hi => by rw [F.comp_jointAct s hh hi, hst i hi]

/-- Profiles with the same action vectors after every nonterminal history are equal. -/
theorem profile_ext {s t : Profile F.Strategy}
    (hst : ∀ h (hh : F.form.IsNonterminal h), F.jointAct s h hh = F.jointAct t h hh) : s = t := by
  funext i g
  apply Subtype.ext
  rw [← F.comp_jointAct s g.2.1 g.2.2, ← F.comp_jointAct t g.2.1 g.2.2, hst]

/-- The joint choice of the movers, as a profile of the underlying (one-mover) game form. -/
noncomputable def jointProfile (s : Profile F.Strategy) : Profile F.form.Strategy :=
  fun _ g => ⟨F.jointAct s g.1 g.2.1, F.jointAct_mem s g.1 g.2.1⟩

theorem act_jointProfile (s : Profile F.Strategy) {h : List X} (hh : F.form.IsNonterminal h) :
    F.form.act (F.jointProfile s) h hh = F.jointAct s h hh := rfl

/-- The (finite or infinite) terminal history reached from `h` when the players follow `s`. -/
noncomputable def outcomeFrom (s : Profile F.Strategy) (h : List X) (hh : h ∈ F.form.H) :
    F.form.Terminal :=
  F.form.outcomeFrom (F.jointProfile s) h hh

/-- The outcome `O(s)` of the profile `s`. -/
noncomputable def outcome (s : Profile F.Strategy) : F.form.Terminal :=
  F.outcomeFrom s [] F.form.nil_mem

theorem outcomeFrom_eq_append (s : Profile F.Strategy) {h : List X}
    (hh : F.form.IsNonterminal h) :
    F.outcomeFrom s h hh.1 = F.outcomeFrom s (h ++ [F.jointAct s h hh]) (F.jointAct_mem s h hh) :=
  F.form.outcomeFrom_eq_append_act (F.jointProfile s) hh

theorem outcomeFrom_eq_append' (s : Profile F.Strategy) {h : List X}
    (hh : F.form.IsNonterminal h) {b : X} (hb : h ++ [b] ∈ F.form.H)
    (e : F.jointAct s h hh = b) : F.outcomeFrom s h hh.1 = F.outcomeFrom s (h ++ [b]) hb := by
  subst e
  exact F.outcomeFrom_eq_append s hh

theorem outcomeFrom_of_isFiniteTerminal (s : Profile F.Strategy) {h : List X}
    (ht : F.form.IsFiniteTerminal h) : F.outcomeFrom s h ht.1 = ⟨Sum.inl h, ht⟩ :=
  F.form.outcomeFrom_of_isFiniteTerminal _ ht

/-- Profiles whose movers act alike at every nonterminal history extending `g` reach the same
terminal history from `g`. -/
theorem outcomeFrom_congr {s t : Profile F.Strategy} {g : List X} (hg : g ∈ F.form.H)
    (hst : ∀ q (hq : F.form.IsNonterminal q), g <+: q → ∀ i (hi : i ∈ F.players q),
      (s i ⟨q, hq, hi⟩).1 = (t i ⟨q, hq, hi⟩).1) :
    F.outcomeFrom s g hg = F.outcomeFrom t g hg :=
  F.form.outcomeFrom_eq_of_playFrom_eq hg (F.form.playFrom_eq_of_act_eq
    fun q hq hpre => F.jointAct_congr hq (hst q hq hpre))

end SimultaneousGameForm

/-- **Claim** (O&R, §6.3.2, p. 102). An *extensive game with perfect information and
simultaneous moves* `⟨N, H, P, (≿ᵢ)⟩`: a simultaneous-move game form and a preference relation
for each player on the terminal histories. -/
structure SimultaneousGame (N X : Type*) (B : N → Type*) where
  /-- The game form `⟨N, H, P⟩`. -/
  form : SimultaneousGameForm N X B
  /-- Player `i`'s preference over terminal histories. -/
  pref : N → form.form.Terminal → form.form.Terminal → Prop
  /-- Each `≿ᵢ` is a preference relation. -/
  isPreference : ∀ i, IsPreference (pref i)

namespace SimultaneousGame

variable (G : SimultaneousGame N X B)

/-- The game with simultaneous moves whose preferences are given by payoff functions. -/
def ofPayoff (F : SimultaneousGameForm N X B) (u : N → F.form.Terminal → ℝ) :
    SimultaneousGame N X B where
  form := F
  pref i := UtilityPref (u i)
  isPreference i := isPreference_of_represents (u := u i) fun _ _ => Iff.rfl

/-- The strategic form: `s ≿ᵢ s'` iff `O(s) ≿ᵢ O(s')`. -/
def strategicForm : StrategicGame N G.form.Strategy where
  pref i s t := G.pref i (G.form.outcome s) (G.form.outcome t)
  isPreference i := (claim_2_1_b G.form.outcome (G.isPreference i)).1

/-- Nash equilibrium of a game with simultaneous moves: a Nash equilibrium of its strategic
form. -/
def IsNashEquilibrium (s : Profile G.form.Strategy) : Prop :=
  G.strategicForm.IsNashEquilibrium s

/-- **Claim** (O&R, §6.3.2, p. 102): subgame perfect equilibrium with simultaneous moves,
Definition 97.2 with "`P(h) = i`" replaced by "`i ∈ P(h)`" (stated, as in
`ExtensiveGame.isSubgamePerfect_iff_outcomeFrom`, with the terminal histories reached from `h`
and profiles that differ from `s*` only in `i`'s strategy). -/
def IsSubgamePerfect (s : Profile G.form.Strategy) : Prop :=
  ∀ (h : List X) (hh : G.form.form.IsNonterminal h) (i : N), i ∈ G.form.players h →
    ∀ t : Profile G.form.Strategy, others t i = others s i →
      G.pref i (G.form.outcomeFrom s h hh.1) (G.form.outcomeFrom t h hh.1)

/-- The one deviation condition with simultaneous moves: no mover `i ∈ P(h)` gains by changing
only his own component of the action vector played after `h`. -/
def NoProfitableOneDeviation (s : Profile G.form.Strategy) : Prop :=
  ∀ (h : List X) (hh : G.form.form.IsNonterminal h) (i : N), i ∈ G.form.players h →
    ∀ (b : X) (hb : h ++ [b] ∈ G.form.form.H),
      (∀ j ∈ G.form.players h, j ≠ i → G.form.comp j b = G.form.comp j (G.form.jointAct s h hh)) →
      G.pref i (G.form.outcomeFrom s h hh.1) (G.form.outcomeFrom s (h ++ [b]) hb)

/-- A subgame perfect equilibrium has no profitable one-shot deviation (any game). -/
theorem IsSubgamePerfect.noProfitableOneDeviation {G : SimultaneousGame N X B}
    {s : Profile G.form.Strategy} (hs : G.IsSubgamePerfect s) : G.NoProfitableOneDeviation s := by
  classical
  intro h hh i hi b hb hoth
  let σ : G.form.Strategy i := fun g =>
    if hg : g.1 = h then ⟨G.form.comp i b, b, by rw [hg]; exact hb, rfl⟩ else s i g
  have hσ : ∀ g, g.1 ≠ h → σ g = s i g := fun g hg => by simp [σ, hg]
  have := hs h hh i hi (update s i σ) (others_update s i σ)
  have hjb : G.form.jointAct (update s i σ) h hh = b := by
    refine (G.form.eq_jointAct _ hh hb fun j hj => ?_).symm
    by_cases hji : j = i
    · subst hji
      simp [σ]
    · rw [update_of_ne hji, hoth j hj hji, G.form.comp_jointAct s hh hj]
  rw [G.form.outcomeFrom_eq_append' _ hh hb hjb] at this
  rwa [G.form.outcomeFrom_congr hb fun q hq hpre j hj => ?_] at this
  by_cases hji : j = i
  · subst hji
    have hne : q ≠ h := by
      rintro rfl
      have := hpre.length_le
      simp at this
    simp [hσ ⟨q, hq, hj⟩ hne]
  · simp [update_of_ne hji]

/-- **The one deviation property with simultaneous moves** for games without infinite
histories (general form of Exercise 103.3 [1]): `s*` is a subgame perfect equilibrium iff no
mover can gain by changing only his own action after a single history. Same argument as Lemma
98.2 (`ExtensiveGameForm.rel_outcomeFrom_of_step`). -/
theorem isSubgamePerfect_iff_oneDeviation (hinf : ∀ x, ¬G.form.form.IsInfiniteHistory x)
    (s : Profile G.form.Strategy) : G.IsSubgamePerfect s ↔ G.NoProfitableOneDeviation s := by
  refine ⟨IsSubgamePerfect.noProfitableOneDeviation, fun hd h hh i hi t ht => ?_⟩
  obtain ⟨n, hn⟩ := G.form.form.exists_not_isNonterminal_playFrom_of_finite hinf
    (G.form.jointProfile t) hh.1
  refine G.form.form.rel_outcomeFrom_of_step (G.isPreference i) (fun g hg => ?_) n h hh.1 hn
  change G.pref i (G.form.outcomeFrom s g hg.1)
    (G.form.outcomeFrom s (g ++ [G.form.jointAct t g hg]) (G.form.jointAct_mem t g hg))
  by_cases hig : i ∈ G.form.players g
  · refine hd g hg i hig _ _ fun j hj hji => ?_
    rw [G.form.comp_jointAct t hg hj, G.form.comp_jointAct s hg hj]
    have := congrFun ht ⟨j, hji⟩
    simp only [others_apply] at this
    rw [this]
  · have he : G.form.jointAct t g hg = G.form.jointAct s g hg :=
      G.form.jointAct_congr hg fun j hj => by
        have hji : j ≠ i := fun e => hig (e ▸ hj)
        have := congrFun ht ⟨j, hji⟩
        simp only [others_apply] at this
        rw [this]
    rw [← G.form.outcomeFrom_eq_append' s hg _ he.symm]
    exact (G.isPreference i).refl _

/-- **Exercise 103.3 [1]** (O&R, p. 103). The one deviation property (Lemma 98.2) holds for
finite horizon extensive games with simultaneous moves. -/
theorem exercise_103_3_1 (hF : G.form.form.HasFiniteHorizon) (s : Profile G.form.Strategy) :
    G.IsSubgamePerfect s ↔ G.NoProfitableOneDeviation s :=
  G.isSubgamePerfect_iff_oneDeviation (G.form.form.not_isInfiniteHistory_of_finiteHorizon hF) s

end SimultaneousGame

/-! #### Games with perfect information as games with simultaneous moves -/

/-- The history structure of a game form, with the trivial player function. -/
abbrev ExtensiveGameForm.toJointForm (F : ExtensiveGameForm N A) : ExtensiveGameForm Unit A where
  H := F.H
  nil_mem := F.nil_mem
  mem_of_append_mem := F.mem_of_append_mem
  player _ := ()

/-- A game form with perfect information is the simultaneous-move game form in which
`P(h) = {player h}` and an action vector is the mover's action. -/
abbrev ExtensiveGameForm.toSimultaneous (F : ExtensiveGameForm N A) :
    SimultaneousGameForm N A (fun _ => A) where
  form := F.toJointForm
  players h := {F.player h}
  comp _ a := a
  comp_inj h a b _ _ hc := hc _ rfl
  comp_prod h _ x hx := by
    obtain ⟨a, ha, e⟩ := hx (F.player h) rfl
    refine ⟨a, ha, fun i hi => ?_⟩
    have hi' : i = F.player h := hi
    subst hi'
    exact e

namespace ExtensiveGameForm

variable (F : ExtensiveGameForm N A)

/-- A strategy of the game with perfect information as a strategy of the simultaneous-move
game. -/
def toSimStrategy {i : N} (σ : F.Strategy i) : F.toSimultaneous.Strategy i := fun g =>
  ⟨(σ ⟨g.1, g.2.1, (Set.mem_singleton_iff.mp g.2.2).symm⟩).1, _,
    (σ ⟨g.1, g.2.1, (Set.mem_singleton_iff.mp g.2.2).symm⟩).2, rfl⟩

/-- A strategy of the simultaneous-move game as a strategy of the game with perfect
information. -/
def ofSimStrategy {i : N} (τ : F.toSimultaneous.Strategy i) : F.Strategy i := fun g =>
  ⟨(τ ⟨g.1, g.2.1, Set.mem_singleton_iff.mpr g.2.2.symm⟩).1, by
    obtain ⟨a, ha, e⟩ := (τ ⟨g.1, g.2.1, Set.mem_singleton_iff.mpr g.2.2.symm⟩).2
    rw [← e]
    exact ha⟩

/-- The strategies of a player are the same in the two formulations. -/
def simStrategyEquiv (i : N) : F.Strategy i ≃ F.toSimultaneous.Strategy i where
  toFun := F.toSimStrategy
  invFun := F.ofSimStrategy
  left_inv _ := rfl
  right_inv _ := rfl

/-- The profile of the simultaneous-move game corresponding to `s`. -/
def toSimProfile (s : Profile F.Strategy) : Profile F.toSimultaneous.Strategy :=
  fun i => F.toSimStrategy (s i)

theorem jointAct_toSimProfile (s : Profile F.Strategy) {h : List A}
    (hh : F.toSimultaneous.form.IsNonterminal h) :
    F.toSimultaneous.jointAct (F.toSimProfile s) h hh = F.act s h hh :=
  (F.toSimultaneous.eq_jointAct _ hh (F.act_mem s h hh) fun i hi => by
    have hi' : i = F.player h := hi
    subst hi'
    rfl).symm

theorem playFrom_toSimProfile (s : Profile F.Strategy) (h : List A) (n : ℕ) :
    F.toJointForm.playFrom (F.toSimultaneous.jointProfile (F.toSimProfile s)) h n =
      F.playFrom s h n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [F.toJointForm.playFrom_succ, F.playFrom_succ, ih]
    by_cases hn : F.IsNonterminal (F.playFrom s h n)
    · rw [F.toJointForm.step_of_isNonterminal _ hn, F.step_of_isNonterminal _ hn]
      exact congrArg (fun a => F.playFrom s h n ++ [a]) (F.jointAct_toSimProfile s hn)
    · rw [F.toJointForm.step_of_not_isNonterminal _ hn, F.step_of_not_isNonterminal _ hn]

/-- The terminal history reached is the same in the two formulations. -/
theorem outcomeFrom_toSimProfile (s : Profile F.Strategy) {h : List A} (hh : h ∈ F.H) :
    (F.toSimultaneous.outcomeFrom (F.toSimProfile s) h hh).1 = (F.outcomeFrom s h hh).1 := by
  have := (F.outcomeFrom_eq_iff s hh
    (z := ⟨(F.toSimultaneous.outcomeFrom (F.toSimProfile s) h hh).1,
      (F.toSimultaneous.outcomeFrom (F.toSimProfile s) h hh).2⟩)).mpr fun n => by
    rw [← F.playFrom_toSimProfile s h n]
    exact F.toJointForm.reaches_outcomeFrom _ h hh n
  exact (congrArg Subtype.val this).symm

theorem outcomeFrom_toSimProfile' (s : Profile F.Strategy) {h : List A} (hh : h ∈ F.H) :
    (⟨(F.toSimultaneous.outcomeFrom (F.toSimProfile s) h hh).1,
      (F.toSimultaneous.outcomeFrom (F.toSimProfile s) h hh).2⟩ : F.Terminal) =
      F.outcomeFrom s h hh :=
  Subtype.ext (F.outcomeFrom_toSimProfile s hh)

end ExtensiveGameForm

/-- A game with perfect information as a game with simultaneous moves (`P(h)` a singleton). -/
abbrev ExtensiveGame.toSimultaneous (G : ExtensiveGame N A) :
    SimultaneousGame N A (fun _ => A) where
  form := G.form.toSimultaneous
  pref i z z' := G.pref i ⟨z.1, z.2⟩ ⟨z'.1, z'.2⟩
  isPreference i := (claim_2_1_b (fun z : G.form.toSimultaneous.form.Terminal =>
    (⟨z.1, z.2⟩ : G.form.Terminal)) (G.isPreference i)).1

/-- **Claim** (O&R, §6.3.2, p. 102). A game with perfect information is the special case of a
game with simultaneous moves in which `P(h)` is a single player after every history: strategies
correspond (`simStrategyEquiv`), outcomes are the same, and a profile is a subgame perfect
equilibrium in one formulation iff it is in the other. -/
theorem claim_6_3_c_embedding (G : ExtensiveGame N A) (s : Profile G.form.Strategy) :
    (∀ h (hh : h ∈ G.form.H),
      (G.form.toSimultaneous.outcomeFrom (G.form.toSimProfile s) h hh).1 =
        (G.form.outcomeFrom s h hh).1) ∧
    (G.IsSubgamePerfect s ↔ G.toSimultaneous.IsSubgamePerfect (G.form.toSimProfile s)) := by
  classical
  refine ⟨fun h hh => G.form.outcomeFrom_toSimProfile s hh, ?_⟩
  rw [ExtensiveGame.isSubgamePerfect_iff_outcomeFrom]
  constructor
  · intro hs h hh i hi t ht
    have hi' : i = G.form.player h := hi
    subst hi'
    let t' : Profile G.form.Strategy := fun j => G.form.ofSimStrategy (t j)
    have htt : G.form.toSimProfile t' = t := rfl
    have ht' : others t' (G.form.player h) = others s (G.form.player h) := by
      funext j
      have := congrFun ht j
      simp only [others_apply] at this ⊢
      change G.form.ofSimStrategy (t j) = s j
      rw [this]
      rfl
    have := hs h hh t' ht'
    rw [← htt]
    change G.pref _ ⟨_, _⟩ ⟨_, _⟩
    rw [G.form.outcomeFrom_toSimProfile' s hh.1, G.form.outcomeFrom_toSimProfile' t' hh.1]
    exact this
  · intro hs h hh t ht
    have := hs h hh (G.form.player h) rfl (G.form.toSimProfile t) (by
      funext j
      have := congrFun ht j
      simp only [others_apply] at this ⊢
      rw [ExtensiveGameForm.toSimProfile, ExtensiveGameForm.toSimProfile, this])
    change G.pref _ ⟨_, _⟩ ⟨_, _⟩ at this
    rw [G.form.outcomeFrom_toSimProfile' s hh.1, G.form.outcomeFrom_toSimProfile' t hh.1] at this
    exact this

/-! #### Exercise 103.3 [2]: Kuhn's theorem fails with simultaneous moves (Matching Pennies) -/

/-- The histories of Matching Pennies played once: the empty history and the one-vector
histories `[(a₁, a₂)]`. -/
abbrev mpTree : ExtensiveGameForm Unit (Bool × Bool) where
  H := {h | h.length ≤ 1}
  nil_mem := by simp
  mem_of_append_mem h h' hm := by
    change (h ++ h').length ≤ 1 at hm
    change h.length ≤ 1
    simp only [List.length_append] at hm
    omega
  player _ := ()

theorem mpTree_isFiniteTerminal (a : Bool × Bool) : mpTree.IsFiniteTerminal [a] :=
  ⟨by simp, fun b hb => by simp at hb⟩

theorem mpTree_nt_nil : mpTree.IsNonterminal [] := ⟨by simp, (true, true), by simp⟩

/-- Matching Pennies as a (one-stage) game form with simultaneous moves: both players move
after `∅`; player 1's component of `(a₁, a₂)` is `a₁`, player 2's is `a₂`. -/
abbrev mpForm : SimultaneousGameForm (Fin 2) (Bool × Bool) (fun _ => Bool) where
  form := mpTree
  players _ := Set.univ
  comp i a := if i = 0 then a.1 else a.2
  comp_inj _ a b _ _ hc := Prod.ext (by simpa using hc 0 trivial) (by simpa using hc 1 trivial)
  comp_prod h hh x _ := by
    refine ⟨(x 0 trivial, x 1 trivial), ?_, fun i _ => by fin_cases i <;> rfl⟩
    obtain ⟨a, ha⟩ := hh.2
    change (h ++ [a]).length ≤ 1 at ha
    change (h ++ [_]).length ≤ 1
    simp only [List.length_append, List.length_singleton] at ha ⊢
    omega

/-- Matching Pennies payoffs: player 1 wins (payoff `1`) if the pennies match, player 2 if they
differ. -/
def mpPay (i : Fin 2) : ActionSeq (Bool × Bool) → ℝ :=
  Sum.elim (fun h => match h with
    | [a] => if i = 0 then (if a.1 = a.2 then 1 else 0) else (if a.1 = a.2 then 0 else 1)
    | _ => 0) fun _ => 0

/-- Matching Pennies as a finite extensive game with simultaneous moves. -/
abbrev mpGame : SimultaneousGame (Fin 2) (Bool × Bool) (fun _ => Bool) where
  form := mpForm
  pref i := UtilityPref fun z => mpPay i z.1
  isPreference i := isPreference_of_represents (u := fun z => mpPay i z.1) fun _ _ => Iff.rfl

/-- **Exercise 103.3 [2]** (O&R, p. 103). Kuhn's theorem (Proposition 99.2) does not hold for
extensive games with simultaneous moves: Matching Pennies, played once, is a finite game with
simultaneous moves that has no subgame perfect equilibrium (at `∅` one of the players gains by
changing his penny). -/
theorem exercise_103_3_2 : mpTree.IsFinite ∧ ∀ s, ¬mpGame.IsSubgamePerfect s := by
  refine ⟨mpTree.isFinite_iff.mpr (List.finite_length_le _ 1), fun s hs => ?_⟩
  have hd := hs.noProfitableOneDeviation
  set a := mpForm.jointAct s [] mpTree_nt_nil with ha
  have hout : mpForm.outcomeFrom s [] mpTree.nil_mem =
      ⟨Sum.inl [a], mpTree_isFiniteTerminal a⟩ := by
    rw [mpForm.outcomeFrom_eq_append s mpTree_nt_nil]
    exact mpForm.outcomeFrom_of_isFiniteTerminal s (mpTree_isFiniteTerminal a)
  by_cases he : a.1 = a.2
  · have := hd [] mpTree_nt_nil 1 trivial (a.1, !a.2) (mpTree_isFiniteTerminal _).1
      fun j _ hj => by
        have : j = 0 := by fin_cases j <;> simp_all
        subst this
        change mpForm.comp 0 (a.1, !a.2) = mpForm.comp 0 a
        simp
    change mpPay 1 (mpForm.outcomeFrom s [(a.1, !a.2)] _).1 ≤
      mpPay 1 (mpForm.outcomeFrom s [] _).1 at this
    rw [hout, mpForm.outcomeFrom_of_isFiniteTerminal s (mpTree_isFiniteTerminal _)] at this
    norm_num [mpPay, he] at this
  · have := hd [] mpTree_nt_nil 0 trivial (a.2, a.2) (mpTree_isFiniteTerminal _).1
      fun j _ hj => by
        have : j = 1 := by fin_cases j <;> simp_all
        subst this
        change mpForm.comp 1 (a.2, a.2) = mpForm.comp 1 a
        simp
    change mpPay 0 (mpForm.outcomeFrom s [(a.2, a.2)] _).1 ≤
      mpPay 0 (mpForm.outcomeFrom s [] _).1 at this
    rw [hout, mpForm.outcomeFrom_of_isFiniteTerminal s (mpTree_isFiniteTerminal _)] at this
    norm_num [mpPay, he] at this

/-! #### Two-stage games: a choice by one player, then simultaneous moves -/

variable {Y Z : Type*}

/-- The histories of a two-stage game: a first move `y ∈ S`; after `y ∈ T` a second move, a
vector `z ∈ Z`. (Exercises 103.1, 103.2 and the cheap-talk game of §6.6.2.) -/
def twoStageH (S T : Set Y) : Set (List (Y ⊕ Z)) :=
  {h | h = [] ∨ (∃ y ∈ S, h = [Sum.inl y]) ∨ ∃ y ∈ T, ∃ z : Z, h = [Sum.inl y, Sum.inr z]}

theorem twoStageH_prefix {S T : Set Y} (hTS : T ⊆ S) (h h' : List (Y ⊕ Z))
    (hm : h ++ h' ∈ twoStageH S T) : h ∈ twoStageH S T := by
  rcases hm with e | ⟨y, hy, e⟩ | ⟨y, hy, z, e⟩
  · exact Or.inl (List.append_eq_nil_iff.mp e).1
  · rcases h with _ | ⟨x, t⟩
    · exact Or.inl rfl
    · simp only [List.cons_append, List.cons.injEq, List.append_eq_nil_iff] at e
      obtain ⟨rfl, rfl, -⟩ := e
      exact Or.inr (Or.inl ⟨y, hy, rfl⟩)
  · rcases h with _ | ⟨x, _ | ⟨x₂, t⟩⟩
    · exact Or.inl rfl
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
      obtain ⟨rfl, -⟩ := e
      exact Or.inr (Or.inl ⟨y, hTS hy, rfl⟩)
    · simp only [List.cons_append, List.cons.injEq, List.append_eq_nil_iff] at e
      obtain ⟨rfl, rfl, rfl, -⟩ := e
      exact Or.inr (Or.inr ⟨y, hy, z, rfl⟩)

/-- The history structure of a two-stage game. -/
abbrev twoStageTree (S T : Set Y) (hTS : T ⊆ S) : ExtensiveGameForm Unit (Y ⊕ Z) where
  H := twoStageH S T
  nil_mem := Or.inl rfl
  mem_of_append_mem := twoStageH_prefix hTS
  player _ := ()

theorem twoStageTree_mem_nil_append {S T : Set Y} (hTS : T ⊆ S) {a : Y ⊕ Z} :
    [] ++ [a] ∈ (twoStageTree S T hTS).H ↔ ∃ y ∈ S, a = Sum.inl y := by
  change [] ++ [a] ∈ twoStageH S T ↔ _
  simp [twoStageH, eq_comm]

theorem twoStageTree_mem_single_append {S T : Set Y} (hTS : T ⊆ S) {y : Y} {a : Y ⊕ Z} :
    [Sum.inl y] ++ [a] ∈ (twoStageTree S T hTS).H ↔ y ∈ T ∧ ∃ z, a = Sum.inr z := by
  constructor
  · rintro (e | ⟨y', _, e⟩ | ⟨y', hy', z, e⟩)
    · simp at e
    · simp at e
    · simp only [List.cons_append, List.nil_append, List.cons.injEq, Sum.inl.injEq] at e
      obtain ⟨rfl, rfl, -⟩ := e
      exact ⟨hy', z, rfl⟩
  · rintro ⟨hy, z, rfl⟩
    exact Or.inr (Or.inr ⟨y, hy, z, rfl⟩)

theorem twoStageTree_isNonterminal_cases {S T : Set Y} (hTS : T ⊆ S) {h : List (Y ⊕ Z)}
    (hh : (twoStageTree S T hTS).IsNonterminal h) :
    (h = [] ∧ S.Nonempty) ∨ ∃ y ∈ T, h = [Sum.inl y] := by
  obtain ⟨a, ha⟩ := ((twoStageTree S T hTS).isNonterminal_iff).mp hh
  rcases (twoStageTree S T hTS).mem_of_append_mem h [a] ha with e | ⟨y, hy, e⟩ | ⟨y, hy, z, e⟩
  · subst e
    obtain ⟨y, hy, -⟩ := (twoStageTree_mem_nil_append hTS).mp ha
    exact Or.inl ⟨rfl, y, hy⟩
  · subst e
    exact Or.inr ⟨y, ((twoStageTree_mem_single_append hTS).mp ha).1, rfl⟩
  · subst e
    rcases ha with e | ⟨_, _, e⟩ | ⟨_, _, _, e⟩ <;> simp at e

theorem twoStageTree_isNonterminal_iff {S T : Set Y} (hTS : T ⊆ S) [Nonempty Z]
    {h : List (Y ⊕ Z)} :
    (twoStageTree S T hTS).IsNonterminal h ↔ (h = [] ∧ S.Nonempty) ∨ ∃ y ∈ T, h = [Sum.inl y] := by
  refine ⟨twoStageTree_isNonterminal_cases hTS, fun hc => ?_⟩
  rw [ExtensiveGameForm.isNonterminal_iff]
  rcases hc with ⟨rfl, y, hy⟩ | ⟨y, hy, rfl⟩
  · exact ⟨Sum.inl y, (twoStageTree_mem_nil_append hTS).mpr ⟨y, hy, rfl⟩⟩
  · obtain ⟨z⟩ : Nonempty Z := inferInstance
    exact ⟨Sum.inr z, (twoStageTree_mem_single_append hTS).mpr ⟨hy, z, rfl⟩⟩

theorem twoStageTree_isFiniteTerminal_two {S T : Set Y} (hTS : T ⊆ S) {y : Y} (hy : y ∈ T)
    (z : Z) : (twoStageTree S T hTS).IsFiniteTerminal [Sum.inl y, Sum.inr z] := by
  refine ⟨Or.inr (Or.inr ⟨y, hy, z, rfl⟩), fun a ha => ?_⟩
  rcases ha with e | ⟨_, _, e⟩ | ⟨_, _, _, e⟩ <;> simp at e

theorem twoStageTree_isFiniteTerminal_one {S T : Set Y} (hTS : T ⊆ S) {y : Y} (hyS : y ∈ S)
    (hyT : y ∉ T) : (twoStageTree S T hTS).IsFiniteTerminal ([Sum.inl y] : List (Y ⊕ Z)) :=
  ⟨Or.inr (Or.inl ⟨y, hyS, rfl⟩), fun _ ha => hyT ((twoStageTree_mem_single_append hTS).mp ha).1⟩

theorem twoStageTree_hasFiniteHorizon (S T : Set Y) (hTS : T ⊆ S) :
    (twoStageTree S T hTS : ExtensiveGameForm Unit (Y ⊕ Z)).HasFiniteHorizon := by
  refine ⟨2, fun h hh => ?_⟩
  rcases hh with rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp

/-- A two-stage game form with simultaneous moves: player `p₀` chooses `y ∈ S` (his component
is `c₁ p₀ y`); after `y ∈ T` the players in `Q` move simultaneously, the vector `z ∈ Z` having
components `c₂ i z`. The hypotheses say that `c₁ p₀` is injective and that `Z` is the product of
the movers' components. -/
abbrev twoStageForm (S T : Set Y) (hTS : T ⊆ S) (p₀ : N) (Q : Set N) (c₁ : (i : N) → Y → B i)
    (c₂ : (i : N) → Z → B i) (hc₁ : ∀ y y', c₁ p₀ y = c₁ p₀ y' → y = y')
    (hc₂ : ∀ z z', (∀ i ∈ Q, c₂ i z = c₂ i z') → z = z')
    (hprod : ∀ x : (i : N) → i ∈ Q → B i, (∀ i (hi : i ∈ Q), ∃ z, c₂ i z = x i hi) →
      ∃ z, ∀ i (hi : i ∈ Q), c₂ i z = x i hi) :
    SimultaneousGameForm N (Y ⊕ Z) B where
  form := twoStageTree S T hTS
  players h := match h with
    | [] => {p₀}
    | _ => Q
  comp i a := Sum.elim (c₁ i) (c₂ i) a
  comp_inj h a b ha hb hc := by
    rcases (twoStageTree S T hTS).mem_of_append_mem h [a] ha with e | ⟨y, _, e⟩ | ⟨y, _, z, e⟩
    · subst e
      obtain ⟨y, _, rfl⟩ := (twoStageTree_mem_nil_append hTS).mp ha
      obtain ⟨y', _, rfl⟩ := (twoStageTree_mem_nil_append hTS).mp hb
      exact congrArg Sum.inl (hc₁ _ _ (hc p₀ rfl))
    · subst e
      obtain ⟨-, z, rfl⟩ := (twoStageTree_mem_single_append hTS).mp ha
      obtain ⟨-, z', rfl⟩ := (twoStageTree_mem_single_append hTS).mp hb
      exact congrArg Sum.inr (hc₂ _ _ hc)
    · subst e
      rcases ha with e | ⟨_, _, e⟩ | ⟨_, _, _, e⟩ <;> simp at e
  comp_prod h hh x hx := by
    rcases twoStageTree_isNonterminal_cases hTS hh with ⟨rfl, -⟩ | ⟨y, hy, rfl⟩
    · obtain ⟨a, ha, e⟩ := hx p₀ rfl
      refine ⟨a, ha, fun i hi => ?_⟩
      have hi' : i = p₀ := hi
      subst hi'
      exact e
    · have hx' : ∀ i (hi : i ∈ Q), ∃ z, c₂ i z = x i hi := by
        intro i hi
        obtain ⟨a, ha, e⟩ := hx i hi
        obtain ⟨-, z, rfl⟩ := (twoStageTree_mem_single_append hTS).mp ha
        exact ⟨z, e⟩
      obtain ⟨z, hz⟩ := hprod x hx'
      exact ⟨Sum.inr z, (twoStageTree_mem_single_append hTS).mpr ⟨hy, z, rfl⟩, hz⟩

/-- The action of player `i` in a two-stage profile: `c₁ i y₀` at `∅`, `c₂ i (r y)` after
`y`. -/
def twoStageChoice (c₁ : (i : N) → Y → B i) (c₂ : (i : N) → Z → B i) (y₀ : Y) (r : Y → Z)
    (i : N) : List (Y ⊕ Z) → B i
  | [Sum.inl y] => c₂ i (r y)
  | _ => c₁ i y₀

/-- The two-stage profile in which `p₀` chooses `y₀` and the movers play `r y` after `y`. -/
def twoStageProfile {S T : Set Y} {hTS : T ⊆ S} {p₀ : N} {Q : Set N} {c₁ : (i : N) → Y → B i}
    {c₂ : (i : N) → Z → B i} {hc₁ : ∀ y y', c₁ p₀ y = c₁ p₀ y' → y = y'}
    {hc₂ : ∀ z z', (∀ i ∈ Q, c₂ i z = c₂ i z') → z = z'}
    {hprod : ∀ x : (i : N) → i ∈ Q → B i, (∀ i (hi : i ∈ Q), ∃ z, c₂ i z = x i hi) →
      ∃ z, ∀ i (hi : i ∈ Q), c₂ i z = x i hi} (y₀ : Y) (hy₀ : y₀ ∈ S) (r : Y → Z) :
    Profile (twoStageForm S T hTS p₀ Q c₁ c₂ hc₁ hc₂ hprod).Strategy := fun i g =>
  ⟨twoStageChoice c₁ c₂ y₀ r i g.1, by
    obtain ⟨h, hh, hi⟩ := g
    rcases twoStageTree_isNonterminal_cases hTS hh with ⟨rfl, -⟩ | ⟨y, hy, rfl⟩
    · have hi' : i = p₀ := hi
      subst hi'
      exact ⟨Sum.inl y₀, (twoStageTree_mem_nil_append hTS).mpr ⟨y₀, hy₀, rfl⟩, rfl⟩
    · exact ⟨Sum.inr (r y), (twoStageTree_mem_single_append hTS).mpr ⟨hy, _, rfl⟩, rfl⟩⟩

theorem twoStageProfile_jointAct_nil {S T : Set Y} {hTS : T ⊆ S} {p₀ : N} {Q : Set N}
    {c₁ : (i : N) → Y → B i} {c₂ : (i : N) → Z → B i} {hc₁ : ∀ y y', c₁ p₀ y = c₁ p₀ y' → y = y'}
    {hc₂ : ∀ z z', (∀ i ∈ Q, c₂ i z = c₂ i z') → z = z'}
    {hprod : ∀ x : (i : N) → i ∈ Q → B i, (∀ i (hi : i ∈ Q), ∃ z, c₂ i z = x i hi) →
      ∃ z, ∀ i (hi : i ∈ Q), c₂ i z = x i hi} (y₀ : Y) (hy₀ : y₀ ∈ S) (r : Y → Z)
    (hh : (twoStageForm S T hTS p₀ Q c₁ c₂ hc₁ hc₂ hprod).form.IsNonterminal []) :
    (twoStageForm S T hTS p₀ Q c₁ c₂ hc₁ hc₂ hprod).jointAct (twoStageProfile y₀ hy₀ r) [] hh =
      Sum.inl y₀ := by
  refine ((twoStageForm S T hTS p₀ Q c₁ c₂ hc₁ hc₂ hprod).eq_jointAct _ hh
    ((twoStageTree_mem_nil_append hTS).mpr ⟨y₀, hy₀, rfl⟩) fun i hi => ?_).symm
  have hi' : i = p₀ := hi
  subst hi'
  rfl

theorem twoStageProfile_jointAct_single {S T : Set Y} {hTS : T ⊆ S} {p₀ : N} {Q : Set N}
    {c₁ : (i : N) → Y → B i} {c₂ : (i : N) → Z → B i} {hc₁ : ∀ y y', c₁ p₀ y = c₁ p₀ y' → y = y'}
    {hc₂ : ∀ z z', (∀ i ∈ Q, c₂ i z = c₂ i z') → z = z'}
    {hprod : ∀ x : (i : N) → i ∈ Q → B i, (∀ i (hi : i ∈ Q), ∃ z, c₂ i z = x i hi) →
      ∃ z, ∀ i (hi : i ∈ Q), c₂ i z = x i hi} (y₀ : Y) (hy₀ : y₀ ∈ S) (r : Y → Z) {y : Y}
    (hy : y ∈ T)
    (hh : (twoStageForm S T hTS p₀ Q c₁ c₂ hc₁ hc₂ hprod).form.IsNonterminal [Sum.inl y]) :
    (twoStageForm S T hTS p₀ Q c₁ c₂ hc₁ hc₂ hprod).jointAct (twoStageProfile y₀ hy₀ r)
      [Sum.inl y] hh = Sum.inr (r y) :=
  ((twoStageForm S T hTS p₀ Q c₁ c₂ hc₁ hc₂ hprod).eq_jointAct _ hh
    ((twoStageTree_mem_single_append hTS).mpr ⟨hy, _, rfl⟩) fun _ _ => rfl).symm

/-! #### Exercise 103.2: Stop, or announce numbers -/

/-- The two-stage form of Exercise 103.2: player 1 chooses Stop (`false`) or Continue (`true`);
after Continue both players announce numbers `(m, n)` simultaneously. Each player's action is in
`Bool ⊕ ℕ`. -/
theorem exr103_2HTS : ({true} : Set Bool) ⊆ Set.univ := Set.subset_univ _

abbrev exr103_2Form : SimultaneousGameForm (Fin 2) (Bool ⊕ (ℕ × ℕ)) (fun _ => Bool ⊕ ℕ) :=
  twoStageForm Set.univ {true} exr103_2HTS 0 Set.univ (fun _ y => Sum.inl y)
    (fun i z => Sum.inr (if i = 0 then z.1 else z.2)) (fun _ _ e => Sum.inl_injective e)
    (fun z z' hc => Prod.ext (by simpa using hc 0 trivial) (by simpa using hc 1 trivial))
    (fun x hx => by
      obtain ⟨z₀, h₀⟩ := hx 0 trivial
      obtain ⟨z₁, h₁⟩ := hx 1 trivial
      refine ⟨(z₀.1, z₁.2), fun i _ => ?_⟩
      fin_cases i
      · simpa using h₀
      · simpa using h₁)

/-- The payoff (to both players) in Exercise 103.2: `1` after Stop, `mn` after Continue and the
announcements `(m, n)`. -/
def exr103_2Pay : List (Bool ⊕ (ℕ × ℕ)) → ℝ
  | [Sum.inl false] => 1
  | [Sum.inl true, Sum.inr p] => p.1 * p.2
  | _ => 0

/-- The game of Exercise 103.2. -/
abbrev exr103_2Game : SimultaneousGame (Fin 2) (Bool ⊕ (ℕ × ℕ)) (fun _ => Bool ⊕ ℕ) where
  form := exr103_2Form
  pref _ := UtilityPref fun z => Sum.elim exr103_2Pay (fun _ => 0) z.1
  isPreference _ := isPreference_of_represents
    (u := fun z : exr103_2Form.form.Terminal => Sum.elim exr103_2Pay (fun _ => 0) z.1)
    fun _ _ => Iff.rfl

theorem exr103_2_nt_nil : exr103_2Form.form.IsNonterminal [] :=
  (twoStageTree_isNonterminal_iff exr103_2HTS).mpr (Or.inl ⟨rfl, true, trivial⟩)

theorem exr103_2_nt_cont : exr103_2Form.form.IsNonterminal [Sum.inl true] :=
  (twoStageTree_isNonterminal_iff exr103_2HTS).mpr (Or.inr ⟨true, Set.mem_singleton true, rfl⟩)

theorem exr103_2_term2 (p : ℕ × ℕ) :
    exr103_2Form.form.IsFiniteTerminal [Sum.inl true, Sum.inr p] :=
  twoStageTree_isFiniteTerminal_two exr103_2HTS (Set.mem_singleton true) p

theorem exr103_2_stop_terminal : exr103_2Form.form.IsFiniteTerminal [Sum.inl false] :=
  twoStageTree_isFiniteTerminal_one exr103_2HTS trivial (by simp)

theorem exr103_2_outcome_two (s : Profile exr103_2Form.Strategy) (p : ℕ × ℕ)
    (hb : [Sum.inl true] ++ [Sum.inr p] ∈ exr103_2Form.form.H) :
    exr103_2Form.outcomeFrom s ([Sum.inl true] ++ [Sum.inr p]) hb =
      ⟨Sum.inl [Sum.inl true, Sum.inr p], exr103_2_term2 p⟩ :=
  exr103_2Form.outcomeFrom_of_isFiniteTerminal s (exr103_2_term2 p)

theorem exr103_2_outcome_stop (s : Profile exr103_2Form.Strategy)
    (hb : [] ++ [Sum.inl false] ∈ exr103_2Form.form.H) :
    exr103_2Form.outcomeFrom s ([] ++ [Sum.inl false]) hb =
      ⟨Sum.inl [Sum.inl false], exr103_2_stop_terminal⟩ :=
  exr103_2Form.outcomeFrom_of_isFiniteTerminal s exr103_2_stop_terminal

/-- The outcome after Continue: the announcements `(m, n)` end the game. -/
theorem exr103_2_outcome_cont (s : Profile exr103_2Form.Strategy) {p : ℕ × ℕ}
    (hp : exr103_2Form.jointAct s [Sum.inl true] exr103_2_nt_cont = Sum.inr p)
    (hb : [] ++ [Sum.inl true] ∈ exr103_2Form.form.H) :
    exr103_2Form.outcomeFrom s ([] ++ [Sum.inl true]) hb =
      ⟨Sum.inl [Sum.inl true, Sum.inr p], exr103_2_term2 p⟩ := by
  change exr103_2Form.outcomeFrom s [Sum.inl true] exr103_2_nt_cont.1 = _
  rw [exr103_2Form.outcomeFrom_eq_append' s exr103_2_nt_cont (exr103_2_term2 p).1 hp]
  exact exr103_2_outcome_two s p _

theorem exr103_2_jointAct_cont (s : Profile exr103_2Form.Strategy) :
    ∃ p : ℕ × ℕ, exr103_2Form.jointAct s [Sum.inl true] exr103_2_nt_cont = Sum.inr p := by
  obtain ⟨-, p, hp⟩ := (twoStageTree_mem_single_append exr103_2HTS).mp
    (exr103_2Form.jointAct_mem s _ exr103_2_nt_cont)
  exact ⟨p, hp⟩

theorem exr103_2_jointAct_nil (s : Profile exr103_2Form.Strategy) :
    ∃ y : Bool, exr103_2Form.jointAct s [] exr103_2_nt_nil = Sum.inl y := by
  obtain ⟨y, -, hy⟩ := (twoStageTree_mem_nil_append exr103_2HTS).mp
    (exr103_2Form.jointAct_mem s _ exr103_2_nt_nil)
  exact ⟨y, hy⟩

/-- **Exercise 103.2** (O&R, p. 103). In the game in which player 1 chooses Stop (payoffs
`(1, 1)`) or Continue, after which both announce nonnegative integers and each gets their
product, a profile is a subgame perfect equilibrium iff player 1 stops and both announce `0`
after Continue: in the subgame after Continue the only Nash equilibrium is `(0, 0)` (against
`n > 0` no announcement of player 1 is a best response). -/
theorem exercise_103_2 (s : Profile exr103_2Form.Strategy) :
    exr103_2Game.IsSubgamePerfect s ↔
      exr103_2Form.jointAct s [] exr103_2_nt_nil = Sum.inl false ∧
        exr103_2Form.jointAct s [Sum.inl true] exr103_2_nt_cont = Sum.inr (0, 0) := by
  obtain ⟨⟨m, n⟩, hp⟩ := exr103_2_jointAct_cont s
  have hcont : exr103_2Form.outcomeFrom s [Sum.inl true] exr103_2_nt_cont.1 =
      ⟨Sum.inl [Sum.inl true, Sum.inr (m, n)], exr103_2_term2 _⟩ :=
    exr103_2_outcome_cont s hp exr103_2_nt_cont.1
  constructor
  · intro hs
    have hd := hs.noProfitableOneDeviation
    have h0 := hd [Sum.inl true] exr103_2_nt_cont 0 trivial (Sum.inr (m + 1, n))
      (exr103_2_term2 _).1 fun j _ hj => by
        have : j = 1 := by fin_cases j <;> simp_all
        subst this
        rw [hp]
        rfl
    have h1 := hd [Sum.inl true] exr103_2_nt_cont 1 trivial (Sum.inr (m, n + 1))
      (exr103_2_term2 _).1 fun j _ hj => by
        have : j = 0 := by fin_cases j <;> simp_all
        subst this
        rw [hp]
        rfl
    change Sum.elim exr103_2Pay (fun _ => 0) (exr103_2Form.outcomeFrom s _ _).1 ≤
      Sum.elim exr103_2Pay (fun _ => 0) (exr103_2Form.outcomeFrom s _ _).1 at h0 h1
    rw [hcont, exr103_2_outcome_two] at h0 h1
    simp only [Sum.elim_inl, exr103_2Pay, Nat.cast_add, Nat.cast_one] at h0 h1
    have hn : n = 0 := by
      have : (n : ℝ) ≤ 0 := by nlinarith
      exact_mod_cast le_antisymm this (Nat.cast_nonneg n)
    have hm : m = 0 := by
      have : (m : ℝ) ≤ 0 := by nlinarith
      exact_mod_cast le_antisymm this (Nat.cast_nonneg m)
    subst hn hm
    refine ⟨?_, hp⟩
    obtain ⟨y, hy⟩ := exr103_2_jointAct_nil s
    rw [hy]
    cases y
    · rfl
    · exfalso
      have h2 := hd [] exr103_2_nt_nil 0 rfl (Sum.inl false) exr103_2_stop_terminal.1
        fun j hj hj0 => absurd hj hj0
      change Sum.elim exr103_2Pay (fun _ => 0) (exr103_2Form.outcomeFrom s _ _).1 ≤
        Sum.elim exr103_2Pay (fun _ => 0) (exr103_2Form.outcomeFrom s _ _).1 at h2
      rw [exr103_2Form.outcomeFrom_eq_append' s exr103_2_nt_nil exr103_2_nt_cont.1 hy,
        exr103_2_outcome_cont s hp, exr103_2_outcome_stop] at h2
      norm_num [exr103_2Pay] at h2
  · rintro ⟨h0, hc⟩
    refine (exr103_2Game.exercise_103_3_1
      (twoStageTree_hasFiniteHorizon _ _ exr103_2HTS) s).mpr ?_
    intro h hh i hi b hb hoth
    change Sum.elim exr103_2Pay (fun _ => 0) (exr103_2Form.outcomeFrom s _ _).1 ≤
      Sum.elim exr103_2Pay (fun _ => 0) (exr103_2Form.outcomeFrom s _ _).1
    rcases twoStageTree_isNonterminal_cases exr103_2HTS hh with ⟨rfl, -⟩ | ⟨y, hy, rfl⟩
    · rw [exr103_2Form.outcomeFrom_eq_append' s exr103_2_nt_nil exr103_2_stop_terminal.1 h0,
        exr103_2_outcome_stop]
      obtain ⟨y', -, rfl⟩ := (twoStageTree_mem_nil_append exr103_2HTS).mp hb
      cases y'
      · rw [exr103_2_outcome_stop]
      · rw [exr103_2_outcome_cont s hc]
        norm_num [exr103_2Pay]
    · have hyt : y = true := hy
      subst hyt
      obtain ⟨-, ⟨m', n'⟩, rfl⟩ := (twoStageTree_mem_single_append exr103_2HTS).mp hb
      rw [hcont, exr103_2_outcome_two]
      rw [hc] at hp
      cases hp
      simp only [Sum.elim_inl, exr103_2Pay, Nat.cast_zero, mul_zero]
      fin_cases i
      · have := hoth 1 trivial (by decide)
        rw [hc] at this
        simp at this
        simp [this]
      · have := hoth 0 trivial (by decide)
        rw [hc] at this
        simp at this
        simp [this]

/-- **Exercise 103.2** (O&R, p. 103): the game has a unique subgame perfect equilibrium (player
1 stops; `(0, 0)` after Continue), with outcome Stop and payoffs `(1, 1)`. -/
theorem exercise_103_2_unique : ∃! s, exr103_2Game.IsSubgamePerfect s := by
  let s₀ : Profile exr103_2Form.Strategy := twoStageProfile false trivial fun _ => (0, 0)
  have h₀ : exr103_2Form.jointAct s₀ [] exr103_2_nt_nil = Sum.inl false :=
    twoStageProfile_jointAct_nil _ _ _ _
  have h₁ : exr103_2Form.jointAct s₀ [Sum.inl true] exr103_2_nt_cont = Sum.inr (0, 0) :=
    twoStageProfile_jointAct_single _ _ _ (Set.mem_singleton true) _
  refine ⟨s₀, (exercise_103_2 s₀).mpr ⟨h₀, h₁⟩, fun t ht => ?_⟩
  obtain ⟨t₀, t₁⟩ := (exercise_103_2 t).mp ht
  refine exr103_2Form.profile_ext fun h hh => ?_
  rcases twoStageTree_isNonterminal_cases exr103_2HTS hh with ⟨rfl, -⟩ | ⟨y, hy, rfl⟩
  · exact t₀.trans h₀.symm
  · have hyt : y = true := hy
    subst hyt
    exact t₁.trans h₁.symm

/-! #### Cheap talk before Battle of the Sexes (§6.6.2, p. 114) -/

variable {M : Type*}

theorem cheapTalkHTS : (Set.univ : Set M) ⊆ Set.univ := Set.Subset.refl _

/-- The cheap-talk game form (O&R, §6.6.2, p. 114): player 1 sends a message `m ∈ M`, then the
players play BoS simultaneously (`true` = `B`, `false` = `S`). -/
abbrev cheapTalkForm (M : Type*) : SimultaneousGameForm (Fin 2) (M ⊕ (Bool × Bool))
    (fun _ => M ⊕ Bool) :=
  twoStageForm Set.univ Set.univ cheapTalkHTS 0 Set.univ (fun _ m => Sum.inl m)
    (fun i z => Sum.inr (if i = 0 then z.1 else z.2)) (fun _ _ e => Sum.inl_injective e)
    (fun z z' hc => Prod.ext (by simpa using hc 0 trivial) (by simpa using hc 1 trivial))
    (fun x hx => by
      obtain ⟨z₀, h₀⟩ := hx 0 trivial
      obtain ⟨z₁, h₁⟩ := hx 1 trivial
      refine ⟨(z₀.1, z₁.2), fun i _ => ?_⟩
      fin_cases i
      · simpa using h₀
      · simpa using h₁)

/-- BoS payoffs (O&R, Figure 16.1): `(B, B) ↦ (2, 1)`, `(S, S) ↦ (1, 2)`, otherwise `(0, 0)`. -/
def bosPay (i : Fin 2) (z : Bool × Bool) : ℝ :=
  if z.1 = z.2 then (if z.1 = (i = 0) then 2 else 1) else 0

/-- The payoffs of the cheap-talk game: only the outcome of BoS matters, not the message. -/
def cheapTalkPay (i : Fin 2) : List (M ⊕ (Bool × Bool)) → ℝ
  | [Sum.inl _, Sum.inr z] => bosPay i z
  | _ => 0

/-- The cheap-talk game: BoS preceded by a message of player 1, the players caring only about
the outcome of BoS. -/
abbrev cheapTalkGame (M : Type*) : SimultaneousGame (Fin 2) (M ⊕ (Bool × Bool))
    (fun _ => M ⊕ Bool) where
  form := cheapTalkForm M
  pref i := UtilityPref fun z => Sum.elim (cheapTalkPay i) (fun _ => 0) z.1
  isPreference i := isPreference_of_represents
    (u := fun z : (cheapTalkForm M).form.Terminal => Sum.elim (cheapTalkPay i) (fun _ => 0) z.1)
    fun _ _ => Iff.rfl

theorem cheapTalk_term2 (m : M) (z : Bool × Bool) :
    (cheapTalkForm M).form.IsFiniteTerminal [Sum.inl m, Sum.inr z] :=
  twoStageTree_isFiniteTerminal_two (cheapTalkHTS (M := M)) (Set.mem_univ m) z

theorem cheapTalk_nt_single (m : M) : (cheapTalkForm M).form.IsNonterminal [Sum.inl m] :=
  (twoStageTree_isNonterminal_iff (cheapTalkHTS (M := M))).mpr (Or.inr ⟨m, Set.mem_univ m, rfl⟩)

theorem cheapTalk_outcome_two (s : Profile (cheapTalkForm M).Strategy) (m : M) (z : Bool × Bool)
    (hb : [Sum.inl m] ++ [Sum.inr z] ∈ (cheapTalkForm M).form.H) :
    (cheapTalkForm M).outcomeFrom s ([Sum.inl m] ++ [Sum.inr z]) hb =
      ⟨Sum.inl [Sum.inl m, Sum.inr z], cheapTalk_term2 m z⟩ :=
  (cheapTalkForm M).outcomeFrom_of_isFiniteTerminal s (cheapTalk_term2 m z)

/-- The profile in which player 1 sends `m₀` and both players play `c` in BoS after every
message (player 2 ignores the message). -/
abbrev cheapTalkProfile (m₀ : M) (c : Bool) : Profile (cheapTalkForm M).Strategy :=
  twoStageProfile m₀ (Set.mem_univ m₀) fun _ => (c, c)

theorem cheapTalkProfile_single (m₀ : M) (c : Bool) (m : M) :
    (cheapTalkForm M).outcomeFrom (cheapTalkProfile m₀ c) [Sum.inl m] (cheapTalk_nt_single m).1 =
      ⟨Sum.inl [Sum.inl m, Sum.inr (c, c)], cheapTalk_term2 m (c, c)⟩ := by
  rw [(cheapTalkForm M).outcomeFrom_eq_append' _ (cheapTalk_nt_single m)
    (cheapTalk_term2 m (c, c)).1 (twoStageProfile_jointAct_single _ _ _ (Set.mem_univ m) _)]
  exact cheapTalk_outcome_two _ m _ _

/-- **Claim** (O&R, §6.6.2, p. 114; cheap talk). In BoS preceded by a message of player 1 from
any nonempty set `M`, for each of the two pure Nash equilibria `(c, c)` of BoS (`c = B` or
`c = S`) there is a subgame perfect equilibrium in which `(c, c)` is played: player 1 sends any
message `m₀` and both players play `c` after every message. In it player 2 completely ignores the
message (his action is the same after every message), and the outcome is `(m₀, (c, c))`. -/
theorem claim_6_6_n (m₀ : M) (c : Bool) :
    (cheapTalkGame M).IsSubgamePerfect (cheapTalkProfile m₀ c) ∧
      (∀ m m' : M, ((cheapTalkProfile m₀ c) 1 ⟨[Sum.inl m], cheapTalk_nt_single m, trivial⟩).1 =
        ((cheapTalkProfile m₀ c) 1 ⟨[Sum.inl m'], cheapTalk_nt_single m', trivial⟩).1) ∧
      ((cheapTalkForm M).outcome (cheapTalkProfile m₀ c)).1 =
        Sum.inl [Sum.inl m₀, Sum.inr (c, c)] := by
  have hnil : (cheapTalkForm M).form.IsNonterminal [] :=
    (twoStageTree_isNonterminal_iff (cheapTalkHTS (M := M))).mpr (Or.inl ⟨rfl, m₀, Set.mem_univ m₀⟩)
  have hout : (cheapTalkForm M).outcomeFrom (cheapTalkProfile m₀ c) [] hnil.1 =
      ⟨Sum.inl [Sum.inl m₀, Sum.inr (c, c)], cheapTalk_term2 m₀ (c, c)⟩ := by
    rw [(cheapTalkForm M).outcomeFrom_eq_append' _ hnil (cheapTalk_nt_single m₀).1
      (twoStageProfile_jointAct_nil _ _ _ _)]
    exact cheapTalkProfile_single m₀ c m₀
  refine ⟨?_, fun _ _ => rfl, congrArg Subtype.val hout⟩
  refine ((cheapTalkGame M).exercise_103_3_1
    (twoStageTree_hasFiniteHorizon _ _ (cheapTalkHTS (M := M))) _).mpr ?_
  intro h hh i hi b hb hoth
  change Sum.elim (cheapTalkPay i) (fun _ => 0) ((cheapTalkForm M).outcomeFrom _ _ _).1 ≤
    Sum.elim (cheapTalkPay i) (fun _ => 0) ((cheapTalkForm M).outcomeFrom _ _ _).1
  rcases twoStageTree_isNonterminal_cases (cheapTalkHTS (M := M)) hh with ⟨rfl, -⟩ | ⟨m, -, rfl⟩
  · obtain ⟨m, -, rfl⟩ := (twoStageTree_mem_nil_append (cheapTalkHTS (M := M))).mp hb
    change Sum.elim (cheapTalkPay i) (fun _ => 0)
      ((cheapTalkForm M).outcomeFrom _ [Sum.inl m] (cheapTalk_nt_single m).1).1 ≤
      Sum.elim (cheapTalkPay i) (fun _ => 0)
        ((cheapTalkForm M).outcomeFrom _ [] hnil.1).1
    rw [hout, cheapTalkProfile_single]
    simp [cheapTalkPay]
  · obtain ⟨-, z, rfl⟩ := (twoStageTree_mem_single_append (cheapTalkHTS (M := M))).mp hb
    rw [cheapTalk_outcome_two, cheapTalkProfile_single]
    have hj := twoStageProfile_jointAct_single (B := fun _ => M ⊕ Bool) m₀ (Set.mem_univ m₀)
      (fun _ => (c, c)) (Set.mem_univ m) (cheapTalk_nt_single m)
    obtain ⟨z₁, z₂⟩ := z
    simp only [Sum.elim_inl, cheapTalkPay]
    fin_cases i
    · have := hoth 1 trivial (by decide)
      rw [hj] at this
      have h2 : z₂ = c := by simpa using this
      subst h2
      cases z₁ <;> cases z₂ <;> simp [bosPay]
    · have := hoth 0 trivial (by decide)
      rw [hj] at this
      have h1 : z₁ = c := by simpa using this
      subst h1
      cases z₁ <;> cases z₂ <;> simp [bosPay]

/-- **Claim** (O&R, §6.6.2, p. 114): the cheap-talk game has subgame perfect equilibria in
which `(B, B)` is played and ones in which `(S, S)` is played (for any nonempty set of
messages). -/
theorem claim_6_6_n_both [Nonempty M] :
    (∃ s, (cheapTalkGame M).IsSubgamePerfect s ∧ ∃ m : M,
        ((cheapTalkForm M).outcome s).1 = Sum.inl [Sum.inl m, Sum.inr (true, true)]) ∧
      ∃ s, (cheapTalkGame M).IsSubgamePerfect s ∧ ∃ m : M,
        ((cheapTalkForm M).outcome s).1 = Sum.inl [Sum.inl m, Sum.inr (false, false)] := by
  obtain ⟨m⟩ : Nonempty M := inferInstance
  exact ⟨⟨_, (claim_6_6_n m true).1, m, (claim_6_6_n m true).2.2⟩,
    ⟨_, (claim_6_6_n m false).1, m, (claim_6_6_n m false).2.2⟩⟩

/-! #### Exercise 103.1: three players share a pie -/

/-- The divisions of the pie, `Δ = {x ∈ ℝ³ | x ≥ 0, x₁ + x₂ + x₃ = 1}`. -/
def pieDelta : Set (Fin 3 → ℝ) := {x | (∀ k, 0 ≤ x k) ∧ ∑ k, x k = 1}

theorem pieHTS : pieDelta ⊆ pieDelta := Set.Subset.refl _

/-- The game form of Exercise 103.1: player 1 (`0`) proposes a division `x ∈ Δ`, then players 2
and 3 (`1`, `2`) simultaneously say yes (`true`) or no (`false`). -/
abbrev pieForm : SimultaneousGameForm (Fin 3) ((Fin 3 → ℝ) ⊕ (Bool × Bool))
    (fun _ => (Fin 3 → ℝ) ⊕ Bool) :=
  twoStageForm pieDelta pieDelta pieHTS 0 {1, 2} (fun _ x => Sum.inl x)
    (fun i z => Sum.inr (if i = 1 then z.1 else z.2)) (fun _ _ e => Sum.inl_injective e)
    (fun z z' hc => Prod.ext (by simpa using hc 1 (by simp)) (by simpa using hc 2 (by simp)))
    (fun x hx => by
      obtain ⟨z₁, h₁⟩ := hx 1 (by simp)
      obtain ⟨z₂, h₂⟩ := hx 2 (by simp)
      refine ⟨(z₁.1, z₂.2), fun i hi => ?_⟩
      rcases hi with rfl | rfl
      · simpa using h₁
      · simpa using h₂)

/-- The payoffs of Exercise 103.1: each player's share if both responders say yes, `0`
otherwise. -/
def piePay (i : Fin 3) : List ((Fin 3 → ℝ) ⊕ (Bool × Bool)) → ℝ
  | [Sum.inl x, Sum.inr z] => if z = (true, true) then x i else 0
  | _ => 0

/-- The game of Exercise 103.1 (each player prefers more of the pie to less). -/
abbrev pieGame : SimultaneousGame (Fin 3) ((Fin 3 → ℝ) ⊕ (Bool × Bool))
    (fun _ => (Fin 3 → ℝ) ⊕ Bool) where
  form := pieForm
  pref i := UtilityPref fun z => Sum.elim (piePay i) (fun _ => 0) z.1
  isPreference i := isPreference_of_represents
    (u := fun z : pieForm.form.Terminal => Sum.elim (piePay i) (fun _ => 0) z.1)
    fun _ _ => Iff.rfl

/-- The Nash equilibria `(r₂, r₃)` of the responders' simultaneous game after the proposal `x`:
`(yes, yes)` and `(no, no)` always, `(yes, no)` iff `x₃ = 0`, `(no, yes)` iff `x₂ = 0`. -/
def PieResponseNE (x : Fin 3 → ℝ) (p : Bool × Bool) : Prop :=
  p.1 = p.2 ∨ (p = (true, false) ∧ x 2 = 0) ∨ (p = (false, true) ∧ x 1 = 0)

theorem pieDelta_e0 : (![1, 0, 0] : Fin 3 → ℝ) ∈ pieDelta :=
  ⟨fun k => by fin_cases k <;> simp, by simp [Fin.sum_univ_three]⟩

theorem pie_nt_nil : pieForm.form.IsNonterminal [] :=
  (twoStageTree_isNonterminal_iff pieHTS).mpr (Or.inl ⟨rfl, _, pieDelta_e0⟩)

theorem pie_nt_single {x : Fin 3 → ℝ} (hx : x ∈ pieDelta) :
    pieForm.form.IsNonterminal [Sum.inl x] :=
  (twoStageTree_isNonterminal_iff pieHTS).mpr (Or.inr ⟨x, hx, rfl⟩)

theorem pie_term2 {x : Fin 3 → ℝ} (hx : x ∈ pieDelta) (z : Bool × Bool) :
    pieForm.form.IsFiniteTerminal [Sum.inl x, Sum.inr z] :=
  twoStageTree_isFiniteTerminal_two pieHTS hx z

theorem pie_outcome_two (s : Profile pieForm.Strategy) {x : Fin 3 → ℝ} (hx : x ∈ pieDelta)
    (z : Bool × Bool) (hb : [Sum.inl x] ++ [Sum.inr z] ∈ pieForm.form.H) :
    pieForm.outcomeFrom s ([Sum.inl x] ++ [Sum.inr z]) hb =
      ⟨Sum.inl [Sum.inl x, Sum.inr z], pie_term2 hx z⟩ :=
  pieForm.outcomeFrom_of_isFiniteTerminal s (pie_term2 hx z)

theorem pie_outcome_single (s : Profile pieForm.Strategy) {x : Fin 3 → ℝ} (hx : x ∈ pieDelta)
    {z : Bool × Bool} (hz : pieForm.jointAct s [Sum.inl x] (pie_nt_single hx) = Sum.inr z)
    (hh : [] ++ [Sum.inl x] ∈ pieForm.form.H) :
    pieForm.outcomeFrom s ([] ++ [Sum.inl x]) hh =
      ⟨Sum.inl [Sum.inl x, Sum.inr z], pie_term2 hx z⟩ := by
  change pieForm.outcomeFrom s [Sum.inl x] (pie_nt_single hx).1 = _
  rw [pieForm.outcomeFrom_eq_append' s (pie_nt_single hx) (pie_term2 hx z).1 hz]
  exact pie_outcome_two s hx z _

/-- Every profile of Exercise 103.1 is described by a proposal `x₀` and responses `r x`. -/
theorem pie_exists_offer_resp (s : Profile pieForm.Strategy) :
    ∃ x₀ ∈ pieDelta, ∃ r : (Fin 3 → ℝ) → Bool × Bool,
      pieForm.jointAct s [] pie_nt_nil = Sum.inl x₀ ∧
        ∀ x (hx : x ∈ pieDelta),
          pieForm.jointAct s [Sum.inl x] (pie_nt_single hx) = Sum.inr (r x) := by
  classical
  obtain ⟨x₀, hx₀, h₀⟩ := (twoStageTree_mem_nil_append pieHTS).mp
    (pieForm.jointAct_mem s _ pie_nt_nil)
  have hz : ∀ x (hx : x ∈ pieDelta), ∃ z : Bool × Bool,
      pieForm.jointAct s [Sum.inl x] (pie_nt_single hx) = Sum.inr z := fun x hx =>
    ((twoStageTree_mem_single_append pieHTS).mp (pieForm.jointAct_mem s _ (pie_nt_single hx))).2
  refine ⟨x₀, hx₀, fun x => if hx : x ∈ pieDelta then (hz x hx).choose else (false, false),
    h₀, fun x hx => ?_⟩
  simp only [hx, ↓reduceDIte]
  exact (hz x hx).choose_spec

/-- A responder's payoff cannot rise by changing his own answer when the answers form a Nash
equilibrium of the responders' game. -/
theorem pie_response_le {x : Fin 3 → ℝ} (hx : x ∈ pieDelta) {p z : Bool × Bool}
    (hp : PieResponseNE x p) (i : Fin 3) (hi : i = 1 ∧ z.2 = p.2 ∨ i = 2 ∧ z.1 = p.1) :
    (if z = (true, true) then x i else 0) ≤ (if p = (true, true) then x i else 0) := by
  have h0 := hx.1 i
  rcases z with ⟨_ | _, _ | _⟩ <;> rcases p with ⟨_ | _, _ | _⟩ <;>
    rcases hi with ⟨rfl, hi⟩ | ⟨rfl, hi⟩ <;> simp_all [PieResponseNE]

/-- **Exercise 103.1** (O&R, p. 103). In the three-player pie game (player 1 proposes a
division `x ∈ Δ`, players 2 and 3 accept or reject simultaneously, the division is implemented
iff both accept, otherwise nobody gets anything), a profile with proposal `x₀` and responses
`r x` is a subgame perfect equilibrium iff (i) after every proposal the responses are a Nash
equilibrium of the responders' game (`PieResponseNE`: both yes, both no, or a lone "yes" by a
responder whose rival gets `0`) and (ii) `x₀` maximises player 1's payoff given the responses. -/
theorem exercise_103_1 (s : Profile pieForm.Strategy) {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ pieDelta)
    {r : (Fin 3 → ℝ) → Bool × Bool} (h₀ : pieForm.jointAct s [] pie_nt_nil = Sum.inl x₀)
    (hr : ∀ x (hx : x ∈ pieDelta),
      pieForm.jointAct s [Sum.inl x] (pie_nt_single hx) = Sum.inr (r x)) :
    pieGame.IsSubgamePerfect s ↔
      (∀ x ∈ pieDelta, PieResponseNE x (r x)) ∧
        ∀ x ∈ pieDelta, (if r x = (true, true) then x 0 else 0) ≤
          (if r x₀ = (true, true) then x₀ 0 else 0) := by
  have hout0 : pieForm.outcomeFrom s [] pie_nt_nil.1 =
      ⟨Sum.inl [Sum.inl x₀, Sum.inr (r x₀)], pie_term2 hx₀ _⟩ := by
    rw [pieForm.outcomeFrom_eq_append' s pie_nt_nil (pie_nt_single hx₀).1 h₀]
    exact pie_outcome_single s hx₀ (hr x₀ hx₀) _
  constructor
  · intro hs
    have hd := hs.noProfitableOneDeviation
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rcases hrx : r x with ⟨_ | _, _ | _⟩
      · exact Or.inl rfl
      · -- (no, yes): player 2 could say yes
        refine Or.inr (Or.inr ⟨rfl, ?_⟩)
        have := hd [Sum.inl x] (pie_nt_single hx) 1 (by simp) (Sum.inr (true, true))
          (pie_term2 hx _).1 fun j hj hj1 => by
            have : j = 2 := by
              rcases hj with rfl | rfl
              · exact absurd rfl hj1
              · rfl
            subst this
            rw [hr x hx, hrx]
            rfl
        change Sum.elim (piePay 1) (fun _ => 0) (pieForm.outcomeFrom s _ _).1 ≤
          Sum.elim (piePay 1) (fun _ => 0) (pieForm.outcomeFrom s _ _).1 at this
        rw [pie_outcome_two s hx, pieForm.outcomeFrom_eq_append' s (pie_nt_single hx)
          (pie_term2 hx _).1 (hr x hx), pie_outcome_two s hx] at this
        simp only [Sum.elim_inl, piePay, hrx, ↓reduceIte] at this
        norm_num at this
        exact le_antisymm this (hx.1 1)
      · -- (yes, no): player 3 could say yes
        refine Or.inr (Or.inl ⟨rfl, ?_⟩)
        have := hd [Sum.inl x] (pie_nt_single hx) 2 (by simp) (Sum.inr (true, true))
          (pie_term2 hx _).1 fun j hj hj2 => by
            have : j = 1 := by
              rcases hj with rfl | rfl
              · rfl
              · exact absurd rfl hj2
            subst this
            rw [hr x hx, hrx]
            rfl
        change Sum.elim (piePay 2) (fun _ => 0) (pieForm.outcomeFrom s _ _).1 ≤
          Sum.elim (piePay 2) (fun _ => 0) (pieForm.outcomeFrom s _ _).1 at this
        rw [pie_outcome_two s hx, pieForm.outcomeFrom_eq_append' s (pie_nt_single hx)
          (pie_term2 hx _).1 (hr x hx), pie_outcome_two s hx] at this
        simp only [Sum.elim_inl, piePay, hrx, ↓reduceIte] at this
        norm_num at this
        exact le_antisymm this (hx.1 2)
      · exact Or.inl rfl
    · have := hd [] pie_nt_nil 0 rfl (Sum.inl x) (pie_nt_single hx).1
        fun j hj hj0 => absurd hj hj0
      change Sum.elim (piePay 0) (fun _ => 0) (pieForm.outcomeFrom s _ _).1 ≤
        Sum.elim (piePay 0) (fun _ => 0) (pieForm.outcomeFrom s _ _).1 at this
      rw [pie_outcome_single s hx (hr x hx), hout0] at this
      simpa only [Sum.elim_inl, piePay] using this
  · rintro ⟨hne, hopt⟩
    refine (pieGame.exercise_103_3_1 (twoStageTree_hasFiniteHorizon _ _ pieHTS) s).mpr ?_
    intro h hh i hi b hb hoth
    rcases twoStageTree_isNonterminal_cases pieHTS hh with ⟨rfl, -⟩ | ⟨x, hx, rfl⟩
    · have hi0 : i = 0 := hi
      subst hi0
      obtain ⟨x, hx, rfl⟩ := (twoStageTree_mem_nil_append pieHTS).mp hb
      change Sum.elim (piePay 0) (fun _ => 0) (pieForm.outcomeFrom s _ _).1 ≤
        Sum.elim (piePay 0) (fun _ => 0) (pieForm.outcomeFrom s _ _).1
      rw [pie_outcome_single s hx (hr x hx), hout0]
      simpa only [Sum.elim_inl, piePay] using hopt x hx
    · obtain ⟨-, z, rfl⟩ := (twoStageTree_mem_single_append pieHTS).mp hb
      change Sum.elim (piePay i) (fun _ => 0) (pieForm.outcomeFrom s _ _).1 ≤
        Sum.elim (piePay i) (fun _ => 0) (pieForm.outcomeFrom s _ _).1
      rw [pie_outcome_two s hx, pieForm.outcomeFrom_eq_append' s (pie_nt_single hx)
        (pie_term2 hx _).1 (hr x hx), pie_outcome_two s hx]
      simp only [Sum.elim_inl, piePay]
      refine pie_response_le hx (hne x hx) i ?_
      rcases hi with rfl | rfl
      · have := hoth 2 (by simp) (by decide)
        rw [hr x hx] at this
        exact Or.inl ⟨rfl, by simpa using this⟩
      · have := hoth 1 (by simp) (by decide)
        rw [hr x hx] at this
        exact Or.inr ⟨rfl, by simpa using this⟩

/-- **Exercise 103.1** (O&R, p. 103): the subgame perfect equilibrium outcomes. Every division
`x* ∈ Δ` is the (accepted) outcome of some subgame perfect equilibrium (the responders accept
`x*` and reject every other proposal), and disagreement is also a subgame perfect equilibrium
outcome (the responders reject every proposal). -/
theorem exercise_103_1_outcomes :
    (∀ x ∈ pieDelta, ∃ s, pieGame.IsSubgamePerfect s ∧
      (pieForm.outcome s).1 = Sum.inl [Sum.inl x, Sum.inr (true, true)]) ∧
    ∃ s, pieGame.IsSubgamePerfect s ∧
      (pieForm.outcome s).1 = Sum.inl [Sum.inl ![1, 0, 0], Sum.inr (false, false)] := by
  classical
  constructor
  · intro x hx
    let r : (Fin 3 → ℝ) → Bool × Bool := fun y => if y = x then (true, true) else (false, false)
    let s : Profile pieForm.Strategy := twoStageProfile x hx r
    have h₀ : pieForm.jointAct s [] pie_nt_nil = Sum.inl x := twoStageProfile_jointAct_nil _ _ _ _
    have hr : ∀ y (hy : y ∈ pieDelta),
        pieForm.jointAct s [Sum.inl y] (pie_nt_single hy) = Sum.inr (r y) := fun y hy =>
      twoStageProfile_jointAct_single _ _ _ hy _
    refine ⟨s, (exercise_103_1 s hx h₀ hr).mpr ⟨fun y _ => ?_, fun y _ => ?_⟩, ?_⟩
    · left
      simp only [r]
      split_ifs <;> rfl
    · have hrx : r x = (true, true) := by simp [r]
      by_cases hyx : y = x
      · subst hyx
        exact le_rfl
      · have hry : r y = (false, false) := by simp [r, hyx]
        simp only [hrx, hry, ↓reduceIte]
        simpa using hx.1 0
    · change (pieForm.outcomeFrom s [] pie_nt_nil.1).1 = _
      rw [pieForm.outcomeFrom_eq_append' s pie_nt_nil (pie_nt_single hx).1 h₀,
        pie_outcome_single s hx (hr x hx)]
      simp [r]
  · let s : Profile pieForm.Strategy := twoStageProfile ![1, 0, 0] pieDelta_e0
      fun _ => (false, false)
    have h₀ : pieForm.jointAct s [] pie_nt_nil = Sum.inl ![1, 0, 0] :=
      twoStageProfile_jointAct_nil _ _ _ _
    have hr : ∀ y (hy : y ∈ pieDelta),
        pieForm.jointAct s [Sum.inl y] (pie_nt_single hy) = Sum.inr (false, false) :=
      fun y hy => twoStageProfile_jointAct_single _ _ _ hy _
    refine ⟨s, (exercise_103_1 s pieDelta_e0 h₀ hr).mpr
      ⟨fun _ _ => Or.inl rfl, fun _ _ => by simp⟩, ?_⟩
    change (pieForm.outcomeFrom s [] pie_nt_nil.1).1 = _
    rw [pieForm.outcomeFrom_eq_append' s pie_nt_nil (pie_nt_single pieDelta_e0).1 h₀,
      pie_outcome_single s pieDelta_e0 (hr _ pieDelta_e0)]

/-! ### §6.4: the interpretation of a strategy (Figure 104.1) -/

/-- The payoffs of Figure 104.1 (Figure 93.1 with numbers) by outcome label: `(A, C, E) ↦ (0, 0)`,
`(A, C, F) ↦ (1, 2)`, `(A, D) ↦ (0, 1)`, `B ↦ (2, 1)`. -/
def fig104_1Pay (i : Fin 2) (l : Fin 4) : ℝ :=
  (![![0, 0], ![1, 2], ![0, 1], ![2, 1]] : Fin 4 → Fin 2 → ℝ) l i

/-- The game of Figure 104.1. -/
abbrev fig104_1Game : ExtensiveGame (Fin 2) (Fin 6) :=
  fig93_1Game (fun i a b => fig104_1Pay i b ≤ fig104_1Pay i a)
    fun i => isPreference_of_represents (u := fig104_1Pay i) fun _ _ => Iff.rfl

/-- **Claim** (O&R, §6.4, p. 103). A strategy is not a plan of action: in Figure 104.1 a
strategy of player 1 specifies her action after `(A, C)` even if it chooses `B` at the start
(`BE ≠ BF`), although `BE` and `BF` lead to the same outcome against every strategy of
player 2. -/
theorem claim_6_4_a :
    fig93_1Strat1 false true ≠ fig93_1Strat1 false false ∧
      ∀ c, fig104_1Game.form.outcome (prof2 (fig93_1Strat1 false true) (fig93_1Strat2 c)) =
        fig104_1Game.form.outcome (prof2 (fig93_1Strat1 false false) (fig93_1Strat2 c)) := by
  refine ⟨claim_6_1_i.2.2.1, fun c => ?_⟩
  change fig93_1Form.outcome _ = fig93_1Form.outcome _
  rw [fig93_1_outcome, fig93_1_outcome]
  rfl

/-- **Claim** (O&R, §6.4, p. 104). In Figure 104.1 player 1 strictly prefers the history `B` to
every terminal history that can result when she chooses `A` (`2 > 0, 1, 0`): whatever the
strategies, the outcome of a strategy beginning with `B` is strictly better for her than that
of any strategy beginning with `A`. (So player 2 cannot rationalise a choice of `A` within the
game: verbal.) -/
theorem claim_6_4_c (y c y' c' : Bool) :
    Strict (fig104_1Game.strategicForm.pref 0)
      (prof2 (fig93_1Strat1 false y') (fig93_1Strat2 c'))
      (prof2 (fig93_1Strat1 true y) (fig93_1Strat2 c)) := by
  unfold Strict
  rw [fig93_1_pref_iff, fig93_1_pref_iff]
  cases y <;> cases c <;> norm_num [fig96_1Table, fig104_1Pay]

end OR.PerfectInformation
