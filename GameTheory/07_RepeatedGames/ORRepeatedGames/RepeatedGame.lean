/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORRepeatedGames.Criteria
import ORPerfectInformation.Extensions
import ORStrategicGames.Examples
import MWGMarketPower.RepeatedGames

/-!
# The infinitely repeated game (O&R §8.1-8.3, pp. 133-139)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 8, §8.1 "The Basic Idea" (pp.
133-134), §8.2 "Infinitely Repeated Games vs. Finitely Repeated Games" (pp. 134-136) and §8.3
"Infinitely Repeated Games: Definitions" (pp. 136-139): the model on which the rest of the
chapter is built. Book period `t = 1, 2, …` is Lean index `t = 0, 1, …`.

## Core API (used by every later module)

* **Histories and strategies** (Def 137.1 and the remark after it, p. 137). A history is a list
  of outcomes in BOOK order (`RHist A := List (Profile A)`, `(h, a)` is `h ++ [a]`); a strategy
  of player `i` is any function `RStrategy A i := RHist A → A i`; `RProfile A` is a profile.
* **Play.** `play s h` is the outcome chosen after `h`; `histFrom s h n` is the history after
  `n` further periods (`histFrom_eq`: `h` followed by the first `n` outcomes of the
  continuation path); `pathFrom s h t` is the outcome in the `t`-th period after `h`;
  `outcome s := pathFrom s []` is the outcome path `(aᵗ)` of `s`; `stream u s h i` is player
  `i`'s payoff stream `(uᵢ(aᵗ))` from `h` on.
* **Equilibrium for any criterion.** For a strict relation `R` on payoff streams (the criteria
  `discPrefers δ`, `lomPrefers`, `overtakes` of `ORRepeatedGames.Criteria`): `IsNE R u s` (no
  player has a strategy whose stream from `∅` he prefers) and `IsSPE R u s` (the same after
  every history). Deviations are `Function.update s i τ` with `τ` an arbitrary strategy.
* **Continuations** (`cont s h`, the strategies `h' ↦ s(h, h')` of the subgame after `h`):
  `pathFrom_cont`, `outcome_cont`, `claim_8_9_d` (the continuation of a subgame perfect
  equilibrium is a subgame perfect equilibrium with outcome the continuation path),
  `isSPE_iff_forall_isNE_cont`.
* **Payoff profiles**: `discValue δ u s` (`(1 − δ) ∑ δᵗ⁻¹ uᵢ(aᵗ)`), `HasLoMValue u s w`.

## Definition 137.1 and the bridges

* `repeatedForm ι A`: the repeated game as project 05's `SimultaneousGameForm` (all finite
  sequences are histories, all players move after every history, `comp i a = a i`).
  `claim_8_3_b`: the terminal histories are exactly the infinite ones, after every history each
  player chooses from all of `Aᵢ`, and strategies of the extensive game are exactly the
  functions `RHist A → A i` (`strategyEquiv`, `ofR`, `toR`).
* `RepeatedGameData`: Def 137.1 (stage game, preferences `≿*ᵢ` on `A^∞`, preference relations,
  weak separability); `toSimultaneousGame`, `definition_137_1`.
* The δ-discounted game `discountedGame` (`def_8_3_t`; a repeated game in the sense of Def
  137.1 for bounded payoffs); `isNE_disc_iff_isNashEquilibrium` and
  `isSPE_disc_iff_isSubgamePerfect`: our `IsNE`/`IsSPE` for discounting are project 05's Nash
  and subgame perfect equilibria of `toSimultaneousGame`.
* MWG Chapters 9 and 12: `toOS` (histories reversed, most recent first), `osPath_toOS`,
  `osValue_toOS` (MWG's `osValue` is the discounted sum along `pathFrom`), and
  `isSPE_disc_iff_isRepeatedSPNE` (our discounted SPE is MWG12's `IsRepeatedSPNE`), through which
  MWG9's one-shot deviation principle and MWG12's folk theorems apply.

## Payoff profiles and examples

* `def_8_3_a` (compact action sets and continuous payoffs give bounded payoffs; finite action
  sets, `def_8_3_a_finite`), `payoffVec`, `IsPayoffProfile`, `IsFeasible` (`def_8_3_v`: rational
  convex combinations), `claim_8_3_x` (`(2, 2)` in the Prisoner's Dilemma is feasible but not a
  payoff profile), `exercise_139_1` (different discount factors give an infeasible payoff
  profile).
* The Prisoner's Dilemma of Figure 134.1 (`pdU`, `figure_134_1`, `claim_8_1_a`) and the game
  `G₂` of Figure 146.1 (`gTwoU`, `figure_146_1`).

## Departures

The book's standing assumption (compact `Aᵢ`, continuous `≿ᵢ`) is replaced by explicit bounds on
the payoff functions where needed (`def_8_3_a` derives them from compactness and continuity of
the `uᵢ`). Def 137.1 asks the extensive game to have nonempty action sets implicitly; the bridge
to project 05 assumes `∀ i, Nonempty (A i)` (with an empty `Aᵢ` every finite history would be
terminal). For the limit of means and overtaking criteria the relations are not preference
relations (`ORRepeatedGames.Criteria`, `claim_8_3_u_lom_not_transitive`), so these games do not
give a `RepeatedGameData`; their equilibria are `IsNE`/`IsSPE` with the strict criteria.
-/

namespace OR.RepeatedGames

open OR.StrategicGames OR.PerfectInformation

variable {ι : Type*} {A : ι → Type*}

/-! ## Histories, strategies and play -/

/-- A finite history of an infinitely repeated game (O&R, Def 137.1, p. 137): the outcomes of
the periods played so far, in book order (`(h, a)` is `h ++ [a]`). -/
abbrev RHist (A : ι → Type*) := List (Profile A)

/-- A strategy of player `i` in an infinitely repeated game (O&R, p. 137): "a function that
assigns an action in `Aᵢ` to every finite sequence of outcomes in `G`". -/
abbrev RStrategy (A : ι → Type*) (i : ι) := RHist A → A i

/-- A strategy profile of the repeated game. -/
abbrev RProfile (A : ι → Type*) := (i : ι) → RStrategy A i

/-- The outcome chosen after the history `h` under the profile `s`. -/
def play (s : RProfile A) (h : RHist A) : Profile A := fun i => s i h

/-- The history after `n` further periods of play under `s`, starting from `h`. -/
def histFrom (s : RProfile A) : RHist A → ℕ → RHist A
  | h, 0 => h
  | h, n + 1 => histFrom s (h ++ [play s h]) n

/-- The outcome of the `t`-th period after the history `h` (Lean index `t = 0` is the period
right after `h`) when the players follow `s`. -/
def pathFrom (s : RProfile A) (h : RHist A) (t : ℕ) : Profile A := play s (histFrom s h t)

/-- The outcome path `(aᵗ)` of the profile `s` (O&R, p. 137): `aᵗ` is Lean `outcome s (t - 1)`. -/
def outcome (s : RProfile A) : ℕ → Profile A := pathFrom s []

/-- Player `i`'s payoff stream `(uᵢ(aᵗ))` from the history `h` on (O&R, p. 137). -/
def stream (u : ι → Profile A → ℝ) (s : RProfile A) (h : RHist A) (i : ι) : ℕ → ℝ :=
  fun t => u i (pathFrom s h t)

theorem histFrom_zero (s : RProfile A) (h : RHist A) : histFrom s h 0 = h := rfl

theorem histFrom_succ (s : RProfile A) (h : RHist A) (n : ℕ) :
    histFrom s h (n + 1) = histFrom s (h ++ [play s h]) n := rfl

theorem pathFrom_zero (s : RProfile A) (h : RHist A) : pathFrom s h 0 = play s h := rfl

theorem pathFrom_succ (s : RProfile A) (h : RHist A) (n : ℕ) :
    pathFrom s h (n + 1) = pathFrom s (h ++ [play s h]) n := rfl

/-- One more period of play appends the outcome of that period. -/
theorem histFrom_succ' (s : RProfile A) (h : RHist A) (n : ℕ) :
    histFrom s h (n + 1) = histFrom s h n ++ [pathFrom s h n] := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [histFrom_succ, ih]
    rfl

/-- The history after `n` periods is `h` followed by the first `n` outcomes of the path. -/
theorem histFrom_eq (s : RProfile A) (h : RHist A) (n : ℕ) :
    histFrom s h n = h ++ seqPrefix (pathFrom s h) n := by
  induction n with
  | zero => simp [histFrom_zero, seqPrefix]
  | succ n ih => rw [histFrom_succ', ih, seqPrefix_succ, List.append_assoc]

theorem length_histFrom (s : RProfile A) (h : RHist A) (n : ℕ) :
    (histFrom s h n).length = h.length + n := by
  rw [histFrom_eq, List.length_append, length_seqPrefix]

/-- Profiles that agree after every history extending `h` give the same path from `h`. -/
theorem pathFrom_congr {s r : RProfile A} {h : RHist A}
    (hsr : ∀ g : RHist A, play s (h ++ g) = play r (h ++ g)) : pathFrom s h = pathFrom r h := by
  have key : ∀ n (g : RHist A), histFrom s (h ++ g) n = histFrom r (h ++ g) n := by
    intro n
    induction n with
    | zero => intro g; rfl
    | succ n ih =>
      intro g
      rw [histFrom_succ, histFrom_succ, hsr g, List.append_assoc, ih]
  funext t
  have e := key t []
  rw [List.append_nil] at e
  unfold pathFrom
  rw [e]
  have := hsr (seqPrefix (pathFrom r h) t)
  rwa [← histFrom_eq] at this

/-! ## Equilibrium for an arbitrary criterion -/

/-- **Definition** (O&R, §8.3, p. 139, with Definition 93.1 of Chapter 6). A Nash equilibrium of
the infinitely repeated game in which the players compare payoff streams by the strict relation
`R` (`discPrefers δ`, `lomPrefers` or `overtakes`): no player `i` has a strategy `τ` such that
the payoff stream of `(s₋ᵢ, τ)` is preferred to that of `s`. -/
def IsNE [DecidableEq ι] (R : (ℕ → ℝ) → (ℕ → ℝ) → Prop) (u : ι → Profile A → ℝ)
    (s : RProfile A) : Prop :=
  ∀ i (τ : RStrategy A i), ¬ R (stream u (Function.update s i τ) [] i) (stream u s [] i)

/-- **Definition** (O&R, §8.3, p. 139, with Definition 97.2 of Chapter 6). A subgame perfect
equilibrium of the infinitely repeated game with criterion `R`: after every history `h`, no
player `i` has a strategy whose payoff stream from `h` on he prefers to that of `s`. -/
def IsSPE [DecidableEq ι] (R : (ℕ → ℝ) → (ℕ → ℝ) → Prop) (u : ι → Profile A → ℝ)
    (s : RProfile A) : Prop :=
  ∀ (h : RHist A) i (τ : RStrategy A i),
    ¬ R (stream u (Function.update s i τ) h i) (stream u s h i)

/-- A subgame perfect equilibrium is a Nash equilibrium. -/
theorem IsSPE.isNE [DecidableEq ι] {R : (ℕ → ℝ) → (ℕ → ℝ) → Prop} {u : ι → Profile A → ℝ}
    {s : RProfile A} (hs : IsSPE R u s) : IsNE R u s :=
  fun i τ => hs [] i τ

/-! ## Continuations (the subgame after a history) -/

/-- The continuation of `s` after the history `h`: the profile `h' ↦ s(h, h')` of the subgame
after `h`, which is again the repeated game (O&R, p. 154). -/
def cont (s : RProfile A) (h : RHist A) : RProfile A := fun i g => s i (h ++ g)

theorem play_cont (s : RProfile A) (h g : RHist A) : play (cont s h) g = play s (h ++ g) := rfl

theorem histFrom_cont (s : RProfile A) (h g : RHist A) (n : ℕ) :
    h ++ histFrom (cont s h) g n = histFrom s (h ++ g) n := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [histFrom_succ, histFrom_succ, ih, play_cont, List.append_assoc]

/-- The path of the continuation from `g` is the path of `s` from `(h, g)`. -/
theorem pathFrom_cont (s : RProfile A) (h g : RHist A) :
    pathFrom (cont s h) g = pathFrom s (h ++ g) := by
  funext n
  unfold pathFrom
  rw [play_cont, histFrom_cont]

/-- **Claim** (O&R, §8.9, p. 154, implicit). The outcome path of the continuation of `s` after
`h` is the path of `s` after `h`. -/
theorem outcome_cont (s : RProfile A) (h : RHist A) : outcome (cont s h) = pathFrom s h := by
  unfold outcome
  rw [pathFrom_cont, List.append_nil]

theorem stream_cont (u : ι → Profile A → ℝ) (s : RProfile A) (h g : RHist A) (i : ι) :
    stream u (cont s h) g i = stream u s (h ++ g) i := by
  unfold stream
  rw [pathFrom_cont]

/-- A deviation in the continuation is the continuation of a deviation. -/
theorem cont_update [DecidableEq ι] (s : RProfile A) (h : RHist A) (i : ι) (τ : RStrategy A i) :
    cont (Function.update s i τ) h = Function.update (cont s h) i (fun g => τ (h ++ g)) := by
  funext j g
  by_cases hj : j = i
  · subst hj
    simp [cont]
  · simp [cont, Function.update_of_ne hj]

/-- **Claim** (O&R, §8.9, p. 154, used in Prop 154.1 and Exercises 146.1, 152.1). The subgame
after any history of the infinitely repeated game is the repeated game itself, so the
continuation `h' ↦ s(h, h')` of a subgame perfect equilibrium `s` after any history `h` is a
subgame perfect equilibrium (for any criterion `R`), and its outcome is the continuation path
of `s` after `h`. -/
theorem claim_8_9_d [DecidableEq ι] {R : (ℕ → ℝ) → (ℕ → ℝ) → Prop} {u : ι → Profile A → ℝ}
    {s : RProfile A} (hs : IsSPE R u s) (h : RHist A) :
    IsSPE R u (cont s h) ∧ outcome (cont s h) = pathFrom s h := by
  refine ⟨fun g i τ' => ?_, outcome_cont s h⟩
  have key := hs (h ++ g) i (fun k => τ' (k.drop h.length))
  have e : Function.update (cont s h) i τ' =
      cont (Function.update s i (fun k => τ' (k.drop h.length))) h := by
    rw [cont_update]
    simp
  rwa [e, stream_cont, stream_cont]

/-- `s` is a subgame perfect equilibrium iff its continuation after every history is a Nash
equilibrium of the repeated game (O&R, Def 97.2: the profile induced in every subgame is a Nash
equilibrium of the subgame). -/
theorem isSPE_iff_forall_isNE_cont [DecidableEq ι] {R : (ℕ → ℝ) → (ℕ → ℝ) → Prop}
    {u : ι → Profile A → ℝ} {s : RProfile A} :
    IsSPE R u s ↔ ∀ h, IsNE R u (cont s h) := by
  refine ⟨fun hs h => (claim_8_9_d hs h).1.isNE, fun hs h i τ => ?_⟩
  have key := hs h i (fun g => τ (h ++ g))
  rwa [← cont_update, stream_cont, stream_cont, List.append_nil] at key

/-! ## Payoff profiles -/

/-- Bounded payoffs give bounded payoff streams. -/
theorem boundedStream_stream {u : ι → Profile A → ℝ} {M : ℝ} (hu : ∀ i a, |u i a| ≤ M)
    (s : RProfile A) (h : RHist A) (i : ι) : BoundedStream (stream u s h i) :=
  ⟨M, fun _ => hu i _⟩

/-- **Definition** (O&R, §8.3, p. 138). The payoff profile of `s` in the δ-discounted repeated
game: `((1 − δ) ∑_{t=1}^∞ δᵗ⁻¹ uᵢ(aᵗ))ᵢ` (printed with upper limit `T`; corrected to `∞`). -/
noncomputable def discValue (δ : ℝ) (u : ι → Profile A → ℝ) (s : RProfile A) (i : ι) : ℝ :=
  discPayoff δ (stream u s [] i)

/-- **Definition** (O&R, §8.3, p. 138). `w` is the payoff profile of `s` in the limit of means
repeated game: `w = lim_T (∑_{t ≤ T} uᵢ(aᵗ)/T)ᵢ` (when the limit exists). -/
def HasLoMValue (u : ι → Profile A → ℝ) (s : RProfile A) (w : ι → ℝ) : Prop :=
  IsLoMPayoffProfile (fun t i => u i (outcome s t)) w

/-- Under discounting with bounded payoffs, `s` is a Nash equilibrium iff no unilateral
deviation raises a player's discounted payoff profile entry. -/
theorem isNE_disc_iff_discValue [DecidableEq ι] {u : ι → Profile A → ℝ} {M δ : ℝ}
    (hu : ∀ i a, |u i a| ≤ M) (h0 : 0 ≤ δ) (h1 : δ < 1) (s : RProfile A) :
    IsNE (discPrefers δ) u s ↔
      ∀ i (τ : RStrategy A i), discValue δ u (Function.update s i τ) i ≤ discValue δ u s i := by
  refine forall_congr' fun i => forall_congr' fun τ => ?_
  rw [discPrefers_iff_discPayoff_lt (boundedStream_stream hu _ _ _)
    (boundedStream_stream hu _ _ _) h0 h1, not_lt]
  rfl


/-! ## The repeated game as an extensive game with simultaneous moves (project 05) -/

/-- The game form of an infinitely repeated game (O&R, Def 137.1, p. 137) as project 05's
extensive game form with perfect information and simultaneous moves: every finite sequence of
outcomes is a history (`H = {∅} ∪ ⋃ₜ Aᵗ`, the infinite histories being `A^∞`), all players move
after every history (`P(h) = N`), and player `i`'s component of an outcome `a` is `aᵢ`. -/
abbrev repeatedForm (ι : Type*) (A : ι → Type*) : SimultaneousGameForm ι (Profile A) A where
  form :=
    { H := Set.univ
      nil_mem := Set.mem_univ _
      mem_of_append_mem := fun _ _ _ => Set.mem_univ _
      player := fun _ => () }
  players _ := Set.univ
  comp i a := a i
  comp_inj _ _ _ _ _ hc := funext fun i => hc i (Set.mem_univ i)
  comp_prod _ _ x _ := ⟨fun i => x i (Set.mem_univ i), Set.mem_univ _, fun _ _ => rfl⟩

/-- Every infinite sequence of outcomes is an (infinite, hence terminal) history. -/
theorem repeatedForm_isInfiniteHistory (x : ℕ → Profile A) :
    (repeatedForm ι A).form.IsInfiniteHistory x :=
  fun _ => Set.mem_univ _

/-- With nonempty action sets every finite history is nonterminal. -/
theorem repeatedForm_isNonterminal [∀ i, Nonempty (A i)] (h : RHist A) :
    (repeatedForm ι A).form.IsNonterminal h :=
  ⟨Set.mem_univ _, Classical.arbitrary _, Set.mem_univ _⟩

/-- After every history each player may choose any of his actions. -/
theorem repeatedForm_mem_actionSetOf [∀ i, Nonempty (A i)] (i : ι) (h : RHist A) (x : A i) :
    x ∈ (repeatedForm ι A).actionSetOf i h := by
  classical
  exact ⟨Function.update (Classical.arbitrary (Profile A)) i x, Set.mem_univ _, by simp⟩

/-- The infinite history `x` as a terminal history of `repeatedForm`. -/
def infTerminal (x : ℕ → Profile A) : (repeatedForm ι A).form.Terminal :=
  ⟨Sum.inr x, repeatedForm_isInfiniteHistory x⟩

/-- The infinite sequence of outcomes of a terminal history (every terminal history is infinite
when action sets are nonempty, `claim_8_3_b`). -/
noncomputable def termSeq [∀ i, Nonempty (A i)] (z : (repeatedForm ι A).form.Terminal) :
    ℕ → Profile A :=
  Sum.elim (fun _ _ => Classical.arbitrary _) id z.1

theorem termSeq_infTerminal [∀ i, Nonempty (A i)] (x : ℕ → Profile A) :
    termSeq (infTerminal x) = x := rfl

/-- A profile of `RStrategy`s as a profile of strategies of `repeatedForm`. -/
def ofR [∀ i, Nonempty (A i)] (s : RProfile A) : Profile (repeatedForm ι A).Strategy :=
  fun i g => ⟨s i g.1, repeatedForm_mem_actionSetOf i g.1 _⟩

/-- A profile of strategies of `repeatedForm` as a profile of `RStrategy`s. -/
def toR [∀ i, Nonempty (A i)] (σ : Profile (repeatedForm ι A).Strategy) : RProfile A :=
  fun i h => (σ i ⟨h, repeatedForm_isNonterminal h, Set.mem_univ i⟩).1

theorem toR_ofR [∀ i, Nonempty (A i)] (s : RProfile A) : toR (ofR s) = s := rfl

theorem ofR_toR [∀ i, Nonempty (A i)] (σ : Profile (repeatedForm ι A).Strategy) :
    ofR (toR σ) = σ := rfl

/-- The strategies of player `i` in the extensive game `repeatedForm` are exactly the functions
from finite sequences of outcomes to `Aᵢ`. -/
def strategyEquiv [∀ i, Nonempty (A i)] (i : ι) :
    (repeatedForm ι A).Strategy i ≃ RStrategy A i where
  toFun σ h := (σ ⟨h, repeatedForm_isNonterminal h, Set.mem_univ i⟩).1
  invFun τ g := ⟨τ g.1, repeatedForm_mem_actionSetOf i g.1 _⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Claim** (O&R, §8.3, p. 137). In the infinitely repeated game (with nonempty action sets)
"a history is terminal if and only if it is infinite. After any nonterminal history every player
`i ∈ N` chooses an action in `Aᵢ`. Thus a strategy of player `i` is a function that assigns an
action in `Aᵢ` to every finite sequence of outcomes in `G`." -/
theorem claim_8_3_b [∀ i, Nonempty (A i)] :
    (∀ z : ActionSeq (Profile A), (repeatedForm ι A).form.IsTerminal z ↔ ∃ x, z = Sum.inr x) ∧
    (∀ (h : RHist A) (i : ι), (repeatedForm ι A).form.IsNonterminal h ∧
      i ∈ (repeatedForm ι A).players h ∧ (repeatedForm ι A).actionSetOf i h = Set.univ) ∧
    ∀ i, Function.Bijective (strategyEquiv (A := A) i) := by
  refine ⟨fun z => ?_, fun h i => ⟨repeatedForm_isNonterminal h, Set.mem_univ i,
    Set.eq_univ_of_forall (repeatedForm_mem_actionSetOf i h)⟩,
    fun i => (strategyEquiv i).bijective⟩
  cases z with
  | inl h =>
    simp only [ExtensiveGameForm.isTerminal_inl, reduceCtorEq, exists_false, iff_false]
    exact fun ht => ht.2 (Classical.arbitrary _) (Set.mem_univ _)
  | inr x => exact ⟨fun _ => ⟨x, rfl⟩, fun _ => repeatedForm_isInfiniteHistory x⟩

/-- The action vector chosen by `ofR s` after `h` is `play s h`. -/
theorem jointAct_ofR [∀ i, Nonempty (A i)] (s : RProfile A) (h : RHist A)
    (hh : (repeatedForm ι A).form.IsNonterminal h) :
    (repeatedForm ι A).jointAct (ofR s) h hh = play s h :=
  ((repeatedForm ι A).eq_jointAct (ofR s) hh (b := play s h) (Set.mem_univ _)
    (fun _ _ => rfl)).symm

/-- Play in project 05's sense follows `histFrom`. -/
theorem playFrom_ofR [∀ i, Nonempty (A i)] (s : RProfile A) (h : RHist A) (n : ℕ) :
    (repeatedForm ι A).form.playFrom ((repeatedForm ι A).jointProfile (ofR s)) h n =
      histFrom s h n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ExtensiveGameForm.playFrom_succ, ih, ExtensiveGameForm.step_of_isNonterminal _ _
      (repeatedForm_isNonterminal _), SimultaneousGameForm.act_jointProfile, jointAct_ofR,
      histFrom_succ']
    rfl

/-- The terminal history reached by `ofR s` from `h` is `h` followed by the path `pathFrom s h`
(O&R's `(h, (aᵗ))`). -/
theorem outcomeFrom_ofR [∀ i, Nonempty (A i)] (s : RProfile A) (h : RHist A) :
    (repeatedForm ι A).outcomeFrom (ofR s) h (Set.mem_univ _) =
      infTerminal (prependSeq h (pathFrom s h)) := by
  refine ((repeatedForm ι A).form.outcomeFrom_eq_iff _ _).2 fun n => ?_
  change IsSeqPrefix _ (Sum.inr _)
  rw [playFrom_ofR, isSeqPrefix_inr, length_histFrom, seqPrefix_prependSeq, histFrom_eq]

theorem prependSeq_nil (x : ℕ → Profile A) : prependSeq [] x = x := by
  funext n
  simp [prependSeq]

/-- The outcome of `ofR s` in project 05's sense is the outcome path of `s`. -/
theorem outcome_ofR [∀ i, Nonempty (A i)] (s : RProfile A) :
    (repeatedForm ι A).outcome (ofR s) = infTerminal (outcome s) := by
  have := outcomeFrom_ofR s []
  rw [prependSeq_nil] at this
  exact this

/-- Profiles of `repeatedForm` that differ from `ofR s` only in player `i`'s strategy are the
profiles `ofR (update s i τ)`. -/
theorem eq_ofR_update [DecidableEq ι] [∀ i, Nonempty (A i)] (s : RProfile A) (i : ι)
    (t : Profile (repeatedForm ι A).Strategy) (ht : others t i = others (ofR s) i) :
    t = ofR (Function.update s i (toR t i)) := by
  have e : toR t = Function.update s i (toR t i) := by
    funext j g
    by_cases hj : j = i
    · subst hj
      simp
    · rw [Function.update_of_ne hj]
      exact congrArg Subtype.val (congrFun (congrFun ht ⟨j, hj⟩)
        ⟨g, repeatedForm_isNonterminal g, Set.mem_univ j⟩)
  rw [← e]
  rfl

theorem others_ofR_update [DecidableEq ι] [∀ i, Nonempty (A i)] (s : RProfile A) (i : ι)
    (τ : RStrategy A i) : others (ofR (Function.update s i τ)) i = others (ofR s) i := by
  funext j g
  simp [others, ofR, Function.update_of_ne j.2]

/-! ## Definition 137.1 -/

/-- **Definition 137.1** (O&R, p. 137). The data of an infinitely repeated game of the strategic
game `G = ⟨N, (Aᵢ), (≿ᵢ)⟩`: the constituent game `stage` and, for each player, a preference
relation `≿*ᵢ` on `A^∞` (`pref i x y` reads `x ≿*ᵢ y`) that extends `≿ᵢ` in the sense of weak
separability: changing the outcome of a single period `t` from `a'` to `a` with `a ≿ᵢ a'` gives
a path that is at least as good. The game form is `repeatedForm` (`toSimultaneousGame`,
`definition_137_1`). -/
structure RepeatedGameData (ι : Type*) (A : ι → Type*) where
  /-- The constituent game `G`. -/
  stage : StrategicGame ι A
  /-- Player `i`'s preference `≿*ᵢ` over infinite sequences of outcomes. -/
  pref : ι → (ℕ → Profile A) → (ℕ → Profile A) → Prop
  /-- Each `≿*ᵢ` is a preference relation. -/
  isPreference : ∀ i, IsPreference (pref i)
  /-- Weak separability: `a ≿ᵢ a'` implies `(…, aᵗ⁻¹, a, aᵗ⁺¹, …) ≿*ᵢ (…, aᵗ⁻¹, a', aᵗ⁺¹, …)`. -/
  weaklySeparable : ∀ i (x : ℕ → Profile A) (t : ℕ) (a a' : Profile A), stage.pref i a a' →
    pref i (Function.update x t a) (Function.update x t a')

/-- The infinitely repeated game as project 05's extensive game with perfect information and
simultaneous moves `⟨N, H, P, (≿*ᵢ)⟩` (the preferences read on the infinite sequence of
outcomes of each terminal history). -/
noncomputable def RepeatedGameData.toSimultaneousGame [∀ i, Nonempty (A i)]
    (G : RepeatedGameData ι A) : SimultaneousGame ι (Profile A) A where
  form := repeatedForm ι A
  pref i z z' := G.pref i (termSeq z) (termSeq z')
  isPreference i := (claim_2_1_b termSeq (G.isPreference i)).1

/-- **Definition 137.1** (O&R, p. 137). An infinitely repeated game of `G` is an extensive game
with perfect information and simultaneous moves `⟨N, H, P, (≿*ᵢ)⟩` in which `H = {∅} ∪ (⋃ₜ Aᵗ) ∪
A^∞`, `P(h) = N` for each nonterminal history `h`, and `≿*ᵢ` is a preference relation on `A^∞`
satisfying weak separability: for `G.toSimultaneousGame` all finite sequences are histories,
all infinite sequences are (terminal) histories, all players move after every nonterminal
history, the preference on terminal histories is `≿*ᵢ`, and it is a weakly separable preference
relation. -/
theorem definition_137_1 [∀ i, Nonempty (A i)] (G : RepeatedGameData ι A) :
    G.toSimultaneousGame.form.form.H = Set.univ ∧
    (∀ x, G.toSimultaneousGame.form.form.IsTerminal (Sum.inr x)) ∧
    (∀ h, G.toSimultaneousGame.form.form.IsNonterminal h →
      G.toSimultaneousGame.form.players h = Set.univ) ∧
    (∀ i x y, G.toSimultaneousGame.pref i (infTerminal x) (infTerminal y) ↔ G.pref i x y) ∧
    (∀ i, IsPreference (G.pref i)) ∧
    ∀ i (x : ℕ → Profile A) (t : ℕ) (a a' : Profile A), G.stage.pref i a a' →
      G.pref i (Function.update x t a) (Function.update x t a') :=
  ⟨rfl, repeatedForm_isInfiniteHistory, fun _ _ => rfl, fun _ _ _ => Iff.rfl, G.isPreference,
    G.weaklySeparable⟩

/-! ## The δ-discounted infinitely repeated game -/

/-- The δ-discounted infinitely repeated game of `⟨N, (Aᵢ), (uᵢ)⟩` (O&R, §8.3, p. 139) with
bounded payoffs and `0 ≤ δ < 1`: constituent game `ofPayoff u`, preferences `≿*ᵢ` derived from
`uᵢ` by the discounting criterion. -/
def discountedGame (δ : ℝ) (u : ι → Profile A → ℝ) {M : ℝ} (hu : ∀ i a, |u i a| ≤ M)
    (h0 : 0 ≤ δ) (h1 : δ < 1) : RepeatedGameData ι A where
  stage := StrategicGame.ofPayoff ⟨u⟩
  pref i := streamRel (u i) (discWeakPref δ)
  isPreference i :=
    ⟨fun _ _ => claim_8_3_u_disc_total δ _ _, fun _ => by simp [streamRel, discWeakPref],
      fun _ _ _ hxy hyz => claim_8_3_u_disc_trans ⟨M, fun _ => hu i _⟩ ⟨M, fun _ => hu i _⟩
        ⟨M, fun _ => hu i _⟩ h0 h1 hxy hyz⟩
  weaklySeparable i x t a a' h :=
    streamRel_weaklySeparable (u i) (claim_8_3_u_disc_separable h0) x t a a' h

/-- The weak discounting relation is the negation of the strict one in the other direction. -/
theorem discWeakPref_iff_not_discPrefers (δ : ℝ) (v w : ℕ → ℝ) :
    discWeakPref δ v w ↔ ¬ discPrefers δ w v := by
  unfold discWeakPref discPrefers
  rw [disc_tsum_swap δ v w, not_lt]
  constructor <;> intro h <;> linarith

/-- **Definition** (O&R, §8.3, p. 139). The δ-discounted infinitely repeated game of
`⟨N, (Aᵢ), (uᵢ)⟩` is an infinitely repeated game in the sense of Def 137.1 (for bounded `uᵢ`):
its constituent game is `⟨N, (Aᵢ), (uᵢ)⟩`, its preferences are `uᵢ` read through the
discounting criterion, and `IsNE (discPrefers δ)` is "no deviation gives a path that is
strictly better according to `≿*ᵢ`". The limit of means and overtaking games are defined the same
way from `lomPrefers`, `overtakes` (`IsNE lomPrefers u`, `IsSPE overtakes u`), but those
criteria are not preference relations (`claim_8_3_u_lom_not_transitive`,
`claim_8_3_u_overtakes_not_transitive`). -/
theorem def_8_3_t [DecidableEq ι] (δ : ℝ) (u : ι → Profile A → ℝ) {M : ℝ}
    (hu : ∀ i a, |u i a| ≤ M) (h0 : 0 ≤ δ) (h1 : δ < 1) :
    (discountedGame δ u hu h0 h1).stage = StrategicGame.ofPayoff ⟨u⟩ ∧
    (∀ i x y, (discountedGame δ u hu h0 h1).pref i x y ↔
      discWeakPref δ (fun t => u i (x t)) (fun t => u i (y t))) ∧
    ∀ s : RProfile A, IsNE (discPrefers δ) u s ↔ ∀ i (τ : RStrategy A i),
      (discountedGame δ u hu h0 h1).pref i (outcome s) (outcome (Function.update s i τ)) := by
  refine ⟨rfl, fun _ _ _ => Iff.rfl, fun s => ?_⟩
  refine forall_congr' fun i => forall_congr' fun τ => ?_
  exact (discWeakPref_iff_not_discPrefers δ _ _).symm

/-- Prefixing two streams with the same finite history multiplies the discounted sum of their
difference by `δ^|h|`, so (for `δ > 0`, bounded payoffs) the comparison is unchanged. -/
theorem discWeakPref_prependSeq {δ : ℝ} {M : ℝ} (h0 : 0 < δ) (h1 : δ < 1) {v : Profile A → ℝ}
    (hv : ∀ a, |v a| ≤ M) (h : RHist A) (x y : ℕ → Profile A) :
    discWeakPref δ (fun t => v (prependSeq h x t)) (fun t => v (prependSeq h y t)) ↔
      discWeakPref δ (fun t => v (x t)) (fun t => v (y t)) := by
  unfold discWeakPref
  set d : ℕ → ℝ := fun t => δ ^ t * (v (prependSeq h x t) - v (prependSeq h y t)) with hd
  have hs : Summable d := by
    have := summable_disc (boundedStream_sub (v := fun t => v (prependSeq h x t))
      (w := fun t => v (prependSeq h y t)) ⟨M, fun _ => hv _⟩ ⟨M, fun _ => hv _⟩) h0.le h1
    exact this
  have hz : ∑ t ∈ Finset.range h.length, d t = 0 :=
    Finset.sum_eq_zero fun t ht => by
      have ht' : t < h.length := Finset.mem_range.1 ht
      simp [hd, prependSeq, ht']
  have key : ∀ t, d (t + h.length) = δ ^ h.length * (δ ^ t * (v (x t) - v (y t))) := by
    intro t
    simp only [hd, prependSeq, pow_add]
    simp only [show ¬ t + h.length < h.length by omega, dite_false, Nat.add_sub_cancel]
    ring
  rw [← hs.sum_add_tsum_nat_add h.length, hz, zero_add]
  simp only [key]
  rw [tsum_mul_left]
  exact ⟨fun hh => nonneg_of_mul_nonneg_right (by linarith) (pow_pos h0 _),
    fun hh => mul_nonneg (pow_pos h0 _).le hh⟩

/-- Our Nash equilibrium of the δ-discounted game (`0 ≤ δ < 1`, bounded payoffs, nonempty
action sets) is a Nash equilibrium of `discountedGame` viewed as project 05's extensive game
with simultaneous moves. -/
theorem isNE_disc_iff_isNashEquilibrium [DecidableEq ι] [∀ i, Nonempty (A i)] {δ : ℝ}
    {u : ι → Profile A → ℝ} {M : ℝ} (hu : ∀ i a, |u i a| ≤ M) (h0 : 0 ≤ δ) (h1 : δ < 1)
    (s : RProfile A) :
    IsNE (discPrefers δ) u s ↔
      (discountedGame δ u hu h0 h1).toSimultaneousGame.IsNashEquilibrium (ofR s) := by
  constructor
  · intro hs i t ht
    rw [eq_ofR_update s i t ht]
    change streamRel (u i) (discWeakPref δ) (termSeq ((repeatedForm ι A).outcome (ofR s)))
      (termSeq ((repeatedForm ι A).outcome (ofR (Function.update s i (toR t i)))))
    rw [outcome_ofR, outcome_ofR, termSeq_infTerminal, termSeq_infTerminal]
    exact (discWeakPref_iff_not_discPrefers δ _ _).2 (hs i (toR t i))
  · intro hs i τ
    have := hs i (ofR (Function.update s i τ)) (others_ofR_update s i τ)
    change streamRel (u i) (discWeakPref δ) (termSeq ((repeatedForm ι A).outcome (ofR s)))
      (termSeq ((repeatedForm ι A).outcome (ofR (Function.update s i τ)))) at this
    rw [outcome_ofR, outcome_ofR, termSeq_infTerminal, termSeq_infTerminal] at this
    exact (discWeakPref_iff_not_discPrefers δ _ _).1 this

/-- Our subgame perfect equilibrium of the δ-discounted game (`0 < δ < 1`, bounded payoffs,
nonempty action sets) is a subgame perfect equilibrium of `discountedGame` viewed as project
05's extensive game with simultaneous moves (O&R, Def 97.2 with simultaneous moves, p. 102). -/
theorem isSPE_disc_iff_isSubgamePerfect [DecidableEq ι] [∀ i, Nonempty (A i)] {δ : ℝ}
    {u : ι → Profile A → ℝ} {M : ℝ} (hu : ∀ i a, |u i a| ≤ M) (h0 : 0 < δ) (h1 : δ < 1)
    (s : RProfile A) :
    IsSPE (discPrefers δ) u s ↔
      (discountedGame δ u hu h0.le h1).toSimultaneousGame.IsSubgamePerfect (ofR s) := by
  constructor
  · intro hs h hh i _ t ht
    rw [eq_ofR_update s i t ht]
    change streamRel (u i) (discWeakPref δ)
      (termSeq ((repeatedForm ι A).outcomeFrom (ofR s) h (Set.mem_univ _)))
      (termSeq ((repeatedForm ι A).outcomeFrom (ofR (Function.update s i (toR t i))) h
        (Set.mem_univ _)))
    rw [outcomeFrom_ofR, outcomeFrom_ofR, termSeq_infTerminal, termSeq_infTerminal]
    unfold streamRel
    rw [discWeakPref_prependSeq h0 h1 (hu i)]
    exact (discWeakPref_iff_not_discPrefers δ _ _).2 (hs h i (toR t i))
  · intro hs h i τ
    have := hs h (repeatedForm_isNonterminal h) i (Set.mem_univ i) (ofR (Function.update s i τ))
      (others_ofR_update s i τ)
    change streamRel (u i) (discWeakPref δ)
      (termSeq ((repeatedForm ι A).outcomeFrom (ofR s) h (Set.mem_univ _)))
      (termSeq ((repeatedForm ι A).outcomeFrom (ofR (Function.update s i τ)) h
        (Set.mem_univ _))) at this
    rw [outcomeFrom_ofR, outcomeFrom_ofR, termSeq_infTerminal, termSeq_infTerminal] at this
    unfold streamRel at this
    rw [discWeakPref_prependSeq h0 h1 (hu i)] at this
    exact (discWeakPref_iff_not_discPrefers δ _ _).1 this

/-! ## Bridge to MWG Chapters 9 and 12 (histories most recent first) -/

/-- MWG's form of a profile (`MWG.DynamicGames.OSProfile`): MWG stores histories most recent
first, so `toOS s` reads the history reversed. -/
def toOS [DecidableEq ι] (s : RProfile A) : MWG.DynamicGames.OSProfile A :=
  fun i h => s i h.reverse

/-- A profile in MWG's form as a profile of `RStrategy`s. -/
def ofOS [DecidableEq ι] (σ : MWG.DynamicGames.OSProfile A) : RProfile A :=
  fun i h => σ i h.reverse

theorem toOS_ofOS [DecidableEq ι] (σ : MWG.DynamicGames.OSProfile A) : toOS (ofOS σ) = σ := by
  funext i h
  simp [toOS, ofOS]

theorem ofOS_toOS [DecidableEq ι] (s : RProfile A) : ofOS (toOS s) = s := by
  funext i h
  simp [toOS, ofOS]

theorem osPlay_toOS [DecidableEq ι] (s : RProfile A) (h : RHist A) :
    MWG.DynamicGames.osPlay (toOS s) h.reverse = play s h := by
  funext i
  simp [MWG.DynamicGames.osPlay, toOS, play]

/-- MWG's play path (histories most recent first) is the reversal of `histFrom`. -/
theorem osPath_toOS [DecidableEq ι] (s : RProfile A) (h : RHist A) (n : ℕ) :
    MWG.DynamicGames.osPath (toOS s) h.reverse n = (histFrom s h n).reverse := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    have e : MWG.DynamicGames.osPlay (toOS s) h.reverse :: h.reverse =
        (h ++ [play s h]).reverse := by
      rw [osPlay_toOS]
      simp
    rw [MWG.DynamicGames.osPath, e, ih]
    rfl

/-- MWG's continuation value `osValue` of the stage payoffs is the (unnormalised) discounted sum
of the payoff stream along `pathFrom`. -/
theorem osValue_toOS [DecidableEq ι] (u : ι → Profile A → ℝ) (δ : ℝ) (s : RProfile A)
    (h : RHist A) (i : ι) :
    MWG.DynamicGames.osValue (MWG.MarketPower.stageU u) δ (toOS s) h.reverse i =
      ∑' n, δ ^ n * stream u s h i n := by
  unfold MWG.DynamicGames.osValue MWG.MarketPower.stageU stream pathFrom
  simp only [osPath_toOS, osPlay_toOS]

/-- A deviation in MWG's form is the MWG form of a deviation. -/
theorem toOS_update [DecidableEq ι] (s : RProfile A) (i : ι)
    (τ : MWG.DynamicGames.OSHist A → A i) :
    Function.update (toOS s) i τ = toOS (Function.update s i (fun h => τ h.reverse)) := by
  funext j h
  by_cases hj : j = i
  · subst hj
    simp [toOS]
  · simp [toOS, Function.update_of_ne hj]

/-- The discounted payoff profile is MWG's normalised value at the empty history. -/
theorem discValue_eq_osValue [DecidableEq ι] (u : ι → Profile A → ℝ) (δ : ℝ) (s : RProfile A)
    (i : ι) :
    discValue δ u s i =
      (1 - δ) * MWG.DynamicGames.osValue (MWG.MarketPower.stageU u) δ (toOS s) [] i := by
  rw [show ([] : MWG.DynamicGames.OSHist A) = ([] : RHist A).reverse from rfl, osValue_toOS]
  rfl

/-- Bridge to MWG Chapter 12: for bounded payoffs and `0 ≤ δ < 1`, `s` is a subgame perfect
equilibrium of the δ-discounted repeated game iff `toOS s` is MWG's `IsRepeatedSPNE` (no
player gains at any history by any change of strategy). Through it MWG9's
`oneShot_deviation_principle_discounted_iff` and MWG12's folk theorems apply to `IsSPE`. -/
theorem isSPE_disc_iff_isRepeatedSPNE [DecidableEq ι] {u : ι → Profile A → ℝ} {δ M : ℝ}
    (hu : ∀ i a, |u i a| ≤ M) (h0 : 0 ≤ δ) (h1 : δ < 1) (s : RProfile A) :
    IsSPE (discPrefers δ) u s ↔ MWG.MarketPower.IsRepeatedSPNE u δ (toOS s) := by
  have hsub : ∀ (r : RProfile A) (h : RHist A) (i : ι),
      discPrefers δ (stream u r h i) (stream u s h i) ↔
        ∑' n, δ ^ n * stream u s h i n < ∑' n, δ ^ n * stream u r h i n := by
    intro r h i
    unfold discPrefers
    rw [disc_tsum_sub (boundedStream_stream hu _ _ _) (boundedStream_stream hu _ _ _) h0 h1,
      sub_pos]
  constructor
  · intro hs i τ h'
    rw [← List.reverse_reverse h', toOS_update, osValue_toOS, osValue_toOS]
    exact not_lt.1 ((hsub _ _ _).not.1 (hs h'.reverse i (fun h => τ h.reverse)))
  · intro hS h i τ
    have := hS i (fun h' => τ h'.reverse) h.reverse
    rw [toOS_update, osValue_toOS, osValue_toOS] at this
    simp only [List.reverse_reverse] at this
    exact (hsub _ _ _).not.2 (not_lt.2 this)

/-! ## The standing assumption and payoff profiles (pp. 136-139) -/

/-- **Definition** (O&R, §8.3, pp. 136-137), the standing assumption "the action set of each
player is compact and the preference relation of each player is continuous", in the form the
chapter uses it: with finitely many players, compact action sets and continuous payoff
functions, all payoffs lie in a bounded set (the premise of the claim on p. 137 that discounted
sums are well defined). -/
theorem def_8_3_a [Finite ι] [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    (u : ι → Profile A → ℝ) (hu : ∀ i, Continuous (u i)) : ∃ M, ∀ i a, |u i a| ≤ M := by
  have hC : ∀ i, ∃ C, ∀ a, |u i a| ≤ C := fun i => by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hu i).continuousOn
    exact ⟨C, fun a => by simpa [Real.norm_eq_abs] using hC a (Set.mem_univ a)⟩
  choose C hC using hC
  obtain ⟨B, hB⟩ := Finite.bddAbove_range C
  exact ⟨B, fun i a => (hC i a).trans (hB (Set.mem_range_self i))⟩

/-- The finite case of the standing assumption (finite action sets, as in the folk theorems):
payoffs are bounded. -/
theorem def_8_3_a_finite [Finite ι] [∀ i, Finite (A i)] (u : ι → Profile A → ℝ) :
    ∃ M, ∀ i a, |u i a| ≤ M := by
  obtain ⟨B, hB⟩ := Finite.bddAbove_range (fun p : ι × Profile A => |u p.1 p.2|)
  exact ⟨B, fun i a => hB (Set.mem_range_self (i, a))⟩

/-- `u(a) = (uᵢ(a))_{i ∈ N}` (O&R, §8.3, p. 139). -/
def payoffVec (u : ι → Profile A → ℝ) (a : Profile A) : ι → ℝ := fun i => u i a

/-- **Definition** (O&R, §8.3, p. 139). `v` is a *payoff profile* of `⟨N, (Aᵢ), (uᵢ)⟩` if
`v = u(a)` for some outcome `a`. -/
def IsPayoffProfile (u : ι → Profile A → ℝ) (v : ι → ℝ) : Prop := ∃ a, v = payoffVec u a

/-- **Definition** (O&R, §8.3, p. 139). `v` is a *feasible payoff profile* of `⟨N, (Aᵢ), (uᵢ)⟩`
if `v = ∑_{a ∈ A} αₐ u(a)` for nonnegative RATIONAL weights `αₐ` summing to `1` (finite `A`). -/
def IsFeasible [Fintype (Profile A)] (u : ι → Profile A → ℝ) (v : ι → ℝ) : Prop :=
  ∃ α : Profile A → ℚ, (∀ a, 0 ≤ α a) ∧ ∑ a, α a = 1 ∧ ∀ i, v i = ∑ a, (α a : ℝ) * u i a

/-- **Definition** (O&R, §8.3, p. 139). Every payoff profile `u(a)` is feasible (weight `1` on
`a`); the converse fails (`claim_8_3_x`). -/
theorem def_8_3_v [Fintype (Profile A)] (u : ι → Profile A → ℝ) {v : ι → ℝ}
    (hv : IsPayoffProfile u v) : IsFeasible u v := by
  classical
  obtain ⟨a, rfl⟩ := hv
  refine ⟨fun b => if b = a then 1 else 0, fun b => by dsimp only; split_ifs <;> norm_num,
    by simp, fun i => ?_⟩
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ a) h)]
  simp [payoffVec]

/-! ## The Prisoner's Dilemma (Figure 134.1) and the game `G₂` (Figure 146.1) -/

/-- The payoffs of the Prisoner's Dilemma of Figure 134.1: project 01's `prisonersDilemma`
(Example 16.2, the same game), action `0` = `C`, `1` = `D`. -/
def pdU : Fin 2 → Profile (fun _ : Fin 2 => Fin 2) → ℝ := prisonersDilemmaPayoff.payoff

/-- **Figure 134.1** (O&R, p. 134). The Prisoner's Dilemma: `(C, C) ↦ (3, 3)`, `(C, D) ↦ (0, 4)`,
`(D, C) ↦ (4, 0)`, `(D, D) ↦ (1, 1)`; it is project 01's `prisonersDilemma`. -/
theorem figure_134_1 :
    (pdU 0 (prof2 0 0) = 3 ∧ pdU 1 (prof2 0 0) = 3) ∧
    (pdU 0 (prof2 0 1) = 0 ∧ pdU 1 (prof2 0 1) = 4) ∧
    (pdU 0 (prof2 1 0) = 4 ∧ pdU 1 (prof2 1 0) = 0) ∧
    (pdU 0 (prof2 1 1) = 1 ∧ pdU 1 (prof2 1 1) = 1) ∧
    prisonersDilemma = StrategicGame.ofPayoff ⟨pdU⟩ := by
  refine ⟨?_, ?_, ?_, ?_, rfl⟩ <;>
    simp [pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁, prisonersDilemmaU₂]

open Kreps.ChoicePreferenceUtility in
/-- **Claim** (O&R, §8.1, p. 133). The Prisoner's Dilemma "has a unique Nash equilibrium, in
which each player chooses `D`; further, for each player the action `D` strictly dominates the
action `C`", and "both players are better off if they cooperate and choose `C`" (project 01's
`example_16_2`, `example_16_2_dominance`, `claim_2_3_c`). -/
theorem claim_8_1_a :
    {a | prisonersDilemma.IsNashEquilibrium a} = {prof2 PD.confess PD.confess} ∧
    ((∀ y, Strict (prisonersDilemma.pref 0) (prof2 PD.confess y) (prof2 PD.dontConfess y)) ∧
      ∀ x, Strict (prisonersDilemma.pref 1) (prof2 x PD.confess) (prof2 x PD.dontConfess)) ∧
    ∀ i, Strict (prisonersDilemma.pref i) (prof2 PD.dontConfess PD.dontConfess)
      (prof2 PD.confess PD.confess) :=
  ⟨example_16_2, example_16_2_dominance, claim_2_3_c⟩

/-- The payoffs of the game `G₂` of Figure 146.1 (action `0` = `A`, `1` = `D`). -/
def gTwoU : Fin 2 → Profile (fun _ : Fin 2 => Fin 2) → ℝ :=
  (payoffTable ![![2, 1], ![0, 0]] ![![3, 5], ![1, 1]]).payoff

/-- **Figure 146.1** (O&R, p. 146). The game `G₂`: `(A, A) ↦ (2, 3)`, `(A, D) ↦ (1, 5)`,
`(D, A) ↦ (0, 1)`, `(D, D) ↦ (0, 1)`. -/
theorem figure_146_1 :
    (gTwoU 0 (prof2 0 0) = 2 ∧ gTwoU 1 (prof2 0 0) = 3) ∧
    (gTwoU 0 (prof2 0 1) = 1 ∧ gTwoU 1 (prof2 0 1) = 5) ∧
    (gTwoU 0 (prof2 1 0) = 0 ∧ gTwoU 1 (prof2 1 0) = 1) ∧
    (gTwoU 0 (prof2 1 1) = 0 ∧ gTwoU 1 (prof2 1 1) = 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [gTwoU]

/-- **Claim** (O&R, §8.3, p. 139). "A feasible payoff profile of `⟨N, (Aᵢ), (uᵢ)⟩` is not
necessarily a payoff profile": in the Prisoner's Dilemma `(2, 2) = ½ u(C, C) + ½ u(D, D)` is
feasible, but no outcome has payoff profile `(2, 2)`. -/
theorem claim_8_3_x : IsFeasible pdU (fun _ => 2) ∧ ¬ IsPayoffProfile pdU (fun _ => 2) := by
  have hne : (prof2 0 0 : Profile (fun _ : Fin 2 => Fin 2)) ≠ prof2 1 1 := by
    simp [prof2_inj]
  refine ⟨⟨fun a => (if a = prof2 0 0 then 1 / 2 else 0) + (if a = prof2 1 1 then 1 / 2 else 0),
    fun a => by dsimp only; split_ifs <;> norm_num, ?_, fun i => ?_⟩, ?_⟩
  · rw [Fintype.sum_eq_add (prof2 0 0) (prof2 1 1) hne (fun x hx => by simp [hx.1, hx.2])]
    simp [hne, hne.symm]
    norm_num
  · rw [Fintype.sum_eq_add (prof2 0 0) (prof2 1 1) hne (fun x hx => by simp [hx.1, hx.2])]
    fin_cases i <;> simp [hne, hne.symm, pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁,
      prisonersDilemmaU₂] <;> norm_num
  · rintro ⟨a, ha⟩
    obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, a = prof2 x y := ⟨a 0, a 1, eq_prof2 a⟩
    have h0 := congrFun ha 0
    have h1 := congrFun ha 1
    fin_cases x <;> fin_cases y <;>
      simp [payoffVec, pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁,
        prisonersDilemmaU₂] at h0 h1

/-! ## Exercise 139.1: different discount factors -/

/-- The constituent game of Exercise 139.1: player 1 chooses between the outcomes `a`
(`true`, payoffs `(1, 0)`) and `b` (`false`, payoffs `(0, 1)`); player 2's action is
irrelevant. -/
def exr139U : Fin 2 → Profile (fun _ : Fin 2 => Bool) → ℝ :=
  fun i a => if a 0 = true then (if i = 0 then 1 else 0) else (if i = 0 then 0 else 1)

/-- Play `a` in the first `T` periods and `b` afterwards. -/
def exr139Profile (T : ℕ) : RProfile (fun _ : Fin 2 => Bool) := fun _ h => decide (h.length < T)

theorem outcome_exr139Profile (T t : ℕ) :
    outcome (exr139Profile T) t = fun _ => decide (t < T) := by
  funext j
  simp [outcome, pathFrom, play, exr139Profile, length_histFrom]

/-- Every feasible payoff profile of the game of Exercise 139.1 lies on the line
`x₁ + x₂ = 1`. -/
theorem exr139_feasible_sum {v : Fin 2 → ℝ} (hv : IsFeasible exr139U v) : v 0 + v 1 = 1 := by
  obtain ⟨α, -, hsum, hα⟩ := hv
  rw [hα 0, hα 1, ← Finset.sum_add_distrib]
  have e : ∀ a, (α a : ℝ) * exr139U 0 a + (α a : ℝ) * exr139U 1 a = (α a : ℝ) := by
    intro a
    simp only [exr139U]
    split_ifs <;> simp_all
  simp only [e]
  exact_mod_cast hsum

/-- **Exercise 139.1** (O&R, p. 139). With player-specific discount factors the payoff profile
`((1 − δᵢ) ∑ δᵢᵗ⁻¹ uᵢ(aᵗ))ᵢ` of a repeated game need not be a feasible payoff profile of the
constituent game: if `0 < δ₁ < δ₂ < 1` and `T ≥ 1`, the path that plays `a` (`u(a) = (1, 0)`)
for `T` periods and then `b` (`u(b) = (0, 1)`) forever has payoff profile `(1 − δ₁ᵀ, δ₂ᵀ)`,
whose sum exceeds `1`, while every feasible payoff profile has sum `1`. (With a common
discount factor the payoff profile `(1 − δᵀ, δᵀ)` lies on the line of feasible profiles, but it
is a feasible profile in the book's sense only if `δᵀ` is rational, the weights being rational.) -/
theorem exercise_139_1 {δ : Fin 2 → ℝ} (h0 : ∀ i, 0 < δ i) (h1 : ∀ i, δ i < 1)
    (h01 : δ 0 < δ 1) {T : ℕ} (hT : 1 ≤ T) :
    (discPayoff (δ 0) (stream exr139U (exr139Profile T) [] 0) = 1 - δ 0 ^ T ∧
      discPayoff (δ 1) (stream exr139U (exr139Profile T) [] 1) = δ 1 ^ T) ∧
    ¬ IsFeasible exr139U (fun i => discPayoff (δ i) (stream exr139U (exr139Profile T) [] i)) := by
  have hs0 : stream exr139U (exr139Profile T) [] 0 = fun t => 1 - exLate T t := by
    funext t
    change exr139U 0 (outcome (exr139Profile T) t) = _
    rw [outcome_exr139Profile]
    by_cases ht : t < T <;> simp [exr139U, exLate, ht]
  have hs1 : stream exr139U (exr139Profile T) [] 1 = exLate T := by
    funext t
    change exr139U 1 (outcome (exr139Profile T) t) = _
    rw [outcome_exr139Profile]
    by_cases ht : t < T <;> simp [exr139U, exLate, ht]
  have p0 : discPayoff (δ 0) (stream exr139U (exr139Profile T) [] 0) = 1 - δ 0 ^ T := by
    have hne : 1 - δ 0 ≠ 0 := (sub_pos.2 (h1 0)).ne'
    have := disc_tsum_sub (v := fun _ => (1 : ℝ)) (w := exLate T) (boundedStream_const 1)
      (boundedStream_exLate T) (h0 0).le (h1 0)
    rw [hs0, discPayoff, this, tsum_exLate (h0 0).le (h1 0)]
    simp only [mul_one]
    rw [tsum_geometric_of_lt_one (h0 0).le (h1 0)]
    field_simp
  have p1 : discPayoff (δ 1) (stream exr139U (exr139Profile T) [] 1) = δ 1 ^ T := by
    have hne : 1 - δ 1 ≠ 0 := (sub_pos.2 (h1 1)).ne'
    rw [hs1, discPayoff, tsum_exLate (h0 1).le (h1 1)]
    field_simp
  refine ⟨⟨p0, p1⟩, fun hf => ?_⟩
  have hsum := exr139_feasible_sum hf
  simp only [p0, p1] at hsum
  have : δ 0 ^ T < δ 1 ^ T := pow_lt_pow_left₀ h01 (h0 0).le (by omega)
  linarith

end OR.RepeatedGames
