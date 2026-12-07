/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORRepeatedGames.RepeatedGame
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Strategies as machines (O&R §8.4, pp. 140-143)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 8, §8.4 "Strategies as Machines"
(pp. 140-143). Book period `t = 1, 2, …` is Lean index `t = 0, 1, …`.

## Machines (reused by Chapter 9)

* `Machine Q I O`: a Moore machine with state set `Q`, input alphabet `I` and output alphabet
  `O` (`init`, `out`, `trans`). O&R's machine for player `i` of a repeated game (p. 140,
  `def_8_4_a`) is `RMachine A i Q := Machine Q (Profile A) (A i)`: the input is the whole action
  profile of the period. Chapter 9's machines, whose transitions read only the opponent's action,
  are `Machine Q (A j) (A i)`; `Machine.comap` (input preprocessing) turns them into Chapter 8
  machines: `opponentMachine j M`, with `opponentMachine_act` (actions, states, number of states)
  and `opponentMachine_executes`; `claim_8_4_d` shows the embedding is not onto.
* `Machine.state M h` (the state after the input history `h`, a left fold of `trans`),
  `Machine.act M h` (the action after `h`), `Machine.Executes M s` (`M` carries out the strategy
  `s`: `M.act h = s h` for every history), `Machine.numStates` (`Nat.card Q`),
  `Machine.startAt` (the same machine started in another state; `Machine.act_append`: the
  continuation of `M.act` after `h` is executed by `M` started in `M.state h`), `Machine.ofFun`
  (the history-recording machine, `claim_8_4_i`).
* Joint operation of a machine profile `M : (i : ι) → RMachine A i (Q i)` (`def_8_4_b`):
  `jointStep` (the state profile of the next period is a function of the current one: the profile
  is "Markovian"), `runState M t`, `runPath M t`, and `runPath_eq_outcome`: the outcome path of
  the machine profile is the outcome of the profile of executed strategies `execProfile M`.

## Results

* `def_8_4_a`, `def_8_4_b`; verbal `claim_8_4_c` (state names have no significance).
* `claim_8_4_d`: the grim strategy is executed by no machine whose transition reads only the
  opponent's action (the reason O&R's transitions read the whole profile).
* Example 141.1 (`grimMachine`, `example_141_1`; `claim_8_4_e`: no one-state machine executes the
  grim strategy, so two states is the minimum).
* Example 141.2 (`mOne`, `example_141_2`: every machine executing the strategy of `M₁` has at
  least four states, and `M₁` has four).
* Example 141.3 (`mTwo`, `pdMachines`, `figure_142_2`: the states, outcomes and payoffs of the
  first six periods; `claim_8_4_f`: from period 6 on the play cycles with period 5).
* `claim_8_4_g`: with finitely many players and finitely many states the state profiles and the
  outcomes are eventually periodic (`iterate_eventually_periodic`); `claim_8_4_h`: the cycle
  need not contain period 1.
* `claim_8_4_i`: every strategy is executed by some machine (states = histories).
* Exercise 143.1 (`exercise_143_1`: the "perfect square" strategy is executed by no machine with
  finitely many states), with the hypotheses that player `i` has two distinct actions and every
  action set is nonempty; `exercise_143_1_printed_false` and
  `exercise_143_1_printed_false_empty`: without two distinct actions, or with an empty action
  set, the claim fails (every strategy is then executed by a one-state machine).
-/

namespace OR.RepeatedGames

open OR.StrategicGames OR.PerfectInformation

/-! ## Generic machines -/

/-- A (Moore) machine with state set `Q`, input alphabet `I` and output alphabet `O`: an initial
state, an output function and a transition function. O&R's machine for player `i` (p. 140) has
`I = A` (action profiles) and `O = Aᵢ` (`RMachine`); the machines of Chapter 9 read only the
opponent's action (`I = Aⱼ`). -/
structure Machine (Q I O : Type*) where
  /-- The initial state `qᵢ⁰`. -/
  init : Q
  /-- The output function `fᵢ : Qᵢ → Aᵢ`. -/
  out : Q → O
  /-- The transition function `τᵢ : Qᵢ × A → Qᵢ` (curried). -/
  trans : Q → I → Q

namespace Machine

variable {Q I O I' : Type*}

/-- The state of `M` after reading the inputs `h` (in order) from the initial state. -/
def state (M : Machine Q I O) (h : List I) : Q := h.foldl M.trans M.init

/-- The output of `M` after the input history `h`: the strategy executed by `M` (O&R, p. 140). -/
def act (M : Machine Q I O) (h : List I) : O := M.out (M.state h)

/-- `M` executes (carries out) the strategy `s`: after every history it plays `s h`. -/
def Executes (M : Machine Q I O) (s : List I → O) : Prop := ∀ h, M.act h = s h

/-- The number of states of `M` (`Nat.card Q`; `0` if `Q` is infinite). -/
noncomputable def numStates (_M : Machine Q I O) : ℕ := Nat.card Q

/-- `M` with its inputs preprocessed by `f` (for instance an action profile read through the
opponent's action, which embeds Chapter 9 machines into Chapter 8 machines). -/
def comap (f : I' → I) (M : Machine Q I O) : Machine Q I' O :=
  ⟨M.init, M.out, fun q x => M.trans q (f x)⟩

/-- `M` started in the state `q` instead of its initial state. -/
def startAt (M : Machine Q I O) (q : Q) : Machine Q I O := ⟨q, M.out, M.trans⟩

/-- The history-recording machine of a strategy `s`: its state is the history so far. -/
def ofFun (s : List I → O) : Machine (List I) I O := ⟨[], s, fun h x => h ++ [x]⟩

theorem state_nil (M : Machine Q I O) : M.state [] = M.init := rfl

theorem state_append (M : Machine Q I O) (h g : List I) :
    M.state (h ++ g) = (M.startAt (M.state h)).state g := by
  simp [state, startAt, List.foldl_append]

theorem state_append_singleton (M : Machine Q I O) (h : List I) (x : I) :
    M.state (h ++ [x]) = M.trans (M.state h) x := by
  simp [state, List.foldl_append]

/-- The continuation of the strategy executed by `M` after `h` is executed by `M` started in the
state reached after `h`. -/
theorem act_append (M : Machine Q I O) (h g : List I) :
    M.act (h ++ g) = (M.startAt (M.state h)).act g := by
  simp only [act, state_append]
  rfl

theorem executes_act (M : Machine Q I O) : M.Executes M.act := fun _ => rfl

/-- A machine executes exactly one strategy, namely `M.act`. -/
theorem executes_iff (M : Machine Q I O) (s : List I → O) : M.Executes s ↔ M.act = s :=
  ⟨fun h => funext h, fun h g => congrFun h g⟩

theorem state_comap (f : I' → I) (M : Machine Q I O) (h : List I') :
    (M.comap f).state h = M.state (h.map f) := by
  simp only [state, comap, List.foldl_map]

theorem act_comap (f : I' → I) (M : Machine Q I O) (h : List I') :
    (M.comap f).act h = M.act (h.map f) := by
  simp only [act, state_comap]
  rfl

/-- If `M` executes `s`, then `M` with inputs preprocessed by `f` executes `h ↦ s (f h)`. -/
theorem executes_comap {f : I' → I} {M : Machine Q I O} {s : List I → O} (hM : M.Executes s) :
    (M.comap f).Executes (fun h => s (h.map f)) := fun h => by
  rw [act_comap, hM]

theorem state_ofFun (s : List I → O) (h : List I) : (ofFun s).state h = h := by
  have key : ∀ g : List I, List.foldl (fun h x => h ++ [x]) g h = g ++ h := by
    induction h with
    | nil => simp
    | cons x h ih => intro g; simp [ih]
  simpa [state, ofFun] using key []

theorem executes_ofFun (s : List I → O) : (ofFun s).Executes s := fun h => by
  simp only [act, state_ofFun]
  rfl

end Machine

/-! ## Machines of a repeated game -/

variable {ι : Type*} {A : ι → Type*}

/-- O&R's machine for player `i` in a repeated game (p. 140): states `Q`, input the action profile
of the period, output an action of player `i`. -/
abbrev RMachine (A : ι → Type*) (i : ι) (Q : Type*) := Machine Q (Profile A) (A i)

/-- A Chapter 9 machine of player `i` (transitions read only the action of player `j`, O&R
p. 164) as a Chapter 8 machine: the input profile is read through `a ↦ aⱼ`. -/
def opponentMachine {i : ι} (j : ι) {Q : Type*} (M : Machine Q (A j) (A i)) : RMachine A i Q :=
  M.comap (fun a => a j)

/-- The embedding of Chapter 9 machines: after a history `h` of profiles, the Chapter 8 machine
plays what the Chapter 9 machine plays after the record `h.map (· j)` of `j`'s actions; it has
the same states (so `claim_8_4_g` and every result on `RMachine`s apply to it). -/
theorem opponentMachine_act {i : ι} (j : ι) {Q : Type*} (M : Machine Q (A j) (A i))
    (h : RHist A) : (opponentMachine j M).act h = M.act (h.map (fun a => a j)) ∧
      (opponentMachine j M).state h = M.state (h.map (fun a => a j)) ∧
      (opponentMachine j M).numStates = M.numStates :=
  ⟨Machine.act_comap _ M h, Machine.state_comap _ M h, rfl⟩

/-- If the Chapter 9 machine `M` executes `s` (a function of `j`'s past actions), the embedded
machine executes the repeated-game strategy `h ↦ s (h.map (· j))`. -/
theorem opponentMachine_executes {i : ι} (j : ι) {Q : Type*} {M : Machine Q (A j) (A i)}
    {s : List (A j) → A i} (hM : M.Executes s) :
    (opponentMachine j M).Executes (fun h => s (h.map (fun a => a j))) :=
  Machine.executes_comap hM

/-- **Definition** (O&R, §8.4, p. 140). A machine for player `i` is a tuple
`⟨Qᵢ, qᵢ⁰, fᵢ, τᵢ⟩` with `qᵢ⁰ ∈ Qᵢ`, `fᵢ : Qᵢ → Aᵢ` and `τᵢ : Qᵢ × A → Qᵢ` (curried); every
such tuple is exactly one `RMachine`, whose executed strategy `M.act` is a strategy of the
repeated game. -/
theorem def_8_4_a {i : ι} {Q : Type*} (q0 : Q) (f : Q → A i) (τ : Q → Profile A → Q) :
    ∃! M : RMachine A i Q, M.init = q0 ∧ M.out = f ∧ M.trans = τ := by
  refine ⟨⟨q0, f, τ⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨q', f', τ'⟩ ⟨h1, h2, h3⟩
  simp only at h1 h2 h3
  rw [h1, h2, h3]

/-- **Claim** (O&R, §8.4, p. 140). Verbal: "the names of the states do not of course have any
significance". Precise kernel: relabelling the states by a bijection does not change the
executed strategy. -/
theorem claim_8_4_c {i : ι} {Q Q' : Type*} (M : RMachine A i Q) (e : Q ≃ Q') :
    (⟨e M.init, fun q => M.out (e.symm q), fun q a => e (M.trans (e.symm q) a)⟩ :
      RMachine A i Q').act = M.act := by
  funext h
  have key : ∀ g : RHist A, ∀ q,
      List.foldl (fun q a => e (M.trans (e.symm q) a)) (e q) g = e (List.foldl M.trans q g) := by
    intro g
    induction g with
    | nil => intro q; rfl
    | cons x g ih => intro q; simp [ih]
  simp only [Machine.act, Machine.state, key, Equiv.symm_apply_apply]

/-- The initial state profile of a machine profile. -/
def jointInit {Q : ι → Type*} (M : (i : ι) → RMachine A i (Q i)) : (i : ι) → Q i :=
  fun i => (M i).init

/-- The outcome chosen when the machines are in the state profile `q`. -/
def jointOut {Q : ι → Type*} (M : (i : ι) → RMachine A i (Q i)) (q : (i : ι) → Q i) :
    Profile A := fun i => (M i).out (q i)

/-- The state profile of the next period: a function of the current state profile only (the
machine profile is "Markovian", O&R, p. 143). -/
def jointStep {Q : ι → Type*} (M : (i : ι) → RMachine A i (Q i)) (q : (i : ι) → Q i) :
    (i : ι) → Q i := fun i => (M i).trans (q i) (jointOut M q)

/-- The state profile in (Lean) period `t` when the players use the machines `M`. -/
def runState {Q : ι → Type*} (M : (i : ι) → RMachine A i (Q i)) (t : ℕ) : (i : ι) → Q i :=
  (jointStep M)^[t] (jointInit M)

/-- The outcome in (Lean) period `t` when the players use the machines `M`. -/
def runPath {Q : ι → Type*} (M : (i : ι) → RMachine A i (Q i)) (t : ℕ) : Profile A :=
  jointOut M (runState M t)

/-- The strategy profile executed by the machine profile `M`. -/
def execProfile {Q : ι → Type*} (M : (i : ι) → RMachine A i (Q i)) : RProfile A :=
  fun i => (M i).act

theorem runState_zero {Q : ι → Type*} (M : (i : ι) → RMachine A i (Q i)) :
    runState M 0 = jointInit M := rfl

theorem runState_succ {Q : ι → Type*} (M : (i : ι) → RMachine A i (Q i)) (t : ℕ) :
    runState M (t + 1) = jointStep M (runState M t) := by
  rw [runState, runState, Function.iterate_succ_apply']

/-- The state of each machine in period `t` is its state after the history of the first `t`
periods of play of the executed strategies. -/
theorem runState_eq {Q : ι → Type*} (M : (i : ι) → RMachine A i (Q i)) (t : ℕ) :
    runState M t = fun i => (M i).state (histFrom (execProfile M) [] t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [runState_succ, ih, histFrom_succ']
    funext i
    rw [Machine.state_append_singleton]
    rfl

/-- **Definition** (O&R, §8.4, p. 140). The operation of a machine profile: in the first period
each machine is in its initial state; in state `qᵢ` it plays `fᵢ(qᵢ)`; after the outcome `a` its
state becomes `τᵢ(qᵢ, a)`. Equivalently each machine plays, after the history `h`, the action
`fᵢ(τᵢ*(qᵢ⁰, h))` (`Machine.act`), and the outcome path of the machine profile is the outcome
of the profile of executed strategies. -/
theorem def_8_4_b {Q : ι → Type*} (M : (i : ι) → RMachine A i (Q i)) :
    runState M 0 = jointInit M ∧
    (∀ t, runPath M t = fun i => (M i).out (runState M t i)) ∧
    (∀ t i, runState M (t + 1) i = (M i).trans (runState M t i) (runPath M t)) ∧
    (∀ i h, (M i).act h = (M i).out ((M i).state h)) ∧
    runPath M = outcome (execProfile M) := by
  refine ⟨rfl, fun _ => rfl, fun t i => by rw [runState_succ]; rfl, fun _ _ => rfl, ?_⟩
  funext t
  rw [runPath, runState_eq]
  rfl

/-- The outcome path of a machine profile is the outcome of the executed strategy profile. -/
theorem runPath_eq_outcome {Q : ι → Type*} (M : (i : ι) → RMachine A i (Q i)) :
    runPath M = outcome (execProfile M) := (def_8_4_b M).2.2.2.2

/-- The outcome path of a profile of machines executing the strategies `s` is the outcome of `s`.
-/
theorem runPath_eq_outcome_of_executes {Q : ι → Type*} (M : (i : ι) → RMachine A i (Q i))
    {s : RProfile A} (hs : ∀ i, (M i).Executes (s i)) : runPath M = outcome s := by
  rw [runPath_eq_outcome]
  congr 1
  funext i h
  exact hs i h

/-! ## Every strategy is executed by a machine; eventual periodicity -/

/-- **Claim** (O&R, §8.4, p. 140: "The set `Qᵢ` is unrestricted"). Every strategy of the repeated
game is executed by some machine: take the finite histories as states, the empty history as
initial state, `τᵢ(h, a) = (h, a)` and `fᵢ = sᵢ`. (Contrast `exercise_143_1`: finitely many states
do not suffice.) -/
theorem claim_8_4_i {i : ι} (s : RStrategy A i) :
    ∃ M : RMachine A i (RHist A), M.Executes s :=
  ⟨Machine.ofFun s, Machine.executes_ofFun s⟩

/-- The iterates of a self-map of a finite set are eventually periodic (pigeonhole). -/
theorem iterate_eventually_periodic {α : Type*} [Finite α] (f : α → α) (x : α) :
    ∃ t₀ p, 0 < p ∧ ∀ t, t₀ ≤ t → f^[t + p] x = f^[t] x := by
  obtain ⟨m, n, hmn, he⟩ := Finite.exists_ne_map_eq_of_infinite (α := ℕ) (fun n => f^[n] x)
  have key : ∀ m n, m < n → f^[m] x = f^[n] x →
      ∃ t₀ p, 0 < p ∧ ∀ t, t₀ ≤ t → f^[t + p] x = f^[t] x := by
    intro m n hlt he
    refine ⟨m, n - m, by omega, fun t ht => ?_⟩
    have h1 : t + (n - m) = (t - m) + n := by omega
    have h2 : t = (t - m) + m := by omega
    rw [h1, Function.iterate_add_apply, ← he, ← Function.iterate_add_apply, ← h2]
  rcases lt_or_gt_of_ne hmn with h | h
  · exact key m n h he
  · exact key n m h he.symm

/-- **Claim** (O&R, §8.4, pp. 142-143). "Whenever each player uses a machine with finitely many
states a cycle is eventually reached, though not necessarily in period 1", because each machine
reads only the outcome of the previous period (`jointStep`): with finitely many players and
finitely many states the sequences of state profiles and of outcomes are eventually periodic. -/
theorem claim_8_4_g [Finite ι] {Q : ι → Type*} [∀ i, Finite (Q i)]
    (M : (i : ι) → RMachine A i (Q i)) :
    ∃ t₀ p, 0 < p ∧ ∀ t, t₀ ≤ t →
      runState M (t + p) = runState M t ∧ runPath M (t + p) = runPath M t := by
  obtain ⟨t₀, p, hp, h⟩ := iterate_eventually_periodic (jointStep M) (jointInit M)
  exact ⟨t₀, p, hp, fun t ht => ⟨h t ht, by rw [runPath, runPath]; exact congrArg _ (h t ht)⟩⟩

/-- Along the history in which the same input `x` arrives every period, the actions of a finite
machine are eventually periodic. -/
theorem Machine.act_replicate_eventually_periodic {Q I O : Type*} [Finite Q] (M : Machine Q I O)
    (x : I) : ∃ t₀ p, 0 < p ∧ ∀ t, t₀ ≤ t →
      M.act (List.replicate (t + p) x) = M.act (List.replicate t x) := by
  have hs : ∀ t, M.state (List.replicate t x) = (fun q => M.trans q x)^[t] M.init := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [List.replicate_succ', Machine.state_append_singleton, ih,
        Function.iterate_succ_apply']
  obtain ⟨t₀, p, hp, h⟩ := iterate_eventually_periodic (fun q => M.trans q x) M.init
  exact ⟨t₀, p, hp, fun t ht => by simp only [Machine.act, hs, h t ht]⟩

/-! ## Exercise 143.1 -/

/-- The strategy of `exercise_143_1`: play `c` after histories whose length is a perfect square
and `d` otherwise. -/
def squareStrategy {i : ι} (c d : A i) : RStrategy A i := fun h =>
  if Nat.sqrt h.length * Nat.sqrt h.length = h.length then c else d

/-- The indicator of the perfect squares is not eventually periodic. -/
theorem not_eventually_periodic_squares (t₀ p : ℕ) (hp : 0 < p) :
    ∃ t, t₀ ≤ t ∧ (∃ m, m * m = t) ∧ ¬ ∃ m, m * m = t + p := by
  refine ⟨(t₀ + p) * (t₀ + p), by nlinarith, ⟨t₀ + p, rfl⟩, ?_⟩
  rintro ⟨m, hm⟩
  have h1 : t₀ + p < m := by
    by_contra hc'
    have hc : m ≤ t₀ + p := Nat.le_of_not_lt hc'
    nlinarith [Nat.mul_le_mul hc hc]
  have h2 : (t₀ + p + 1) * (t₀ + p + 1) ≤ m * m := Nat.mul_le_mul h1 h1
  nlinarith

/-- **Exercise 143.1** (O&R, p. 143). Not every strategy of an infinitely repeated game can be
executed by a machine with finitely many states: if player `i` has two distinct actions `c ≠ d`
(and every action set is nonempty), the strategy "play `c` iff the number of periods played so
far is a perfect square" (`squareStrategy`) is executed by no machine with a finite set of states.
Along the history in which a fixed profile is played every period, the actions of a finite
machine are eventually periodic, and the perfect squares are not. -/
theorem exercise_143_1 [∀ j, Nonempty (A j)] {i : ι} {c d : A i} (hcd : c ≠ d) (Q : Type*)
    [Finite Q] (M : RMachine A i Q) : ¬ M.Executes (squareStrategy c d) := by
  intro hM
  let x : Profile A := fun j => Classical.arbitrary (A j)
  obtain ⟨t₀, p, hp, hper⟩ := M.act_replicate_eventually_periodic x
  obtain ⟨t, ht, ⟨m, hm⟩, hn⟩ := not_eventually_periodic_squares t₀ p hp
  have e := hper t ht
  rw [hM, hM] at e
  have h1 : ¬ Nat.sqrt (t + p) * Nat.sqrt (t + p) = t + p := by
    rwa [← Nat.exists_mul_self]
  have h2 : Nat.sqrt t * Nat.sqrt t = t := by
    rw [← Nat.exists_mul_self]
    exact ⟨m, hm⟩
  simp only [squareStrategy, List.length_replicate, h1, h2, ↓reduceIte] at e
  exact hcd e.symm

/-- **Exercise 143.1, as printed** (O&R, p. 143): the claim needs some player with two distinct
actions. If every action set has at most one element, every strategy is executed by a machine
with a single state. -/
theorem exercise_143_1_printed_false [∀ j, Subsingleton (A j)] {i : ι} (s : RStrategy A i) :
    ∃ M : RMachine A i Unit, M.numStates = 1 ∧ M.Executes s :=
  ⟨⟨(), fun _ => s [], fun _ _ => ()⟩, by simp [Machine.numStates],
    fun _ => Subsingleton.elim _ _⟩

/-- **Exercise 143.1, as printed** (O&R, p. 143), second missing hypothesis: if some action set is
empty there are no outcomes, the only history is `∅`, and every strategy is executed by a
one-state machine (even if player `i` has two distinct actions). -/
theorem exercise_143_1_printed_false_empty [IsEmpty (Profile A)] {i : ι} (s : RStrategy A i) :
    ∃ M : RMachine A i Unit, M.numStates = 1 ∧ M.Executes s := by
  refine ⟨⟨(), fun _ => s [], fun _ _ => ()⟩, by simp [Machine.numStates], fun h => ?_⟩
  cases h with
  | nil => rfl
  | cons a _ => exact isEmptyElim a

/-! ## Machines in the repeated Prisoner's Dilemma (Examples 141.1-141.3) -/

/-- An outcome of the Prisoner's Dilemma of Figure 134.1 (action `0` is `C`, `1` is `D`). -/
abbrev PDOutcome := Profile (fun _ : Fin 2 => Fin 2)

/-- The grim strategy of the repeated Prisoner's Dilemma (O&R, p. 141; for either player): `C`
so long as both players have chosen `C` in every period in the past, otherwise `D`. -/
def grimStrategy (h : RHist (fun _ : Fin 2 => Fin 2)) : Fin 2 :=
  if ∀ a ∈ h, a = prof2 0 0 then 0 else 1

/-- The machine of Example 141.1 (Figure 141.1): states `𝒞 = 0` and `𝒟 = 1`, initial state `𝒞`,
`fᵢ(𝒞) = C`, `fᵢ(𝒟) = D`, `τᵢ(𝒞, (C, C)) = 𝒞` and `τᵢ(q, a) = 𝒟` otherwise. -/
def grimMachine : Machine (Fin 2) PDOutcome (Fin 2) :=
  ⟨0, id, fun q a => if q = 0 ∧ a = prof2 0 0 then 0 else 1⟩

/-- **Example 141.1** (O&R, p. 141). The two-state machine `grimMachine` carries out the grim
strategy (for either player). -/
theorem example_141_1 : grimMachine.Executes grimStrategy ∧ grimMachine.numStates = 2 := by
  refine ⟨fun h => ?_, by simp [Machine.numStates]⟩
  have key : grimMachine.state h = grimStrategy h := by
    induction h using List.reverseRecOn with
    | nil => rfl
    | append_singleton h a ih =>
      rw [Machine.state_append_singleton, ih]
      simp only [grimMachine, grimStrategy, List.forall_mem_append]
      by_cases hh : ∀ b ∈ h, b = prof2 0 0 <;> by_cases ha : a = prof2 0 0 <;> simp [hh, ha]
  simp only [Machine.act, key]
  rfl

/-- **Claim** (O&R, §8.4, p. 141, Example 141.1: the machine is "the simplest one" carrying out the
grim strategy). Every machine executing the grim strategy has at least two states. -/
theorem claim_8_4_e {Q : Type*} (M : Machine Q PDOutcome (Fin 2))
    (hM : M.Executes grimStrategy) : Nontrivial Q ∧ (Finite Q → 2 ≤ Nat.card Q) := by
  have hne : M.state [] ≠ M.state [prof2 1 1] := by
    intro he
    have e1 := hM []
    have e2 := hM [prof2 1 1]
    simp only [Machine.act] at e1 e2
    rw [he, e2] at e1
    revert e1
    decide
  refine ⟨nontrivial_of_ne _ _ hne, fun _ => ?_⟩
  have := nontrivial_of_ne _ _ hne
  exact Finite.one_lt_card

/-- **Claim** (O&R, §8.4, p. 140). The input of the transition function must include the
player's own action: a strategy prescribes actions also after histories inconsistent with the
player's own plan. Precise kernel: for either player, the grim strategy is executed by no machine
whose transition reads only one player's action (`Machine.comap (fun a => a j)`, the form of the
machines of Chapter 9): the histories `((C, C))` and `((D, C))` (or `((C, D))`) look the same to
it, but grim plays `C` after the first and `D` after the second. -/
theorem claim_8_4_d (j : Fin 2) {Q : Type*} (M : Machine Q (Fin 2) (Fin 2)) :
    ¬ (M.comap (fun a : PDOutcome => a j)).Executes grimStrategy := by
  intro hM
  obtain ⟨x, hx, hcc, hg⟩ : ∃ x : PDOutcome, x j = 0 ∧ (prof2 0 0 : PDOutcome) j = 0 ∧
      grimStrategy [x] = 1 := by
    fin_cases j
    · exact ⟨prof2 0 1, rfl, rfl, by decide⟩
    · exact ⟨prof2 1 0, rfl, rfl, by decide⟩
  have e1 := hM [prof2 0 0]
  have e2 := hM [x]
  rw [Machine.act_comap] at e1 e2
  simp only [List.map_cons, List.map_nil, hx, hcc] at e1 e2
  rw [e1, hg] at e2
  revert e2
  decide

/-- The machine `M₁` of Example 141.2 (Figure 141.2) for player 1: states `P₀, …, P₃` (`Fin 4`),
initial state `P₀`; it plays `C` in `P₀` and `D` otherwise; from `P₀` it stays in `P₀` if player
2 plays `C` and moves to `P₁` if he plays `D`; `P₁ → P₂ → P₃ → P₀` whatever the outcome. -/
def mOne : Machine (Fin 4) PDOutcome (Fin 2) :=
  ⟨0, fun q => if q = 0 then 0 else 1, fun q a => if q = 0 then (if a 1 = 0 then 0 else 1)
    else q + 1⟩

/-- **Example 141.2** (O&R, p. 141). The machine `M₁` plays `C` as long as player 2 plays `C`; if
player 2 plays `D` when it should play `C`, it plays `D` for three periods and then reverts to
`C`. It has four states, and "a machine must have at least four states in order to carry out
this strategy": every machine (with finitely many states) executing the strategy of `M₁` has at
least four. (The histories `∅`, `((C, D))`, `((C, D), (C, C))`, `((C, D), (C, C), (C, C))` lead to
pairwise different states, because the continuations of the strategy after them differ.) -/
theorem example_141_2 :
    mOne.numStates = 4 ∧
    (∀ n, mOne.act (List.replicate n (prof2 0 0)) = 0) ∧
    (mOne.act [prof2 0 1] = 1 ∧ mOne.act [prof2 0 1, prof2 0 0] = 1 ∧
      mOne.act [prof2 0 1, prof2 0 0, prof2 0 0] = 1 ∧
      mOne.act [prof2 0 1, prof2 0 0, prof2 0 0, prof2 0 0] = 0) ∧
    ∀ (Q : Type*) [Finite Q] (M : Machine Q PDOutcome (Fin 2)), M.Executes mOne.act →
      4 ≤ Nat.card Q := by
  refine ⟨by simp [Machine.numStates], fun n => ?_, by decide, fun Q _ M hM => ?_⟩
  · have hs : mOne.state (List.replicate n (prof2 0 0)) = 0 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.replicate_succ', Machine.state_append_singleton, ih]
        rfl
    simp only [Machine.act, hs]
    rfl
  · let cc : PDOutcome := prof2 0 0
    let cd : PDOutcome := prof2 0 1
    let hs : Fin 4 → RHist (fun _ : Fin 2 => Fin 2) := ![[], [cd], [cd, cc], [cd, cc, cc]]
    let sig : Fin 4 → Fin 2 × Fin 2 × Fin 2 := fun k =>
      (mOne.act (hs k), mOne.act (hs k ++ [cc]), mOne.act (hs k ++ [cc, cc]))
    have hsig : Function.Injective sig := by decide
    have hinj : Function.Injective fun k => M.state (hs k) := by
      intro k l hkl
      apply hsig
      have hg : ∀ g, mOne.act (hs k ++ g) = mOne.act (hs l ++ g) := by
        intro g
        rw [← hM, ← hM, Machine.act_append, Machine.act_append]
        simp only at hkl
        rw [hkl]
      have h0 := hg []
      rw [List.append_nil, List.append_nil] at h0
      simp only [sig, h0, hg [cc], hg [cc, cc]]
    have := Nat.card_le_card_of_injective _ hinj
    simpa using this

/-- The machine `M₂` of Example 141.3 (Figure 142.1) for player 2: states `R₀, R₁` (`Fin 2`),
initial state `R₀`, plays `C` in `R₀` and `D` in `R₁`; it moves to `R₁` whenever player 1 plays
`C` and to `R₀` whenever player 1 plays `D`. -/
def mTwo : Machine (Fin 2) PDOutcome (Fin 2) :=
  ⟨0, id, fun _ a => if a 0 = 0 then 1 else 0⟩

/-- The state sets of `(M₁, M₂)`: `Fin 4` for player 1 and `Fin 2` for player 2. -/
def pdQ : Fin 2 → Type := prof2 (B := fun _ => Type) (Fin 4) (Fin 2)

/-- The machine profile `(M₁, M₂)` of Example 141.3. -/
def pdMachines : (i : Fin 2) → RMachine (fun _ : Fin 2 => Fin 2) i (pdQ i) :=
  prof2 (B := fun i => RMachine (fun _ : Fin 2 => Fin 2) i (pdQ i)) mOne mTwo

/-- **Example 141.3 and Figure 142.2** (O&R, pp. 141-142). When player 1 uses `M₁` and player 2
uses `M₂`, the states, outcomes and payoffs of the first six periods are
`(P₀, R₀), (C, C), (3, 3)`; `(P₀, R₁), (C, D), (0, 4)`; `(P₁, R₁), (D, D), (1, 1)`;
`(P₂, R₀), (D, C), (4, 0)`; `(P₃, R₀), (D, C), (4, 0)`; `(P₀, R₀), (C, C), (3, 3)`. -/
theorem figure_142_2 :
    (runState pdMachines 0 0 = (0 : Fin 4) ∧ runState pdMachines 0 1 = (0 : Fin 2) ∧
      runPath pdMachines 0 = prof2 0 0) ∧
    (runState pdMachines 1 0 = (0 : Fin 4) ∧ runState pdMachines 1 1 = (1 : Fin 2) ∧
      runPath pdMachines 1 = prof2 0 1) ∧
    (runState pdMachines 2 0 = (1 : Fin 4) ∧ runState pdMachines 2 1 = (1 : Fin 2) ∧
      runPath pdMachines 2 = prof2 1 1) ∧
    (runState pdMachines 3 0 = (2 : Fin 4) ∧ runState pdMachines 3 1 = (0 : Fin 2) ∧
      runPath pdMachines 3 = prof2 1 0) ∧
    (runState pdMachines 4 0 = (3 : Fin 4) ∧ runState pdMachines 4 1 = (0 : Fin 2) ∧
      runPath pdMachines 4 = prof2 1 0) ∧
    (runState pdMachines 5 0 = (0 : Fin 4) ∧ runState pdMachines 5 1 = (0 : Fin 2) ∧
      runPath pdMachines 5 = prof2 0 0) := by
  refine ⟨⟨rfl, rfl, ?_⟩, ⟨rfl, rfl, ?_⟩, ⟨rfl, rfl, ?_⟩, ⟨rfl, rfl, ?_⟩, ⟨rfl, rfl, ?_⟩,
    ⟨rfl, rfl, ?_⟩⟩ <;> funext i <;> fin_cases i <;> rfl

/-- **Figure 142.2** (O&R, p. 142), payoff column: in the first six periods of the play of
`(M₁, M₂)` the payoffs are `(3, 3), (0, 4), (1, 1), (4, 0), (4, 0), (3, 3)`. -/
theorem figure_142_2_payoffs (t : Fin 6) :
    pdU 0 (runPath pdMachines t) = ![3, 0, 1, 4, 4, 3] t ∧
    pdU 1 (runPath pdMachines t) = ![3, 4, 1, 0, 0, 3] t := by
  obtain ⟨⟨-, -, h0⟩, ⟨-, -, h1⟩, ⟨-, -, h2⟩, ⟨-, -, h3⟩, ⟨-, -, h4⟩, ⟨-, -, h5⟩⟩ := figure_142_2
  fin_cases t <;>
    simp [h0, h1, h2, h3, h4, h5, pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁,
      prisonersDilemmaU₂]

/-- **Claim** (O&R, §8.4, p. 142). Under `(M₁, M₂)` the pair of states in period 6 is the same
as in period 1; "subsequently the states and outcomes cycle, following the pattern in the first
five periods". -/
theorem claim_8_4_f :
    runState pdMachines 5 = runState pdMachines 0 ∧
    ∀ t, runState pdMachines (t + 5) = runState pdMachines t ∧
      runPath pdMachines (t + 5) = runPath pdMachines t := by
  have h5 : runState pdMachines 5 = runState pdMachines 0 := by
    funext i
    fin_cases i <;> rfl
  have hs : ∀ t, runState pdMachines (t + 5) = runState pdMachines t := by
    intro t
    rw [runState, Function.iterate_add_apply]
    exact congrArg ((jointStep pdMachines)^[t]) h5
  exact ⟨h5, fun t => ⟨hs t, by rw [runPath, runPath, hs]⟩⟩

/-- The machine of `claim_8_4_h` for player 2: plays `D` in the first period and `C` forever
after (states `0` and `1`, absorbing in `1`). -/
def dOnceMachine : Machine (Fin 2) PDOutcome (Fin 2) :=
  ⟨0, fun q => if q = 0 then 1 else 0, fun _ _ => 1⟩

/-- The machine profile (grim, `dOnceMachine`) of `claim_8_4_h`. -/
def claimHMachines : (i : Fin 2) → RMachine (fun _ : Fin 2 => Fin 2) i (Fin 2) :=
  prof2 (B := fun i => RMachine (fun _ : Fin 2 => Fin 2) i (Fin 2)) grimMachine dOnceMachine

/-- **Claim** (O&R, §8.4, p. 143). A cycle is eventually reached, "though not necessarily in
period 1": if player 1 uses the grim machine and player 2 a machine that plays `D` once and then
`C` forever, the outcomes are `(C, D)` and then `(D, C)` forever, so the outcome path is
eventually periodic (from period 2, with period 1) but no cycle contains period 1. -/
theorem claim_8_4_h :
    runPath claimHMachines 0 = prof2 0 1 ∧ (∀ t, runPath claimHMachines (t + 1) = prof2 1 0) ∧
    ¬ ∃ p, 0 < p ∧ ∀ t, runPath claimHMachines (t + p) = runPath claimHMachines t := by
  have hs : ∀ t, runState claimHMachines (t + 1) = fun _ => 1 := by
    intro t
    induction t with
    | zero => funext i; fin_cases i <;> rfl
    | succ t ih =>
      rw [runState_succ, ih]
      funext i
      fin_cases i <;> rfl
  have h0 : runPath claimHMachines 0 = prof2 0 1 := by
    funext i
    fin_cases i <;> rfl
  have h1 : ∀ t, runPath claimHMachines (t + 1) = prof2 1 0 := by
    intro t
    rw [runPath, hs]
    funext i
    fin_cases i <;> rfl
  refine ⟨h0, h1, ?_⟩
  rintro ⟨p, hp, hper⟩
  have e := hper 0
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Nat.zero_add, h1, h0] at e
  exact absurd (prof2_inj.mp e).1 (by decide)

end OR.RepeatedGames
