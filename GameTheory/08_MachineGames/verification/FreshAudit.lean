import ORRepeatedGames.NashFolk
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Contracting
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Complexity and the machine game (O&R §9.1-§9.2, pp. 163-166)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 9, "Complexity Considerations in
Repeated Games", §9.1 (pp. 163-164) and §9.2 up to Figure 166.1 (pp. 164-166). Two players,
`Fin 2` (O&R's player 1 is `0`); book period `t = 1, 2, …` is Lean index `t = 0, 1, …`.

## Definitions (reused by the later modules)

* `opp i`: the opponent `j ≠ i` of player `i`.
* `MMachine A i Q` (`def_9_2_a`): a machine of player `i` in the sense of Chapter 9,
  `⟨Qᵢ, qᵢ⁰, fᵢ, τᵢ⟩` with `τᵢ : Qᵢ × Aⱼ → Qᵢ`; it is ORRepeatedGames' `Machine Q (A j) (A i)`.
  Embedded into Chapter 8 machines by `opponentMachine` (`claim_9_2_a`).
* Joint operation (`def_9_2_b`): for a machine profile `M : (i : Fin 2) → MMachine A i (Q i)`,
  `mState M t` (the state pair `qᵗ`) and `mPath M t` (the outcome `aᵗ`), defined through
  ORRepeatedGames' `runState`/`runPath` of the embedded machines; `mPath_congr`: the outcome path
  depends only on the strategies the machines execute. `payoffU δ u M i` is `Uᵢ(M₁, M₂)`.
* Homomorphisms of machines (`machine_hom_act`), relabelling of states (`relabel`) and padding
  with unreachable states (`pad`) keep the executed strategy.
* `FinMachine A i` (`def_9_2_c`): the strategy set `Mᵢ` of all finite machines. A Lean type cannot
  range over all finite state sets, so a finite machine is a pair `⟨n, M⟩` with
  `M : MMachine A i (Fin n)`; `complexity ⟨n, M⟩ = n = c(M)` (necessarily `n ≥ 1`). Every machine
  with a finite state set is a `FinMachine` up to relabelling (`toFinMachine`). Profiles are
  `MProfile A`, and `mgU δ u P i` is `Uᵢ` of a profile.

## The machine game (Definition 165.1)

A machine game is a `StrategicGame (Fin 2) (FinMachine A)` of project 01 (preference orderings
`≿ᵢ` over machine profiles) satisfying the printed monotonicity clause (`IsMachineGame`). The
clause as printed requires `≻ᵢ` only when the payoff rises at equal complexity or the complexity
falls at equal payoff; `printedClause_iff_jointlyMonotone` proves that, for a preference ordering,
this is equivalent to joint monotonicity (payoff weakly up, complexity weakly down, one strictly),
because a machine can always be padded with unreachable states (`pad`). Nash equilibria of the
machine game are project 01's `IsNashEquilibrium`. Special cases: additive preferences
`Uᵢ − γ c(Mᵢ)`, `γ > 0` (`additiveGame`, `definition_165_1_additive`), lexicographic preferences
(`lexGame`, `definition_165_1_lex`), and, for comparison (§9.2, p. 165), payoff-only preferences
(`payoffGame`, which is not a machine game: `payoffGame_not_isMachineGame`).

## The Prisoner's Dilemma of Figure 166.1

`pd5U`: temptation payoff `5` (Chapter 8's Figure 134.1, `pdU`, has `4`; `figure_166_1`); the
minmax payoff of each player is `1`, attained at `(D, D)` (`pd5U_minmax`).

## Claims

`claim_9_1_a`, `claim_9_2_c`, `claim_9_2_d` are verbal (source map); `claim_9_2_a` (Chapter 8
machines are strategies, Chapter 9 machines plans: the embedding and its failure to be onto),
`claim_9_2_e` (lexicographic preferences refine the payoff ranking, and their Nash equilibria
are Nash equilibria of the payoff-only machine game). `claim_9_2_b` (the Nash folk theorem for
the payoff-only machine game) is in the next module.
-/

namespace OR.MachineGames

open OR.StrategicGames OR.PerfectInformation OR.RepeatedGames Kreps.ChoicePreferenceUtility
open MWG.NoncooperativeGames MWG.MarketPower

/-! ## Players -/

/-- The opponent `j ≠ i` of player `i` in a two-player game. -/
def opp (i : Fin 2) : Fin 2 := 1 - i

theorem opp_zero : opp 0 = 1 := by decide

theorem opp_one : opp 1 = 0 := by decide

theorem opp_ne (i : Fin 2) : opp i ≠ i := by
  fin_cases i <;> decide

theorem opp_opp (i : Fin 2) : opp (opp i) = i := by
  fin_cases i <;> decide

/-- Every player is `i` or the opponent of `i`. -/
theorem eq_or_eq_opp (i j : Fin 2) : j = i ∨ j = opp i := by
  fin_cases i <;> fin_cases j <;> decide

/-! ## Machines of Chapter 9 -/

variable {A : Fin 2 → Type*}

/-- A machine of player `i` in the sense of Chapter 9 (O&R, p. 164): states `Q`, input the
opponent's action, output an action of player `i`. -/
abbrev MMachine (A : Fin 2 → Type*) (i : Fin 2) (Q : Type*) := Machine Q (A (opp i)) (A i)

/-- **Definition** (O&R, §9.2, p. 164). A machine of player `i` is a four-tuple
`⟨Qᵢ, qᵢ⁰, fᵢ, τᵢ⟩` with `qᵢ⁰ ∈ Qᵢ`, `fᵢ : Qᵢ → Aᵢ` and `τᵢ : Qᵢ × Aⱼ → Qᵢ` (`j ≠ i`): every such
tuple is exactly one `MMachine`. -/
theorem def_9_2_a {i : Fin 2} {Q : Type*} (q0 : Q) (f : Q → A i) (τ : Q × A (opp i) → Q) :
    ∃! M : MMachine A i Q, M.init = q0 ∧ M.out = f ∧ ∀ q x, M.trans q x = τ (q, x) := by
  refine ⟨⟨q0, f, fun q x => τ (q, x)⟩, ⟨rfl, rfl, fun _ _ => rfl⟩, ?_⟩
  rintro ⟨q', f', τ'⟩ ⟨h1, h2, h3⟩
  simp only at h1 h2 h3
  subst h1 h2
  have : τ' = fun q x => τ (q, x) := funext fun q => funext fun x => h3 q x
  rw [this]

/-- **Claim** (O&R, §9.2, p. 164). A Chapter 8 machine is a strategy (its transitions read the
whole outcome, so it specifies play after histories that its own plan precludes); a Chapter 9
machine is a plan of action. Precise kernel: a Chapter 9 machine of `i` is a Chapter 8 machine
reading the outcome through `a ↦ aⱼ` (`opponentMachine`), with the same actions and the same
number of states; but the embedding is not onto: the grim strategy of Example 141.1 is executed
by a Chapter 8 machine and by no machine whose transitions read only the opponent's action. -/
theorem claim_9_2_a {Q R : Type*} (i : Fin 2) (M : MMachine A i Q)
    (M' : Machine R (Fin 2) (Fin 2)) (j : Fin 2) :
    (∀ h : RHist A, (opponentMachine (opp i) M).act h = M.act (h.map fun a => a (opp i))) ∧
    (opponentMachine (opp i) M).numStates = M.numStates ∧
    grimMachine.Executes grimStrategy ∧
    ¬ (M'.comap (fun a : PDOutcome => a j)).Executes grimStrategy :=
  ⟨fun h => (opponentMachine_act (opp i) M h).1, (opponentMachine_act (opp i) M []).2.2,
    example_141_1.1, claim_8_4_d j M'⟩

/-! ## Homomorphisms, relabelling and padding -/

/-- A map of state sets compatible with the initial states, the outputs and the transitions
(a homomorphism of machines) carries the state after every history to the state after it, so
the two machines execute the same strategy. -/
theorem machine_hom_act {Q Q' I O : Type*} (M : Machine Q I O) (M' : Machine Q' I O)
    (g : Q → Q') (hi : g M.init = M'.init) (ho : ∀ q, M'.out (g q) = M.out q)
    (ht : ∀ q x, M'.trans (g q) x = g (M.trans q x)) :
    (∀ h, M'.state h = g (M.state h)) ∧ M'.act = M.act := by
  have key : ∀ (h : List I) (q : Q),
      List.foldl M'.trans (g q) h = g (List.foldl M.trans q h) := by
    intro h
    induction h with
    | nil => intro q; rfl
    | cons x h ih => intro q; rw [List.foldl_cons, List.foldl_cons, ht, ih]
  have hs : ∀ h, M'.state h = g (M.state h) := fun h => by
    rw [Machine.state, Machine.state, ← hi, key]
  exact ⟨hs, funext fun h => by rw [Machine.act, Machine.act, hs, ho]⟩

/-- `M` with its states renamed by the bijection `e`. -/
def relabel {Q Q' I O : Type*} (M : Machine Q I O) (e : Q ≃ Q') : Machine Q' I O :=
  ⟨e M.init, fun q => M.out (e.symm q), fun q x => e (M.trans (e.symm q) x)⟩

/-- Renaming the states does not change the executed strategy or the number of states
(the Chapter 9 analogue of `claim_8_4_c`). -/
theorem relabel_act {Q Q' I O : Type*} (M : Machine Q I O) (e : Q ≃ Q') :
    (relabel M e).act = M.act ∧ (relabel M e).numStates = M.numStates := by
  refine ⟨(machine_hom_act M (relabel M e) e rfl (fun q => ?_) (fun q x => ?_)).2, ?_⟩
  · simp [relabel]
  · simp [relabel]
  · exact Nat.card_congr e.symm

/-- `M : Machine (Fin n) I O` padded to `m ≥ n` states: the new states are never reached
(they play the initial action and return to the initial state). -/
def pad {n : ℕ} {I O : Type*} (M : Machine (Fin n) I O) (m : ℕ) (hnm : n ≤ m) :
    Machine (Fin m) I O :=
  ⟨Fin.castLE hnm M.init, fun q => if h : (q : ℕ) < n then M.out ⟨q, h⟩ else M.out M.init,
    fun q x => if h : (q : ℕ) < n then Fin.castLE hnm (M.trans ⟨q, h⟩ x)
      else Fin.castLE hnm M.init⟩

/-- Padding does not change the executed strategy. -/
theorem pad_act {n : ℕ} {I O : Type*} (M : Machine (Fin n) I O) (m : ℕ) (hnm : n ≤ m) :
    (pad M m hnm).act = M.act :=
  (machine_hom_act M (pad M m hnm) (Fin.castLE hnm) rfl (fun q => by simp [pad])
    (fun q x => by simp [pad])).2

/-! ## The joint operation of a machine pair -/

variable {Q : Fin 2 → Type*}

/-- The Chapter 8 machines of a profile of Chapter 9 machines. -/
def toRMachines (M : (i : Fin 2) → MMachine A i (Q i)) : (i : Fin 2) → RMachine A i (Q i) :=
  fun i => opponentMachine (opp i) (M i)

/-- The pair of states `qᵗ(M₁, M₂)` in (Lean) period `t`. -/
def mState (M : (i : Fin 2) → MMachine A i (Q i)) (t : ℕ) : (i : Fin 2) → Q i :=
  runState (toRMachines M) t

/-- The outcome `aᵗ(M₁, M₂)` in (Lean) period `t`. -/
def mPath (M : (i : Fin 2) → MMachine A i (Q i)) (t : ℕ) : Profile A :=
  runPath (toRMachines M) t

/-- **Definition** (O&R, §9.2, p. 164). The sequences induced by a machine pair:
`qᵢ¹ = qᵢ⁰`, `aᵢᵗ = fᵢ(qᵢᵗ)` and `qᵢᵗ⁺¹ = τᵢ(qᵢᵗ, aⱼᵗ)`; the outcome path is the outcome of the
profile of strategies executed by the (embedded) machines. -/
theorem def_9_2_b (M : (i : Fin 2) → MMachine A i (Q i)) :
    (∀ i, mState M 0 i = (M i).init) ∧
    (∀ t i, mPath M t i = (M i).out (mState M t i)) ∧
    (∀ t i, mState M (t + 1) i = (M i).trans (mState M t i) (mPath M t (opp i))) ∧
    mPath M = outcome (execProfile (toRMachines M)) := by
  refine ⟨fun _ => rfl, fun _ _ => rfl, fun t i => ?_, runPath_eq_outcome _⟩
  change runState (toRMachines M) (t + 1) i = _
  rw [runState_succ]
  rfl

/-- **Definition** (O&R, §9.2, p. 164). The three recursion equations determine the
sequences: any sequences of state pairs and outcomes satisfying them are `mState` and
`mPath`. -/
theorem def_9_2_b_unique (M : (i : Fin 2) → MMachine A i (Q i)) (q : ℕ → (i : Fin 2) → Q i)
    (a : ℕ → Profile A) (h0 : ∀ i, q 0 i = (M i).init) (ha : ∀ t i, a t i = (M i).out (q t i))
    (hq : ∀ t i, q (t + 1) i = (M i).trans (q t i) (a t (opp i))) :
    q = mState M ∧ a = mPath M := by
  have hs : ∀ t, q t = mState M t := by
    intro t
    induction t with
    | zero => funext i; rw [h0, (def_9_2_b M).1]
    | succ t ih =>
      funext i
      rw [hq, (def_9_2_b M).2.2.1, ha, ih, ← (def_9_2_b M).2.1]
  refine ⟨funext hs, funext fun t => funext fun i => ?_⟩
  rw [ha, hs, (def_9_2_b M).2.1]

/-- The state of player `i`'s machine in period `t` is its state after reading the opponent's
actions of the first `t` periods (so `aᵢᵗ` is the action of the plan `Mᵢ.act`). -/
theorem mState_eq_state (M : (i : Fin 2) → MMachine A i (Q i)) (t : ℕ) (i : Fin 2) :
    mState M t i = (M i).state ((seqPrefix (mPath M) t).map fun a => a (opp i)) ∧
      mPath M t i = (M i).act ((seqPrefix (mPath M) t).map fun a => a (opp i)) := by
  have hs : ∀ t, mState M t i =
      (M i).state ((seqPrefix (mPath M) t).map fun a => a (opp i)) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [(def_9_2_b M).2.2.1, ih, seqPrefix_succ, List.map_append, List.map_cons,
        List.map_nil, Machine.state_append_singleton]
  exact ⟨hs t, by rw [(def_9_2_b M).2.1, hs]; rfl⟩

/-- The outcome path of a machine pair depends only on the strategies the machines execute. -/
theorem mPath_congr {Q' : Fin 2 → Type*} {M : (i : Fin 2) → MMachine A i (Q i)}
    {M' : (i : Fin 2) → MMachine A i (Q' i)} (h : ∀ i, (M i).act = (M' i).act) :
    mPath M = mPath M' := by
  change runPath (toRMachines M) = runPath (toRMachines M')
  rw [runPath_eq_outcome, runPath_eq_outcome]
  congr 1
  funext i g
  change (opponentMachine (opp i) (M i)).act g = (opponentMachine (opp i) (M' i)).act g
  rw [(opponentMachine_act _ _ g).1, (opponentMachine_act _ _ g).1, h i]

/-- Player `i`'s payoff `Uᵢ(M₁, M₂) = (1 − δ) ∑_{t ≥ 1} δᵗ⁻¹ uᵢ(aᵗ(M₁, M₂))` in the δ-discounted
repeated game (O&R, §9.2, p. 165). -/
noncomputable def payoffU (δ : ℝ) (u : Fin 2 → Profile A → ℝ)
    (M : (i : Fin 2) → MMachine A i (Q i)) (i : Fin 2) : ℝ :=
  discPayoff δ (fun t => u i (mPath M t))

/-- **Definition** (O&R, §9.2, p. 165). `Uᵢ(M₁, M₂)` is the discounted payoff
`(1 − δ) ∑ δᵗ uᵢ(aᵗ)` of the outcome path, i.e. player `i`'s payoff in the δ-discounted repeated
game (`discValue` of Chapter 8) of the strategy pair executed by the machines. -/
theorem payoffU_eq (δ : ℝ) (u : Fin 2 → Profile A → ℝ) (M : (i : Fin 2) → MMachine A i (Q i))
    (i : Fin 2) :
    payoffU δ u M i = (1 - δ) * ∑' t, δ ^ t * u i (mPath M t) ∧
      payoffU δ u M i = discValue δ u (execProfile (toRMachines M)) i := by
  refine ⟨rfl, ?_⟩
  simp only [payoffU, discValue, (def_9_2_b M).2.2.2]
  rfl

/-- Machines executing the same strategies give the same payoffs. -/
theorem payoffU_congr {Q' : Fin 2 → Type*} (δ : ℝ) (u : Fin 2 → Profile A → ℝ)
    {M : (i : Fin 2) → MMachine A i (Q i)} {M' : (i : Fin 2) → MMachine A i (Q' i)}
    (h : ∀ i, (M i).act = (M' i).act) (i : Fin 2) : payoffU δ u M i = payoffU δ u M' i := by
  simp only [payoffU, mPath_congr h]

/-! ## Finite machines and complexity -/

/-- The strategy set `Mᵢ` of the machine game: the finite machines of player `i`, as a number of
states `n` and a machine with states `Fin n` (O&R, p. 165). -/
abbrev FinMachine (A : Fin 2 → Type*) (i : Fin 2) := Σ n : ℕ, MMachine A i (Fin n)

/-- The complexity `c(M)` of a finite machine: its number of states (O&R, p. 165). -/
def complexity {i : Fin 2} (M : FinMachine A i) : ℕ := M.1

/-- A machine profile of the machine game. -/
abbrev MProfile (A : Fin 2 → Type*) := (i : Fin 2) → FinMachine A i

/-- The machines of a profile of finite machines. -/
def machinesOf (P : MProfile A) : (i : Fin 2) → MMachine A i (Fin (P i).1) := fun i => (P i).2

/-- Player `i`'s repeated-game payoff `Uᵢ` of a profile of finite machines. -/
noncomputable def mgU (δ : ℝ) (u : Fin 2 → Profile A → ℝ) (P : MProfile A) (i : Fin 2) : ℝ :=
  payoffU δ u (machinesOf P) i

/-- A machine with a finite state set as a finite machine (states relabelled by `Fin n`). -/
noncomputable def toFinMachine {i : Fin 2} {R : Type*} [Finite R] (M : MMachine A i R) :
    FinMachine A i :=
  ⟨Nat.card R, relabel M (Finite.equivFin R)⟩

/-- **Definition** (O&R, §9.2, p. 165). The complexity `c(M)` of `M = ⟨Q, q⁰, f, τ⟩` is the
number of states `|Q|`: for `⟨n, M⟩` it is `n` (`Machine.numStates`, which is `≥ 1`), and every
machine with finitely many states is, after renaming its states, a finite machine executing the
same strategy with complexity its number of states. -/
theorem def_9_2_c {i : Fin 2} (M : FinMachine A i) {R : Type*} [Finite R] (M' : MMachine A i R) :
    complexity M = M.2.numStates ∧ 1 ≤ complexity M ∧
      (toFinMachine M').2.act = M'.act ∧ complexity (toFinMachine M') = M'.numStates := by
  refine ⟨by simp [complexity, Machine.numStates], ?_, (relabel_act _ _).1, rfl⟩
  obtain ⟨n, M⟩ := M
  have : 0 < n := Fin.pos M.init
  exact this

/-- Replacing player `i`'s machine by one executing the same strategy does not change any
player's payoff. -/
theorem mgU_update_of_act_eq (δ : ℝ) (u : Fin 2 → Profile A → ℝ) (P : MProfile A) (i : Fin 2)
    (N : FinMachine A i) (h : N.2.act = (P i).2.act) (k : Fin 2) :
    mgU δ u (Function.update P i N) k = mgU δ u P k := by
  refine payoffU_congr δ u (fun l => ?_) k
  by_cases hl : l = i
  · subst hl
    change (Function.update P l N l).2.act = (P l).2.act
    rw [Function.update_self, h]
  · change (Function.update P i N l).2.act = (P l).2.act
    rw [Function.update_of_ne hl]

/-- Every finite machine can be padded to any larger number of states without changing any
player's payoff. -/
theorem exists_pad (δ : ℝ) (u : Fin 2 → Profile A → ℝ) (P : MProfile A) (i : Fin 2) (m : ℕ)
    (hm : complexity (P i) ≤ m) :
    ∃ N : FinMachine A i, complexity N = m ∧ ∀ k, mgU δ u (Function.update P i N) k = mgU δ u P k :=
  ⟨⟨m, pad (P i).2 m hm⟩, rfl, mgU_update_of_act_eq δ u P i _ (pad_act _ _ _)⟩

/-! ## The machine game (Definition 165.1) -/

/-- The clause of Definition 165.1 as printed: `(M₁, M₂) ≻ᵢ (M₁', M₂')` whenever
`Uᵢ > Uᵢ'` and `c(Mᵢ) = c(Mᵢ')`, or `Uᵢ = Uᵢ'` and `c(Mᵢ) < c(Mᵢ')`. -/
def PrintedClause (δ : ℝ) (u : Fin 2 → Profile A → ℝ) (i : Fin 2)
    (r : MProfile A → MProfile A → Prop) : Prop :=
  ∀ P P' : MProfile A,
    (mgU δ u P' i < mgU δ u P i ∧ complexity (P i) = complexity (P' i)) ∨
      (mgU δ u P i = mgU δ u P' i ∧ complexity (P i) < complexity (P' i)) → Strict r P P'

/-- Joint monotonicity: `(M₁, M₂) ≻ᵢ (M₁', M₂')` whenever `Uᵢ ≥ Uᵢ'` and `c(Mᵢ) ≤ c(Mᵢ')` with
at least one inequality strict. -/
def JointlyMonotone (δ : ℝ) (u : Fin 2 → Profile A → ℝ) (i : Fin 2)
    (r : MProfile A → MProfile A → Prop) : Prop :=
  ∀ P P' : MProfile A, mgU δ u P' i ≤ mgU δ u P i → complexity (P i) ≤ complexity (P' i) →
    (mgU δ u P' i < mgU δ u P i ∨ complexity (P i) < complexity (P' i)) → Strict r P P'

/-- For a preference ordering, the printed clause of Definition 165.1 is equivalent to joint
monotonicity: if `Uᵢ > Uᵢ'` and `c(Mᵢ) < c(Mᵢ')`, pad `Mᵢ` to `c(Mᵢ')` states (same payoff), and
chain the two printed comparisons. -/
theorem printedClause_iff_jointlyMonotone (δ : ℝ) (u : Fin 2 → Profile A → ℝ) (i : Fin 2)
    {r : MProfile A → MProfile A → Prop} (hr : IsPreference r) :
    PrintedClause δ u i r ↔ JointlyMonotone δ u i r := by
  constructor
  · intro hp P P' hU hc hs
    rcases hc.lt_or_eq with hc | hc
    · rcases hU.lt_or_eq with hU | hU
      · obtain ⟨N, hN, hNU⟩ := exists_pad δ u P i _ hc.le
        have h1 : Strict r P (Function.update P i N) := by
          refine hp _ _ (Or.inr ⟨(hNU i).symm, ?_⟩)
          rw [Function.update_self, hN]
          exact hc
        have h2 : Strict r (Function.update P i N) P' := by
          refine hp _ _ (Or.inl ⟨by rw [hNU i]; exact hU, ?_⟩)
          rw [Function.update_self, hN]
        exact hr.strict_trans h1 h2
      · exact hp P P' (Or.inr ⟨hU.symm, hc⟩)
    · rcases hs with hs | hs
      · exact hp P P' (Or.inl ⟨hs, hc⟩)
      · exact absurd hc hs.ne
  · intro hm P P' h
    rcases h with ⟨hU, hc⟩ | ⟨hU, hc⟩
    · exact hm P P' hU.le hc.le (Or.inl hU)
    · exact hm P P' hU.ge hc.le (Or.inr hc)

/-- A machine game of the δ-discounted repeated game of `⟨{1, 2}, (Aᵢ), (uᵢ)⟩`: a strategic game
whose strategies are the finite machines and whose preference orderings satisfy the clause of
Definition 165.1. -/
def IsMachineGame (δ : ℝ) (u : Fin 2 → Profile A → ℝ) (G : StrategicGame (Fin 2) (FinMachine A)) :
    Prop :=
  ∀ i, PrintedClause δ u i (G.pref i)

/-- **Definition 165.1** (O&R, p. 165). A machine game is the strategic game
`⟨{1, 2}, (Mᵢ), (≿ᵢ)⟩` whose action sets are the sets of finite machines and whose preference
orderings are increasing in `Uᵢ` and decreasing in `c(Mᵢ)`; the printed clause is equivalent to
joint monotonicity of each `≿ᵢ` (`printedClause_iff_jointlyMonotone`). -/
theorem definition_165_1 (δ : ℝ) (u : Fin 2 → Profile A → ℝ)
    (G : StrategicGame (Fin 2) (FinMachine A)) :
    IsMachineGame δ u G ↔ ∀ i, JointlyMonotone δ u i (G.pref i) :=
  forall_congr' fun i => printedClause_iff_jointlyMonotone δ u i (G.isPreference i)

/-- **Definition 165.1** (O&R, p. 165). A Nash equilibrium of a machine game is a Nash
equilibrium of the strategic game (project 01's Definition 14.1): no player has a finite machine
he strictly prefers, given the opponent's machine. -/
theorem definition_165_1_nash (G : StrategicGame (Fin 2) (FinMachine A)) (P : MProfile A) :
    G.IsNashEquilibrium P ↔
      ∀ i (N : FinMachine A i), ¬ Strict (G.pref i) (Function.update P i N) P :=
  G.isNashEquilibrium_iff_not_strict P

/-- In a Nash equilibrium of a machine game, no player has a machine that is at most as complex
and gives a higher payoff, or that is less complex and gives at least the same payoff. -/
theorem IsMachineGame.no_better_simpler {δ : ℝ} {u : Fin 2 → Profile A → ℝ}
    {G : StrategicGame (Fin 2) (FinMachine A)} (hG : IsMachineGame δ u G) {P : MProfile A}
    (hP : G.IsNashEquilibrium P) (i : Fin 2) (N : FinMachine A i) :
    ¬ (mgU δ u P i ≤ mgU δ u (Function.update P i N) i ∧ complexity N ≤ complexity (P i) ∧
      (mgU δ u P i < mgU δ u (Function.update P i N) i ∨ complexity N < complexity (P i))) := by
  rintro ⟨hU, hc, hs⟩
  have hm := (definition_165_1 δ u G).mp hG i (Function.update P i N) P hU
    (by rw [Function.update_self]; exact hc) (by rw [Function.update_self]; exact hs)
  exact (definition_165_1_nash G P).mp hP i N hm

/-! ## Additive, lexicographic and payoff-only preferences -/

/-- The additive machine game: `≿ᵢ` is represented by `Uᵢ(M₁, M₂) − γ c(Mᵢ)` (O&R, p. 165). -/
noncomputable def additiveGame (δ : ℝ) (u : Fin 2 → Profile A → ℝ) (γ : ℝ) :
    StrategicGame (Fin 2) (FinMachine A) :=
  StrategicGame.ofPayoff ⟨fun i P => mgU δ u P i - γ * complexity (P i)⟩

/-- **Definition 165.1** (O&R, p. 165), the additive special case: with `γ > 0` (the cost of each
state), preferences represented by `Uᵢ − γ c(Mᵢ)` define a machine game. -/
theorem definition_165_1_additive (δ : ℝ) (u : Fin 2 → Profile A → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    IsMachineGame δ u (additiveGame δ u γ) := by
  rw [definition_165_1]
  intro i P P' hU hc hs
  have hc' : (complexity (P i) : ℝ) ≤ complexity (P' i) := by exact_mod_cast hc
  have key : mgU δ u P' i - γ * complexity (P' i) < mgU δ u P i - γ * complexity (P i) := by
    rcases hs with hs | hs
    · nlinarith
    · have : (complexity (P i) : ℝ) < complexity (P' i) := by exact_mod_cast hs
      nlinarith
  exact ⟨key.le, fun h => absurd h (not_le.mpr key)⟩

/-- Nash equilibria of the additive machine game: no machine raises `Uᵢ − γ c(Mᵢ)`. -/
theorem additiveGame_isNE_iff (δ : ℝ) (u : Fin 2 → Profile A → ℝ) (γ : ℝ) (P : MProfile A) :
    (additiveGame δ u γ).IsNashEquilibrium P ↔ ∀ i (N : FinMachine A i),
      mgU δ u (Function.update P i N) i - γ * complexity N ≤
        mgU δ u P i - γ * complexity (P i) := by
  rw [StrategicGame.isNashEquilibrium_iff_update]
  refine forall_congr' fun i => forall_congr' fun N => ?_
  change mgU δ u (Function.update P i N) i - γ * complexity (Function.update P i N i) ≤ _ ↔ _
  rw [Function.update_self]

/-- Lexicographic preferences: player `i` cares first about `Uᵢ` and then about `c(Mᵢ)`
(O&R, pp. 165-166). -/
def lexMachinePref (δ : ℝ) (u : Fin 2 → Profile A → ℝ) (i : Fin 2) (P P' : MProfile A) : Prop :=
  mgU δ u P' i < mgU δ u P i ∨
    (mgU δ u P i = mgU δ u P' i ∧ complexity (P i) ≤ complexity (P' i))

/-- Lexicographic preferences are preference orderings. -/
theorem isPreference_lexMachinePref (δ : ℝ) (u : Fin 2 → Profile A → ℝ) (i : Fin 2) :
    IsPreference (lexMachinePref δ u i) where
  complete P P' := by
    rcases lt_trichotomy (mgU δ u P i) (mgU δ u P' i) with h | h | h
    · exact Or.inr (Or.inl h)
    · rcases le_total (complexity (P i)) (complexity (P' i)) with hc | hc
      · exact Or.inl (Or.inr ⟨h, hc⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hc⟩)
    · exact Or.inl (Or.inl h)
  refl P := Or.inr ⟨rfl, le_rfl⟩
  trans P P' P'' h1 h2 := by
    rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
    · exact Or.inl (h2.trans h1)
    · exact Or.inl (h2 ▸ h1)
    · exact Or.inl (h1 ▸ h2)
    · exact Or.inr ⟨h1.trans h2, h1'.trans h2'⟩

/-- The lexicographic machine game. -/
def lexGame (δ : ℝ) (u : Fin 2 → Profile A → ℝ) : StrategicGame (Fin 2) (FinMachine A) :=
  ⟨lexMachinePref δ u, isPreference_lexMachinePref δ u⟩

/-- Strict lexicographic preference: a higher payoff, or the same payoff with fewer states. -/
theorem strict_lexMachinePref_iff (δ : ℝ) (u : Fin 2 → Profile A → ℝ) (i : Fin 2)
    (P P' : MProfile A) : Strict (lexMachinePref δ u i) P P' ↔
      mgU δ u P' i < mgU δ u P i ∨
        (mgU δ u P i = mgU δ u P' i ∧ complexity (P i) < complexity (P' i)) := by
  unfold Strict lexMachinePref
  constructor
  · rintro ⟨h1 | ⟨h1, h1'⟩, h2⟩
    · exact Or.inl h1
    · refine Or.inr ⟨h1, lt_of_le_of_ne h1' fun he => h2 (Or.inr ⟨h1.symm, he.ge⟩)⟩
  · rintro (h | ⟨h, h'⟩)
    · refine ⟨Or.inl h, ?_⟩
      rintro (h2 | ⟨h2, -⟩)
      · exact lt_asymm h h2
      · exact h.ne h2
    · refine ⟨Or.inr ⟨h, h'.le⟩, ?_⟩
      rintro (h2 | ⟨-, h2⟩)
      · exact h2.ne h
      · exact absurd h2 (not_le.mpr h')

/-- **Definition 165.1** (O&R, pp. 165-166), the lexicographic special case: lexicographic
preferences define a machine game. -/
theorem definition_165_1_lex (δ : ℝ) (u : Fin 2 → Profile A → ℝ) :
    IsMachineGame δ u (lexGame δ u) := by
  intro i P P' h
  rw [show (lexGame δ u).pref i = lexMachinePref δ u i from rfl, strict_lexMachinePref_iff]
  rcases h with ⟨h, -⟩ | h
  · exact Or.inl h
  · exact Or.inr h

/-- Nash equilibria of the lexicographic machine game: no machine raises `Uᵢ`, and every machine
giving the same `Uᵢ` has at least as many states. -/
theorem lexGame_isNE_iff (δ : ℝ) (u : Fin 2 → Profile A → ℝ) (P : MProfile A) :
    (lexGame δ u).IsNashEquilibrium P ↔ ∀ i (N : FinMachine A i),
      mgU δ u (Function.update P i N) i ≤ mgU δ u P i ∧
        (mgU δ u (Function.update P i N) i = mgU δ u P i → complexity (P i) ≤ complexity N) := by
  rw [definition_165_1_nash]
  refine forall_congr' fun i => forall_congr' fun N => ?_
  rw [show (lexGame δ u).pref i = lexMachinePref δ u i from rfl, strict_lexMachinePref_iff,
    Function.update_self]
  constructor
  · intro h
    refine ⟨not_lt.mp fun h' => h (Or.inl h'), fun he => not_lt.mp fun h' => h (Or.inr ⟨he, h'⟩)⟩
  · rintro ⟨h1, h2⟩ (h | ⟨he, hc⟩)
    · exact absurd h (not_lt.mpr h1)
    · exact absurd (h2 he) (not_le.mpr hc)

/-- The machine game in which each player cares only about his repeated-game payoff `Uᵢ`
(O&R, §9.2, p. 165). -/
noncomputable def payoffGame (δ : ℝ) (u : Fin 2 → Profile A → ℝ) :
    StrategicGame (Fin 2) (FinMachine A) :=
  StrategicGame.ofPayoff ⟨fun i P => mgU δ u P i⟩

/-- Nash equilibria of the payoff-only machine game: no finite machine raises `Uᵢ`. -/
theorem payoffGame_isNE_iff (δ : ℝ) (u : Fin 2 → Profile A → ℝ) (P : MProfile A) :
    (payoffGame δ u).IsNashEquilibrium P ↔
      ∀ i (N : FinMachine A i), mgU δ u (Function.update P i N) i ≤ mgU δ u P i := by
  rw [StrategicGame.isNashEquilibrium_iff_update]
  rfl

/-- Payoff-only preferences are not those of a machine game (Definition 165.1 requires a strict
preference for fewer states at equal payoff), as soon as some player has an action. -/
theorem payoffGame_not_isMachineGame (δ : ℝ) (u : Fin 2 → Profile A → ℝ)
    (x : (i : Fin 2) → A i) : ¬ IsMachineGame δ u (payoffGame δ u) := by
  intro h
  let P : MProfile A := fun i => ⟨1, ⟨0, fun _ => x i, fun _ _ => 0⟩⟩
  obtain ⟨N, hN, hNU⟩ := exists_pad δ u P 0 2 (by change 1 ≤ 2; norm_num)
  have hs := h 0 P (Function.update P 0 N) (Or.inr ⟨(hNU 0).symm, by
    rw [Function.update_self, hN]; change 1 < 2; norm_num⟩)
  exact hs.2 (by
    change mgU δ u P 0 ≤ mgU δ u (Function.update P 0 N) 0
    rw [hNU 0])

/-! ## Claims of §9.1-§9.2 -/

/-- **Claim** (O&R, §9.2, p. 166). Lexicographic preferences are close to the preferences of the
standard repeated game: they rank a higher payoff strictly higher whatever the complexities,
and a Nash equilibrium of the lexicographic machine game is a Nash equilibrium of the machine
game with payoff-only preferences. -/
theorem claim_9_2_e (δ : ℝ) (u : Fin 2 → Profile A → ℝ) :
    (∀ i (P P' : MProfile A), mgU δ u P' i < mgU δ u P i →
      Strict ((lexGame δ u).pref i) P P') ∧
    ∀ P : MProfile A, (lexGame δ u).IsNashEquilibrium P → (payoffGame δ u).IsNashEquilibrium P := by
  refine ⟨fun i P P' h => (strict_lexMachinePref_iff δ u i P P').mpr (Or.inl h), fun P hP => ?_⟩
  rw [payoffGame_isNE_iff]
  exact fun i N => ((lexGame_isNE_iff δ u P).mp hP i N).1

/-! ## The Prisoner's Dilemma of Figure 166.1 -/

/-- The payoffs of the Prisoner's Dilemma of Figure 166.1 (action `0` = `C`, `1` = `D`). -/
def pd5U : Fin 2 → Profile (fun _ : Fin 2 => Fin 2) → ℝ :=
  (payoffTable ![![3, 0], ![5, 1]] ![![3, 5], ![0, 1]]).payoff

/-- **Figure 166.1** (O&R, p. 166). The Prisoner's Dilemma of Chapter 9:
`(C, C) ↦ (3, 3)`, `(C, D) ↦ (0, 5)`, `(D, C) ↦ (5, 0)`, `(D, D) ↦ (1, 1)`. It differs from
Chapter 8's Figure 134.1 (`pdU`), whose temptation payoff is `4`. -/
theorem figure_166_1 :
    (pd5U 0 (prof2 0 0) = 3 ∧ pd5U 1 (prof2 0 0) = 3) ∧
    (pd5U 0 (prof2 0 1) = 0 ∧ pd5U 1 (prof2 0 1) = 5) ∧
    (pd5U 0 (prof2 1 0) = 5 ∧ pd5U 1 (prof2 1 0) = 0) ∧
    (pd5U 0 (prof2 1 1) = 1 ∧ pd5U 1 (prof2 1 1) = 1) ∧
    pd5U 0 (prof2 1 0) ≠ pdU 0 (prof2 1 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [pd5U, pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁, prisonersDilemmaU₂]

/-- In the Prisoner's Dilemma of Figure 166.1, `D` strictly dominates `C` for each player and
each player's minmax payoff is `1`, attained by the opponent playing `D` (the profile `(D, D)`
solves (143.2) for both players). -/
theorem pd5U_minmax :
    (∀ i (x : Profile (fun _ : Fin 2 => Fin 2)),
      pd5U i (Function.update x i 0) < pd5U i (Function.update x i 1)) ∧
    ∀ i, minimaxValue pd5U i = 1 ∧ IsMinmaxProfile pd5U i (prof2 1 1) := by
  obtain ⟨M, hM⟩ := def_8_3_a_finite pd5U
  have hpd : ∀ i, IsMinmaxProfile pd5U i (prof2 1 1) := by
    intro i x
    obtain ⟨a, b, rfl⟩ : ∃ a b : Fin 2, x = prof2 a b := ⟨x 0, x 1, eq_prof2 x⟩
    rw [bestReplyValue_fin2, bestReplyValue_fin2]
    fin_cases i <;> fin_cases a <;> fin_cases b <;> norm_num [pd5U]
  refine ⟨fun i x => ?_, fun i => ⟨?_, hpd i⟩⟩
  · obtain ⟨a, b, rfl⟩ : ∃ a b : Fin 2, x = prof2 a b := ⟨x 0, x 1, eq_prof2 x⟩
    fin_cases i <;> fin_cases a <;> fin_cases b <;> norm_num [pd5U]
  · rw [← bestReplyValue_eq_of_isMinmaxProfile hM (hpd i), bestReplyValue_fin2]
    fin_cases i <;> norm_num [pd5U]

end OR.MachineGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Examples of machine games and the folk theorem without complexity (O&R §9.2, pp. 165-167)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 9, §9.2, pp. 165-167: the Nash folk
theorem for the machine game with payoff-only preferences (`claim_9_2_b`), Example 166.1 and
Example 166.2. Two players `Fin 2`; book period `t` is Lean index `t - 1`; in the Prisoner's
Dilemma `C = 0`, `D = 1`.

## Tools

* `disc_le_of_bellman`, `disc_eq_of_bellman`: verification of a discounted payoff by a value
  function along the stream (Bellman inequality with slacks, and its equality case).
* `mStrategies` (the strategies a machine pair executes), `mgU_update`: `Uᵢ` after a player
  changes machine is the repeated-game payoff of the corresponding unilateral deviation;
  `payoffGame_isNE_of_isNE`.
* `outcome_machine`, `disc_le_machine`: the opponent of a machine faces a finite Markov decision
  problem on the machine's states; a value function `V` on the states satisfying the Bellman
  inequality bounds every strategy of the opponent, with a loss of at least `δᵗ e` for an action
  of slack `e` in period `t`.
* `four_le_card_of_replicate`: the four-state argument of p. 167.

## Example 166.1 (grim machine `grimM`, Figure 166.2)

(i) `example_166_1_i`: for `δ ∈ [1/2, 1)` the grim pair executes a Nash equilibrium of the
repeated game (no strategy at all gives more), so no machine raises `Uᵢ`; the threshold `1/2` is
sharp (`example_166_1_i_sharp`). (ii) `example_166_1_ii`: the one-state machine always playing `C`
generates the same path and payoffs, for every δ. (iii) `example_166_1_iii`: hence the grim pair
is not a Nash equilibrium of any machine game (Definition 165.1), for every δ. Combined:
`example_166_1`.

## Example 166.2 (machine `pmM`, Figure 167.1)

(i) `example_166_2_i`: path `(D, D)³` then `(C, C)` forever, `Uᵢ = (1 − δ)(1 + δ + δ²) + 3δ³`.
(ii) `example_166_2_ii`: under the book's condition `5 + δ + δ² + δ³ < 3 + 3δ + 3δ² + 3δ³`
(`pm_hyp_iff`: `δ + δ² + δ³ > 1`; it holds for `δ > 3/5`, `example_166_2_ii_delta`) the pair
executes a Nash equilibrium of the repeated game. (iii) `example_166_2_iii`: every machine with the
same payoff against `M` has at least four states; the proof shows that such a machine must play
the optimal action in every period (`pm_gap`, `pm_four`), and the strict inequality is needed
(`example_166_2_iii_boundary`: when `δ + δ² + δ³ = 1`, which happens for some `δ ∈ (0, 1)`, the
one-state always-`D` machine does as well). (iv) `example_166_2_iv`: `(M, M)` is a Nash equilibrium
of the lexicographic machine game, and of the additive one for every cost `γ` below
`δ³ · pmGap δ / 3`. Combined: `example_166_2`.

## Claim 9.2.b (folk theorem without complexity costs)

`claim_9_2_b`: for a strictly enforceable feasible `w` of a finite two-player game and `ε > 0`,
for all δ close to 1 the payoff-only machine game has a Nash equilibrium within `ε` of `w`. The
trigger machine of Exercise 145.1 reads whole outcomes, so it is not a Chapter 9 machine; the
equilibrium uses the opponent-reading trigger machines `oppTrigger` (`γ + 1` states), whose
behaviour against any unilateral deviation is that of the trigger strategies
(`trigPair_deviation`, the analogue of `trigger_deviation`); the δ bounds reuse the lemmas of the
proof of `proposition_145_2` (`periodic_disc_uniform`, `disc_deviation_nonpos`).

`claim_9_2_f` (p. 167: the machine-game problem is harder than finding an optimal repeated-game
strategy, and no constraint is imposed on solving it) is verbal (source map).
-/

namespace OR.MachineGames

open OR.StrategicGames OR.PerfectInformation OR.RepeatedGames Kreps.ChoicePreferenceUtility
open MWG.NoncooperativeGames MWG.MarketPower

/-! ## Value-function bounds for discounted streams -/

/-- The partial Bellman sums `(1 − δ) ∑_{k < n} δᵏ wₖ + δⁿ Vₙ` converge to the discounted payoff
of `w` when `w` and `V` are bounded. -/
theorem tendsto_bellmanSum {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) {w V : ℕ → ℝ}
    (hw : BoundedStream w) (hV : BoundedStream V) :
    Filter.Tendsto (fun n => (1 - δ) * ∑ k ∈ Finset.range n, δ ^ k * w k + δ ^ n * V n)
      Filter.atTop (nhds (discPayoff δ w)) := by
  have h1' := ((summable_disc hw h0 h1).hasSum.tendsto_sum_nat).const_mul (1 - δ)
  obtain ⟨B, hB⟩ := hV
  have h2 : Filter.Tendsto (fun n => δ ^ n * V n) Filter.atTop (nhds 0) := by
    have hg : Filter.Tendsto (fun n => δ ^ n * B) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const B
    refine squeeze_zero_norm (fun n => ?_) hg
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (hB n) (pow_nonneg h0 n)
  simpa [discPayoff] using h1'.add h2

/-- **Verification by a value function.** If along a bounded stream `w` the values `Vₜ` satisfy
the Bellman inequality `(1 − δ) wₜ + δ Vₜ₊₁ ≤ Vₜ − eₜ` with slacks `eₜ ≥ 0`, then the discounted
payoff of `w` is at most `V₀`, and falls short of it by at least `δᵗ eₜ` for every `t`. -/
theorem disc_le_of_bellman {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) {w V e : ℕ → ℝ}
    (hw : BoundedStream w) (hV : BoundedStream V) (he : ∀ t, 0 ≤ e t)
    (h : ∀ t, (1 - δ) * w t + δ * V (t + 1) ≤ V t - e t) (t : ℕ) :
    discPayoff δ w ≤ V 0 - δ ^ t * e t := by
  set S : ℕ → ℝ := fun n => (1 - δ) * ∑ k ∈ Finset.range n, δ ^ k * w k + δ ^ n * V n
    with hS
  have hstep : ∀ n, S (n + 1) ≤ S n - δ ^ n * e n := by
    intro n
    have hd : S (n + 1) - (S n - δ ^ n * e n) =
        δ ^ n * ((1 - δ) * w n + δ * V (n + 1)) - δ ^ n * (V n - e n) := by
      simp only [hS, Finset.sum_range_succ, pow_succ]
      ring
    have := mul_le_mul_of_nonneg_left (h n) (pow_nonneg h0 n)
    linarith
  have hanti : Antitone S := antitone_nat_of_succ_le fun n => (hstep n).trans
    (by linarith [mul_nonneg (pow_nonneg h0 n) (he n)])
  have hS0 : S 0 = V 0 := by simp [hS]
  calc discPayoff δ w ≤ S (t + 1) :=
        le_of_tendsto (tendsto_bellmanSum h0 h1 hw hV)
          (Filter.eventually_atTop.2 ⟨t + 1, fun m hm => hanti hm⟩)
    _ ≤ S t - δ ^ t * e t := hstep t
    _ ≤ V 0 - δ ^ t * e t := by linarith [hanti (Nat.zero_le t)]

/-- **Verification by a value function, equality case.** If `(1 − δ) wₜ + δ Vₜ₊₁ = Vₜ` for all
`t`, the discounted payoff of `w` is `V₀`. -/
theorem disc_eq_of_bellman {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) {w V : ℕ → ℝ}
    (hw : BoundedStream w) (hV : BoundedStream V)
    (h : ∀ t, (1 - δ) * w t + δ * V (t + 1) = V t) : discPayoff δ w = V 0 := by
  have hc : ∀ n, (1 - δ) * ∑ k ∈ Finset.range n, δ ^ k * w k + δ ^ n * V n = V 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← ih, Finset.sum_range_succ, pow_succ, ← h n]
      ring
  have := tendsto_bellmanSum h0 h1 hw hV
  simp only [hc] at this
  exact tendsto_nhds_unique this tendsto_const_nhds

/-! ## Playing against a machine -/

variable {A : Fin 2 → Type*}

/-- The repeated-game strategies executed by a pair of Chapter 9 machines. -/
def mStrategies {Q : Fin 2 → Type*} (M : (i : Fin 2) → MMachine A i (Q i)) : RProfile A :=
  execProfile (toRMachines M)

theorem mStrategies_apply {Q : Fin 2 → Type*} (M : (i : Fin 2) → MMachine A i (Q i))
    (i : Fin 2) (h : RHist A) : mStrategies M i h = (M i).act (h.map fun a => a (opp i)) :=
  (opponentMachine_act (opp i) (M i) h).1

/-- The outcome path of a machine pair is the outcome of the strategies it executes. -/
theorem mPath_eq_outcome {Q : Fin 2 → Type*} (M : (i : Fin 2) → MMachine A i (Q i)) :
    mPath M = outcome (mStrategies M) :=
  (def_9_2_b M).2.2.2

/-- `Uᵢ` of a profile of finite machines is the δ-discounted payoff of the executed strategies. -/
theorem mgU_eq_discValue (δ : ℝ) (u : Fin 2 → Profile A → ℝ) (P : MProfile A) (i : Fin 2) :
    mgU δ u P i = discValue δ u (mStrategies (machinesOf P)) i :=
  (payoffU_eq δ u (machinesOf P) i).2

/-- Replacing player `j`'s machine by `N` replaces his executed strategy by the one `N`
executes. -/
theorem mStrategies_update (P : MProfile A) (j : Fin 2) (N : FinMachine A j) :
    mStrategies (machinesOf (Function.update P j N)) = Function.update
      (mStrategies (machinesOf P)) j (fun h => N.2.act (h.map fun a => a (opp j))) := by
  funext i h
  rw [mStrategies_apply]
  by_cases hij : i = j
  · subst hij
    rw [Function.update_self i _ (mStrategies (machinesOf P))]
    change (Function.update P i N i).2.act _ = _
    rw [Function.update_self]
  · rw [Function.update_of_ne hij _ (mStrategies (machinesOf P)), mStrategies_apply]
    change (Function.update P j N i).2.act _ = _
    rw [Function.update_of_ne hij]
    rfl

/-- `Uⱼ` after player `j` replaces his machine by `N`. -/
theorem mgU_update (δ : ℝ) (u : Fin 2 → Profile A → ℝ) (P : MProfile A) (j : Fin 2)
    (N : FinMachine A j) (k : Fin 2) :
    mgU δ u (Function.update P j N) k = discValue δ u (Function.update
      (mStrategies (machinesOf P)) j (fun h => N.2.act (h.map fun a => a (opp j)))) k := by
  rw [mgU_eq_discValue, mStrategies_update]

/-- A Nash equilibrium of the δ-discounted repeated game executed by a profile of finite machines
is a Nash equilibrium of the machine game with payoff-only preferences. -/
theorem payoffGame_isNE_of_isNE {δ : ℝ} {u : Fin 2 → Profile A → ℝ} {B : ℝ}
    (hu : ∀ i a, |u i a| ≤ B) (h0 : 0 ≤ δ) (h1 : δ < 1) {P : MProfile A}
    (hP : IsNE (discPrefers δ) u (mStrategies (machinesOf P))) :
    (payoffGame δ u).IsNashEquilibrium P := by
  rw [payoffGame_isNE_iff]
  intro i N
  rw [mgU_update, mgU_eq_discValue]
  exact (isNE_disc_iff_discValue hu h0 h1 _).1 hP i _

/-- The state of a machine of player `i` that reads the actions of player `r`, along the outcome
path of a profile in which `i` follows the machine: `i` plays the machine's output, and the state
moves with `r`'s action. -/
theorem outcome_machine {i r : Fin 2} {Q : Type*} (M : Machine Q (A r) (A i)) (s : RProfile A)
    (hs : ∀ h, s i h = M.act (h.map fun a => a r)) (t : ℕ) :
    outcome s t i = M.out (M.state ((seqPrefix (outcome s) t).map fun a => a r)) ∧
      M.state ((seqPrefix (outcome s) (t + 1)).map fun a => a r) =
        M.trans (M.state ((seqPrefix (outcome s) t).map fun a => a r)) (outcome s t r) := by
  refine ⟨?_, ?_⟩
  · change s i (histFrom s [] t) = _
    rw [histFrom_eq, List.nil_append, hs]
    rfl
  · rw [seqPrefix_succ, List.map_append, List.map_cons, List.map_nil,
      Machine.state_append_singleton]

/-- **Verification against a machine.** Player `r` faces player `i`'s machine `M` (which reads
`r`'s actions). If `V` is a bounded function on `M`'s states such that, for every state `q` and
outcome `a` with `aᵢ = f(q)`, `(1 − δ) u_r(a) + δ V(τ(q, a_r)) ≤ V(q) − e(q, a_r)` with `e ≥ 0`,
then every strategy of `r` yields at most `V(q⁰)`, and at most `V(q⁰) − δᵗ e(qᵗ, a_rᵗ)` for each
period `t`. -/
theorem disc_le_machine {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) {u : Fin 2 → Profile A → ℝ}
    {i r : Fin 2} {B BV : ℝ} (hu : ∀ a, |u r a| ≤ B) {Q : Type*} (M : Machine Q (A r) (A i))
    (V : Q → ℝ) (hVb : ∀ q, |V q| ≤ BV) (e : Q → A r → ℝ) (he : ∀ q x, 0 ≤ e q x)
    (hV : ∀ q (a : Profile A), a i = M.out q →
      (1 - δ) * u r a + δ * V (M.trans q (a r)) ≤ V q - e q (a r))
    (s : RProfile A) (hs : ∀ h, s i h = M.act (h.map fun a => a r)) (t : ℕ) :
    discPayoff δ (fun t => u r (outcome s t)) ≤ V M.init -
      δ ^ t * e (M.state ((seqPrefix (outcome s) t).map fun a => a r)) (outcome s t r) := by
  set q : ℕ → Q := fun t => M.state ((seqPrefix (outcome s) t).map fun a => a r) with hq
  have h := disc_le_of_bellman (w := fun t => u r (outcome s t)) (V := fun t => V (q t))
    (e := fun t => e (q t) (outcome s t r)) h0 h1 ⟨B, fun t => hu _⟩ ⟨BV, fun t => hVb _⟩
    (fun t => he _ _) (fun t => by
      have hm := outcome_machine M s hs t
      simp only [hq]
      rw [hm.2]
      exact hV _ _ hm.1) t
  exact h

/-- The four-state argument of Example 166.2 (O&R, p. 167). If a machine, fed the same input `d`
three times, outputs `o` in its first three states and something else in the fourth, those four
states are distinct, so the machine has at least four states. -/
theorem four_le_card_of_replicate {R I O : Type*} [Finite R] (N : Machine R I O) (d : I) (o : O)
    (h : ∀ t, t < 3 → N.act (List.replicate t d) = o) (h3 : N.act (List.replicate 3 d) ≠ o) :
    4 ≤ Nat.card R := by
  set r : ℕ → R := fun t => N.state (List.replicate t d) with hr
  have hsucc : ∀ t, r (t + 1) = N.trans (r t) d := fun t => by
    simp only [hr, List.replicate_succ', Machine.state_append_singleton]
  have ho : ∀ t, t < 3 → N.out (r t) = o := h
  have h3' : N.out (r 3) ≠ o := h3
  have h30 : r 3 ≠ r 0 := fun e => h3' (e ▸ ho 0 (by norm_num))
  have h31 : r 3 ≠ r 1 := fun e => h3' (e ▸ ho 1 (by norm_num))
  have h32 : r 3 ≠ r 2 := fun e => h3' (e ▸ ho 2 (by norm_num))
  have h21 : r 2 ≠ r 1 := fun e =>
    h32 ((hsucc 2).trans ((congrArg (N.trans · d) e).trans (hsucc 1).symm))
  have h20 : r 2 ≠ r 0 := fun e =>
    h31 ((hsucc 2).trans ((congrArg (N.trans · d) e).trans (hsucc 0).symm))
  have h10 : r 1 ≠ r 0 := fun e =>
    h21 ((hsucc 1).trans ((congrArg (N.trans · d) e).trans (hsucc 0).symm))
  have hinj : Function.Injective fun k : Fin 4 => r k := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  simpa using Nat.card_le_card_of_injective _ hinj

/-! ## The Prisoner's Dilemma of Figure 166.1 from one player's point of view -/

/-- The action sets of the Prisoner's Dilemma: `C = 0`, `D = 1` for both players. -/
abbrev PDA : Fin 2 → Type := fun _ => Fin 2

/-- A player's payoff in Figure 166.1 as a function of his own action `x` and his opponent's
action `y`. -/
def pdTab (x y : Fin 2) : ℝ := ![![3, 0], ![5, 1]] x y

theorem pd5U_eq (k : Fin 2) (a : Profile PDA) : pd5U k a = pdTab (a k) (a (opp k)) := by
  obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, a = prof2 x y := ⟨a 0, a 1, eq_prof2 a⟩
  rcases eq_or_eq_opp 0 k with rfl | rfl
  · rw [opp_zero]
    fin_cases x <;> fin_cases y <;> norm_num [pd5U, pdTab]
  · rw [opp_opp, opp_zero]
    fin_cases x <;> fin_cases y <;> norm_num [pd5U, pdTab]

theorem pd5U_abs_le (k : Fin 2) (a : Profile PDA) : |pd5U k a| ≤ 5 := by
  rw [pd5U_eq]
  generalize a k = x
  generalize a (opp k) = y
  fin_cases x <;> fin_cases y <;> norm_num [pdTab]

theorem prof2_const (x : Fin 2) (l : Fin 2) : (prof2 x x : Profile PDA) l = x := by
  fin_cases l <;> rfl

/-- In a two-player game, an outcome is determined by player `i`'s and his opponent's
actions. -/
theorem pd_ext (i : Fin 2) {a b : Profile A} (h1 : a i = b i) (h2 : a (opp i) = b (opp i)) :
    a = b := by
  funext l
  rcases eq_or_eq_opp i l with rfl | rfl
  · exact h1
  · exact h2

/-- Player `j`'s discounted payoff in the δ-discounted repeated game is the discounted sum of his
payoffs along the outcome path. -/
theorem discValue_eq_discPayoff (δ : ℝ) (u : Fin 2 → Profile A → ℝ) (s : RProfile A)
    (j : Fin 2) : discValue δ u s j = discPayoff δ (fun t => u j (outcome s t)) :=
  rfl

/-! ## Example 166.1: the grim machine -/

/-- The machine `M` of Figure 166.2 (grim): state `0` (`𝒞`) plays `C` and stays while the
opponent plays `C`; state `1` (`𝒟`) plays `D` and is absorbing. -/
def grimM : Machine (Fin 2) (Fin 2) (Fin 2) := ⟨0, fun q => q, fun q x => ![![0, 1], ![1, 1]] q x⟩

/-- Both players use the grim machine. -/
def grimPair : (i : Fin 2) → MMachine PDA i (Fin 2) := fun _ => grimM

/-- The grim machine profile in the machine game (two states each). -/
def grimP : MProfile PDA := fun _ => ⟨2, grimM⟩

/-- The one-state machine that always plays `C`. -/
def allCM : Machine (Fin 1) (Fin 2) (Fin 2) := ⟨0, fun _ => 0, fun _ _ => 0⟩

/-- The one-state machine that always plays `C`, as a finite machine of player `i`. -/
def allCN (i : Fin 2) : FinMachine PDA i := ⟨1, allCM⟩

/-- When both players use the grim machine, both play `C` in every period. -/
theorem mPath_grimPair : mPath grimPair = fun _ => prof2 0 0 := by
  refine ((def_9_2_b_unique grimPair (fun _ _ => 0) (fun _ => prof2 0 0) (fun _ => rfl)
    (fun t i => ?_) (fun t i => ?_)).2).symm
  · fin_cases i <;> rfl
  · fin_cases i <;> decide

/-- Against the grim machine, a player who always plays `C` meets `C` in every period. -/
theorem outcome_allC_grim (i : Fin 2) (τ : RStrategy PDA (opp i)) (hτ : ∀ h, τ h = 0) :
    outcome (Function.update (mStrategies grimPair) (opp i) τ) = fun _ => prof2 0 0 := by
  set s := Function.update (mStrategies grimPair) (opp i) τ
  have hs : ∀ h, s i h = grimM.act (h.map fun a => a (opp i)) := fun h => by
    simp only [s]
    rw [Function.update_of_ne (opp_ne i).symm]
    exact mStrategies_apply _ _ _
  have hdev : ∀ t, outcome s t (opp i) = 0 := fun t => by
    change s (opp i) _ = 0
    simp only [s, Function.update_self, hτ]
  have hq : ∀ t, grimM.state ((seqPrefix (outcome s) t).map fun a => a (opp i)) = 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [(outcome_machine grimM s hs t).2, ih, hdev]; rfl
  funext t
  refine pd_ext i ?_ ?_
  · rw [(outcome_machine grimM s hs t).1, hq, prof2_const]
    rfl
  · rw [hdev, prof2_const]

/-- Player `i`'s payoff when both use the grim machine is `3` (for `0 ≤ δ < 1`). -/
theorem mgU_grimP {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (i : Fin 2) : mgU δ pd5U grimP i = 3 := by
  change discPayoff δ (fun t => pd5U i (mPath grimPair t)) = 3
  rw [mPath_grimPair]
  have : pd5U i (prof2 0 0) = 3 := by rw [pd5U_eq, prof2_const, prof2_const]; rfl
  simp only [this]
  exact discPayoff_const h0 h1 3

/-- **Example 166.1** (O&R, p. 166), part (i). For `δ ≥ 1/2` the grim machine is a best
response to itself in the δ-discounted repeated game of the Prisoner's Dilemma of Figure 166.1:
the strategy pair it executes is a Nash equilibrium of the repeated game (no strategy at all,
however complex, gives a player more than `3`), and so no finite machine gives a player a higher
payoff `Uᵢ` against the grim machine. -/
theorem example_166_1_i {δ : ℝ} (hδ : 1 / 2 ≤ δ) (h1 : δ < 1) :
    IsNE (discPrefers δ) pd5U (mStrategies grimPair) ∧ (∀ i, mgU δ pd5U grimP i = 3) ∧
      ∀ i (N : FinMachine PDA i),
        mgU δ pd5U (Function.update grimP i N) i ≤ mgU δ pd5U grimP i := by
  have h0 : 0 ≤ δ := by linarith
  have hval : ∀ j, discValue δ pd5U (mStrategies grimPair) j = 3 := fun j => by
    rw [← mgU_grimP h0 h1 j, mgU_eq_discValue]
    rfl
  have hne : IsNE (discPrefers δ) pd5U (mStrategies grimPair) := by
    rw [isNE_disc_iff_discValue (fun k a => pd5U_abs_le k a) h0 h1]
    intro j τ
    obtain ⟨i, rfl⟩ : ∃ i, j = opp i := ⟨opp j, (opp_opp j).symm⟩
    rw [hval, discValue_eq_discPayoff]
    set V : Fin 2 → ℝ := ![3, 1]
    set e : Fin 2 → Fin 2 → ℝ := fun q x =>
      V q - (1 - δ) * pdTab x (grimM.out q) - δ * V (grimM.trans q x) with he
    have hb := disc_le_machine (u := pd5U) (i := i) (r := opp i) (B := 5) (BV := 3) h0 h1
      (fun a => pd5U_abs_le _ a) grimM V
      (fun q => by fin_cases q <;> norm_num [V]) e
      (fun q x => by fin_cases q <;> fin_cases x <;> norm_num [he, V, grimM, pdTab] <;> linarith)
      (fun q a ha => by
        rw [pd5U_eq, opp_opp, ha, he]
        beta_reduce
        linarith)
      (Function.update (mStrategies grimPair) (opp i) τ)
      (fun h => by
        rw [Function.update_of_ne (opp_ne i).symm]
        exact mStrategies_apply _ _ _) 0
    simp only [pow_zero, one_mul] at hb
    refine hb.trans ?_
    have : 0 ≤ e (grimM.state ((seqPrefix (outcome (Function.update (mStrategies grimPair) (opp i)
      τ)) 0).map fun a => a (opp i))) (outcome (Function.update (mStrategies grimPair) (opp i) τ)
        0 (opp i)) := by
      change 0 ≤ e 0 _
      generalize outcome (Function.update (mStrategies grimPair) (opp i) τ) 0 (opp i) = x
      fin_cases x <;> norm_num [he, V, grimM, pdTab] <;> linarith
    change V 0 - _ ≤ 3
    have hV0 : V 0 = 3 := rfl
    linarith
  refine ⟨hne, fun i => mgU_grimP h0 h1 i, fun i N => ?_⟩
  rw [mgU_update, mgU_eq_discValue]
  exact (isNE_disc_iff_discValue (fun k a => pd5U_abs_le k a) h0 h1 _).1 hne i _

/-- **Example 166.1** (O&R, p. 166), the threshold in part (i) is sharp: for `0 ≤ δ < 1/2` the
grim machine is not a best response to itself (always playing `D` yields `5 − 4δ > 3`). -/
theorem example_166_1_i_sharp {δ : ℝ} (h0 : 0 ≤ δ) (hδ : δ < 1 / 2) :
    ¬ IsNE (discPrefers δ) pd5U (mStrategies grimPair) := by
  have h1 : δ < 1 := by linarith
  rw [isNE_disc_iff_discValue (fun k a => pd5U_abs_le k a) h0 h1]
  intro hne
  have hle := hne (opp 0) (fun _ => 1)
  set s := Function.update (mStrategies grimPair) (opp 0) (fun _ => 1)
  have hs : ∀ h, s 0 h = grimM.act (h.map fun a => a (opp 0)) := fun h => by
    simp only [s]
    rw [Function.update_of_ne (opp_ne 0).symm]
    exact mStrategies_apply _ _ _
  have hdev : ∀ t, outcome s t (opp 0) = 1 := fun t => by
    change s (opp 0) (histFrom s [] t) = 1
    simp only [s, Function.update_self]
  have hq : ∀ t, grimM.state ((seqPrefix (outcome s) (t + 1)).map fun a => a (opp 0)) = 1 := by
    intro t
    induction t with
    | zero => rw [(outcome_machine grimM s hs 0).2, hdev]; rfl
    | succ t ih => rw [(outcome_machine grimM s hs (t + 1)).2, ih, hdev]; rfl
  have hw : (fun t => pd5U (opp 0) (outcome s t)) = fun t => if t = 0 then 5 else 1 := by
    funext t
    rw [pd5U_eq, opp_opp, hdev, (outcome_machine grimM s hs t).1]
    rcases t with _ | t
    · rfl
    · rw [hq]
      rfl
  have hval : discValue δ pd5U s (opp 0) = 5 - 4 * δ := by
    rw [discValue_eq_discPayoff, hw, discPayoff_head h0 h1 ⟨5, fun t => by split_ifs <;> norm_num⟩]
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    rw [discPayoff_const h0 h1]
    norm_num
    ring
  have h3 : discValue δ pd5U (mStrategies grimPair) (opp 0) = 3 := by
    rw [← mgU_grimP h0 h1 (opp 0), mgU_eq_discValue]
    rfl
  rw [hval, h3] at hle
  linarith

/-- **Example 166.1** (O&R, p. 166), part (ii). Against the grim machine, the one-state machine
that always plays `C` generates the same outcome path (`(C, C)` in every period) as the grim
machine itself, so it gives both players the same payoffs, for every δ; and it is less complex
(one state instead of two). -/
theorem example_166_1_ii (δ : ℝ) (i : Fin 2) :
    mPath (machinesOf (Function.update grimP i (allCN i))) = mPath grimPair ∧
      (∀ k, mgU δ pd5U (Function.update grimP i (allCN i)) k = mgU δ pd5U grimP k) ∧
      complexity (allCN i) < complexity (grimP i) := by
  have hp : mPath (machinesOf (Function.update grimP i (allCN i))) = mPath grimPair := by
    rw [mPath_eq_outcome, mStrategies_update, mPath_grimPair]
    obtain ⟨k, rfl⟩ : ∃ k, i = opp k := ⟨opp i, (opp_opp i).symm⟩
    exact outcome_allC_grim k _ fun _ => rfl
  refine ⟨hp, fun k => ?_, by change 1 < 2; norm_num⟩
  change discPayoff δ (fun t => pd5U k (mPath _ t)) = discPayoff δ (fun t => pd5U k (mPath _ t))
  rw [hp]
  rfl

/-- **Example 166.1** (O&R, p. 166), part (iii). For every δ, the grim machine pair is not a Nash
equilibrium of any machine game (Definition 165.1) of the δ-discounted repeated Prisoner's
Dilemma: either player can drop the state `𝒟` without changing any payoff. -/
theorem example_166_1_iii (δ : ℝ) (G : StrategicGame (Fin 2) (FinMachine PDA))
    (hG : IsMachineGame δ pd5U G) : ¬ G.IsNashEquilibrium grimP := by
  intro hP
  have he := (example_166_1_ii δ 0).2.1 0
  exact hG.no_better_simpler hP 0 (allCN 0) ⟨he.ge, by decide, Or.inr (by decide)⟩

/-- **Example 166.1** (O&R, p. 166). For the Prisoner's Dilemma of Figure 166.1 and the grim
machine `M` (Figure 166.2): (i) there is `δ̲ < 1` (namely `1/2`) such that for every
`δ ∈ [δ̲, 1)` no strategy, and so no machine however complex, gives a player a higher payoff
than `M` against `M`; (ii) the one-state machine always playing `C` gives the same payoff against
`M`; (iii) hence `(M, M)` is not a Nash equilibrium of the machine game. -/
theorem example_166_1 :
    (∃ δ₀ < 1, ∀ δ, δ₀ ≤ δ → δ < 1 → IsNE (discPrefers δ) pd5U (mStrategies grimPair) ∧
      ∀ i (N : FinMachine PDA i),
        mgU δ pd5U (Function.update grimP i N) i ≤ mgU δ pd5U grimP i) ∧
    (∀ δ i, mgU δ pd5U (Function.update grimP i (allCN i)) i = mgU δ pd5U grimP i ∧
      complexity (allCN i) < complexity (grimP i)) ∧
    ∀ δ (G : StrategicGame (Fin 2) (FinMachine PDA)), IsMachineGame δ pd5U G →
      ¬ G.IsNashEquilibrium grimP :=
  ⟨⟨1 / 2, by norm_num, fun _ hδ h1 => ⟨(example_166_1_i hδ h1).1, (example_166_1_i hδ h1).2.2⟩⟩,
    fun δ i => ⟨(example_166_1_ii δ i).2.1 i, (example_166_1_ii δ i).2.2⟩,
    fun δ G hG => example_166_1_iii δ G hG⟩

/-! ## Example 166.2: a machine that displays its ability to punish -/

/-- The machine `M` of Figure 167.1. States `P1, P2, P3, R` are `0, 1, 2, 3`; `P1, P2, P3` play
`D` and `R` plays `C`. On `D` the machine moves `P1 → P2 → P3 → R` and `R → P1`; on `C` it moves
`Pₖ → P1` and stays in `R`. -/
def pmM : Machine (Fin 4) (Fin 2) (Fin 2) :=
  ⟨0, ![1, 1, 1, 0], fun q x => ![![0, 1], ![0, 2], ![0, 3], ![3, 0]] q x⟩

/-- Both players use the machine of Figure 167.1. -/
def pmPair : (i : Fin 2) → MMachine PDA i (Fin 4) := fun _ => pmM

/-- The profile of Figure 167.1 machines in the machine game (four states each). -/
def pmP : MProfile PDA := fun _ => ⟨4, pmM⟩

/-- The state of each machine in (Lean) period `t` when both use `M`: `P1, P2, P3`, then `R`. -/
def pmState (t : ℕ) : Fin 4 := ⟨min t 3, by omega⟩

theorem pmState_of_ge {t : ℕ} (ht : 3 ≤ t) : pmState t = 3 := by
  unfold pmState
  ext
  change min t 3 = 3
  omega

theorem pm_cases (t : ℕ) : t = 0 ∨ t = 1 ∨ t = 2 ∨ 3 ≤ t := by omega

/-- When both players follow `M`, each machine moves on the action it plays itself. -/
theorem pmState_succ (t : ℕ) :
    pmState (t + 1) = pmM.trans (pmState t) (pmM.out (pmState t)) := by
  rcases pm_cases t with rfl | rfl | rfl | ht
  · decide
  · decide
  · decide
  · rw [pmState_of_ge ht, pmState_of_ge (by omega)]
    decide

theorem pmM_out_pmState (t : ℕ) : pmM.out (pmState t) = if t < 3 then 1 else 0 := by
  rcases pm_cases t with rfl | rfl | rfl | ht
  · decide
  · decide
  · decide
  · rw [pmState_of_ge ht]
    simp only [show ¬ t < 3 by omega, ↓reduceIte]
    decide

/-- When both players use `M`, both play `pmM.out (pmState t)` in period `t`. -/
theorem mPath_pmPair (t : ℕ) :
    mPath pmPair t = prof2 (pmM.out (pmState t)) (pmM.out (pmState t)) := by
  have h := (def_9_2_b_unique pmPair (fun t _ => pmState t)
    (fun t => prof2 (pmM.out (pmState t)) (pmM.out (pmState t))) (fun _ => rfl)
    (fun t i => prof2_const _ i) (fun t i => by
      change pmState (t + 1) = pmM.trans (pmState t) _
      rw [prof2_const, pmState_succ])).2
  rw [← h]

/-- The values `V(q)` of the states of `M` for the opponent's best response. -/
def pmV (δ : ℝ) : Fin 4 → ℝ := ![1 + 2 * δ ^ 3, 1 + 2 * δ ^ 2, 1 + 2 * δ, 3]

/-- The slack in the Bellman inequality at state `q` and action `x`. -/
def pmE (δ : ℝ) (q : Fin 4) (x : Fin 2) : ℝ :=
  pmV δ q - (1 - δ) * pdTab x (pmM.out q) - δ * pmV δ (pmM.trans q x)

/-- The least slack of a suboptimal action. -/
def pmGap (δ : ℝ) : ℝ := min (1 - δ) (2 * (1 - δ) * (δ + δ ^ 2 + δ ^ 3 - 1))

theorem pmE_out (δ : ℝ) (q : Fin 4) : pmE δ q (pmM.out q) = 0 := by
  fin_cases q <;> simp [pmE, pmV, pmM, pdTab] <;> ring

theorem pmE_ge {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (q : Fin 4) (x : Fin 2) (hx : x ≠ pmM.out q) :
    pmGap δ ≤ pmE δ q x := by
  have k1 : 0 ≤ 1 - δ := by linarith
  have k2 : 0 ≤ δ ^ 2 * (1 - δ ^ 2) := mul_nonneg (sq_nonneg δ) (by nlinarith)
  have k3 : 0 ≤ δ * (1 - δ ^ 3) := mul_nonneg h0 (by nlinarith [pow_le_one₀ h0 h1.le (n := 3)])
  have k4 : 0 ≤ δ ^ 3 * (1 - δ) := mul_nonneg (pow_nonneg h0 3) k1
  fin_cases q <;> fin_cases x
  all_goals first | exact (hx (by decide)).elim | skip
  · refine (min_le_left _ _).trans ?_
    simp [pmE, pmV, pmM, pdTab]
    nlinarith
  · refine (min_le_left _ _).trans ?_
    simp [pmE, pmV, pmM, pdTab]
    nlinarith
  · refine (min_le_left _ _).trans ?_
    simp [pmE, pmV, pmM, pdTab]
    nlinarith
  · refine (min_le_right _ _).trans (le_of_eq ?_)
    simp [pmE, pmV, pmM, pdTab]
    ring

theorem pmGap_pos {δ : ℝ} (h1 : δ < 1) (hs : 1 < δ + δ ^ 2 + δ ^ 3) : 0 < pmGap δ :=
  lt_min (by linarith) (mul_pos (by linarith) (by linarith))

theorem pmE_nonneg {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (hs : 1 < δ + δ ^ 2 + δ ^ 3) (q : Fin 4)
    (x : Fin 2) : 0 ≤ pmE δ q x := by
  by_cases hx : x = pmM.out q
  · rw [hx, pmE_out]
  · exact (pmGap_pos h1 hs).le.trans (pmE_ge h0 h1 q x hx)

theorem pmV_abs {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (q : Fin 4) : |pmV δ q| ≤ 3 := by
  have p1 := pow_le_one₀ h0 h1.le (n := 2)
  have p2 := pow_le_one₀ h0 h1.le (n := 3)
  have p3 := pow_nonneg h0 2
  have p4 := pow_nonneg h0 3
  rw [abs_le]
  fin_cases q <;> simp [pmV] <;> constructor <;> nlinarith

/-- The book's condition `5 + δ + δ² + δ³ < 3 + 3δ + 3δ² + 3δ³` is `δ + δ² + δ³ > 1`. -/
theorem pm_hyp_iff (δ : ℝ) :
    5 + δ + δ ^ 2 + δ ^ 3 < 3 + 3 * δ + 3 * δ ^ 2 + 3 * δ ^ 3 ↔ 1 < δ + δ ^ 2 + δ ^ 3 := by
  constructor <;> intro h <;> linarith

/-- Each player's payoff when both use `M` is `V(P1) = 1 + 2δ³`. -/
theorem mgU_pmP {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (i : Fin 2) :
    mgU δ pd5U pmP i = pmV δ 0 := by
  change discPayoff δ (fun t => pd5U i (mPath pmPair t)) = pmV δ (pmState 0)
  refine disc_eq_of_bellman (V := fun t => pmV δ (pmState t)) h0 h1
    ⟨5, fun t => pd5U_abs_le _ _⟩ ⟨3, fun t => pmV_abs h0 h1 _⟩ fun t => ?_
  have := pmE_out δ (pmState t)
  rw [pmE, ← pmState_succ] at this
  simp only [mPath_pmPair, pd5U_eq, prof2_const]
  linarith

theorem discValue_pmPair {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (i : Fin 2) :
    discValue δ pd5U (mStrategies pmPair) i = pmV δ 0 := by
  rw [← mgU_pmP h0 h1 i, mgU_eq_discValue]
  rfl

/-- Against `M`, any strategy of the opponent yields at most `V(P1)`, and at most
`V(P1) − δᵗ e(qᵗ, aᵗ)` for each period `t`, where `e` is the slack of his period-`t` action. -/
theorem pm_bound {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (hs : 1 < δ + δ ^ 2 + δ ^ 3) (i : Fin 2)
    (τ : RStrategy PDA (opp i)) (t : ℕ) :
    discValue δ pd5U (Function.update (mStrategies pmPair) (opp i) τ) (opp i) ≤ pmV δ 0 -
      δ ^ t * pmE δ (pmM.state ((seqPrefix (outcome (Function.update (mStrategies pmPair)
        (opp i) τ)) t).map fun a => a (opp i)))
        (outcome (Function.update (mStrategies pmPair) (opp i) τ) t (opp i)) := by
  rw [discValue_eq_discPayoff]
  exact disc_le_machine (i := i) (r := opp i) (B := 5) (BV := 3) h0 h1 (fun a => pd5U_abs_le _ a)
    pmM (pmV δ) (pmV_abs h0 h1) (pmE δ) (pmE_nonneg h0 h1 hs)
    (fun q a ha => by
      rw [pd5U_eq, opp_opp, ha, pmE]
      linarith)
    _ (fun h => by
      rw [Function.update_of_ne (opp_ne i).symm]
      exact mStrategies_apply _ _ _) t

/-- The four-state argument of Example 166.2 (O&R, p. 167): if, against `M`, a machine `N`
plays the optimal action (`D` in `P1, P2, P3`, `C` in `R`) in each of the first four periods,
then `N` has at least four states. -/
theorem pm_four (i : Fin 2) (N : FinMachine PDA (opp i))
    (h : ∀ t, t ≤ 3 → outcome (Function.update (mStrategies pmPair) (opp i)
      (fun h => N.2.act (h.map fun a => a (opp (opp i))))) t (opp i) =
      pmM.out (pmM.state ((seqPrefix (outcome (Function.update (mStrategies pmPair) (opp i)
        (fun h => N.2.act (h.map fun a => a (opp (opp i)))))) t).map fun a => a (opp i)))) :
    4 ≤ complexity N := by
  set s := Function.update (mStrategies pmPair) (opp i)
    (fun h => N.2.act (h.map fun a => a (opp (opp i))))
  have hs : ∀ h, s i h = pmM.act (h.map fun a => a (opp i)) := fun h => by
    simp only [s]
    rw [Function.update_of_ne (opp_ne i).symm]
    exact mStrategies_apply _ _ _
  have hq : ∀ t, t ≤ 3 →
      pmM.state ((seqPrefix (outcome s) t).map fun a => a (opp i)) = pmState t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      rw [(outcome_machine pmM s hs t).2, h t (by omega), ih (by omega), pmState_succ]
  have hxi : ∀ t, t < 3 → outcome s t i = 1 := fun t ht => by
    rw [(outcome_machine pmM s hs t).1, hq t (by omega), pmM_out_pmState]
    simp only [ht, ↓reduceIte]
  have hlist : ∀ t, t ≤ 3 →
      (seqPrefix (outcome s) t).map (fun a => a (opp (opp i))) = List.replicate t 1 := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      rw [seqPrefix_succ, List.map_append, ih (by omega), List.replicate_succ', List.map_cons,
        List.map_nil, opp_opp, hxi t (by omega)]
  have hact : ∀ t, t ≤ 3 → N.2.act (List.replicate t 1) = outcome s t (opp i) := fun t ht => by
    change _ = s (opp i) (histFrom s [] t)
    rw [histFrom_eq, List.nil_append]
    simp only [s, Function.update_self]
    exact (congrArg N.2.act (hlist t ht)).symm
  have key := four_le_card_of_replicate N.2 1 1
    (fun t ht => by rw [hact t (by omega), h t (by omega), hq t (by omega), pmM_out_pmState]
                    simp only [ht, ↓reduceIte])
    (by rw [hact 3 le_rfl, h 3 le_rfl, hq 3 le_rfl]; change pmM.out (pmState 3) ≠ (1 : Fin 2)
        decide)
  simpa [complexity] using key

/-- Against `M`, a machine with fewer than four states falls short of `V(P1)` by at least
`δ³ · pmGap δ`. -/
theorem pm_gap {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (hs : 1 < δ + δ ^ 2 + δ ^ 3) (i : Fin 2)
    (N : FinMachine PDA (opp i)) (hN : complexity N < 4) :
    mgU δ pd5U (Function.update pmP (opp i) N) (opp i) ≤ pmV δ 0 - δ ^ 3 * pmGap δ := by
  rw [mgU_update]
  change discValue δ pd5U (Function.update (mStrategies pmPair) (opp i)
    (fun h => N.2.act (h.map fun a => a (opp (opp i))))) (opp i) ≤ _
  by_contra hc
  refine absurd (pm_four i N fun t ht => ?_) (by omega)
  by_contra hne
  have hb := pm_bound h0 h1 hs i (fun h => N.2.act (h.map fun a => a (opp (opp i)))) t
  have hge := pmE_ge h0 h1 _ _ hne
  have hp : δ ^ 3 ≤ δ ^ t := pow_le_pow_of_le_one h0 h1.le ht
  have hg := (pmGap_pos h1 hs).le
  apply hc
  refine hb.trans ?_
  nlinarith [mul_le_mul hp hge hg (pow_nonneg h0 t)]

/-- Against `M`, no machine gives more than `V(P1)`. -/
theorem pm_le {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (hs : 1 < δ + δ ^ 2 + δ ^ 3) (i : Fin 2)
    (N : FinMachine PDA (opp i)) :
    mgU δ pd5U (Function.update pmP (opp i) N) (opp i) ≤ pmV δ 0 := by
  rw [mgU_update]
  have hb := pm_bound h0 h1 hs i (fun h => N.2.act (h.map fun a => a (opp (opp i)))) 0
  simp only [pow_zero, one_mul] at hb
  exact hb.trans (sub_le_self _ (pmE_nonneg h0 h1 hs _ _))

/-- **Example 166.2** (O&R, pp. 166-167), part (i). If both players use the machine `M` of
Figure 167.1, the outcome is `(D, D)` in periods 1-3 and `(C, C)` afterwards, so each player's
payoff sequence is `(1, 1, 1, 3, 3, …)` and `Uᵢ(M, M) = (1 − δ)(1 + δ + δ²) + 3δ³`. -/
theorem example_166_2_i :
    (∀ t, mPath pmPair t = if t < 3 then prof2 1 1 else prof2 0 0) ∧
    (∀ i t, pd5U i (mPath pmPair t) = if t < 3 then 1 else 3) ∧
    ∀ δ, 0 ≤ δ → δ < 1 → ∀ i, mgU δ pd5U pmP i = (1 - δ) * (1 + δ + δ ^ 2) + 3 * δ ^ 3 := by
  have hp : ∀ t, mPath pmPair t = if t < 3 then prof2 1 1 else prof2 0 0 := fun t => by
    rw [mPath_pmPair, pmM_out_pmState]
    split_ifs <;> rfl
  refine ⟨hp, fun i t => ?_, fun δ h0 h1 i => ?_⟩
  · rw [hp]
    split_ifs
    · rw [pd5U_eq, prof2_const, prof2_const]
      rfl
    · rw [pd5U_eq, prof2_const, prof2_const]
      rfl
  · rw [mgU_pmP h0 h1]
    simp [pmV]
    ring

/-- **Example 166.2** (O&R, p. 167), part (ii). If `5 + δ + δ² + δ³ < 3 + 3δ + 3δ² + 3δ³`, no
strategy of the repeated game, and so no machine however complex, gives a player a higher payoff
than `M` against `M`: the strategy pair executed by `(M, M)` is a Nash equilibrium of the
δ-discounted repeated game. -/
theorem example_166_2_ii {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    (hδ : 5 + δ + δ ^ 2 + δ ^ 3 < 3 + 3 * δ + 3 * δ ^ 2 + 3 * δ ^ 3) :
    IsNE (discPrefers δ) pd5U (mStrategies pmPair) ∧ ∀ i (N : FinMachine PDA i),
      mgU δ pd5U (Function.update pmP i N) i ≤ mgU δ pd5U pmP i := by
  have hs := (pm_hyp_iff δ).1 hδ
  refine ⟨?_, fun j N => ?_⟩
  · rw [isNE_disc_iff_discValue (fun k a => pd5U_abs_le k a) h0 h1]
    intro j τ
    obtain ⟨i, rfl⟩ : ∃ i, j = opp i := ⟨opp j, (opp_opp j).symm⟩
    rw [discValue_pmPair h0 h1]
    have hb := pm_bound h0 h1 hs i τ 0
    simp only [pow_zero, one_mul] at hb
    exact hb.trans (sub_le_self _ (pmE_nonneg h0 h1 hs _ _))
  · obtain ⟨i, rfl⟩ : ∃ i, j = opp i := ⟨opp j, (opp_opp j).symm⟩
    rw [mgU_pmP h0 h1]
    exact pm_le h0 h1 hs i N

/-- The condition of Example 166.2 holds for all `δ ∈ (3/5, 1)` ("δ close enough to 1"). -/
theorem example_166_2_ii_delta :
    ∃ δ₀ : ℝ, δ₀ < 1 ∧ ∀ δ : ℝ, δ₀ < δ → δ < 1 →
      5 + δ + δ ^ 2 + δ ^ 3 < 3 + 3 * δ + 3 * δ ^ 2 + 3 * δ ^ 3 := by
  refine ⟨3 / 5, by norm_num, fun δ hδ _ => (pm_hyp_iff δ).2 ?_⟩
  nlinarith [mul_pos (by linarith : (0 : ℝ) < δ) (by linarith : (0 : ℝ) < δ)]

theorem pm_pos {δ : ℝ} (h0 : 0 ≤ δ) (hs : 1 < δ + δ ^ 2 + δ ^ 3) : 0 < δ := by
  rcases h0.lt_or_eq with h | h
  · exact h
  · subst h
    norm_num at hs

/-- **Example 166.2** (O&R, p. 167), part (iii). If `5 + δ + δ² + δ³ < 3 + 3δ + 3δ² + 3δ³`, every
machine of a player that achieves the payoff `Uᵢ(M, M)` against `M` has at least four states. -/
theorem example_166_2_iii {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    (hδ : 5 + δ + δ ^ 2 + δ ^ 3 < 3 + 3 * δ + 3 * δ ^ 2 + 3 * δ ^ 3) (j : Fin 2)
    (N : FinMachine PDA j) (h : mgU δ pd5U (Function.update pmP j N) j = mgU δ pd5U pmP j) :
    4 ≤ complexity N := by
  have hs := (pm_hyp_iff δ).1 hδ
  obtain ⟨i, rfl⟩ : ∃ i, j = opp i := ⟨opp j, (opp_opp j).symm⟩
  by_contra hN
  have hg := pm_gap h0 h1 hs i N (by omega)
  rw [h, mgU_pmP h0 h1] at hg
  nlinarith [mul_pos (pow_pos (pm_pos h0 hs) 3) (pmGap_pos h1 hs)]

/-- **Example 166.2** (O&R, p. 167), part (iv). If `5 + δ + δ² + δ³ < 3 + 3δ + 3δ² + 3δ³`, then
`(M, M)` is a Nash equilibrium of the machine game with lexicographic preferences, and of the
machine game with additive preferences `Uᵢ − γ c(Mᵢ)` whenever the cost `γ > 0` of a state is
small enough (given δ). -/
theorem example_166_2_iv {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    (hδ : 5 + δ + δ ^ 2 + δ ^ 3 < 3 + 3 * δ + 3 * δ ^ 2 + 3 * δ ^ 3) :
    (lexGame δ pd5U).IsNashEquilibrium pmP ∧
      ∃ γ₀ > 0, ∀ γ, 0 < γ → γ < γ₀ → (additiveGame δ pd5U γ).IsNashEquilibrium pmP := by
  have hs := (pm_hyp_iff δ).1 hδ
  have hg0 := mul_pos (pow_pos (pm_pos h0 hs) 3) (pmGap_pos h1 hs)
  refine ⟨?_, δ ^ 3 * pmGap δ / 3, by positivity, fun γ hγ hγ0 => ?_⟩
  · rw [lexGame_isNE_iff]
    intro j N
    refine ⟨(example_166_2_ii h0 h1 hδ).2 j N, fun he => ?_⟩
    exact example_166_2_iii h0 h1 hδ j N he
  · rw [additiveGame_isNE_iff]
    intro j N
    obtain ⟨i, rfl⟩ : ∃ i, j = opp i := ⟨opp j, (opp_opp j).symm⟩
    change _ ≤ mgU δ pd5U pmP (opp i) - γ * ((4 : ℕ) : ℝ)
    rw [mgU_pmP h0 h1]
    have hc1 : (1 : ℝ) ≤ complexity N := by exact_mod_cast (def_9_2_c N pmM).2.1
    by_cases hN : 4 ≤ complexity N
    · have hc : (4 : ℝ) ≤ complexity N := by exact_mod_cast hN
      have := pm_le h0 h1 hs i N
      push_cast
      nlinarith
    · have := pm_gap h0 h1 hs i N (by omega)
      push_cast
      nlinarith

/-- The one-state machine that always plays `D`. -/
def allDM : Machine (Fin 1) (Fin 2) (Fin 2) := ⟨0, fun _ => 1, fun _ _ => 0⟩

/-- The one-state machine that always plays `D`, as a finite machine of player `i`. -/
def allDN (i : Fin 2) : FinMachine PDA i := ⟨1, allDM⟩

/-- **Example 166.2** (O&R, p. 167): the strict inequality is needed in part (iii). There is
`δ ∈ (0, 1)` with `δ + δ² + δ³ = 1` (equality in the book's condition), and for every such δ the
one-state machine that always plays `D` gives the same payoff as `M` against `M`, so `(M, M)` is
not a Nash equilibrium of the lexicographic machine game. -/
theorem example_166_2_iii_boundary :
    (∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ δ + δ ^ 2 + δ ^ 3 = 1) ∧
    ∀ δ : ℝ, 0 ≤ δ → δ < 1 → δ + δ ^ 2 + δ ^ 3 = 1 → ∀ j,
      mgU δ pd5U (Function.update pmP j (allDN j)) j = mgU δ pd5U pmP j ∧
        complexity (allDN j) < complexity (pmP j) ∧ ¬ (lexGame δ pd5U).IsNashEquilibrium pmP := by
  refine ⟨?_, fun δ h0 h1 hb j => ?_⟩
  · have hc : ContinuousOn (fun δ : ℝ => δ + δ ^ 2 + δ ^ 3) (Set.Icc 0 1) :=
      (by fun_prop : Continuous fun δ : ℝ => δ + δ ^ 2 + δ ^ 3).continuousOn
    obtain ⟨δ, ⟨hl, hr⟩, hδ⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1) hc
      (show (1 : ℝ) ∈ Set.Ioo _ _ by norm_num)
    exact ⟨δ, hl, hr, hδ⟩
  have heq : ∀ k, mgU δ pd5U (Function.update pmP k (allDN k)) k = mgU δ pd5U pmP k := by
    intro k
    obtain ⟨i, rfl⟩ : ∃ i, k = opp i := ⟨opp k, (opp_opp k).symm⟩
    rw [mgU_update, mgU_pmP h0 h1]
    set s := Function.update (mStrategies (machinesOf pmP)) (opp i)
      (fun h => (allDN (opp i)).2.act (h.map fun a => a (opp (opp i))))
    have hs : ∀ h, s i h = pmM.act (h.map fun a => a (opp i)) := fun h => by
      simp only [s]
      rw [Function.update_of_ne (opp_ne i).symm]
      exact mStrategies_apply _ _ _
    have hdev : ∀ t, outcome s t (opp i) = 1 := fun t => by
      change s (opp i) (histFrom s [] t) = 1
      simp only [s, Function.update_self]
      rfl
    rw [discValue_eq_discPayoff]
    refine disc_eq_of_bellman (V := fun t => pmV δ (pmM.state ((seqPrefix (outcome s) t).map
      fun a => a (opp i)))) h0 h1 ⟨5, fun t => pd5U_abs_le _ _⟩ ⟨3, fun t => pmV_abs h0 h1 _⟩
      fun t => ?_
    have hm := outcome_machine pmM s hs t
    rw [hm.2, pd5U_eq, opp_opp, hm.1, hdev]
    generalize pmM.state ((seqPrefix (outcome s) t).map fun a => a (opp i)) = q
    have hk : 2 - 4 * δ + 2 * δ ^ 4 = 0 := by
      have := congrArg (fun z => 2 * (1 - δ) * z) hb
      beta_reduce at this
      linear_combination -this
    fin_cases q <;> simp [pmV, pmM, pdTab] <;> nlinarith
  refine ⟨heq j, by change 1 < 4; norm_num, fun hne => ?_⟩
  have := ((lexGame_isNE_iff δ pd5U pmP).1 hne 0 (allDN 0)).2 (heq 0)
  exact absurd this (by change ¬ 4 ≤ 1; norm_num)

/-- **Example 166.2** (O&R, pp. 166-167). For the Prisoner's Dilemma of Figure 166.1 and the
machine `M` of Figure 167.1: there is `δ̲ < 1` such that for every `δ ∈ (δ̲, 1)` no machine gives
a player a higher payoff than `M` against `M`, every machine achieving the same payoff has at
least four states, and so `(M, M)` is a Nash equilibrium of the lexicographic machine game and of
every additive machine game with a small enough cost of states. -/
theorem example_166_2 :
    ∃ δ₀ : ℝ, δ₀ < 1 ∧ ∀ δ : ℝ, δ₀ < δ → δ < 1 →
      (∀ i (N : FinMachine PDA i), mgU δ pd5U (Function.update pmP i N) i ≤ mgU δ pd5U pmP i ∧
        (mgU δ pd5U (Function.update pmP i N) i = mgU δ pd5U pmP i → 4 ≤ complexity N)) ∧
      (lexGame δ pd5U).IsNashEquilibrium pmP ∧
      ∃ γ₀ > 0, ∀ γ, 0 < γ → γ < γ₀ → (additiveGame δ pd5U γ).IsNashEquilibrium pmP := by
  obtain ⟨δ₀, hδ₀, h⟩ := example_166_2_ii_delta
  refine ⟨max δ₀ 0, max_lt hδ₀ (by norm_num), fun δ hδ h1 => ?_⟩
  have h0 : 0 ≤ δ := (le_max_right _ _).trans hδ.le
  have hb := h δ ((le_max_left _ _).trans_lt hδ) h1
  exact ⟨fun i N => ⟨(example_166_2_ii h0 h1 hb).2 i N, example_166_2_iii h0 h1 hb i N⟩,
    example_166_2_iv h0 h1 hb⟩

/-! ## Claim 9.2.b: the Nash folk theorem for the payoff-only machine game -/

open Classical in
/-- The opponent-reading trigger machine of player `i` for the cycle `c` (the Chapter 9 version
of Exercise 145.1's machine): states `some k` (`Norm_k`, `k < γ`) and `none` (punishment);
`Norm_k` plays `cᵏᵢ` and moves to `Norm_{k+1 mod γ}` if the opponent played `cᵏⱼ`, to
punishment otherwise; punishment plays `i`'s part of the minmax profile against `j` and is
absorbing. It has `γ + 1` states. -/
noncomputable def oppTrigger [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : Fin 2 → Profile A → ℝ) {γ : ℕ} (hγ : 0 < γ) (c : Fin γ → Profile A) (i : Fin 2) :
    MMachine A i (Option (Fin γ)) where
  init := some ⟨0, hγ⟩
  out q := q.elim (punish u (opp i) i) fun k => c k i
  trans q x := q.bind fun k =>
    if x = c k (opp i) then some ⟨(k.1 + 1) % γ, Nat.mod_lt _ hγ⟩ else none

/-- While the opponent has followed the cycle, the trigger machine is in `Norm_{t mod γ}`. -/
theorem oppTrigger_state_on [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : Fin 2 → Profile A → ℝ) {γ : ℕ} (hγ : 0 < γ) (c : Fin γ → Profile A) (i : Fin 2)
    (s : RProfile A) (hs : ∀ h, s i h = (oppTrigger u hγ c i).act (h.map fun a => a (opp i)))
    (t : ℕ) (h : ∀ k, k < t → outcome s k (opp i) = cyclePath hγ c k (opp i)) :
    (oppTrigger u hγ c i).state ((seqPrefix (outcome s) t).map fun a => a (opp i)) =
      some ⟨t % γ, Nat.mod_lt _ hγ⟩ := by
  induction t with
  | zero => simp [Machine.state, oppTrigger, Nat.zero_mod]
  | succ t ih =>
    rw [(outcome_machine _ s hs t).2, ih (fun k hk => h k (by omega))]
    have ht := h t (by omega)
    simp only [cyclePath] at ht
    simp [oppTrigger, ht, Nat.mod_add_mod]

/-- Once the opponent has deviated from the cycle, the trigger machine is in the punishment
state. -/
theorem oppTrigger_state_off [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : Fin 2 → Profile A → ℝ) {γ : ℕ} (hγ : 0 < γ) (c : Fin γ → Profile A) (i : Fin 2)
    (s : RProfile A) (hs : ∀ h, s i h = (oppTrigger u hγ c i).act (h.map fun a => a (opp i)))
    (t : ℕ) (h : ∃ k, k < t ∧ outcome s k (opp i) ≠ cyclePath hγ c k (opp i)) :
    (oppTrigger u hγ c i).state ((seqPrefix (outcome s) t).map fun a => a (opp i)) = none := by
  induction t with
  | zero => obtain ⟨k, hk, -⟩ := h; omega
  | succ t ih =>
    rw [(outcome_machine _ s hs t).2]
    by_cases h' : ∃ k, k < t ∧ outcome s k (opp i) ≠ cyclePath hγ c k (opp i)
    · rw [ih h']
      rfl
    · push Not at h'
      obtain ⟨k, hk, hne⟩ := h
      have hkt : k = t := by
        by_contra hkt
        exact hne (h' k (by omega))
      subst hkt
      rw [oppTrigger_state_on u hγ c i s hs k h']
      simp only [cyclePath] at hne
      simp [oppTrigger, hne]

/-- The pair of opponent-reading trigger machines. -/
noncomputable def trigPair [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : Fin 2 → Profile A → ℝ) {γ : ℕ} (hγ : 0 < γ) (c : Fin γ → Profile A) :
    (i : Fin 2) → MMachine A i (Option (Fin γ)) :=
  fun i => oppTrigger u hγ c i

/-- The pair of trigger machines follows the cycle. -/
theorem outcome_trigPair [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : Fin 2 → Profile A → ℝ) {γ : ℕ} (hγ : 0 < γ) (c : Fin γ → Profile A) :
    outcome (mStrategies (trigPair u hγ c)) = cyclePath hγ c := by
  set s := mStrategies (trigPair u hγ c)
  have key : ∀ t, ∀ k, k < t → outcome s k = cyclePath hγ c k := by
    intro t
    induction t with
    | zero => intro k hk; omega
    | succ t ih =>
      intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact ih k hk
      · funext l
        have hl := (outcome_machine (oppTrigger u hγ c l) s
          (fun h => mStrategies_apply _ l h) k).1
        rw [hl, oppTrigger_state_on u hγ c l s (fun h => mStrategies_apply _ l h) k
          (fun m hm => by rw [ih m hm])]
        rfl
  funext t
  exact key (t + 1) t (by omega)

/-- **Deviations from the trigger machines.** If player `opp i` deviates (strategy `τ`) against
player `i`'s trigger machine, either the outcome path is still the cycle path, or there is a first
period `t₀` before which it is the cycle path, and after which the deviator receives at most his
minmax payoff in every period. -/
theorem trigPair_deviation [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : Fin 2 → Profile A → ℝ) {γ : ℕ} (hγ : 0 < γ) (c : Fin γ → Profile A) (i : Fin 2)
    (τ : RStrategy A (opp i)) :
    (∀ t, outcome (Function.update (mStrategies (trigPair u hγ c)) (opp i) τ) t =
      cyclePath hγ c t) ∨
    ∃ t₀, (∀ k, k < t₀ → outcome (Function.update (mStrategies (trigPair u hγ c)) (opp i) τ) k =
      cyclePath hγ c k) ∧ ∀ t, t₀ < t →
        u (opp i) (outcome (Function.update (mStrategies (trigPair u hγ c)) (opp i) τ) t) ≤
          minimaxValue u (opp i) := by
  classical
  set s := Function.update (mStrategies (trigPair u hγ c)) (opp i) τ
  have hs : ∀ h, s i h = (oppTrigger u hγ c i).act (h.map fun a => a (opp i)) := fun h => by
    simp only [s]
    rw [Function.update_of_ne (opp_ne i).symm]
    exact mStrategies_apply _ _ _
  have hon : ∀ t, (∀ k, k < t → outcome s k (opp i) = cyclePath hγ c k (opp i)) →
      outcome s t i = cyclePath hγ c t i := fun t h => by
    rw [(outcome_machine _ s hs t).1, oppTrigger_state_on u hγ c i s hs t h]
    rfl
  by_cases hall : ∀ t, outcome s t (opp i) = cyclePath hγ c t (opp i)
  · exact Or.inl fun t => pd_ext i (hon t fun k _ => hall k) (hall t)
  · right
    push Not at hall
    refine ⟨Nat.find hall, fun k hk => ?_, fun t ht => ?_⟩
    · have hag : ∀ m, m < k → outcome s m (opp i) = cyclePath hγ c m (opp i) :=
        fun m hm => not_not.1 (Nat.find_min hall (by omega))
      exact pd_ext i (hon k hag) (not_not.1 (Nat.find_min hall hk))
    · have hoff := oppTrigger_state_off u hγ c i s hs t ⟨_, ht, Nat.find_spec hall⟩
      have hxt : outcome s t = Function.update (punish u (opp i)) (opp i) (outcome s t (opp i)) :=
        pd_ext i (by
          rw [Function.update_of_ne (opp_ne i).symm, (outcome_machine _ s hs t).1, hoff]
          rfl) (by rw [Function.update_self])
      rw [hxt]
      exact u_update_punish_le u (opp i) _

/-- **Claim** (O&R, §9.2, p. 165). If each player cares only about his payoff `Uᵢ` in the
δ-discounted repeated game, the machine game has the conclusion of the Nash folk theorem
(Proposition 145.2), since the trigger strategies can be implemented by finite machines: for a
strictly enforceable feasible payoff profile `w` of a finite two-player game and every `ε > 0`
there is `δ̲ < 1` such that for every `δ ∈ (δ̲, 1)` the payoff-only machine game has a Nash
equilibrium (a pair of opponent-reading trigger machines, `oppTrigger`) whose payoff profile is
within `ε` of `w`; the strategies it executes are a Nash equilibrium of the repeated game. -/
theorem claim_9_2_b [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (u : Fin 2 → Profile A → ℝ)
    {w : Fin 2 → ℝ} (hf : IsFeasible u w) (he : IsStrictlyEnforceable u w) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ₀ : ℝ, δ₀ < 1 ∧ ∀ δ : ℝ, δ₀ < δ → δ < 1 → ∃ P : MProfile A,
      (payoffGame δ u).IsNashEquilibrium P ∧ IsNE (discPrefers δ) u (mStrategies (machinesOf P)) ∧
        ∀ i, |mgU δ u P i - w i| < ε := by
  obtain ⟨β, hγ, hw⟩ := (isFeasible_iff_nat u w).1 hf
  obtain ⟨c, -, havg, -⟩ := claim_8_5_a u β hγ
  obtain ⟨M₁, hM₁⟩ := def_8_3_a_finite u
  set M := max M₁ 0
  have hM : ∀ i a, |u i a| ≤ M := fun i a => (hM₁ i a).trans (le_max_left _ _)
  set p := cyclePath hγ c with hp
  have hper : ∀ i t, u i (p (t + ∑ a, β a)) = u i (p t) := fun i t => by
    rw [hp, cyclePath_add]
  have hS : ∀ i, (∑ t ∈ Finset.range (∑ a, β a), u i (p t)) / ((∑ a, β a : ℕ) : ℝ) = w i :=
    fun i => by rw [hp, sum_range_cyclePath hγ c (u i), havg i, hw i]
  set η : Fin 2 → ℝ := fun i => min ε ((w i - minimaxValue u i) / 2)
  have hη : ∀ i, 0 < η i := fun i => lt_min hε (by linarith [he i])
  have hδex : ∀ i, ∃ δ₀ < 1, ∀ δ, δ₀ < δ → δ < 1 →
      (∀ m, |(1 - δ) * ∑' k, δ ^ k * u i (p (m + k)) - w i| < η i) ∧
        2 * M * (1 - δ) ≤ δ * η i := by
    intro i
    obtain ⟨δ₁, hδ₁, h⟩ := periodic_disc_uniform hγ (hper i) (fun t => hM i (p t)) (hη i)
    refine ⟨max δ₁ (2 * M / (2 * M + η i)), max_lt hδ₁ ?_, fun δ hδ0 hδ1 => ⟨fun m => ?_, ?_⟩⟩
    · rw [div_lt_one (by linarith [hη i, le_max_right M₁ 0])]
      linarith [hη i]
    · rw [← hS i]
      exact h δ ((le_max_left _ _).trans_lt hδ0) hδ1 m
    · have hκ := (le_max_right δ₁ _).trans_lt hδ0
      rw [div_lt_iff₀ (by linarith [hη i, le_max_right M₁ 0])] at hκ
      nlinarith
  choose δf hδf1 hδf using hδex
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max δf
  refine ⟨max (δf i₀) 0, max_lt (hδf1 i₀) (by norm_num), fun δ hδ0 hδ1 => ?_⟩
  have h0 : 0 ≤ δ := (le_max_right _ _).trans hδ0.le
  have hδi : ∀ i, δf i < δ := fun i => ((hi₀ i).trans (le_max_left _ _)).trans_lt hδ0
  set s := mStrategies (trigPair u hγ c)
  have hval : ∀ i, discValue δ u s i = (1 - δ) * ∑' k, δ ^ k * u i (p k) := fun i => by
    change (1 - δ) * ∑' t, δ ^ t * u i (outcome s t) = _
    rw [outcome_trigPair]
  have hne : IsNE (discPrefers δ) u s := by
    intro j τ
    obtain ⟨i, rfl⟩ : ∃ i, j = opp i := ⟨opp j, (opp_opp j).symm⟩
    have hδj := hδf (opp i) δ (hδi (opp i)) hδ1
    have hon : stream u s [] (opp i) = fun t => u (opp i) (p t) := by
      funext t
      change u (opp i) (outcome s t) = _
      rw [outcome_trigPair]
    rcases trigPair_deviation u hγ c i τ with hall | ⟨t₀, hbef, haft⟩
    · have : stream u (Function.update s (opp i) τ) [] (opp i) = stream u s [] (opp i) := by
        rw [hon]
        funext t
        exact congrArg (u (opp i)) (hall t)
      rw [this]
      exact discPrefers_irrefl _ _
    · unfold discPrefers
      rw [not_lt, hon]
      have htl := hδj.1 (t₀ + 1)
      rw [abs_lt] at htl
      have hηw : η (opp i) ≤ (w (opp i) - minimaxValue u (opp i)) / 2 := min_le_right _ _
      refine disc_deviation_nonpos (e := fun t => u (opp i) (p t))
        (v := minimaxValue u (opp i)) (B := M) (η := η (opp i)) (t₀ := t₀) h0 hδ1
        (fun t => hM _ _) (fun t => hM _ _) (fun k hk => ?_) haft (by linarith [htl.1]) hδj.2
      change u (opp i) (outcome _ k) = u (opp i) (p k)
      rw [hbef k hk]
  set P : MProfile A := fun i => toFinMachine (trigPair u hγ c i)
  have hPs : mStrategies (machinesOf P) = s := by
    funext i h
    rw [mStrategies_apply]
    exact (congrFun (relabel_act _ _).1 _).trans (mStrategies_apply _ i h).symm
  refine ⟨P, payoffGame_isNE_of_isNE hM h0 hδ1 (hPs ▸ hne), hPs ▸ hne, fun i => ?_⟩
  rw [mgU_eq_discValue, hPs, hval]
  have h := (hδf i δ (hδi i) hδ1).1 0
  simp only [zero_add] at h
  exact h.trans_le (min_le_left _ _)

end OR.MachineGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Best responses to a finite machine (O&R §9.3, pp. 168-169)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 9, §9.3, pp. 168-169: the decision
problem of a player facing a finite machine, Lemma 168.1, Lemma 168.2 and Exercise 169.1. Two
players `Fin 2` (except in Exercise 169.1); book period `t` is Lean index `t - 1`.

## The opponent of a finite machine (a finite discounted Markov decision problem)

Player `j = opp i` faces the machine `M = ⟨Qᵢ, qᵢ⁰, fᵢ, τᵢ⟩` of player `i` (finitely many states,
finitely many actions of `j`). `bellmanOp δ u M` is the Bellman operator
`V ↦ (q ↦ max_x [(1 − δ) uⱼ(fᵢ(q), x) + δ V(τᵢ(q, x))])`; it is a `δ`-contraction in the sup
metric (`bellmanOp_contracting`), so it has a unique fixed point (`exists_bellman_fixedPoint`,
`bellman_fixedPoint_unique`, Banach's theorem from Mathlib). `brActions δ u M V q` is O&R's `Aⱼ(q)`
(the maximisers), `brSlack` the loss of an action. Every strategy of `j` yields at most `V(qᵢ⁰)`,
less `δᵗ` times the loss of its period-`t` action (`br_payoff_le`); a strategy playing from `Aⱼ`
along its own path attains `V(qᵢ⁰)` (`br_payoff_eq`); `brMachine M σ` implements a policy `σ`
with the states of `M` (`br_payoff_brMachine`). Hence `V(q)` is the largest payoff from state `q`
(`br_isGreatest`, `claim_9_3_b`), best responses are characterised (`claim_9_3_c`) and one is
implemented with `c(Mᵢ)` states (`claim_9_3_d`).

## Results

* `claim_9_3_a`, `lemma_168_1`: an unused state can be removed without changing the outcome path,
  so in a Nash equilibrium of a machine game every state is used.
* `lemma_168_2` (finite action sets): in a Nash equilibrium `c(M₁*) = c(M₂*)` and the executed
  strategy pair is a Nash equilibrium of the δ-discounted repeated game; `lemma_168_2_br`: the
  form used later (`Uⱼ = V(qᵢ⁰)`, and for `δ > 0` every equilibrium action of `j` lies in
  `Aⱼ(qᵢᵗ)`).
* `exercise_169_1`: machine games with `n` players (`NMachine`, transitions read the other players'
  actions; `nLexGame`, a machine game by `nLexGame_isNMachineGame`) and a three-player game with a
  Nash equilibrium of complexities `(2, 2, 1)`.

## Departures (docs/corrections.md)

* The Derman step (`max_{sⱼ} Uⱼ(Mᵢ*, sⱼ)` is attained) needs finite action sets: with compact
  action sets `[0, 1]` and continuous payoffs the maximum need not exist
  (`claim_9_3_b_printed_false`); Lemma 168.2 is proved with finite action sets.
* `Aⱼ(q)` must maximise `(1 − δ) uⱼ + δ Vⱼ ∘ τᵢ` (with the normalised `Vⱼ = max Uⱼ`), not the
  printed `uⱼ + δ Vⱼ ∘ τᵢ` (`claim_9_3_c_book_set_false`); and the "only if" of the
  characterisation holds only at the states reached on the strategy's own path
  (`claim_9_3_c_printed_false`). For the "only if" `δ > 0` is needed.
-/

namespace OR.MachineGames

open OR.StrategicGames OR.PerfectInformation OR.RepeatedGames Kreps.ChoicePreferenceUtility

variable {A : Fin 2 → Type*}

/-! ## Outcomes of a two-player profile -/

/-- The outcome in which player `i` plays `y` and his opponent plays `x`. -/
def mkProf (i : Fin 2) (y : A i) (x : A (opp i)) : Profile A := fun k =>
  if h : k = i then h ▸ y else ((eq_or_eq_opp i k).resolve_left h) ▸ x

theorem mkProf_self (i : Fin 2) (y : A i) (x : A (opp i)) : mkProf i y x i = y := by
  simp [mkProf]

theorem mkProf_opp (i : Fin 2) (y : A i) (x : A (opp i)) : mkProf i y x (opp i) = x := by
  unfold mkProf
  split_ifs with h
  · exact absurd h (opp_ne i)
  · rfl

theorem mkProf_eq (i : Fin 2) (a : Profile A) : mkProf i (a i) (a (opp i)) = a :=
  pd_ext i (mkProf_self _ _ _) (mkProf_opp _ _ _)

/-- A unilateral change of player `i`'s strategy that agrees with his strategy at every history
on the outcome path does not change the outcome path. -/
theorem outcome_update_of_onPath (s : RProfile A) (i : Fin 2) (f : RStrategy A i)
    (hf : ∀ t, f (seqPrefix (outcome s) t) = s i (seqPrefix (outcome s) t)) :
    outcome (Function.update s i f) = outcome s := by
  have hp : ∀ t, play (Function.update s i f) (seqPrefix (outcome s) t) = outcome s t := by
    intro t
    have e : outcome s t = play s (seqPrefix (outcome s) t) := by
      change play s (histFrom s [] t) = _
      rw [histFrom_eq, List.nil_append]
      rfl
    rw [e]
    funext k
    by_cases hk : k = i
    · subst hk
      simp only [play, Function.update_self]
      exact hf t
    · simp only [play, Function.update_of_ne hk]
  have hh : ∀ t, histFrom (Function.update s i f) [] t = seqPrefix (outcome s) t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have hq : pathFrom (Function.update s i f) [] t = outcome s t := by
        unfold pathFrom
        rw [ih, hp]
      rw [histFrom_succ', ih, seqPrefix_succ, hq]
  funext t
  change play _ (histFrom _ [] t) = _
  rw [hh, hp]

/-! ## The decision problem of the opponent of a finite machine -/

variable {Q : Type*}

/-- Player `opp i`'s payoff in a period in which player `i`'s machine `M` is in state `q` and he
plays `x`. -/
def brReward (u : Fin 2 → Profile A → ℝ) {i : Fin 2} (M : MMachine A i Q) (q : Q)
    (x : A (opp i)) : ℝ :=
  u (opp i) (mkProf i (M.out q) x)

/-- The (normalised) Bellman objective `(1 − δ) uⱼ(fᵢ(q), x) + δ V(τᵢ(q, x))` of the opponent
`j = opp i` of the machine `M`. -/
def brObj (δ : ℝ) (u : Fin 2 → Profile A → ℝ) {i : Fin 2} (M : MMachine A i Q) (V : Q → ℝ)
    (q : Q) (x : A (opp i)) : ℝ :=
  (1 - δ) * brReward u M q x + δ * V (M.trans q x)

/-- The Bellman operator `V ↦ (q ↦ max_x [(1 − δ) uⱼ(fᵢ(q), x) + δ V(τᵢ(q, x))])` of the
opponent of `M` (finitely many actions). -/
noncomputable def bellmanOp {i : Fin 2} [Fintype (A (opp i))] [Nonempty (A (opp i))] (δ : ℝ)
    (u : Fin 2 → Profile A → ℝ) (M : MMachine A i Q) (V : Q → ℝ) : Q → ℝ :=
  fun q => Finset.univ.sup' Finset.univ_nonempty (brObj δ u M V q)

/-- O&R's `Aⱼ(q)` (p. 168), normalised: the maximisers of the Bellman objective at state `q`. -/
def brActions (δ : ℝ) (u : Fin 2 → Profile A → ℝ) {i : Fin 2} (M : MMachine A i Q) (V : Q → ℝ)
    (q : Q) : Set (A (opp i)) :=
  {x | ∀ y, brObj δ u M V q y ≤ brObj δ u M V q x}

/-- The loss `V(q) − [(1 − δ) uⱼ(fᵢ(q), x) + δ V(τᵢ(q, x))]` of the action `x` at state `q`. -/
def brSlack (δ : ℝ) (u : Fin 2 → Profile A → ℝ) {i : Fin 2} (M : MMachine A i Q) (V : Q → ℝ)
    (q : Q) (x : A (opp i)) : ℝ :=
  V q - brObj δ u M V q x

/-- The state of player `i`'s machine `M` in period `t` of the outcome path of `s`. -/
def brState {i : Fin 2} (M : MMachine A i Q) (s : RProfile A) (t : ℕ) : Q :=
  M.state ((seqPrefix (outcome s) t).map fun a => a (opp i))

variable {i : Fin 2} [Fintype (A (opp i))] [Nonempty (A (opp i))] {δ : ℝ}
  {u : Fin 2 → Profile A → ℝ} {M : MMachine A i Q}

/-- The Bellman operator moves values by at most `δ` times their sup distance. -/
theorem bellmanOp_dist_le [Fintype Q] (h0 : 0 ≤ δ) (V W : Q → ℝ) :
    dist (bellmanOp δ u M V) (bellmanOp δ u M W) ≤ δ * dist V W := by
  refine (dist_pi_le_iff (mul_nonneg h0 dist_nonneg)).2 fun q => ?_
  have key : ∀ V W : Q → ℝ, bellmanOp δ u M V q ≤ bellmanOp δ u M W q + δ * dist V W := by
    intro V W
    refine Finset.sup'_le _ _ fun x _ => ?_
    have h1 : brObj δ u M W q x ≤ bellmanOp δ u M W q :=
      Finset.le_sup' (brObj δ u M W q) (Finset.mem_univ x)
    have h2 : V (M.trans q x) - W (M.trans q x) ≤ dist V W :=
      (le_abs_self _).trans ((Real.dist_eq _ _).symm.le.trans (dist_le_pi_dist V W _))
    have h3 := mul_le_mul_of_nonneg_left h2 h0
    simp only [brObj] at h1 ⊢
    linarith
  rw [Real.dist_eq, abs_le]
  constructor
  · have := key W V
    rw [dist_comm] at this
    linarith
  · have := key V W
    linarith

/-- For `0 ≤ δ < 1` the Bellman operator is a contraction (sup metric, finitely many states). -/
theorem bellmanOp_contracting [Fintype Q] (h0 : 0 ≤ δ) (h1 : δ < 1) :
    ContractingWith ⟨δ, h0⟩ (bellmanOp δ u M) :=
  ⟨(NNReal.coe_lt_coe (r₁ := ⟨δ, h0⟩) (r₂ := 1)).1 h1,
    LipschitzWith.of_dist_le_mul fun V W => bellmanOp_dist_le h0 V W⟩

/-- The Bellman equation has a solution (Banach's fixed point theorem). -/
theorem exists_bellman_fixedPoint [Finite Q] (h0 : 0 ≤ δ) (h1 : δ < 1) :
    ∃ V : Q → ℝ, bellmanOp δ u M V = V := by
  let _ : Fintype Q := Fintype.ofFinite Q
  exact ⟨_, (bellmanOp_contracting h0 h1).fixedPoint_isFixedPt⟩

/-- The solution of the Bellman equation is unique. -/
theorem bellman_fixedPoint_unique [Finite Q] (h0 : 0 ≤ δ) (h1 : δ < 1) {V W : Q → ℝ}
    (hV : bellmanOp δ u M V = V) (hW : bellmanOp δ u M W = W) : V = W := by
  let _ : Fintype Q := Fintype.ofFinite Q
  have h := bellmanOp_dist_le (u := u) (M := M) h0 V W
  rw [hV, hW] at h
  have : dist V W ≤ 0 := by nlinarith [dist_nonneg (x := V) (y := W)]
  exact dist_le_zero.1 this

/-- At a solution of the Bellman equation every action has a nonnegative loss. -/
theorem brSlack_nonneg {V : Q → ℝ} (hV : bellmanOp δ u M V = V) (q : Q) (x : A (opp i)) :
    0 ≤ brSlack δ u M V q x := by
  have h : brObj δ u M V q x ≤ bellmanOp δ u M V q :=
    Finset.le_sup' (brObj δ u M V q) (Finset.mem_univ x)
  rw [hV] at h
  simp only [brSlack]
  linarith

/-- At a solution of the Bellman equation, `x ∈ Aⱼ(q)` iff `x` has zero loss. -/
theorem mem_brActions_iff {V : Q → ℝ} (hV : bellmanOp δ u M V = V) (q : Q) (x : A (opp i)) :
    x ∈ brActions δ u M V q ↔ brSlack δ u M V q x = 0 := by
  have hq : V q = bellmanOp δ u M V q := by rw [hV]
  constructor
  · intro hx
    have h1 : bellmanOp δ u M V q ≤ brObj δ u M V q x := Finset.sup'_le _ _ fun y _ => hx y
    have h2 := brSlack_nonneg hV q x
    simp only [brSlack] at h2 ⊢
    linarith
  · intro hx y
    have h1 : brObj δ u M V q y ≤ bellmanOp δ u M V q :=
      Finset.le_sup' (brObj δ u M V q) (Finset.mem_univ y)
    simp only [brSlack] at hx
    linarith

omit [Fintype (A (opp i))] in
/-- With finitely many actions, `Aⱼ(q)` is nonempty at every state: there is a policy choosing a
member of `Aⱼ(q)` at each state. -/
theorem exists_brPolicy [Finite (A (opp i))] (V : Q → ℝ) :
    ∃ σ : Q → A (opp i), ∀ q, σ q ∈ brActions δ u M V q := by
  let _ : Fintype (A (opp i)) := Fintype.ofFinite _
  have h : ∀ q, ∃ x, x ∈ brActions δ u M V q := fun q => by
    obtain ⟨x, -, hx⟩ := Finset.exists_max_image Finset.univ (brObj δ u M V q)
      Finset.univ_nonempty
    exact ⟨x, fun y => hx y (Finset.mem_univ y)⟩
  exact ⟨fun q => (h q).choose, fun q => (h q).choose_spec⟩

/-- A solution of the Bellman equation on finitely many states is bounded. -/
theorem abs_le_sum_abs [Fintype Q] (V : Q → ℝ) (q : Q) : |V q| ≤ ∑ q', |V q'| :=
  Finset.single_le_sum (f := fun q' => |V q'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ q)

/-- **Upper bound.** Against `M`, every strategy of `j = opp i` yields at most `V(qᵢ⁰)`, and at most
`V(qᵢ⁰) − δᵗ` times the loss of its period-`t` action. -/
theorem br_payoff_le [Finite Q] (h0 : 0 ≤ δ) (h1 : δ < 1) {B : ℝ} (hu : ∀ a, |u (opp i) a| ≤ B)
    {V : Q → ℝ} (hV : bellmanOp δ u M V = V) (s : RProfile A)
    (hs : ∀ h, s i h = M.act (h.map fun a => a (opp i))) (t : ℕ) :
    discValue δ u s (opp i) ≤
      V M.init - δ ^ t * brSlack δ u M V (brState M s t) (outcome s t (opp i)) := by
  let _ : Fintype Q := Fintype.ofFinite Q
  refine disc_le_machine h0 h1 hu M V (abs_le_sum_abs V) (brSlack δ u M V)
    (fun q x => brSlack_nonneg hV q x) (fun q a ha => ?_) s hs t
  simp only [brSlack, brObj, brReward, ← ha, mkProf_eq]
  linarith

/-- Against `M`, every strategy of `j = opp i` yields at most `V(qᵢ⁰)`. -/
theorem br_payoff_le_value [Finite Q] (h0 : 0 ≤ δ) (h1 : δ < 1) {B : ℝ}
    (hu : ∀ a, |u (opp i) a| ≤ B) {V : Q → ℝ} (hV : bellmanOp δ u M V = V) (s : RProfile A)
    (hs : ∀ h, s i h = M.act (h.map fun a => a (opp i))) : discValue δ u s (opp i) ≤ V M.init := by
  have h := br_payoff_le h0 h1 hu hV s hs 0
  have := brSlack_nonneg hV (brState M s 0) (outcome s 0 (opp i))
  simp only [pow_zero, one_mul] at h
  linarith

/-- **Attainment.** A strategy of `j` whose action in every period of its own outcome path lies in
`Aⱼ(qᵢᵗ)` yields `V(qᵢ⁰)`. -/
theorem br_payoff_eq [Finite Q] (h0 : 0 ≤ δ) (h1 : δ < 1) {B : ℝ} (hu : ∀ a, |u (opp i) a| ≤ B)
    {V : Q → ℝ} (hV : bellmanOp δ u M V = V) (s : RProfile A)
    (hs : ∀ h, s i h = M.act (h.map fun a => a (opp i)))
    (hc : ∀ t, outcome s t (opp i) ∈ brActions δ u M V (brState M s t)) :
    discValue δ u s (opp i) = V M.init := by
  let _ : Fintype Q := Fintype.ofFinite Q
  refine disc_eq_of_bellman (w := fun t => u (opp i) (outcome s t))
    (V := fun t => V (brState M s t)) h0 h1 ⟨B, fun t => hu _⟩
    ⟨_, fun t => abs_le_sum_abs V _⟩ fun t => ?_
  have hm := outcome_machine M s hs t
  have hz := (mem_brActions_iff hV _ _).1 (hc t)
  have hp : mkProf i (M.out (brState M s t)) (outcome s t (opp i)) = outcome s t := by
    rw [show M.out (brState M s t) = outcome s t i from hm.1.symm, mkProf_eq]
  simp only [brSlack, brObj, brReward, hp] at hz
  change (1 - δ) * u (opp i) (outcome s t) + δ * V (brState M s (t + 1)) = V (brState M s t)
  rw [show brState M s (t + 1) = M.trans (brState M s t) (outcome s t (opp i)) from hm.2]
  linarith

/-- **Conserving on the path.** For `δ > 0`, a strategy of `j` that yields at least `V(qᵢ⁰)` plays
a member of `Aⱼ(qᵢᵗ)` in every period of its own outcome path. -/
theorem br_conserving [Finite Q] (hδ : 0 < δ) (h1 : δ < 1) {B : ℝ} (hu : ∀ a, |u (opp i) a| ≤ B)
    {V : Q → ℝ} (hV : bellmanOp δ u M V = V) (s : RProfile A)
    (hs : ∀ h, s i h = M.act (h.map fun a => a (opp i))) (hopt : V M.init ≤ discValue δ u s (opp i))
    (t : ℕ) : outcome s t (opp i) ∈ brActions δ u M V (brState M s t) := by
  have h := br_payoff_le hδ.le h1 hu hV s hs t
  have hn := brSlack_nonneg hV (brState M s t) (outcome s t (opp i))
  have hp := pow_pos hδ t
  refine (mem_brActions_iff hV _ _).2 (le_antisymm ?_ hn)
  by_contra hc
  push Not at hc
  nlinarith

/-- The machine of `j = opp i` that implements the stationary policy `σ` against `M` (O&R,
p. 169): states `Qᵢ`, initial state `qᵢ⁰`, output `σ`, transition `(q, x) ↦ τᵢ(q, σ(q))`. -/
def brMachine (M : MMachine A i Q) (σ : Q → A (opp i)) : MMachine A (opp i) Q :=
  ⟨M.init, σ, fun q _ => M.trans q (σ q)⟩

omit [Fintype (A (opp i))] [Nonempty (A (opp i))] in
/-- Against `M`, the machine `brMachine M σ` plays `σ(qᵢᵗ)` in every period. -/
theorem outcome_brMachine (σ : Q → A (opp i)) (s : RProfile A)
    (hs : ∀ h, s i h = M.act (h.map fun a => a (opp i))) (t : ℕ) :
    let s' := Function.update s (opp i)
      (fun h => (brMachine M σ).act (h.map fun a => a (opp (opp i))))
    outcome s' t (opp i) = σ (brState M s' t) := by
  intro s'
  have hsM : ∀ h, s' i h = M.act (h.map fun a => a (opp i)) := fun h => by
    simp only [s', Function.update_of_ne (opp_ne i).symm, hs]
  have hsN : ∀ h, s' (opp i) h = (brMachine M σ).act (h.map fun a => a (opp (opp i))) :=
    fun h => by simp only [s', Function.update_self]
  have key : ∀ t, (brMachine M σ).state ((seqPrefix (outcome s') t).map
      fun a => a (opp (opp i))) = brState M s' t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have e : brState M s' (t + 1) = M.trans (brState M s' t) (outcome s' t (opp i)) :=
        (outcome_machine M s' hsM t).2
      have o : outcome s' t (opp i) = σ ((brMachine M σ).state ((seqPrefix (outcome s') t).map
          fun a => a (opp (opp i)))) := (outcome_machine (brMachine M σ) s' hsN t).1
      rw [(outcome_machine (brMachine M σ) s' hsN t).2, e, o, ih]
      rfl
  rw [(outcome_machine (brMachine M σ) s' hsN t).1, ← key t]
  rfl

/-- The machine implementing a policy that chooses from `Aⱼ(q)` at every state attains
`V(qᵢ⁰)`. -/
theorem br_payoff_brMachine [Finite Q] (h0 : 0 ≤ δ) (h1 : δ < 1) {B : ℝ}
    (hu : ∀ a, |u (opp i) a| ≤ B) {V : Q → ℝ} (hV : bellmanOp δ u M V = V)
    {σ : Q → A (opp i)} (hσ : ∀ q, σ q ∈ brActions δ u M V q) (s : RProfile A)
    (hs : ∀ h, s i h = M.act (h.map fun a => a (opp i))) :
    discValue δ u (Function.update s (opp i)
      (fun h => (brMachine M σ).act (h.map fun a => a (opp (opp i))))) (opp i) = V M.init := by
  refine br_payoff_eq h0 h1 hu hV _ (fun h => ?_) fun t => ?_
  · simp only [Function.update_of_ne (opp_ne i).symm, hs]
  · rw [outcome_brMachine σ s hs t]
    exact hσ _

omit [Fintype (A (opp i))] [Nonempty (A (opp i))] in
/-- A deviation of `j = opp i` leaves player `i` following his machine. -/
theorem update_opp_follows (s : RProfile A) (hs : ∀ h, s i h = M.act (h.map fun a => a (opp i)))
    (τ : RStrategy A (opp i)) (h : RHist A) :
    Function.update s (opp i) τ i h = M.act (h.map fun a => a (opp i)) := by
  rw [Function.update_of_ne (opp_ne i).symm, hs]

/-- **Value of the decision problem.** For a solution `V` of the Bellman equation, `V(qᵢ⁰)` is the
largest payoff `j = opp i` can obtain against `M`, and it is attained. -/
theorem br_isGreatest [Finite Q] (h0 : 0 ≤ δ) (h1 : δ < 1) {B : ℝ} (hu : ∀ a, |u (opp i) a| ≤ B)
    {V : Q → ℝ} (hV : bellmanOp δ u M V = V) (s : RProfile A)
    (hs : ∀ h, s i h = M.act (h.map fun a => a (opp i))) :
    IsGreatest (Set.range fun τ : RStrategy A (opp i) =>
      discValue δ u (Function.update s (opp i) τ) (opp i)) (V M.init) := by
  obtain ⟨σ, hσ⟩ := exists_brPolicy (δ := δ) (u := u) (M := M) V
  refine ⟨⟨_, br_payoff_brMachine h0 h1 hu hV hσ s hs⟩, ?_⟩
  rintro _ ⟨τ, rfl⟩
  exact br_payoff_le_value h0 h1 hu hV _ (update_opp_follows s hs τ)

/-- **Claim** (O&R, §9.3, p. 168, citing Derman 1970). With finitely many actions, player `j`'s
problem `max_{sⱼ} Uⱼ(Mᵢ*, sⱼ)` against a finite machine has a solution. Precisely: the Bellman
equation has a solution `V` (`exists_bellman_fixedPoint`), and for every state `q`,
`V(q) = max_{sⱼ} Uⱼ(Mᵢ*(q), sⱼ)`, the maximum being attained (`Mᵢ*(q)` is `M.startAt q`, the
machine started in state `q`; for `q = qᵢ⁰` it is `M` itself). -/
theorem claim_9_3_b [Finite Q] (h0 : 0 ≤ δ) (h1 : δ < 1) {B : ℝ} (hu : ∀ a, |u (opp i) a| ≤ B) :
    ∃ V : Q → ℝ, bellmanOp δ u M V = V ∧ ∀ q (s : RProfile A),
      (∀ h, s i h = (M.startAt q).act (h.map fun a => a (opp i))) →
      IsGreatest (Set.range fun τ : RStrategy A (opp i) =>
        discValue δ u (Function.update s (opp i) τ) (opp i)) (V q) := by
  obtain ⟨V, hV⟩ := exists_bellman_fixedPoint (u := u) (M := M) h0 h1
  exact ⟨V, hV, fun q s hs => br_isGreatest (M := M.startAt q) h0 h1 hu hV s hs⟩

/-- **Claim** (O&R, §9.3, p. 168), "if" direction. A strategy of `j` that plays a member of
`Aⱼ(qᵢᵗ)` in every period of its outcome path is a best response to `M` (for `0 ≤ δ < 1`). -/
theorem claim_9_3_c_if [Finite Q] (h0 : 0 ≤ δ) (h1 : δ < 1) {B : ℝ}
    (hu : ∀ a, |u (opp i) a| ≤ B) {V : Q → ℝ} (hV : bellmanOp δ u M V = V) (s : RProfile A)
    (hs : ∀ h, s i h = M.act (h.map fun a => a (opp i)))
    (hc : ∀ t, outcome s t (opp i) ∈ brActions δ u M V (brState M s t))
    (τ : RStrategy A (opp i)) :
    discValue δ u (Function.update s (opp i) τ) (opp i) ≤ discValue δ u s (opp i) := by
  rw [br_payoff_eq h0 h1 hu hV s hs hc]
  exact br_payoff_le_value h0 h1 hu hV _ (update_opp_follows s hs τ)

/-- **Claim** (O&R, §9.3, p. 168). For `0 < δ < 1`, a strategy `sⱼ` of `j` is a best response to
the strategy of the finite machine `M` iff the action it plays when `M` is in state `q` is a
member of `Aⱼ(q)`, the "only if" holding at the states `qᵢᵗ` of `sⱼ`'s own outcome path (the
printed "only if" at every state is false: `claim_9_3_c_printed_false`). Here `Aⱼ(q)` is the
argmax of the normalised objective `(1 − δ) uⱼ + δ Vⱼ ∘ τᵢ` (`claim_9_3_c_book_set_false`). -/
theorem claim_9_3_c [Finite Q] (hδ : 0 < δ) (h1 : δ < 1) {B : ℝ}
    (hu : ∀ a, |u (opp i) a| ≤ B) {V : Q → ℝ} (hV : bellmanOp δ u M V = V) (s : RProfile A)
    (hs : ∀ h, s i h = M.act (h.map fun a => a (opp i))) :
    (∀ τ : RStrategy A (opp i),
      discValue δ u (Function.update s (opp i) τ) (opp i) ≤ discValue δ u s (opp i)) ↔
      ∀ t, outcome s t (opp i) ∈ brActions δ u M V (brState M s t) := by
  refine ⟨fun hopt t => br_conserving hδ h1 hu hV s hs ?_ t,
    fun hc τ => claim_9_3_c_if hδ.le h1 hu hV s hs hc τ⟩
  obtain ⟨⟨τ, hτ⟩, -⟩ := br_isGreatest hδ.le h1 hu hV s hs
  rw [← hτ]
  exact hopt τ

omit [Fintype (A (opp i))] in
/-- **Claim** (O&R, §9.3, pp. 168-169). There is a best response of `j` to the finite machine `M`
implemented by a machine with the same states as `M` (so `c(Mᵢ*)` states): initial state `qᵢ⁰`,
output a policy `a*ⱼ` choosing from `Aⱼ(q)`, transition `τⱼ(q, x) = τᵢ(q, fⱼ(q))`. -/
theorem claim_9_3_d [Finite Q] [Finite (A (opp i))] (h0 : 0 ≤ δ) (h1 : δ < 1) {B : ℝ}
    (hu : ∀ a, |u (opp i) a| ≤ B)
    (s : RProfile A) (hs : ∀ h, s i h = M.act (h.map fun a => a (opp i))) :
    ∃ N : MMachine A (opp i) Q, N.init = M.init ∧ (∀ q x, N.trans q x = M.trans q (N.out q)) ∧
      ∀ τ : RStrategy A (opp i), discValue δ u (Function.update s (opp i) τ) (opp i) ≤
        discValue δ u (Function.update s (opp i)
          (fun h => N.act (h.map fun a => a (opp (opp i))))) (opp i) := by
  let _ : Fintype (A (opp i)) := Fintype.ofFinite _
  obtain ⟨V, hV⟩ := exists_bellman_fixedPoint (u := u) (M := M) h0 h1
  obtain ⟨σ, hσ⟩ := exists_brPolicy (δ := δ) (u := u) (M := M) V
  refine ⟨brMachine M σ, rfl, fun _ _ => rfl, fun τ => ?_⟩
  rw [br_payoff_brMachine h0 h1 hu hV hσ s hs]
  exact br_payoff_le_value h0 h1 hu hV _ (update_opp_follows s hs τ)

/-! ## The characterisation of best responses as printed -/

/-- The objective printed on p. 168, `uⱼ(fᵢ(q), x) + δ V(τᵢ(q, x))` (payoff not normalised). -/
def bookObj (δ : ℝ) (u : Fin 2 → Profile A → ℝ) (M : MMachine A i Q) (V : Q → ℝ) (q : Q)
    (x : A (opp i)) : ℝ :=
  u (opp i) (mkProf i (M.out q) x) + δ * V (M.trans q x)

/-- Player `0`'s machine of the normalisation counterexample: in state `0` he plays `0` and stays
while player `1` plays `1`; otherwise he moves to the absorbing state `1`, where he plays `1`. -/
def bookM : MMachine PDA 0 (Fin 2) := ⟨0, fun q => q, fun q x => if q = 0 ∧ x = 1 then 0 else 1⟩

/-- Player `1`'s payoffs of the normalisation counterexample: `1` for `(0, 0)`, `1/2` for `(0, 1)`,
`0` when player `0` plays `1`. -/
noncomputable def uB : Fin 2 → Profile PDA → ℝ :=
  fun _ a => if a 0 = 0 then (if a (opp 0) = 1 then 1 / 2 else 1) else 0

/-- The profile of the counterexamples: player `0` follows the machine `M`, player `1` always
plays `0`. -/
def followAndZero (M : MMachine PDA 0 (Fin 2)) : RProfile PDA :=
  fun k h => if k = 0 then M.act (h.map fun a => a (opp 0)) else 0

theorem followAndZero_zero (M : MMachine PDA 0 (Fin 2)) (h : RHist PDA) :
    followAndZero M 0 h = M.act (h.map fun a => a (opp 0)) := rfl

theorem followAndZero_opp (M : MMachine PDA 0 (Fin 2)) (h : RHist PDA) :
    followAndZero M (opp 0) h = 0 := by
  simp [followAndZero, opp_ne]

theorem outcome_followAndZero (M : MMachine PDA 0 (Fin 2)) (t : ℕ) :
    outcome (followAndZero M) t (opp 0) = 0 :=
  followAndZero_opp M (histFrom (followAndZero M) [] t)

/-- The book's objective, unlike the normalised one, can select a wrong action. -/
theorem brReward_uB (q x : Fin 2) :
    brReward uB bookM q x = if q = 0 then (if x = 1 then 1 / 2 else 1) else 0 := by
  simp only [brReward, uB, mkProf_self, mkProf_opp]
  rfl

/-- **Claim** (O&R, §9.3, p. 168), with the set `Aⱼ(q)` as printed (maximisers of
`uⱼ(fᵢ(q), aⱼ) + δVⱼ(τᵢ(q, aⱼ))`, with `Vⱼ` the normalised value `max Uⱼ`), is false: the payoff
term must be weighted by `1 − δ`. For `δ = 3/4`, the machine `bookM` and the payoffs `uB`, the
values are `Vⱼ = (1/2, 0)` (the Bellman equation holds, so by `claim_9_3_b` they are the maximal
payoffs from each state); the strategy "always `0`" plays a member of the printed `Aⱼ(q)` in every
period, yet it is not a best response. -/
theorem claim_9_3_c_book_set_false :
    bellmanOp (3 / 4) uB bookM ![1 / 2, 0] = ![1 / 2, 0] ∧
    (∀ t, ∀ y, bookObj (3 / 4) uB bookM ![1 / 2, 0] (brState bookM (followAndZero bookM) t) y ≤
      bookObj (3 / 4) uB bookM ![1 / 2, 0] (brState bookM (followAndZero bookM) t)
        (outcome (followAndZero bookM) t (opp 0))) ∧
    ¬ ∀ τ : RStrategy PDA (opp 0),
      discValue (3 / 4) uB (Function.update (followAndZero bookM) (opp 0) τ) (opp 0) ≤
        discValue (3 / 4) uB (followAndZero bookM) (opp 0) := by
  have hobj : ∀ q x, brObj (3 / 4) uB bookM ![1 / 2, 0] q x =
      (1 - 3 / 4) * (if q = 0 then (if x = 1 then 1 / 2 else 1) else 0) +
        3 / 4 * ![(1 / 2 : ℝ), 0] (if q = 0 ∧ x = 1 then 0 else 1) := fun q x => by
    rw [brObj, brReward_uB]
    rfl
  have hV : bellmanOp (3 / 4) uB bookM ![1 / 2, 0] = ![1 / 2, 0] := by
    funext q
    obtain rfl | rfl : q = 0 ∨ q = 1 := by fin_cases q <;> simp
    · refine le_antisymm (Finset.sup'_le _ _ fun x _ => ?_) ?_
      · obtain rfl | rfl : x = 0 ∨ x = 1 := by fin_cases x <;> simp
        · rw [hobj]; norm_num
        · rw [hobj]; norm_num
      · refine le_trans (le_of_eq ?_) (Finset.le_sup' (brObj (3 / 4) uB bookM ![1 / 2, 0] 0)
          (Finset.mem_univ 1))
        rw [hobj]; norm_num
    · refine le_antisymm (Finset.sup'_le _ _ fun x _ => ?_) ?_
      · rw [hobj]; simp
      · refine le_trans (le_of_eq ?_) (Finset.le_sup' (brObj (3 / 4) uB bookM ![1 / 2, 0] 1)
          (Finset.mem_univ 0))
        rw [hobj]; simp
  have hst : ∀ t, brState bookM (followAndZero bookM) (t + 1) = 1 := fun t => by
    have e : brState bookM (followAndZero bookM) (t + 1) = bookM.trans
        (brState bookM (followAndZero bookM) t) (outcome (followAndZero bookM) t (opp 0)) :=
      (outcome_machine bookM (followAndZero bookM) (followAndZero_zero bookM) t).2
    rw [e, outcome_followAndZero]
    simp [bookM]
  have hu : ∀ a, |uB (opp 0) a| ≤ 1 := fun a => by
    unfold uB
    split_ifs <;> norm_num
  refine ⟨hV, fun t y => ?_, fun hbr => ?_⟩
  · rw [outcome_followAndZero]
    cases t with
    | zero =>
      change bookObj _ _ _ _ 0 y ≤ bookObj _ _ _ _ 0 0
      obtain rfl | rfl : y = 0 ∨ y = 1 := by fin_cases y <;> simp
      · exact le_rfl
      · simp only [bookObj, uB, mkProf_self, mkProf_opp]
        norm_num [bookM]
    | succ t =>
      rw [hst t]
      simp only [bookObj, uB, mkProf_self, mkProf_opp]
      norm_num [bookM]
  · have h0 := ((claim_9_3_c (by norm_num) (by norm_num) hu hV (followAndZero bookM)
      (followAndZero_zero bookM)).1 hbr 0) 1
    rw [outcome_followAndZero] at h0
    change brObj _ _ _ _ 0 1 ≤ brObj _ _ _ _ 0 0 at h0
    rw [hobj, hobj] at h0
    norm_num at h0

/-- The grim machine of Figure 166.2 as player `0`'s machine. -/
def grim0 : MMachine PDA 0 (Fin 2) := grimM

/-- **Claim** (O&R, §9.3, p. 168), "only if" as printed (at every state of player `i`'s machine),
is false. In the Prisoner's Dilemma of Figure 166.1 with `δ ∈ [1/2, 1)`, against the grim machine
(values `V = (3, 1)`), the strategy "always `C`" is a best response, but after the history in
which player `1` played `D` the grim machine is in state `𝒟` and "always `C`" plays `C`, which is
not in `Aⱼ(𝒟) = {D}`. -/
theorem claim_9_3_c_printed_false {δ : ℝ} (hδ : 1 / 2 ≤ δ) (h1 : δ < 1) :
    bellmanOp δ pd5U grim0 ![3, 1] = ![3, 1] ∧
    (∀ τ : RStrategy PDA (opp 0),
      discValue δ pd5U (Function.update (followAndZero grim0) (opp 0) τ) (opp 0) ≤
        discValue δ pd5U (followAndZero grim0) (opp 0)) ∧
    ∃ h : RHist PDA, grim0.state (h.map fun a => a (opp 0)) = 1 ∧
      followAndZero grim0 (opp 0) h ∉
        brActions δ pd5U grim0 ![3, 1] 1 := by
  have hobj : ∀ q x, brObj δ pd5U grim0 ![3, 1] q x =
      (1 - δ) * pdTab x q + δ * ![(3 : ℝ), 1] (![![0, 1], ![1, 1]] q x) := fun q x => by
    rw [brObj, brReward, pd5U_eq, mkProf_opp, opp_opp, mkProf_self]
    rfl
  have hV : bellmanOp δ pd5U grim0 ![3, 1] = ![3, 1] := by
    funext q
    obtain rfl | rfl : q = 0 ∨ q = 1 := by fin_cases q <;> simp
    · refine le_antisymm (Finset.sup'_le _ _ fun x _ => ?_) ?_
      · obtain rfl | rfl : x = 0 ∨ x = 1 := by fin_cases x <;> simp
        · rw [hobj]; norm_num [pdTab]; linarith
        · rw [hobj]; norm_num [pdTab]; linarith
      · refine le_trans (le_of_eq ?_) (Finset.le_sup' (brObj δ pd5U
          grim0 ![3, 1] 0) (Finset.mem_univ 0))
        rw [hobj]; norm_num [pdTab]; ring
    · refine le_antisymm (Finset.sup'_le _ _ fun x _ => ?_) ?_
      · obtain rfl | rfl : x = 0 ∨ x = 1 := by fin_cases x <;> simp
        · rw [hobj]; norm_num [pdTab]; linarith
        · rw [hobj]; norm_num [pdTab]
      · refine le_trans (le_of_eq ?_) (Finset.le_sup' (brObj δ pd5U
          grim0 ![3, 1] 1) (Finset.mem_univ 1))
        rw [hobj]; norm_num [pdTab]
  have hu : ∀ a, |pd5U (opp 0) a| ≤ 5 := pd5U_abs_le _
  have hst : ∀ t, brState grim0 (followAndZero grim0) t = 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have e : brState grim0 (followAndZero grim0) (t + 1) = grim0.trans
          (brState grim0 (followAndZero grim0) t) (outcome (followAndZero grim0) t (opp 0)) :=
        (outcome_machine grim0 (followAndZero grim0) (followAndZero_zero grim0) t).2
      rw [e, outcome_followAndZero, ih]
      rfl
  refine ⟨hV, fun τ => claim_9_3_c_if (by linarith) h1 hu hV _ (followAndZero_zero grim0)
    (fun t y => ?_) τ, ⟨[fun _ => 1], rfl, fun hm => ?_⟩⟩
  · rw [outcome_followAndZero, hst t]
    obtain rfl | rfl : y = 0 ∨ y = 1 := by fin_cases y <;> simp
    · exact le_rfl
    · rw [hobj, hobj]; norm_num [pdTab]; linarith
  · have := hm 1
    rw [followAndZero_opp, hobj, hobj] at this
    norm_num [pdTab] at this
    linarith

/-! ## Infinite action sets: no best response (the Derman step needs finiteness) -/

/-- A discounted payoff of a stream bounded above by `c` and strictly below it in some period
`k` (with `δᵏ > 0`) is strictly below `c`. -/
theorem discPayoff_lt_of_le {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) {w : ℕ → ℝ} (hw : BoundedStream w)
    {c : ℝ} (hc : ∀ t, w t ≤ c) {k : ℕ} (hk : w k < c) (hδk : 0 < δ ^ k) :
    discPayoff δ w < c := by
  have hlt : ∑' t, δ ^ t * w t < ∑' t, δ ^ t * c :=
    Summable.tsum_lt_tsum (i := k) (fun t => mul_le_mul_of_nonneg_left (hc t) (pow_nonneg h0 t))
      (mul_lt_mul_of_pos_left hk hδk) (summable_disc hw h0 h1)
      ((summable_geometric_of_lt_one h0 h1).mul_right c)
  have hcst := discPayoff_const h0 h1 c
  unfold discPayoff at hcst ⊢
  rw [← hcst]
  exact mul_lt_mul_of_pos_left hlt (by linarith)

/-- The compact action set `[0, 1]` of both players in the counterexample. -/
abbrev UI : Fin 2 → Type := fun _ => Set.Icc (0 : ℝ) 1

/-- The continuous payoffs `uₖ(a) = a₀ a₁` of the counterexample. -/
def uI : Fin 2 → Profile UI → ℝ := fun _ a => (a 0 : ℝ) * (a 1 : ℝ)

/-- Player `0`'s two-state machine of the counterexample: in state `0` he plays `1` and stays as
long as player `1` plays less than `1`; when player `1` plays `1` he moves to the absorbing state
`1`, in which he plays `0`. -/
noncomputable def trapM : MMachine UI 0 (Fin 2) :=
  ⟨0, fun q => if q = 0 then ⟨1, by norm_num, le_rfl⟩ else ⟨0, le_rfl, by norm_num⟩,
    fun q x => if q = 0 ∧ (x : ℝ) < 1 then 0 else 1⟩

/-- **Claim** (O&R, §9.3, p. 168), printed for arbitrary action sets, is false. With compact
action sets `[0, 1]`, continuous payoffs `uₖ(a) = a₀a₁` and the two-state machine `trapM` of
player `0`, for every `δ ∈ (0, 1)` player `1`'s payoffs against `trapM` have supremum `1`, which
no strategy attains: `max_{sⱼ} Uⱼ(Mᵢ*, sⱼ)` does not exist, so the proof of Lemma 168.2 needs
finite action sets (assumed in `lemma_168_2`). -/
theorem claim_9_3_b_printed_false :
    (∀ k, CompactSpace (UI k)) ∧ (∀ k, Continuous (uI k)) ∧
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ s : RProfile UI,
      (∀ h, s 0 h = trapM.act (h.map fun a => a (opp 0))) →
      (∀ τ : RStrategy UI (opp 0),
        discValue δ uI (Function.update s (opp 0) τ) (opp 0) < 1) ∧
      (∀ ε > 0, ∃ τ : RStrategy UI (opp 0),
        1 - ε < discValue δ uI (Function.update s (opp 0) τ) (opp 0)) ∧
      ¬ ∃ τ' : RStrategy UI (opp 0), ∀ τ : RStrategy UI (opp 0),
        discValue δ uI (Function.update s (opp 0) τ) (opp 0) ≤
          discValue δ uI (Function.update s (opp 0) τ') (opp 0) := by
  refine ⟨fun _ => inferInstance, fun _ => ((continuous_subtype_val.comp (continuous_apply 0)).mul
    (continuous_subtype_val.comp (continuous_apply 1))), fun δ hδ h1 s hs => ?_⟩
  have hfol : ∀ τ : RStrategy UI (opp 0), ∀ h,
      Function.update s (opp 0) τ 0 h = trapM.act (h.map fun a => a (opp 0)) :=
    fun τ h => update_opp_follows (M := trapM) s hs τ h
  have hle : ∀ (a : Profile UI), uI (opp 0) a ≤ 1 := fun a => by
    simp only [uI]
    exact (mul_le_mul (a 0).2.2 (a 1).2.2 (a 1).2.1 zero_le_one).trans (by norm_num)
  have hbd : ∀ (s' : RProfile UI), BoundedStream (fun t => uI (opp 0) (outcome s' t)) :=
    fun s' => ⟨1, fun t => by
      simp only [uI]
      rw [abs_of_nonneg (mul_nonneg (outcome s' t 0).2.1 (outcome s' t 1).2.1)]
      exact hle _⟩
  have hlt : ∀ τ : RStrategy UI (opp 0),
      discValue δ uI (Function.update s (opp 0) τ) (opp 0) < 1 := by
    intro τ
    set s' := Function.update s (opp 0) τ
    have m0 := outcome_machine trapM s' (hfol τ) 0
    have m1 := outcome_machine trapM s' (hfol τ) 1
    have hx : (outcome s' 0 (opp 0) : ℝ) ≤ 1 := (outcome s' 0 (opp 0)).2.2
    have e0 : (outcome s' 0 0 : ℝ) = 1 := by rw [m0.1]; rfl
    rcases hx.lt_or_eq with hx | hx
    · refine discPayoff_lt_of_le hδ.le h1 (hbd s') (fun t => hle _) (k := 0) ?_ (by simp)
      change (outcome s' 0 0 : ℝ) * (outcome s' 0 1 : ℝ) < 1
      rw [e0, one_mul]
      exact hx
    · refine discPayoff_lt_of_le hδ.le h1 (hbd s') (fun t => hle _) (k := 1) ?_ (by simpa)
      have hq : trapM.state ((seqPrefix (outcome s') 1).map fun a => a (opp 0)) = 1 := by
        rw [m0.2]
        change trapM.trans 0 _ = 1
        simp only [trapM, hx, lt_irrefl, and_false, ↓reduceIte]
      have e1 : (outcome s' 1 0 : ℝ) = 0 := by rw [m1.1, hq]; rfl
      change (outcome s' 1 0 : ℝ) * (outcome s' 1 1 : ℝ) < 1
      rw [e1, zero_mul]
      exact one_pos
  have hsup : ∀ ε > 0, ∃ τ : RStrategy UI (opp 0),
      1 - ε < discValue δ uI (Function.update s (opp 0) τ) (opp 0) := by
    intro ε hε
    set c : ℝ := 1 - min ε 1 / 2 with hc
    have hc0 : 0 ≤ c := by have := min_le_right ε 1; rw [hc]; linarith
    have hc1 : c < 1 := by have := lt_min hε one_pos; rw [hc]; linarith
    let τ : RStrategy UI (opp 0) := fun _ => ⟨c, hc0, hc1.le⟩
    refine ⟨τ, ?_⟩
    set s' := Function.update s (opp 0) τ
    have hτ : ∀ t, (outcome s' t (opp 0) : ℝ) = c := fun t => by
      have e : outcome s' t (opp 0) = τ (histFrom s' [] t) := by
        change s' (opp 0) (histFrom s' [] t) = _
        simp only [s', Function.update_self]
      rw [e]
    have hq : ∀ t, trapM.state ((seqPrefix (outcome s') t).map fun a => a (opp 0)) = 0 := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [(outcome_machine trapM s' (hfol τ) t).2, ih]
        simp only [trapM, hτ t, hc1, and_self, ↓reduceIte]
    have hw : (fun t => uI (opp 0) (outcome s' t)) = fun _ => c := by
      funext t
      change (outcome s' t 0 : ℝ) * (outcome s' t 1 : ℝ) = c
      rw [(outcome_machine trapM s' (hfol τ) t).1, hq t]
      change (1 : ℝ) * (outcome s' t (opp 0) : ℝ) = c
      rw [hτ t, one_mul]
    change 1 - ε < discPayoff δ (fun t => uI (opp 0) (outcome s' t))
    rw [hw, discPayoff_const hδ.le h1, hc]
    have := min_le_left ε 1
    linarith
  refine ⟨hlt, hsup, ?_⟩
  rintro ⟨τ', hτ'⟩
  obtain ⟨τ, hτ⟩ := hsup _ (sub_pos.2 (hlt τ'))
  have := hτ' τ
  linarith

end OR.MachineGames

namespace OR.MachineGames

open OR.StrategicGames OR.PerfectInformation OR.RepeatedGames Kreps.ChoicePreferenceUtility

variable {A : Fin 2 → Type*}

/-! ## Unused states (Lemma 168.1) -/

open Classical in
/-- The machine `M` restricted to a set `S` of its states containing the initial state; a
transition leaving `S` is redirected to the initial state. -/
noncomputable def restrictM {Q I O : Type*} (M : Machine Q I O) (S : Set Q) (h0 : M.init ∈ S) :
    Machine S I O :=
  ⟨⟨M.init, h0⟩, fun q => M.out q,
    fun q x => if h : M.trans q x ∈ S then ⟨_, h⟩ else ⟨M.init, h0⟩⟩

/-- A transition of the restricted machine that stays in `S` is the original transition. -/
theorem restrictM_trans_val {Q I O : Type*} (M : Machine Q I O) (S : Set Q) (h0 : M.init ∈ S)
    (q : S) (x : I) (h : M.trans q x ∈ S) : ((restrictM M S h0).trans q x : Q) = M.trans q x := by
  simp [restrictM, h]

/-- **Claim** (O&R, §9.3, p. 168). If a state `q` of player `i`'s machine is not used when the
machines operate, it can be eliminated without changing the outcome path: there is a machine
with fewer states giving the same outcome path, hence the same payoffs `Uₖ` for every δ and every
constituent game. (Hence, by Definition 165.1, the pair is not a Nash equilibrium:
`lemma_168_1`.) -/
theorem claim_9_3_a (P : MProfile A) (i : Fin 2) (q : Fin (P i).1)
    (hq : ∀ t, mState (machinesOf P) t i ≠ q) :
    ∃ N : FinMachine A i, complexity N < complexity (P i) ∧
      mPath (machinesOf (Function.update P i N)) = mPath (machinesOf P) ∧
      ∀ (δ : ℝ) (u : Fin 2 → Profile A → ℝ) k,
        mgU δ u (Function.update P i N) k = mgU δ u P k := by
  set M := machinesOf P i with hMdef
  set S : Set (Fin (P i).1) := Set.range fun t => mState (machinesOf P) t i with hS
  have h0 : M.init ∈ S := ⟨0, (def_9_2_b (machinesOf P)).1 i⟩
  set R := restrictM M S h0 with hR
  set s := mStrategies (machinesOf P) with hsdef
  have hmem : ∀ t, M.state ((seqPrefix (outcome s) t).map fun a => a (opp i)) ∈ S := fun t =>
    ⟨t, by dsimp only; rw [(mState_eq_state (machinesOf P) t i).1, mPath_eq_outcome]⟩
  have key : ∀ t, (R.state ((seqPrefix (outcome s) t).map fun a => a (opp i)) : Fin (P i).1) =
      M.state ((seqPrefix (outcome s) t).map fun a => a (opp i)) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have hm := hmem (t + 1)
      simp only [seqPrefix_succ, List.map_append, List.map_cons, List.map_nil,
        Machine.state_append_singleton] at hm ⊢
      rw [← ih] at hm ⊢
      exact restrictM_trans_val M S h0 _ _ hm
  have hpath : mPath (machinesOf (Function.update P i (toFinMachine R))) =
      mPath (machinesOf P) := by
    rw [mPath_eq_outcome, mPath_eq_outcome, mStrategies_update]
    refine outcome_update_of_onPath _ i _ fun t => ?_
    rw [mStrategies_apply, (def_9_2_c (toFinMachine R) R).2.2.1]
    change M.out (R.state _ : Fin (P i).1) = M.out (M.state _)
    rw [key t]
  refine ⟨toFinMachine R, ?_, hpath, fun δ u k => ?_⟩
  · have h := Finite.card_subtype_lt (p := fun x => x ∈ S) (x := q)
      (by rintro ⟨t, ht⟩; exact hq t ht)
    change Nat.card S < (P i).1
    rwa [Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin] at h
  · simp only [mgU, payoffU, hpath]

/-- **Lemma 168.1** (O&R, p. 168). If `(M₁*, M₂*)` is a Nash equilibrium of a machine game, then
every state `qᵢ` of every machine `Mᵢ*` is used: `qᵢᵗ(M₁*, M₂*) = qᵢ` for some period `t`. -/
theorem lemma_168_1 {δ : ℝ} {u : Fin 2 → Profile A → ℝ}
    {G : StrategicGame (Fin 2) (FinMachine A)} (hG : IsMachineGame δ u G) {P : MProfile A}
    (hP : G.IsNashEquilibrium P) (i : Fin 2) (q : Fin (P i).1) :
    ∃ t, mState (machinesOf P) t i = q := by
  by_contra h
  push Not at h
  obtain ⟨N, hc, -, hU⟩ := claim_9_3_a P i q h
  exact hG.no_better_simpler hP i N ⟨(hU δ u i).ge, hc.le, Or.inr hc⟩

/-! ## Lemma 168.2 -/

/-- Bounded payoffs of a game with finitely many outcomes. -/
theorem abs_u_le_sum [Fintype (Profile A)] (u : Fin 2 → Profile A → ℝ) (k : Fin 2)
    (a : Profile A) : |u k a| ≤ ∑ k', ∑ b, |u k' b| :=
  (Finset.single_le_sum (f := fun b => |u k b|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ a)).trans (Finset.single_le_sum (f := fun k' => ∑ b, |u k' b|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k))

/-- With finite action sets, against the machine of player `i` in a profile, player `j = opp i` has
a finite machine with `c(Mᵢ)` states whose payoff is at least that of every repeated-game strategy
(the machine of `claim_9_3_d`). -/
theorem exists_brFinMachine [∀ k, Finite (A k)] {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    (u : Fin 2 → Profile A → ℝ) (P : MProfile A) (i : Fin 2) :
    ∃ N : FinMachine A (opp i), complexity N = complexity (P i) ∧
      ∀ τ : RStrategy A (opp i), discValue δ u
        (Function.update (mStrategies (machinesOf P)) (opp i) τ) (opp i) ≤
          mgU δ u (Function.update P (opp i) N) (opp i) := by
  let _ : Fintype (Profile A) := Fintype.ofFinite _
  have : Nonempty (A (opp i)) := ⟨(P (opp i)).2.out (P (opp i)).2.init⟩
  obtain ⟨N, -, -, hN⟩ := claim_9_3_d (u := u) (M := machinesOf P i) h0 h1
    (abs_u_le_sum u (opp i)) (mStrategies (machinesOf P)) (mStrategies_apply _ i)
  refine ⟨⟨(P i).1, N⟩, rfl, fun τ => ?_⟩
  rw [mgU_update]
  exact hN τ

/-- **Lemma 168.2** (O&R, pp. 168-169), with finite action sets (O&R's Derman step needs them:
`claim_9_3_b_printed_false`). If `(M₁*, M₂*)` is a Nash equilibrium of a machine game then
`c(M₁*) = c(M₂*)`, and the pair of strategies of the repeated game executed by `(M₁*, M₂*)` is a
Nash equilibrium of the δ-discounted repeated game. -/
theorem lemma_168_2 [∀ k, Finite (A k)] {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    {u : Fin 2 → Profile A → ℝ} {G : StrategicGame (Fin 2) (FinMachine A)}
    (hG : IsMachineGame δ u G) {P : MProfile A} (hP : G.IsNashEquilibrium P) :
    complexity (P 0) = complexity (P 1) ∧ IsNE (discPrefers δ) u (mStrategies (machinesOf P)) := by
  let _ : Fintype (Profile A) := Fintype.ofFinite _
  have hc : ∀ i, complexity (P (opp i)) ≤ complexity (P i) := fun i => by
    obtain ⟨N, hN, hbr⟩ := exists_brFinMachine h0 h1 u P i
    by_contra hlt
    push Not at hlt
    refine hG.no_better_simpler hP (opp i) N ⟨?_, by rw [hN]; exact hlt.le,
      Or.inr (by rw [hN]; exact hlt)⟩
    have := hbr (mStrategies (machinesOf P) (opp i))
    rwa [Function.update_eq_self, ← mgU_eq_discValue] at this
  have heq : ∀ i, complexity (P (opp i)) = complexity (P i) := fun i =>
    le_antisymm (hc i) (by have := hc (opp i); rwa [opp_opp] at this)
  have hbr : ∀ i (τ : RStrategy A (opp i)),
      discValue δ u (Function.update (mStrategies (machinesOf P)) (opp i) τ) (opp i) ≤
        discValue δ u (mStrategies (machinesOf P)) (opp i) := fun i τ => by
    obtain ⟨N, hN, hbr⟩ := exists_brFinMachine h0 h1 u P i
    refine (hbr τ).trans (not_lt.1 fun hlt => hG.no_better_simpler hP (opp i) N
      ⟨?_, by rw [hN, heq i], Or.inl ?_⟩)
    · rw [mgU_eq_discValue]
      exact hlt.le
    · rw [mgU_eq_discValue]
      exact hlt
  refine ⟨by have := heq 0; rw [opp_zero] at this; exact this.symm, ?_⟩
  rw [isNE_disc_iff_discValue (abs_u_le_sum u) h0 h1]
  intro k τ
  obtain ⟨i, rfl⟩ : ∃ i, k = opp i := ⟨opp k, (opp_opp k).symm⟩
  exact hbr i τ

/-- **Lemma 168.2** (O&R, pp. 168-169), the form used in the proofs of Lemma 170.1 and
Proposition 171.1. In a Nash equilibrium of a machine game with finite action sets, for every
solution `V` of player `j = opp i`'s Bellman equation against `Mᵢ*`: `Uⱼ(M₁*, M₂*) = V(qᵢ⁰)`, and
for `δ > 0` player `j`'s action in every period `t` is in `Aⱼ(qᵢᵗ(M₁*, M₂*))`. -/
theorem lemma_168_2_br [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)] {δ : ℝ} (h0 : 0 ≤ δ)
    (h1 : δ < 1) {u : Fin 2 → Profile A → ℝ} {G : StrategicGame (Fin 2) (FinMachine A)}
    (hG : IsMachineGame δ u G) {P : MProfile A} (hP : G.IsNashEquilibrium P) (i : Fin 2)
    {V : Fin (P i).1 → ℝ} (hV : bellmanOp δ u (machinesOf P i) V = V) :
    mgU δ u P (opp i) = V (machinesOf P i).init ∧
      (0 < δ → ∀ t, mPath (machinesOf P) t (opp i) ∈
        brActions δ u (machinesOf P i) V (mState (machinesOf P) t i)) := by
  have hNE := (isNE_disc_iff_discValue (abs_u_le_sum u) h0 h1 _).1 (lemma_168_2 h0 h1 hG hP).2
  set s := mStrategies (machinesOf P) with hsdef
  have hs := mStrategies_apply (machinesOf P) i
  obtain ⟨⟨τ, hτ⟩, hmax⟩ := br_isGreatest h0 h1 (abs_u_le_sum u (opp i)) hV s hs
  have hval : discValue δ u s (opp i) = V (machinesOf P i).init := by
    refine le_antisymm (hmax ⟨s (opp i), by simp only [Function.update_eq_self]⟩) ?_
    rw [← hτ]
    exact hNE (opp i) τ
  refine ⟨by rw [mgU_eq_discValue, hval], fun hδ t => ?_⟩
  have hc := (claim_9_3_c hδ h1 (abs_u_le_sum u (opp i)) hV s hs).1 (hNE (opp i)) t
  have hst : brState (machinesOf P i) s t = mState (machinesOf P) t i := by
    rw [(mState_eq_state (machinesOf P) t i).1, mPath_eq_outcome]
    rfl
  rw [mPath_eq_outcome, ← hst]
  exact hc

/-! ## Machine games with more than two players (Exercise 169.1) -/

/-- The actions of the players other than `i`. -/
abbrev Others {ι : Type*} (B : ι → Type*) (i : ι) := (j : {j : ι // j ≠ i}) → B j

/-- The other players' actions in an outcome. -/
def othersOf {ι : Type*} {B : ι → Type*} (i : ι) (a : Profile B) : Others B i := fun j => a j

/-- A machine of player `i` of an `n`-player game in the sense of Chapter 9: its transitions read
the other players' actions (Exercise 169.1, three players). -/
abbrev NMachine {ι : Type*} (B : ι → Type*) (i : ι) (Q : Type*) := Machine Q (Others B i) (B i)

/-- The finite machines of player `i` (states `Fin n`), the strategies of the machine game. -/
abbrev NFinMachine {ι : Type*} (B : ι → Type*) (i : ι) := Σ n : ℕ, NMachine B i (Fin n)

/-- Profiles of finite machines. -/
abbrev NProfile {ι : Type*} (B : ι → Type*) := (i : ι) → NFinMachine B i

/-- The repeated-game strategies executed by a profile of finite machines. -/
def nStrat {ι : Type*} {B : ι → Type*} (P : NProfile B) : RProfile B :=
  fun k h => (P k).2.act (h.map (othersOf k))

/-- The outcome path of a profile of finite machines. -/
def nPath {ι : Type*} {B : ι → Type*} (P : NProfile B) : ℕ → Profile B :=
  runPath fun k => (P k).2.comap (othersOf k)

/-- Player `i`'s δ-discounted payoff `Uᵢ` of a profile of finite machines. -/
noncomputable def nU {ι : Type*} {B : ι → Type*} (δ : ℝ) (u : ι → Profile B → ℝ) (P : NProfile B)
    (i : ι) : ℝ :=
  discPayoff δ (fun t => u i (nPath P t))

/-- The complexity (number of states) of a finite machine. -/
def nComplexity {ι : Type*} {B : ι → Type*} {i : ι} (N : NFinMachine B i) : ℕ := N.1

/-- The outcome path of a machine profile is the outcome of the strategies it executes. -/
theorem nPath_eq {ι : Type*} {B : ι → Type*} (P : NProfile B) : nPath P = outcome (nStrat P) := by
  rw [nPath, runPath_eq_outcome]
  congr 1
  funext k h
  exact Machine.act_comap _ _ h

/-- Replacing player `k`'s machine replaces his executed strategy. -/
theorem nStrat_update {ι : Type*} [DecidableEq ι] {B : ι → Type*} (P : NProfile B) (k : ι)
    (N : NFinMachine B k) :
    nStrat (Function.update P k N) =
      Function.update (nStrat P) k (fun h => N.2.act (h.map (othersOf k))) := by
  funext l h
  by_cases hl : l = k
  · subst hl
    rw [Function.update_self l _ (nStrat P)]
    change (Function.update P l N l).2.act _ = _
    rw [Function.update_self]
  · rw [Function.update_of_ne hl _ (nStrat P)]
    change (Function.update P k N l).2.act _ = _
    rw [Function.update_of_ne hl]
    rfl

/-- The printed clause of Definition 165.1 for `n` players: `≻ᵢ` whenever `Uᵢ` rises at equal
complexity, or complexity falls at equal `Uᵢ`. -/
def IsNMachineGame {ι : Type*} [DecidableEq ι] {B : ι → Type*} (δ : ℝ) (u : ι → Profile B → ℝ)
    (G : StrategicGame ι (NFinMachine B)) : Prop :=
  ∀ i (P P' : NProfile B),
    (nU δ u P' i < nU δ u P i ∧ nComplexity (P i) = nComplexity (P' i)) ∨
      (nU δ u P i = nU δ u P' i ∧ nComplexity (P i) < nComplexity (P' i)) →
      Strict (G.pref i) P P'

/-- Lexicographic preferences of the `n`-player machine game. -/
def nLexPref {ι : Type*} {B : ι → Type*} (δ : ℝ) (u : ι → Profile B → ℝ) (i : ι)
    (P P' : NProfile B) : Prop :=
  nU δ u P' i < nU δ u P i ∨ (nU δ u P i = nU δ u P' i ∧ nComplexity (P i) ≤ nComplexity (P' i))

/-- Lexicographic preferences are preference orderings. -/
theorem isPreference_nLexPref {ι : Type*} {B : ι → Type*} (δ : ℝ) (u : ι → Profile B → ℝ)
    (i : ι) : IsPreference (nLexPref δ u i) where
  complete P P' := by
    rcases lt_trichotomy (nU δ u P i) (nU δ u P' i) with h | h | h
    · exact Or.inr (Or.inl h)
    · rcases le_total (nComplexity (P i)) (nComplexity (P' i)) with hc | hc
      · exact Or.inl (Or.inr ⟨h, hc⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hc⟩)
    · exact Or.inl (Or.inl h)
  refl P := Or.inr ⟨rfl, le_rfl⟩
  trans P P' P'' h1 h2 := by
    rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
    · exact Or.inl (h2.trans h1)
    · exact Or.inl (h2 ▸ h1)
    · exact Or.inl (h1 ▸ h2)
    · exact Or.inr ⟨h1.trans h2, h1'.trans h2'⟩

/-- The lexicographic `n`-player machine game. -/
def nLexGame {ι : Type*} {B : ι → Type*} (δ : ℝ) (u : ι → Profile B → ℝ) :
    StrategicGame ι (NFinMachine B) :=
  ⟨nLexPref δ u, isPreference_nLexPref δ u⟩

/-- Strict lexicographic preference: a higher payoff, or the same payoff with fewer states. -/
theorem strict_nLexPref_iff {ι : Type*} {B : ι → Type*} (δ : ℝ) (u : ι → Profile B → ℝ) (i : ι)
    (P P' : NProfile B) : Strict (nLexPref δ u i) P P' ↔
      nU δ u P' i < nU δ u P i ∨
        (nU δ u P i = nU δ u P' i ∧ nComplexity (P i) < nComplexity (P' i)) := by
  unfold Strict nLexPref
  constructor
  · rintro ⟨h1 | ⟨h1, h1'⟩, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, lt_of_le_of_ne h1' fun he => h2 (Or.inr ⟨h1.symm, he.ge⟩)⟩
  · rintro (h | ⟨h, h'⟩)
    · refine ⟨Or.inl h, ?_⟩
      rintro (h2 | ⟨h2, -⟩)
      · exact lt_asymm h h2
      · exact h.ne h2
    · refine ⟨Or.inr ⟨h, h'.le⟩, ?_⟩
      rintro (h2 | ⟨-, h2⟩)
      · exact h2.ne h
      · exact absurd h2 (not_le.mpr h')

/-- The lexicographic `n`-player machine game satisfies the clause of Definition 165.1. -/
theorem nLexGame_isNMachineGame {ι : Type*} [DecidableEq ι] {B : ι → Type*} (δ : ℝ)
    (u : ι → Profile B → ℝ) : IsNMachineGame δ u (nLexGame δ u) := by
  intro i P P' h
  rw [show (nLexGame δ u).pref i = nLexPref δ u i from rfl, strict_nLexPref_iff]
  rcases h with ⟨h, -⟩ | h
  · exact Or.inl h
  · exact Or.inr h

/-- Nash equilibria of the lexicographic `n`-player machine game. -/
theorem nLexGame_isNE_iff {ι : Type*} [DecidableEq ι] {B : ι → Type*} (δ : ℝ)
    (u : ι → Profile B → ℝ) (P : NProfile B) :
    (nLexGame δ u).IsNashEquilibrium P ↔ ∀ i (N : NFinMachine B i),
      nU δ u (Function.update P i N) i ≤ nU δ u P i ∧
        (nU δ u (Function.update P i N) i = nU δ u P i →
          nComplexity (P i) ≤ nComplexity N) := by
  rw [StrategicGame.isNashEquilibrium_iff_not_strict]
  refine forall_congr' fun i => forall_congr' fun N => ?_
  rw [show (nLexGame δ u).pref i = nLexPref δ u i from rfl, strict_nLexPref_iff,
    Function.update_self]
  constructor
  · intro h
    exact ⟨not_lt.mp fun h' => h (Or.inl h'), fun he => not_lt.mp fun h' => h (Or.inr ⟨he, h'⟩)⟩
  · rintro ⟨h1, h2⟩ (h | ⟨he, hc⟩)
    · exact absurd h (not_lt.mpr h1)
    · exact absurd (h2 he) (not_le.mpr hc)

/-! ### The example: two players alternate, a third is indifferent -/

/-- Action sets `{0, 1}` for three players. -/
abbrev B3 : Fin 3 → Type := fun _ => Fin 2

/-- Players `0` and `1` get `1` when their actions match and `0` otherwise; player `2` always
gets `0`. -/
def u3 : Fin 3 → Profile B3 → ℝ := fun k a => if k = 2 then 0 else if a 0 = a 1 then 1 else 0

/-- The two-state machine that alternates `0, 1, 0, 1, …` whatever it reads. -/
def altM {I : Type*} : Machine (Fin 2) I (Fin 2) := ⟨0, id, fun q _ => q + 1⟩

/-- The one-state machine that always plays `0`. -/
def constM {I : Type*} : Machine (Fin 1) I (Fin 2) := ⟨0, fun _ => 0, fun _ _ => 0⟩

/-- The equilibrium of Exercise 169.1: players `0` and `1` use `altM` (two states), player `2`
uses `constM` (one state). -/
def P3 : NProfile B3 := fun k => if k = 2 then ⟨1, constM⟩ else ⟨2, altM⟩

/-- The parity of `t` as an action. -/
def par (t : ℕ) : Fin 2 := ⟨t % 2, Nat.mod_lt _ two_pos⟩

/-- `altM` plays the parity of the length of the history. -/
theorem altM_act {I : Type*} (g : List I) :
    (altM : Machine (Fin 2) I (Fin 2)).act g = par g.length := by
  have key : ∀ (g : List I) (q : Fin 2),
      ((g.foldl (altM : Machine (Fin 2) I (Fin 2)).trans q : Fin 2) : ℕ) =
        ((q : ℕ) + g.length) % 2 := by
    intro g
    induction g with
    | nil => intro q; simp [Nat.mod_eq_of_lt q.2]
    | cons x g ih =>
      intro q
      rw [List.foldl_cons, ih, List.length_cons]
      change (((q + 1 : Fin 2) : ℕ) + _) % 2 = _
      rw [Fin.val_add]
      have h1 : ((1 : Fin 2) : ℕ) = 1 := rfl
      rw [h1]
      omega
  apply Fin.ext
  change ((Machine.state altM g : Fin 2) : ℕ) = g.length % 2
  rw [Machine.state, key]
  change (((0 : Fin 2) : ℕ) + g.length) % 2 = _
  rw [Fin.val_zero, zero_add]

/-- A player following `altM` plays the parity of the period. -/
theorem outcome_alt (s : RProfile B3) (k : Fin 3) {I : Type*} (f : Profile B3 → I)
    (h : ∀ g, s k g = (altM : Machine (Fin 2) I (Fin 2)).act (g.map f)) (t : ℕ) :
    outcome s t k = par t := by
  change s k (histFrom s [] t) = _
  rw [h, altM_act, List.length_map, length_histFrom, List.length_nil, zero_add]

/-- A player following a one-state machine plays a constant action. -/
theorem outcome_one (s : RProfile B3) (k : Fin 3) {I : Type*} (N : Machine (Fin 1) I (Fin 2))
    (f : Profile B3 → I) (h : ∀ g, s k g = N.act (g.map f)) (t : ℕ) :
    outcome s t k = N.out 0 := by
  change s k (histFrom s [] t) = _
  rw [h]
  exact congrArg N.out (Subsingleton.elim _ _)

theorem u3_abs_le (k : Fin 3) (a : Profile B3) : |u3 k a| ≤ 1 := by
  unfold u3
  split_ifs <;> norm_num

/-- If, in every period, players `0` and `1` match exactly when `x` equals the parity of the
period, then the payoff of player `k ∈ {0, 1}` is below `1` (for `0 < δ < 1`). -/
theorem u3_lt {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1) (s : RProfile B3) (k : Fin 3) (hk : k ≠ 2)
    (x : Fin 2) (hm : ∀ t : ℕ, outcome s t 0 = outcome s t 1 ↔ x = par t) :
    discPayoff δ (fun t => u3 k (outcome s t)) < 1 := by
  have hb : ∀ t, u3 k (outcome s t) ≤ 1 := fun t => (le_abs_self _).trans (u3_abs_le _ _)
  have hne : ∃ t : ℕ, ¬ x = par t := by
    fin_cases x
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  obtain ⟨t, hxt⟩ := hne
  refine discPayoff_lt_of_le hδ.le h1 ⟨1, fun t => u3_abs_le _ _⟩ hb (k := t) ?_ (pow_pos hδ t)
  have : ¬ outcome s t 0 = outcome s t 1 := fun h => hxt ((hm t).1 h)
  simp only [u3, hk, this, ↓reduceIte]
  norm_num

/-- **Exercise 169.1** (O&R, p. 169). A three-player game whose machine game has a Nash
equilibrium in which the numbers of states differ: players `0` and `1` (actions `{0, 1}`) get `1`
when their actions match and `0` otherwise, player `2` always gets `0`. With lexicographic
preferences (a machine game: `nLexGame_isNMachineGame`), for every `δ ∈ (0, 1)` the profile in
which players `0` and `1` alternate `0, 1, 0, …` with two-state machines and player `2` uses a
one-state machine is a Nash equilibrium, with complexities `(2, 2, 1)`. (Lemma 168.2 fails for
three players: player `2`'s machine need not mirror the others'.) -/
theorem exercise_169_1 {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1) :
    IsNMachineGame δ u3 (nLexGame δ u3) ∧ (nLexGame δ u3).IsNashEquilibrium P3 ∧
      nComplexity (P3 0) = 2 ∧ nComplexity (P3 1) = 2 ∧ nComplexity (P3 2) = 1 := by
  refine ⟨nLexGame_isNMachineGame δ u3, ?_, rfl, rfl, rfl⟩
  rw [nLexGame_isNE_iff]
  have hP : ∀ t, nPath P3 t 0 = par t ∧ nPath P3 t 1 = par t := fun t => by
    rw [nPath_eq]
    exact ⟨outcome_alt _ 0 (othersOf 0) (fun g => rfl) t,
      outcome_alt _ 1 (othersOf 1) (fun g => rfl) t⟩
  have hU : ∀ k, k ≠ 2 → nU δ u3 P3 k = 1 := fun k hk => by
    have : (fun t => u3 k (nPath P3 t)) = fun _ => 1 := funext fun t => by
      simp only [u3, hk, (hP t).1, (hP t).2, ↓reduceIte]
    rw [nU, this, discPayoff_const hδ.le h1]
  have hle : ∀ k (P : NProfile B3), nU δ u3 P k ≤ 1 := fun k P => by
    have := discPayoff_mono hδ.le h1 ⟨1, fun t => u3_abs_le k (nPath P t)⟩
      ⟨1, fun _ => by norm_num⟩ (fun t => (le_abs_self _).trans (u3_abs_le k (nPath P t)))
    rwa [discPayoff_const hδ.le h1] at this
  have h2 : ∀ P : NProfile B3, nU δ u3 P 2 = 0 := fun P => by
    have : (fun t => u3 2 (nPath P t)) = fun _ => 0 := funext fun t => by simp [u3]
    rw [nU, this, discPayoff_const hδ.le h1]
  intro k ⟨n, N⟩
  have hn : 0 < n := Fin.pos N.init
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  · refine ⟨(hle _ _).trans (hU 0 (by decide)).ge, fun he => ?_⟩
    change 2 ≤ n
    by_contra hn2
    obtain rfl : n = 1 := by omega
    have hlt := u3_lt hδ h1 (nStrat (Function.update P3 0 ⟨1, N⟩)) 0 (by decide) (N.out 0)
      fun t => by
        rw [outcome_one _ 0 N (othersOf 0) (fun g => by
            rw [nStrat_update, Function.update_self]) t,
          outcome_alt _ 1 (othersOf 1) (fun g => by
            rw [nStrat_update, Function.update_of_ne (by decide)]; rfl) t]
    rw [nU, nPath_eq, hU 0 (by decide)] at he
    linarith
  · refine ⟨(hle _ _).trans (hU 1 (by decide)).ge, fun he => ?_⟩
    change 2 ≤ n
    by_contra hn2
    obtain rfl : n = 1 := by omega
    have hlt := u3_lt hδ h1 (nStrat (Function.update P3 1 ⟨1, N⟩)) 1 (by decide) (N.out 0)
      fun t => by
        rw [outcome_one _ 1 N (othersOf 1) (fun g => by
            rw [nStrat_update, Function.update_self]) t,
          outcome_alt _ 0 (othersOf 0) (fun g => by
            rw [nStrat_update, Function.update_of_ne (by decide)]; rfl) t, eq_comm]
    rw [nU, nPath_eq, hU 1 (by decide)] at he
    linarith
  · exact ⟨by rw [h2, h2], fun _ => hn⟩

end OR.MachineGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The structure of the equilibria of a machine game (O&R §9.3, pp. 169-172)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 9, §9.3 from Figure 169.1 to the end
of the section (pp. 169-172). Two players `Fin 2`; book period `t` is Lean index `t - 1`.

## Results

* `lemma_170_1`: in a Nash equilibrium of a machine game (finite action sets, `0 < δ < 1`), if a
  player takes the same action in two periods so does the other. O&R's proof establishes the
  statement with the players exchanged (`lemma_170_1_swapped`): if `aⱼᵗ = aⱼˢ` but `aᵢᵗ ≠ aᵢˢ`,
  player `j` merges the states `qᵢᵗ, qᵢˢ` of `i`'s machine into one state of a best-response
  machine (`strMergeM`), telling them apart by `i`'s action, and so needs fewer states.
* `proposition_171_1`: in a Nash equilibrium the states of periods `1, …, t* − 1` are distinct
  and from `t*` on both machines repeat with a common period `1 ≤ ℓ < t*`, and `c(Mᵢ*) = t* − 1`.
  The step "`tⱼ = tᵢ`" (`str_no_skip`) jumps ahead in the machine of the player whose cycle starts
  later; when that cycle would start in period 1 the jump is made by changing the initial state
  (O&R's transition out of `qⱼ^{tᵢ−1}` is undefined there). The printed statement without
  `ℓ ≥ 1` is satisfied by every machine pair (`proposition_171_1_printed_trivial`).
* `def_9_3_a` (`cycleStart`, `cycleEnd`: O&R's `t₀`, `t*`), `claim_9_3_l` (introductory states
  entered once, cycle states once per cycle, `c(Mᵢ*) = t*`-in-Lean, a bijection between the
  machines' states), `claim_9_3_k` and `claim_9_3_k_pd` (two-action games: the path uses a
  "diagonal" pair of outcomes), `claim_9_3_n` (equilibrium after every history:
  `IsNashAfterEveryHistory`, with instance `strAllD_isNashAfterEveryHistory`; then there is no
  introductory phase).
* Figure 169.1 (`fig169`, `fig169P`; states `figSt`): `claim_9_3_e` (the path), `claim_9_3_f`
  (for `k ≥ 2` and every `δ ∈ (9/10, 1)` a Nash equilibrium of the repeated game, by value
  functions `figV`), `claim_9_3_g` (the `k + 2`-state machine `M₁'` gives the same path, so the
  pair is not a Nash equilibrium of any machine game), `claim_9_3_h` (player 2 exploits `M₁'` for
  every `δ ∈ (2/3, 1)`), `claim_9_3_j` (the path violates Lemma 170.1).

Lemma 170.1, Proposition 171.1 and the claims built on them assume finite action sets, as
Lemma 168.2 does (O&R's Derman step needs them: `claim_9_3_b_printed_false`).
-/

namespace OR.MachineGames

open OR.StrategicGames OR.PerfectInformation OR.RepeatedGames Kreps.ChoicePreferenceUtility

variable {A : Fin 2 → Type*}

/-! ## Machines that reproduce the outcome path -/

/-- If a machine `N` of player `i`, fed the opponent's actions along the outcome path of `P`, runs
through the states `r t` and plays player `i`'s actions of that path, then replacing `Mᵢ` by `N`
does not change the outcome path. -/
theorem str_simPath (P : MProfile A) (i : Fin 2) {R : Type*} [Finite R] (N : MMachine A i R)
    (r : ℕ → R) (h0 : r 0 = N.init) (hout : ∀ t, N.out (r t) = mPath (machinesOf P) t i)
    (hstep : ∀ t, r (t + 1) = N.trans (r t) (mPath (machinesOf P) t (opp i))) :
    mPath (machinesOf (Function.update P i (toFinMachine N))) = mPath (machinesOf P) := by
  have hst : ∀ t, N.state ((seqPrefix (mPath (machinesOf P)) t).map fun a => a (opp i)) = r t := by
    intro t
    induction t with
    | zero => exact h0.symm
    | succ t ih =>
      rw [seqPrefix_succ, List.map_append, List.map_cons, List.map_nil,
        Machine.state_append_singleton, ih, hstep]
  rw [mPath_eq_outcome, mStrategies_update, mPath_eq_outcome]
  refine outcome_update_of_onPath _ i _ fun t => ?_
  rw [(def_9_2_c (toFinMachine N) N).2.2.1, mStrategies_apply, ← mPath_eq_outcome,
    ← (mState_eq_state (machinesOf P) t i).2]
  change N.out (N.state _) = _
  rw [hst, hout]

/-- In a Nash equilibrium of a machine game no player has a machine with at most as many states
that reproduces the outcome path but leaves one of its states unused: restricting it to the
states it uses gives a machine with fewer states and the same payoff. -/
theorem str_not_nash_of_sim {δ : ℝ} {u : Fin 2 → Profile A → ℝ}
    {G : StrategicGame (Fin 2) (FinMachine A)} (hG : IsMachineGame δ u G) {P : MProfile A}
    (hP : G.IsNashEquilibrium P) (i : Fin 2) {R : Type*} [Finite R] (N : MMachine A i R)
    (r : ℕ → R) (h0 : r 0 = N.init) (hout : ∀ t, N.out (r t) = mPath (machinesOf P) t i)
    (hstep : ∀ t, r (t + 1) = N.trans (r t) (mPath (machinesOf P) t (opp i)))
    (hR : Nat.card R ≤ complexity (P i)) (q : R) (hq : ∀ t, r t ≠ q) : False := by
  set S : Set R := Set.range r with hS
  have hS0 : N.init ∈ S := ⟨0, h0⟩
  set N' := restrictM N S hS0 with hN'
  have hpath := str_simPath P i N' (fun t => ⟨r t, t, rfl⟩) (Subtype.ext h0) hout fun t => by
    refine Subtype.ext ?_
    have hm : N.trans (r t) (mPath (machinesOf P) t (opp i)) ∈ S := ⟨t + 1, hstep t⟩
    rw [restrictM_trans_val N S hS0 _ _ hm]
    exact hstep t
  have hc : complexity (toFinMachine N') < complexity (P i) := by
    have h := Finite.card_subtype_lt (p := fun x => x ∈ S) (x := q)
      (by rintro ⟨t, ht⟩; exact hq t ht)
    exact lt_of_lt_of_le h hR
  have hU : mgU δ u (Function.update P i (toFinMachine N')) i = mgU δ u P i := by
    simp only [mgU, payoffU, hpath]
  exact hG.no_better_simpler hP i _ ⟨hU.ge, hc.le, Or.inr hc⟩

/-! ## Lemma 170.1 -/

/-- Transport along `k = k'` commutes with evaluating an action profile. -/
theorem str_cast_app {k k' : Fin 2} (h : k = k') (a : Profile A) :
    cast (congrArg A h) (a k) = a k' := by
  subst h
  rfl

/-- An action of player `opp (opp i)` as an action of player `i`. -/
def strCast {i : Fin 2} (y : A (opp (opp i))) : A i := cast (congrArg A (opp_opp i)) y

theorem strCast_app (i : Fin 2) (a : Profile A) : strCast (a (opp (opp i))) = a i :=
  str_cast_app (opp_opp i) a

/-- The state `qs` merged into `qt`. -/
def strMerge {Q : Type*} [DecidableEq Q] (qt qs : Q) (hts : qt ≠ qs) (q : Q) :
    {q : Q // q ≠ qs} :=
  if h : q = qs then ⟨qt, hts⟩ else ⟨q, h⟩

theorem strMerge_val {Q : Type*} [DecidableEq Q] (qt qs : Q) (hts : qt ≠ qs) (q : Q) :
    (strMerge qt qs hts q : Q) = if q = qs then qt else q := by
  unfold strMerge
  split_ifs <;> rfl

open Classical in
/-- The machine of the proof of Lemma 170.1 (O&R, p. 171), for player `j = opp i`: it carries out
the policy `σ` against player `i`'s machine `M` with the states of `M` other than `qs`; the states
`qt` and `qs` (at which `σ` plays the same action) are merged into `qt`, and when in `qt` the
machine tells them apart by `i`'s action (`fᵢ(qs)` or not). -/
noncomputable def strMergeM {i : Fin 2} {Q : Type*} [DecidableEq Q] (M : MMachine A i Q)
    (σ : Q → A (opp i)) (qt qs : Q) (hts : qt ≠ qs) : MMachine A (opp i) {q : Q // q ≠ qs} :=
  ⟨strMerge qt qs hts M.init, fun q => σ q, fun q y =>
    strMerge qt qs hts (M.trans (if (q : Q) = qt ∧ strCast y = M.out qs then qs else q) (σ q))⟩

/-- **Lemma 170.1**, the form proved by O&R (with the players' roles exchanged, p. 171): in a Nash
equilibrium of a machine game with finite action sets, if player `j = opp i` takes the same
action in two periods then so does player `i`. -/
theorem lemma_170_1_swapped [∀ k, Finite (A k)] {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1)
    {u : Fin 2 → Profile A → ℝ} {G : StrategicGame (Fin 2) (FinMachine A)}
    (hG : IsMachineGame δ u G) {P : MProfile A} (hP : G.IsNashEquilibrium P) (i : Fin 2)
    (t s : ℕ) (h : mPath (machinesOf P) t (opp i) = mPath (machinesOf P) s (opp i)) :
    mPath (machinesOf P) t i = mPath (machinesOf P) s i := by
  classical
  let _ : ∀ k, Fintype (A k) := fun k => Fintype.ofFinite _
  have _ : ∀ k, Nonempty (A k) := fun k => ⟨(P k).2.out (P k).2.init⟩
  let _ : Fintype (Profile A) := Fintype.ofFinite _
  by_contra hne
  set M := machinesOf P i with hM
  set qt := mState (machinesOf P) t i with hqt
  set qs := mState (machinesOf P) s i with hqs
  have hout : ∀ t, mPath (machinesOf P) t i = M.out (mState (machinesOf P) t i) :=
    fun t => (def_9_2_b _).2.1 t i
  have hoo : M.out qt ≠ M.out qs := by rw [← hout, ← hout]; exact hne
  have hts : qt ≠ qs := fun e => hoo (by rw [e])
  obtain ⟨V, hV⟩ := exists_bellman_fixedPoint (u := u) (M := M) hδ.le h1
  obtain ⟨hU, hbr⟩ := lemma_168_2_br hδ.le h1 hG hP i hV
  obtain ⟨σ0, hσ0⟩ := exists_brPolicy (δ := δ) (u := u) (M := M) V
  set x0 := mPath (machinesOf P) t (opp i) with hx0
  set σ : Fin (P i).1 → A (opp i) := fun q => if q = qt ∨ q = qs then x0 else σ0 q with hσdef
  have hσ : ∀ q, σ q ∈ brActions δ u M V q := by
    intro q
    simp only [hσdef]
    split_ifs with hq
    · rcases hq with rfl | rfl
      · exact hbr hδ t
      · have hs := hbr hδ s
        rw [← h] at hs
        exact hs
    · exact hσ0 q
  have hσm : ∀ q, σ (strMerge qt qs hts q) = σ q := by
    intro q
    rw [strMerge_val]
    split_ifs with hq
    · subst hq
      simp [hσdef]
    · rfl
  set N := strMergeM M σ qt qs hts with hN
  set s' := Function.update (mStrategies (machinesOf P)) (opp i)
    (fun h => N.act (h.map fun a => a (opp (opp i)))) with hs'
  have hsM : ∀ h, s' i h = M.act (h.map fun a => a (opp i)) :=
    update_opp_follows (mStrategies (machinesOf P)) (mStrategies_apply _ i) _
  have hsN : ∀ h, s' (opp i) h = N.act (h.map fun a => a (opp (opp i))) := fun h => by
    simp only [hs', Function.update_self]
  have key : ∀ t, N.state ((seqPrefix (outcome s') t).map fun a => a (opp (opp i))) =
      strMerge qt qs hts (brState M s' t) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have hN1 := outcome_machine N s' hsN t
      have hM1 := outcome_machine M s' hsM t
      have e1 : brState M s' (t + 1) = M.trans (brState M s' t) (outcome s' t (opp i)) := hM1.2
      rw [hN1.2, ih, e1, hN1.1, ih]
      change strMerge qt qs hts (M.trans (if (strMerge qt qs hts (brState M s' t) : Fin _) = qt ∧
          strCast (outcome s' t (opp (opp i))) = M.out qs then qs else
          (strMerge qt qs hts (brState M s' t) : Fin _)) (σ (strMerge qt qs hts _))) = _
      rw [strCast_app, hM1.1, hσm]
      congr 2
      swap
      · exact (hσm _).symm
      change (if (strMerge qt qs hts (brState M s' t) : Fin _) = qt ∧
          M.out (brState M s' t) = M.out qs then qs else
          (strMerge qt qs hts (brState M s' t) : Fin _)) = brState M s' t
      rw [strMerge_val]
      generalize brState M s' t = r
      by_cases hr : r = qs
      · subst hr
        simp
      · by_cases hrt : r = qt
        · subst hrt
          simp [hoo]
        · simp [hr, hrt]
  have hact : ∀ t, outcome s' t (opp i) = σ (brState M s' t) := by
    intro t
    rw [(outcome_machine N s' hsN t).1, key]
    exact hσm _
  have hval : discValue δ u s' (opp i) = V M.init :=
    br_payoff_eq hδ.le h1 (abs_u_le_sum u (opp i)) hV s' hsM fun t => by
      rw [hact]
      exact hσ _
  have hcomp : complexity (P (opp i)) = complexity (P i) := by
    have := (lemma_168_2 hδ.le h1 hG hP).1
    rcases eq_or_eq_opp 0 i with rfl | rfl
    · rw [opp_zero]; exact this.symm
    · rw [opp_opp]; exact this
  have hc : complexity (toFinMachine N) < complexity (P (opp i)) := by
    rw [hcomp]
    change Nat.card {q : Fin (P i).1 // q ≠ qs} < (P i).1
    have := Finite.card_subtype_lt (p := fun q : Fin (P i).1 => q ≠ qs) (x := qs) (by simp)
    simpa using this
  have hUN : mgU δ u (Function.update P (opp i) (toFinMachine N)) (opp i) = mgU δ u P (opp i) := by
    rw [mgU_update, (def_9_2_c (toFinMachine N) N).2.2.1, hU]
    exact hval
  exact hG.no_better_simpler hP (opp i) _ ⟨hUN.ge, hc.le, Or.inr hc⟩

/-- **Lemma 170.1** (O&R, p. 170), with finite action sets (as for Lemma 168.2, on which it rests).
If `(M₁*, M₂*)` is a Nash equilibrium of a machine game then there is a one-to-one correspondence
between the actions of the two players prescribed by `(M₁*, M₂*)`: if `aᵢᵗ = aᵢˢ` then
`aⱼᵗ = aⱼˢ`. (For `t = s` there is nothing to prove, so `t ≠ s` is not assumed.) -/
theorem lemma_170_1 [∀ k, Finite (A k)] {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1)
    {u : Fin 2 → Profile A → ℝ} {G : StrategicGame (Fin 2) (FinMachine A)}
    (hG : IsMachineGame δ u G) {P : MProfile A} (hP : G.IsNashEquilibrium P) (i : Fin 2)
    (t s : ℕ) (h : mPath (machinesOf P) t i = mPath (machinesOf P) s i) :
    mPath (machinesOf P) t (opp i) = mPath (machinesOf P) s (opp i) := by
  refine lemma_170_1_swapped hδ h1 hG hP (opp i) t s ?_
  rw [opp_opp]
  exact h

/-! ## Proposition 171.1 -/

/-- The state pair of the next period is a function of the current state pair, so equal state
pairs stay equal. -/
theorem str_mState_add {Q : Fin 2 → Type*} (M : (i : Fin 2) → MMachine A i (Q i)) {a b : ℕ}
    (h : mState M a = mState M b) (m : ℕ) : mState M (a + m) = mState M (b + m) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    change runState (toRMachines M) (a + m + 1) = runState (toRMachines M) (b + m + 1)
    rw [runState_succ, runState_succ]
    exact congrArg (jointStep (toRMachines M)) ih

/-- If a sequence repeats `q T = q t₀` and continues identically, `q (T + m) = q (t₀ + m)`, then
every term from `t₀` on is one of the terms with index in `[t₀, T)`. -/
theorem str_reduce {X : Type*} (q : ℕ → X) {t0 T : ℕ} (hlt : t0 < T)
    (h : ∀ m, q (T + m) = q (t0 + m)) : ∀ t, t0 ≤ t → ∃ s, t0 ≤ s ∧ s < T ∧ q t = q s := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    by_cases hT : t < T
    · exact ⟨t, ht, hT, rfl⟩
    · obtain ⟨m, rfl⟩ : ∃ m, t = T + m := ⟨t - T, by omega⟩
      obtain ⟨s, h1, h2, h3⟩ := ih (t0 + m) (by omega) (by omega)
      exact ⟨s, h1, h2, (h m).trans h3⟩

/-- In a Nash equilibrium (finite action sets, `0 < δ < 1`), once a state of one machine recurs,
`qₖᵀ = qₖ^{t₀}`, that machine's states and the whole outcome path repeat from then on (by
Lemma 170.1, the opponent's actions repeat with the player's own). -/
theorem str_repeat [∀ k, Finite (A k)] {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1)
    {u : Fin 2 → Profile A → ℝ} {G : StrategicGame (Fin 2) (FinMachine A)}
    (hG : IsMachineGame δ u G) {P : MProfile A} (hP : G.IsNashEquilibrium P) (k : Fin 2)
    {t0 T : ℕ} (h : mState (machinesOf P) T k = mState (machinesOf P) t0 k) (m : ℕ) :
    mState (machinesOf P) (T + m) k = mState (machinesOf P) (t0 + m) k ∧
      mPath (machinesOf P) (T + m) = mPath (machinesOf P) (t0 + m) := by
  have hpath : ∀ x y, mState (machinesOf P) x k = mState (machinesOf P) y k →
      mPath (machinesOf P) x = mPath (machinesOf P) y := by
    intro x y hxy
    have hk : mPath (machinesOf P) x k = mPath (machinesOf P) y k := by
      rw [(def_9_2_b _).2.1, (def_9_2_b _).2.1, hxy]
    exact pd_ext k hk (lemma_170_1 hδ h1 hG hP k x y hk)
  induction m with
  | zero => exact ⟨h, hpath _ _ h⟩
  | succ m ih =>
    have hs : mState (machinesOf P) (T + m + 1) k = mState (machinesOf P) (t0 + m + 1) k := by
      rw [(def_9_2_b _).2.2.1, (def_9_2_b _).2.2.1, ih.1, ih.2]
    exact ⟨hs, hpath _ _ hs⟩

/-- The step "`tⱼ = tᵢ`" of the proof of Proposition 171.1 (O&R, p. 172). Suppose that player
`k`'s states in periods `0, …, T − 1` are distinct, that from `T` on they are among those of the
periods in `(a, T)`, and that the outcome path repeats with period `T − a` from `a` on. Then the
pair is not a Nash equilibrium: player `k` can jump in period `a` to the state of period `T`
(changing the transition out of the state of period `a − 1`, or, when `a = 0`, the initial
state), which reproduces the outcome path and never uses the state of period `a`. -/
theorem str_no_skip {δ : ℝ} {u : Fin 2 → Profile A → ℝ}
    {G : StrategicGame (Fin 2) (FinMachine A)} (hG : IsMachineGame δ u G) {P : MProfile A}
    (hP : G.IsNashEquilibrium P) (k : Fin 2) {a T : ℕ} (haT : a < T)
    (hdist : ∀ t t', t < T → t' < T →
      mState (machinesOf P) t k = mState (machinesOf P) t' k → t = t')
    (hC : ∀ t, T ≤ t → ∃ s, a < s ∧ s < T ∧
      mState (machinesOf P) t k = mState (machinesOf P) s k)
    (hper : ∀ t, a ≤ t → mPath (machinesOf P) (t + (T - a)) = mPath (machinesOf P) t) :
    False := by
  set M := machinesOf P k with hM
  have hrec : ∀ t, mState (machinesOf P) (t + 1) k =
      M.trans (mState (machinesOf P) t k) (mPath (machinesOf P) t (opp k)) :=
    fun t => (def_9_2_b _).2.2.1 t k
  have hout : ∀ t, M.out (mState (machinesOf P) t k) = mPath (machinesOf P) t k :=
    fun t => ((def_9_2_b _).2.1 t k).symm
  have hne : ∀ t, a ≤ t → a ≠ 0 →
      mState (machinesOf P) (t + (T - a)) k ≠ mState (machinesOf P) (a - 1) k := by
    intro t ht ha0 he
    obtain ⟨s, hs1, hs2, hs3⟩ := hC (t + (T - a)) (by omega)
    have := hdist s (a - 1) hs2 (by omega) (hs3.symm.trans he)
    omega
  let N : MMachine A k (Fin (P k).1) :=
    ⟨if a = 0 then mState (machinesOf P) T k else M.init, M.out, fun x y =>
      if a ≠ 0 ∧ x = mState (machinesOf P) (a - 1) k then mState (machinesOf P) T k
      else M.trans x y⟩
  refine str_not_nash_of_sim hG hP k N (fun t => if t < a then mState (machinesOf P) t k
    else mState (machinesOf P) (t + (T - a)) k) ?_ ?_ ?_ (by simp [complexity])
    (mState (machinesOf P) a k) ?_
  · change (if 0 < a then _ else _) = if a = 0 then _ else _
    by_cases ha : a = 0
    · simp only [ha, lt_irrefl, ↓reduceIte, Nat.zero_add, Nat.sub_zero]
    · simp only [ha, Nat.pos_of_ne_zero ha, ↓reduceIte]
      exact (def_9_2_b _).1 k
  · intro t
    change M.out (if t < a then _ else _) = _
    split_ifs with ht
    · exact hout t
    · rw [hout, hper t (by omega)]
  · intro t
    change (if t + 1 < a then _ else _) =
      if a ≠ 0 ∧ (if t < a then _ else _) = mState (machinesOf P) (a - 1) k then _ else
        M.trans (if t < a then _ else _) _
    by_cases h1 : t + 1 < a
    · have ht : t < a := by omega
      have hc : ¬ (a ≠ 0 ∧ mState (machinesOf P) t k = mState (machinesOf P) (a - 1) k) := by
        rintro ⟨-, he⟩
        have := hdist t (a - 1) (by omega) (by omega) he
        omega
      simp only [h1, ht, hc, ↓reduceIte]
      exact hrec t
    · by_cases h2 : t + 1 = a
      · have ht : t < a := by omega
        have hc : a ≠ 0 ∧ mState (machinesOf P) t k = mState (machinesOf P) (a - 1) k :=
          ⟨by omega, by rw [show a - 1 = t by omega]⟩
        simp only [h1, ht, ↓reduceIte]
        rw [show t + 1 + (T - a) = T by omega]
        exact (ite_eq_left_iff.2 fun h => absurd hc h).symm
      · have ht : ¬ t < a := by omega
        have hc : ¬ (a ≠ 0 ∧ mState (machinesOf P) (t + (T - a)) k =
            mState (machinesOf P) (a - 1) k) := fun hc => hne t (by omega) hc.1 hc.2
        simp only [h1, ht, hc, ↓reduceIte]
        rw [← hper t (by omega), show t + 1 + (T - a) = t + (T - a) + 1 by omega]
        exact hrec _
  · intro t
    split_ifs with ht
    · intro he
      have := hdist t a (by omega) haT he
      omega
    · intro he
      obtain ⟨s, hs1, hs2, hs3⟩ := hC (t + (T - a)) (by omega)
      have := hdist s a hs2 haT (hs3.symm.trans he)
      omega

/-- **Proposition 171.1** (O&R, pp. 171-172), with finite action sets (inherited from Lemma 168.2
through Lemma 170.1) and with the period length `ℓ ≥ 1` stated (O&R state only `ℓ < t*`, which
`ℓ = 0` satisfies trivially: `proposition_171_1_printed_trivial`). In a Nash equilibrium of a
machine game there are `T` (O&R's `t* − 1`) and `1 ≤ ℓ ≤ T` (O&R's `ℓ < t*`) such that, for both
players, the states of periods `1, …, t* − 1` (Lean `0, …, T − 1`) are distinct and
`qᵢᵗ = qᵢᵗ⁻ℓ` from period `t*` (Lean `T`) on; moreover `c(Mᵢ*) = t* − 1` for both players. -/
theorem proposition_171_1 [∀ k, Finite (A k)] {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1)
    {u : Fin 2 → Profile A → ℝ} {G : StrategicGame (Fin 2) (FinMachine A)}
    (hG : IsMachineGame δ u G) {P : MProfile A} (hP : G.IsNashEquilibrium P) :
    ∃ T ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ T ∧ ∀ k : Fin 2, complexity (P k) = T ∧
      (∀ t t', t < T → t' < T →
        mState (machinesOf P) t k = mState (machinesOf P) t' k → t = t') ∧
      ∀ t, T ≤ t → mState (machinesOf P) t k = mState (machinesOf P) (t - ℓ) k := by
  classical
  have hex : ∃ T, ∃ k : Fin 2, ∃ t' < T,
      mState (machinesOf P) T k = mState (machinesOf P) t' k := by
    obtain ⟨x, y, hxy, hf⟩ :=
      Finite.exists_ne_map_eq_of_infinite fun t : ℕ => mState (machinesOf P) t 0
    rcases lt_or_gt_of_ne hxy with hl | hl
    · exact ⟨y, 0, x, hl, hf.symm⟩
    · exact ⟨x, 0, y, hl, hf⟩
  set T := Nat.find hex with hTdef
  obtain ⟨i, ti, hti, hrep⟩ := Nat.find_spec hex
  have hdist : ∀ k t t', t < T → t' < T →
      mState (machinesOf P) t k = mState (machinesOf P) t' k → t = t' := by
    intro k t t' ht ht' he
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact Nat.find_min hex ht' ⟨k, t, hl, he.symm⟩
    · exact Nat.find_min hex ht ⟨k, t', hl, he⟩
  have hper_i := str_repeat hδ h1 hG hP i hrep
  have hci : complexity (P i) = T := by
    let g : Fin T → Fin (P i).1 := fun x => mState (machinesOf P) x i
    have hinj : Function.Injective g := fun x y h => Fin.ext (hdist i x y x.2 y.2 h)
    have hsurj : Function.Surjective g := by
      intro y
      obtain ⟨t, ht⟩ := lemma_168_1 hG hP i y
      by_cases htt : t < ti
      · exact ⟨⟨t, by omega⟩, ht⟩
      · obtain ⟨s, -, hs, e⟩ := str_reduce (fun t => mState (machinesOf P) t i) hti
          (fun m => (hper_i m).1) t (by omega)
        exact ⟨⟨s, hs⟩, e.symm.trans ht⟩
    have c1 := Fintype.card_le_of_injective g hinj
    have c2 := Fintype.card_le_of_surjective g hsurj
    simp only [Fintype.card_fin] at c1 c2
    exact le_antisymm c2 c1
  have hc01 := (lemma_168_2 hδ.le h1 hG hP).1
  have hcj : complexity (P (opp i)) = T := by
    rcases eq_or_eq_opp 0 i with rfl | rfl
    · rw [opp_zero, ← hc01]; exact hci
    · rw [opp_opp, hc01]; exact hci
  obtain ⟨tj, htj, hrepj⟩ : ∃ tj < T,
      mState (machinesOf P) T (opp i) = mState (machinesOf P) tj (opp i) := by
    let f : Fin (T + 1) → Fin (P (opp i)).1 := fun x => mState (machinesOf P) x (opp i)
    obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
      simp only [Fintype.card_fin]
      have : (P (opp i)).1 = T := hcj
      omega)
    have hxy' : (x : ℕ) ≠ y := fun h => hxy (Fin.ext h)
    rcases lt_or_gt_of_ne hxy' with hl | hl
    · have hy : (y : ℕ) = T := by
        by_contra hy
        exact hxy' (hdist _ x y (by omega) (by omega) hf)
      exact ⟨x, by omega,
        (congrArg (fun t => mState (machinesOf P) t (opp i)) hy).symm.trans hf.symm⟩
    · have hx : (x : ℕ) = T := by
        by_contra hx
        exact hxy' (hdist _ x y (by omega) (by omega) hf)
      exact ⟨y, by omega, (congrArg (fun t => mState (machinesOf P) t (opp i)) hx).symm.trans hf⟩
  have hper_j := str_repeat hδ h1 hG hP (opp i) hrepj
  have heq : ti = tj := by
    rcases lt_trichotomy ti tj with hlt | heq | hgt
    · exfalso
      refine str_no_skip hG hP (opp i) (a := ti) hti (hdist (opp i)) (fun t ht => ?_)
        (fun t ht => ?_)
      · obtain ⟨s, hs1, hs2, hs3⟩ := str_reduce (fun t => mState (machinesOf P) t (opp i)) htj
          (fun m => (hper_j m).1) t (by omega)
        exact ⟨s, by omega, hs2, hs3⟩
      · obtain ⟨m, rfl⟩ : ∃ m, t = ti + m := ⟨t - ti, by omega⟩
        rw [show ti + m + (T - ti) = T + m by omega]
        exact (hper_i m).2
    · exact heq
    · exfalso
      refine str_no_skip hG hP i (a := tj) htj (hdist i) (fun t ht => ?_) (fun t ht => ?_)
      · obtain ⟨s, hs1, hs2, hs3⟩ := str_reduce (fun t => mState (machinesOf P) t i) hti
          (fun m => (hper_i m).1) t (by omega)
        exact ⟨s, by omega, hs2, hs3⟩
      · obtain ⟨m, rfl⟩ : ∃ m, t = tj + m := ⟨t - tj, by omega⟩
        rw [show tj + m + (T - tj) = T + m by omega]
        exact (hper_j m).2
  subst heq
  refine ⟨T, T - ti, by omega, by omega, fun k => ?_⟩
  rcases eq_or_eq_opp i k with rfl | rfl
  · refine ⟨hci, hdist k, fun t ht => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, t = T + m := ⟨t - T, by omega⟩
    rw [show T + m - (T - ti) = ti + m by omega]
    exact (hper_i m).1
  · refine ⟨hcj, hdist _, fun t ht => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, t = T + m := ⟨t - T, by omega⟩
    rw [show T + m - (T - ti) = ti + m by omega]
    exact (hper_j m).1

/-- **Proposition 171.1** as printed (O&R, p. 171), without `ℓ ≥ 1`, is satisfied by every pair
of machines, equilibrium or not (take `t* = 1`, `ℓ = 0`): the bound `ℓ ≥ 1` is needed for
content. -/
theorem proposition_171_1_printed_trivial (P : MProfile A) :
    ∃ T ℓ : ℕ, ℓ ≤ T ∧ ∀ k : Fin 2,
      (∀ t t', t < T → t' < T →
        mState (machinesOf P) t k = mState (machinesOf P) t' k → t = t') ∧
      ∀ t, T ≤ t → mState (machinesOf P) t k = mState (machinesOf P) (t - ℓ) k :=
  ⟨0, 0, le_rfl, fun _ => ⟨fun _ _ ht => absurd ht (Nat.not_lt_zero _),
    fun t _ => by rw [Nat.sub_zero]⟩⟩

/-! ## The introductory and cycling phases (O&R, p. 171) -/

/-- Some state pair of a pair of finite machines recurs. -/
theorem str_exists_repeat (P : MProfile A) :
    ∃ t₀, ∃ t, t₀ < t ∧ mState (machinesOf P) t = mState (machinesOf P) t₀ := by
  obtain ⟨x, y, hxy, hf⟩ :=
    Finite.exists_ne_map_eq_of_infinite fun t : ℕ => mState (machinesOf P) t
  rcases lt_or_gt_of_ne hxy with hl | hl
  · exact ⟨x, y, hl, hf.symm⟩
  · exact ⟨y, x, hl, hf⟩

open Classical in
/-- O&R's `t₀` (p. 171): the first period whose state pair recurs (start of the cycling
phase). -/
noncomputable def cycleStart (P : MProfile A) : ℕ := Nat.find (str_exists_repeat P)

open Classical in
/-- O&R's `t*` (p. 171): the first period after `t₀` with the state pair of period `t₀`. -/
noncomputable def cycleEnd (P : MProfile A) : ℕ := Nat.find (Nat.find_spec (str_exists_repeat P))

open Classical in
/-- **Definition** (O&R, §9.3, p. 171). For a pair of finite machines, `t₀ = cycleStart P` is the
first period such that `qᵗ = q^{t₀}` for some `t > t₀` (for both players) and `t* = cycleEnd P` is
the first such `t`; they exist since the machines are finite. From `t₀` on the state pairs cycle
with period `t* − t₀` (the cycling phase; the periods before `t₀` form the introductory phase),
and the state pairs of the periods before `t*` are distinct. -/
theorem def_9_3_a (P : MProfile A) :
    cycleStart P < cycleEnd P ∧
    mState (machinesOf P) (cycleEnd P) = mState (machinesOf P) (cycleStart P) ∧
    (∀ t₀ t, t₀ < t → mState (machinesOf P) t = mState (machinesOf P) t₀ → cycleStart P ≤ t₀) ∧
    (∀ t, cycleStart P < t → mState (machinesOf P) t = mState (machinesOf P) (cycleStart P) →
      cycleEnd P ≤ t) ∧
    (∀ t, cycleStart P ≤ t → mState (machinesOf P) (t + (cycleEnd P - cycleStart P)) =
      mState (machinesOf P) t) ∧
    ∀ t t', t < cycleEnd P → t' < cycleEnd P →
      mState (machinesOf P) t = mState (machinesOf P) t' → t = t' := by
  have hs0 := Nat.find_spec (str_exists_repeat P)
  have hs1 := Nat.find_spec hs0
  have h0 : cycleStart P = Nat.find (str_exists_repeat P) := rfl
  have h1 : cycleEnd P = Nat.find hs0 := rfl
  have hmin0 : ∀ t₀ t, t₀ < t → mState (machinesOf P) t = mState (machinesOf P) t₀ →
      cycleStart P ≤ t₀ := fun t₀ t ht he => Nat.find_min' _ ⟨t, ht, he⟩
  have hmin1 : ∀ t, cycleStart P < t →
      mState (machinesOf P) t = mState (machinesOf P) (cycleStart P) → cycleEnd P ≤ t :=
    fun t ht he => Nat.find_min' _ ⟨ht, he⟩
  have hlt : cycleStart P < cycleEnd P := hs1.1
  have hrep : mState (machinesOf P) (cycleEnd P) = mState (machinesOf P) (cycleStart P) := hs1.2
  have hper : ∀ t, cycleStart P ≤ t → mState (machinesOf P) (t + (cycleEnd P - cycleStart P)) =
      mState (machinesOf P) t := by
    intro t ht
    obtain ⟨m, rfl⟩ : ∃ m, t = cycleStart P + m := ⟨t - cycleStart P, by omega⟩
    rw [show cycleStart P + m + (cycleEnd P - cycleStart P) = cycleEnd P + m by omega]
    exact str_mState_add _ hrep m
  refine ⟨hlt, hrep, hmin0, hmin1, hper, ?_⟩
  intro t t' ht ht' he
  by_contra hne
  wlog hl : t < t' generalizing t t'
  · exact this t' t ht' ht he.symm (Ne.symm hne) (by omega)
  have h1 := hmin0 t t' hl he.symm
  rcases h1.lt_or_eq with h1 | h1
  · -- `t₀ < t < t' < t*`: then `q^{t₀ + (t' − t)} = q^{t₀}` with `t₀ < t₀ + (t' − t) < t*`
    have e1 := str_mState_add _ he (cycleEnd P - t)
    rw [show t + (cycleEnd P - t) = cycleEnd P by omega, hrep] at e1
    have e2 := str_mState_add _ hrep (t' - t)
    have e3 : mState (machinesOf P) (cycleStart P + (t' - t)) =
        mState (machinesOf P) (cycleStart P) := by
      rw [← e2, show cycleEnd P + (t' - t) = t' + (cycleEnd P - t) by omega]
      exact e1.symm
    have := hmin1 (cycleStart P + (t' - t)) (by omega) e3
    omega
  · subst h1
    have := hmin1 t' hl he.symm
    omega

/-- The terms with index below `T − ℓ` of a sequence that is distinct on `[0, T)` and satisfies
`qₜ = q_{t − ℓ}` from `T` on (`ℓ ≥ 1`) occur only once. -/
theorem str_intro_once {X : Type*} (q : ℕ → X) {T ℓ : ℕ} (hℓ1 : 1 ≤ ℓ)
    (hd : ∀ t t', t < T → t' < T → q t = q t' → t = t')
    (hp : ∀ t, T ≤ t → q t = q (t - ℓ)) : ∀ t t', t < T - ℓ → t' ≠ t → q t' ≠ q t := by
  intro t t'
  induction t' using Nat.strong_induction_on with
  | _ t' ih =>
    intro ht hne he
    by_cases hT : t' < T
    · exact hne (hd t' t hT (by omega) he)
    · rw [hp t' (by omega)] at he
      exact ih (t' - ℓ) (by omega) ht (by omega) he

/-- Within one cycle (a window of `ℓ` consecutive periods from `T − ℓ` on) the terms of such a
sequence are distinct. -/
theorem str_cycle_once {X : Type*} (q : ℕ → X) {T ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ T)
    (hd : ∀ t t', t < T → t' < T → q t = q t' → t = t')
    (hp : ∀ t, T ≤ t → q t = q (t - ℓ)) :
    ∀ t t', T - ℓ ≤ t → t < t' → t' < t + ℓ → q t ≠ q t' := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro t' ht htt' ht' he
    by_cases hT : t' < T
    · have := hd t t' (by omega) hT he
      omega
    · by_cases hT' : t < T
      · rw [hp t' (by omega)] at he
        have := hd t (t' - ℓ) hT' (by omega) he
        omega
      · rw [hp t (by omega), hp t' (by omega)] at he
        exact ih (t - ℓ) (by omega) (t' - ℓ) (by omega) (by omega) (by omega) he

/-- Two such sequences with the same `T` and `ℓ` reduce simultaneously to indices below `T`. -/
theorem str_reduce2 {X Y : Type*} (q : ℕ → X) (r : ℕ → Y) {T ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ T)
    (hq : ∀ t, T ≤ t → q t = q (t - ℓ)) (hr : ∀ t, T ≤ t → r t = r (t - ℓ)) :
    ∀ t, ∃ s < T, q t = q s ∧ r t = r s := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases hT : t < T
    · exact ⟨t, hT, rfl, rfl⟩
    · obtain ⟨s, hs, h1, h2⟩ := ih (t - ℓ) (by omega)
      exact ⟨s, hs, (hq t (by omega)).trans h1, (hr t (by omega)).trans h2⟩

open Classical in
/-- In a Nash equilibrium, O&R's `t₀` and `t*` (`def_9_3_a`) are `T − ℓ` and `T` of
Proposition 171.1. -/
theorem str_cycle_eq {T ℓ : ℕ} {P : MProfile A} (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ T)
    (h : ∀ k : Fin 2, (∀ t t', t < T → t' < T →
        mState (machinesOf P) t k = mState (machinesOf P) t' k → t = t') ∧
      ∀ t, T ≤ t → mState (machinesOf P) t k = mState (machinesOf P) (t - ℓ) k) :
    cycleStart P = T - ℓ ∧ cycleEnd P = T := by
  obtain ⟨hlt, hrep, hmin0, hmin1, -, -⟩ := def_9_3_a P
  have hT : mState (machinesOf P) T = mState (machinesOf P) (T - ℓ) :=
    funext fun k => (h k).2 T le_rfl
  have hs : cycleStart P = T - ℓ := by
    refine le_antisymm (hmin0 _ T (by omega) hT) (not_lt.1 fun hc => ?_)
    exact str_intro_once (fun t => mState (machinesOf P) t 0) hℓ1 (h 0).1 (h 0).2
      (cycleStart P) (cycleEnd P) hc (by omega) (congrFun hrep 0)
  refine ⟨hs, le_antisymm (hmin1 T (by omega) (by rw [hs]; exact hT)) (not_lt.1 fun hc => ?_)⟩
  have := (h 0).1 _ _ hc (by omega) (congrFun hrep 0)
  omega

/-- **Claim** (O&R, §9.3, p. 171), the consequences of Proposition 171.1 (finite action sets,
`0 < δ < 1`). In a Nash equilibrium of a machine game, for each player: each state of the
introductory phase (periods before `t₀`) is entered only once, so in particular the states used
in the introductory and cycling phases are disjoint; each state used in the cycling phase appears
only once in each cycle (`t* − t₀` periods); `c(Mᵢ*)` is the number of periods before `t*`; and
there is a one-to-one correspondence between the states of the two machines, matching the states
the machines are in in each period ("each machine knows the state of the other"). -/
theorem claim_9_3_l [∀ k, Finite (A k)] {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1)
    {u : Fin 2 → Profile A → ℝ} {G : StrategicGame (Fin 2) (FinMachine A)}
    (hG : IsMachineGame δ u G) {P : MProfile A} (hP : G.IsNashEquilibrium P) :
    (∀ k t t', t < cycleStart P → t' ≠ t →
      mState (machinesOf P) t' k ≠ mState (machinesOf P) t k) ∧
    (∀ k t t', t < cycleStart P → cycleStart P ≤ t' →
      mState (machinesOf P) t' k ≠ mState (machinesOf P) t k) ∧
    (∀ k t t', cycleStart P ≤ t → t < t' → t' < t + (cycleEnd P - cycleStart P) →
      mState (machinesOf P) t k ≠ mState (machinesOf P) t' k) ∧
    (∀ k, complexity (P k) = cycleEnd P) ∧
    ∃ e : Fin (P 0).1 ≃ Fin (P 1).1, ∀ t,
      e (mState (machinesOf P) t 0) = mState (machinesOf P) t 1 := by
  obtain ⟨T, ℓ, hℓ1, hℓ, h⟩ := proposition_171_1 hδ h1 hG hP
  obtain ⟨hs, he⟩ := str_cycle_eq hℓ1 hℓ fun k => (h k).2
  have hintro : ∀ k t t', t < cycleStart P → t' ≠ t →
      mState (machinesOf P) t' k ≠ mState (machinesOf P) t k := fun k t t' ht =>
    str_intro_once (fun t => mState (machinesOf P) t k) hℓ1 (h k).2.1 (h k).2.2 t t'
      (by omega)
  refine ⟨hintro, fun k t t' ht ht' => hintro k t t' ht (by omega), fun k t t' ht htt' ht' =>
    str_cycle_once (fun t => mState (machinesOf P) t k) hℓ1 hℓ (h k).2.1 (h k).2.2 t t'
      (by omega) htt' (by omega), fun k => by rw [he]; exact (h k).1, ?_⟩
  have hbij : ∀ k : Fin 2, Function.Bijective fun x : Fin T => mState (machinesOf P) x k := by
    intro k
    refine (Fintype.bijective_iff_injective_and_card _).2
      ⟨fun x y hxy => Fin.ext ((h k).2.1 x y x.2 y.2 hxy), ?_⟩
    simp only [Fintype.card_fin]
    exact ((h k).1).symm
  refine ⟨(Equiv.ofBijective _ (hbij 0)).symm.trans (Equiv.ofBijective _ (hbij 1)),
    fun t => ?_⟩
  obtain ⟨s, hsT, e0, e1⟩ := str_reduce2 (fun t => mState (machinesOf P) t 0)
    (fun t => mState (machinesOf P) t 1) hℓ1 hℓ (h 0).2.2 (h 1).2.2 t
  simp only [Equiv.trans_apply]
  rw [e0, e1]
  have : (Equiv.ofBijective _ (hbij 0)).symm (mState (machinesOf P) s 0) = ⟨s, hsT⟩ :=
    (Equiv.ofBijective _ (hbij 0)).symm_apply_eq.2 rfl
  rw [this]
  rfl

/-! ## Games with two actions per player (claim 9.3.k) -/

/-- **Claim** (O&R, §9.3, p. 171), first part (finite action sets, `0 < δ < 1`): in a Nash
equilibrium of a machine game, two different outcomes on the path differ in both players'
actions; if each player has two actions, at most two different outcomes appear on the path. -/
theorem claim_9_3_k [∀ k, Fintype (A k)] {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1)
    {u : Fin 2 → Profile A → ℝ} {G : StrategicGame (Fin 2) (FinMachine A)}
    (hG : IsMachineGame δ u G) {P : MProfile A} (hP : G.IsNashEquilibrium P) :
    (∀ t s, mPath (machinesOf P) t ≠ mPath (machinesOf P) s →
      ∀ k, mPath (machinesOf P) t k ≠ mPath (machinesOf P) s k) ∧
    ((∀ k, Fintype.card (A k) = 2) → ∀ t s r, mPath (machinesOf P) t = mPath (machinesOf P) s ∨
      mPath (machinesOf P) s = mPath (machinesOf P) r ∨
      mPath (machinesOf P) t = mPath (machinesOf P) r) := by
  classical
  have heq : ∀ k x y, mPath (machinesOf P) x k = mPath (machinesOf P) y k →
      mPath (machinesOf P) x = mPath (machinesOf P) y := fun k x y h =>
    pd_ext k h (lemma_170_1 hδ h1 hG hP k x y h)
  refine ⟨fun t s hne k hk => hne (heq k t s hk), fun h2 t s r => ?_⟩
  by_cases hts : mPath (machinesOf P) t 0 = mPath (machinesOf P) s 0
  · exact Or.inl (heq 0 t s hts)
  by_cases hsr : mPath (machinesOf P) s 0 = mPath (machinesOf P) r 0
  · exact Or.inr (Or.inl (heq 0 s r hsr))
  by_cases htr : mPath (machinesOf P) t 0 = mPath (machinesOf P) r 0
  · exact Or.inr (Or.inr (heq 0 t r htr))
  exfalso
  have hc := Finset.card_le_univ ({mPath (machinesOf P) t 0, mPath (machinesOf P) s 0,
    mPath (machinesOf P) r 0} : Finset (A 0))
  rw [Finset.card_insert_of_notMem (by simp [hts, htr]),
    Finset.card_insert_of_notMem (by simp [hsr]), Finset.card_singleton, h2] at hc
  omega

theorem str_fin2 : ∀ a b c d : Fin 2, a ≠ c → b ≠ d → c = d → a = b := by decide

/-- **Claim** (O&R, §9.3, p. 171), the Prisoner's Dilemma (any payoffs on `{C, D}²`, finite action
sets, `0 < δ < 1`): the outcomes on the path of a Nash equilibrium of a machine game are all in
`{(C, C), (D, D)}` or all in `{(C, D), (D, C)}`. -/
theorem claim_9_3_k_pd {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1) {u : Fin 2 → Profile PDA → ℝ}
    {G : StrategicGame (Fin 2) (FinMachine PDA)} (hG : IsMachineGame δ u G) {P : MProfile PDA}
    (hP : G.IsNashEquilibrium P) :
    (∀ t, mPath (machinesOf P) t ∈ ({prof2 0 0, prof2 1 1} : Set (Profile PDA))) ∨
      ∀ t, mPath (machinesOf P) t ∈ ({prof2 0 1, prof2 1 0} : Set (Profile PDA)) := by
  have hd : ∀ t s, mPath (machinesOf P) t 0 = mPath (machinesOf P) t 1 →
      mPath (machinesOf P) s 0 = mPath (machinesOf P) s 1 := by
    intro t s ht
    by_contra hs
    have h0 : mPath (machinesOf P) s 0 ≠ mPath (machinesOf P) t 0 := fun e => hs (by
      have := lemma_170_1 hδ h1 hG hP 0 t s e.symm
      rw [opp_zero] at this
      rw [e, ht]
      exact this)
    have h1' : mPath (machinesOf P) s 1 ≠ mPath (machinesOf P) t 1 := fun e => hs (by
      have := lemma_170_1 hδ h1 hG hP 1 t s e.symm
      rw [opp_one] at this
      rw [e, ← ht]
      exact this.symm)
    exact hs (str_fin2 _ _ _ _ h0 h1' ht)
  have hmem : ∀ a : Profile PDA, (a 0 = a 1 → a ∈ ({prof2 0 0, prof2 1 1} : Set _)) ∧
      (a 0 ≠ a 1 → a ∈ ({prof2 0 1, prof2 1 0} : Set _)) := by
    intro a
    rw [eq_prof2 a]
    generalize a 0 = x
    generalize a 1 = y
    fin_cases x <;> fin_cases y <;> simp [prof2]
  by_cases h : ∃ t, mPath (machinesOf P) t 0 = mPath (machinesOf P) t 1
  · obtain ⟨t, ht⟩ := h
    exact Or.inl fun s => (hmem _).1 (hd t s ht)
  · push Not at h
    exact Or.inr fun s => (hmem _).2 (h s)

/-! ## Equilibrium after every history (claim 9.3.n) -/

/-- The machine profile in which each machine starts in the state it is in after the history
`h`. -/
def restartAt (P : MProfile A) (h : List (Profile A)) : MProfile A := fun i =>
  ⟨(P i).1, (machinesOf P i).startAt ((machinesOf P i).state (h.map fun a => a (opp i)))⟩

/-- The refinement of O&R, p. 172: after every history of the repeated game the pair of machines
(started in the states reached) is a Nash equilibrium of the machine game. -/
def IsNashAfterEveryHistory (G : StrategicGame (Fin 2) (FinMachine A)) (P : MProfile A) : Prop :=
  ∀ h : List (Profile A), G.IsNashEquilibrium (restartAt P h)

theorem restartAt_nil (P : MProfile A) : restartAt P [] = P := rfl

/-- After the first `T` periods of play the restarted machines run through the states of periods
`T, T + 1, …`. -/
theorem mState_restartAt (P : MProfile A) (T t : ℕ) (i : Fin 2) :
    mState (machinesOf (restartAt P (seqPrefix (mPath (machinesOf P)) T))) t i =
      mState (machinesOf P) (T + t) i := by
  have h := (def_9_2_b_unique (machinesOf (restartAt P (seqPrefix (mPath (machinesOf P)) T)))
    (fun t i => mState (machinesOf P) (T + t) i) (fun t => mPath (machinesOf P) (T + t))
    (fun i => (mState_eq_state (machinesOf P) T i).1) (fun t i => (def_9_2_b _).2.1 (T + t) i)
    (fun t i => (def_9_2_b _).2.2.1 (T + t) i)).1
  exact (congrFun (congrFun h t) i).symm

/-- **Claim** (O&R, §9.3, p. 172), finite action sets, `0 < δ < 1`. If the pair of machines is a
Nash equilibrium of the machine game after every history, then there is no introductory phase:
`t₀` is the first period and the state pairs cycle from the start. (That this "severely
restricts" the equilibrium paths is verbal; Exercise 173.2 is an instance.) -/
theorem claim_9_3_n [∀ k, Finite (A k)] {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1)
    {u : Fin 2 → Profile A → ℝ} {G : StrategicGame (Fin 2) (FinMachine A)}
    (hG : IsMachineGame δ u G) {P : MProfile A} (hPh : IsNashAfterEveryHistory G P) :
    cycleStart P = 0 ∧ ∀ t, mState (machinesOf P) (t + cycleEnd P) = mState (machinesOf P) t := by
  have hP : G.IsNashEquilibrium P := hPh []
  obtain ⟨T, ℓ, hℓ1, hℓ, h⟩ := proposition_171_1 hδ h1 hG hP
  obtain ⟨hs, he⟩ := str_cycle_eq hℓ1 hℓ fun k => (h k).2
  have h0 : T - ℓ = 0 := by
    by_contra hne
    obtain ⟨t, ht⟩ := lemma_168_1 hG (hPh (seqPrefix (mPath (machinesOf P)) T)) 0
      (mState (machinesOf P) 0 0)
    rw [mState_restartAt] at ht
    exact str_intro_once (fun t => mState (machinesOf P) t 0) hℓ1 (h 0).2.1 (h 0).2.2 0 (T + t)
      (by omega) (by omega) ht
  refine ⟨by rw [hs, h0], fun t => funext fun k => ?_⟩
  rw [he, (h k).2.2 (t + T) (by omega), show t + T - ℓ = t + (T - ℓ) by omega, h0, Nat.add_zero]

/-- Both players always play `D` (one-state machines). -/
def strAllD : MProfile PDA := fun i => allDN i

theorem restartAt_strAllD (h : List (Profile PDA)) : restartAt strAllD h = strAllD := by
  funext i
  have e : ∀ x : Fin 1, allDM.startAt x = allDM := fun x => by
    rw [Subsingleton.elim x 0]
    rfl
  change (⟨1, allDM.startAt (allDM.state (h.map fun a => a (opp i)))⟩ : FinMachine PDA i) =
    ⟨1, allDM⟩
  rw [e]

/-- An instance of `IsNashAfterEveryHistory`: in the Prisoner's Dilemma of Figure 166.1 with
lexicographic preferences, the pair of one-state machines that always play `D` is a Nash
equilibrium of the machine game after every history (every `δ ∈ [0, 1)`). -/
theorem strAllD_isNashAfterEveryHistory {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) :
    IsNashAfterEveryHistory (lexGame δ pd5U) strAllD := by
  intro h
  rw [restartAt_strAllD, lexGame_isNE_iff]
  have hU : ∀ i, mgU δ pd5U strAllD i = 1 := by
    intro i
    change discPayoff δ (fun t => pd5U i (mPath (machinesOf strAllD) t)) = 1
    have hp : ∀ t k, mPath (machinesOf strAllD) t k = 1 := fun t k => (def_9_2_b _).2.1 t k
    simp only [pd5U_eq, hp]
    exact discPayoff_const h0 h1 _
  intro i N
  refine ⟨?_, fun _ => (def_9_2_c N allDM).2.1⟩
  rw [hU, mgU_update, discValue_eq_discPayoff]
  set s := Function.update (mStrategies (machinesOf strAllD)) i
    (fun h => N.2.act (h.map fun a => a (opp i))) with hs
  have hsD : ∀ h, s (opp i) h = allDM.act (h.map fun a => a (opp (opp i))) := fun h => by
    rw [hs, Function.update_of_ne (opp_ne i)]
    exact mStrategies_apply _ _ _
  have hD : ∀ t, outcome s t (opp i) = 1 := fun t => (outcome_machine allDM s hsD t).1
  calc discPayoff δ (fun t => pd5U i (outcome s t)) ≤ discPayoff δ (fun _ => (1 : ℝ)) :=
        discPayoff_mono h0 h1 ⟨5, fun t => pd5U_abs_le _ _⟩ ⟨1, fun _ => by norm_num⟩
          fun t => by
            rw [pd5U_eq, hD]
            generalize outcome s t i = x
            fin_cases x <;> norm_num [pdTab]
    _ = 1 := discPayoff_const h0 h1 1

/-- The hypotheses of Lemma 170.1, Proposition 171.1 and claims 9.3.k-l have an instance: for
`δ ∈ (3/5, 1)`, the machines of Figure 167.1 form a Nash equilibrium of the lexicographic machine
game of the Prisoner's Dilemma (Example 166.2). -/
theorem str_hyp_instance : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ IsMachineGame δ pd5U (lexGame δ pd5U) ∧
    (lexGame δ pd5U).IsNashEquilibrium pmP := by
  obtain ⟨δ₀, hδ₀, h⟩ := example_166_2_ii_delta
  set δ := max δ₀ (3 / 5) + (1 - max δ₀ (3 / 5)) / 2 with hδ
  have hm : max δ₀ (3 / 5) < 1 := max_lt hδ₀ (by norm_num)
  have hlo : max δ₀ (3 / 5) < δ := by rw [hδ]; linarith
  have hhi : δ < 1 := by rw [hδ]; linarith
  have h35 : (3 : ℝ) / 5 < δ := lt_of_le_of_lt (le_max_right _ _) hlo
  refine ⟨δ, by linarith, hhi, definition_165_1_lex δ pd5U, ?_⟩
  exact (example_166_2_iv (by linarith) hhi (h δ (lt_of_le_of_lt (le_max_left _ _) hlo) hhi)).1

/-! ## Figure 169.1 -/

/-- The successor state in the machines of Figure 169.1: states `0, …, k − 1` are `I₁, …, I_k`
and `k, k + 1, k + 2, k + 3` are `Q₁, …, Q₄`; `I₁ → ⋯ → I_k → Q₁ → Q₂ → Q₃ → Q₄ → Q₁`. -/
def figNext (k : ℕ) (q : Fin (k + 4)) : Fin (k + 4) :=
  if h : q.val = k + 3 then ⟨k, by omega⟩ else ⟨q.val + 1, by have := q.isLt; omega⟩

/-- A machine of the shape of Figure 169.1: in state `q` it plays `o q`; if the opponent plays the
expected action `e q` it moves to the successor state, otherwise to `I₁`. -/
def figM (k : ℕ) (o e : ℕ → Fin 2) : Machine (Fin (k + 4)) (Fin 2) (Fin 2) :=
  ⟨⟨0, by omega⟩, fun q => o q.val, fun q x => if x = e q.val then figNext k q else ⟨0, by omega⟩⟩

/-- Player 1's actions in Figure 169.1: `D` in `I₁, …, I_k` and `Q₄`, `C` in `Q₁, Q₂, Q₃`. -/
def figO1 (k n : ℕ) : Fin 2 := if n < k ∨ n = k + 3 then 1 else 0

/-- Player 2's actions in Figure 169.1: `D` in `I₁, …, I_k` and `Q₃`, `C` in `Q₁, Q₂, Q₄`. -/
def figO2 (k n : ℕ) : Fin 2 := if n < k ∨ n = k + 2 then 1 else 0

/-- The machine `M₁` of Figure 169.1 (player 1 expects player 2's actions). -/
def fig169M1 (k : ℕ) : Machine (Fin (k + 4)) (Fin 2) (Fin 2) := figM k (figO1 k) (figO2 k)

/-- The machine `M₂` of Figure 169.1 (player 2 expects player 1's actions). -/
def fig169M2 (k : ℕ) : Machine (Fin (k + 4)) (Fin 2) (Fin 2) := figM k (figO2 k) (figO1 k)

/-- The pair `(M₁, M₂)` of Figure 169.1. -/
def fig169 (k : ℕ) : (i : Fin 2) → MMachine PDA i (Fin (k + 4)) :=
  fun i => ![fig169M1 k, fig169M2 k] i

/-- The pair of Figure 169.1 as a profile of the machine game (`k + 4` states each). -/
def fig169P (k : ℕ) : MProfile PDA := fun i => ⟨k + 4, fig169 k i⟩

/-- The common state of the two machines in (Lean) period `t`. -/
def figSt (k t : ℕ) : Fin (k + 4) :=
  if h : t < k then ⟨t, by omega⟩ else ⟨k + (t - k) % 4, by omega⟩

theorem figSt_val (k t : ℕ) : (figSt k t).val = if t < k then t else k + (t - k) % 4 := by
  unfold figSt
  split_ifs <;> rfl

theorem figSt_succ (k t : ℕ) : figSt k (t + 1) = figNext k (figSt k t) := by
  apply Fin.ext
  have hv := figSt_val k t
  have hv1 := figSt_val k (t + 1)
  unfold figNext
  split_ifs at hv hv1 <;> split_ifs <;> (try dsimp only) <;> omega

theorem figO1_lt {k n : ℕ} (h : n < k) : figO1 k n = 1 := by
  simp [figO1, h]

theorem figO2_lt {k n : ℕ} (h : n < k) : figO2 k n = 1 := by
  simp [figO2, h]

/-- When both use the machines of Figure 169.1 they are always in the same state `figSt k t`,
player 1 plays `figO1` and player 2 plays `figO2` of it. -/
theorem mPath_fig169 (k t : ℕ) :
    mPath (fig169 k) t = prof2 (figO1 k (figSt k t)) (figO2 k (figSt k t)) ∧
      ∀ i, mState (fig169 k) t i = figSt k t := by
  have h0 : ∀ i, figSt k 0 = (fig169 k i).init := by
    intro i
    have : figSt k 0 = ⟨0, by omega⟩ := Fin.ext (by rw [figSt_val, Fin.val_mk]; split_ifs <;> omega)
    fin_cases i <;> exact this
  have ha : ∀ t i, prof2 (figO1 k (figSt k t)) (figO2 k (figSt k t)) i =
      (fig169 k i).out (figSt k t) := by
    intro t i
    fin_cases i <;> rfl
  have hq : ∀ t i, figSt k (t + 1) = (fig169 k i).trans (figSt k t)
      (prof2 (figO1 k (figSt k t)) (figO2 k (figSt k t)) (opp i)) := by
    intro t i
    fin_cases i
    · change figSt k (t + 1) = if figO2 k (figSt k t) = figO2 k (figSt k t) then _ else _
      simp [figSt_succ]
    · change figSt k (t + 1) = if figO1 k (figSt k t) = figO1 k (figSt k t) then _ else _
      simp [figSt_succ]
  have h := def_9_2_b_unique (fig169 k) (fun t _ => figSt k t)
    (fun t => prof2 (figO1 k (figSt k t)) (figO2 k (figSt k t))) h0 ha hq
  exact ⟨(congrFun h.2 t).symm, fun i => (congrFun (congrFun h.1 t) i).symm⟩

/-- **Claim** (O&R, §9.3, p. 169; Figure 169.1). The pair `(M₁, M₂)` generates the path in which
`(D, D)` occurs in the first `k` periods, after which `(C, C), (C, C), (C, D), (D, C)` is repeated
indefinitely. -/
theorem claim_9_3_e (k : ℕ) :
    (∀ t, t < k → mPath (fig169 k) t = prof2 1 1) ∧
    ∀ m, mPath (fig169 k) (k + 4 * m) = prof2 0 0 ∧ mPath (fig169 k) (k + 4 * m + 1) = prof2 0 0 ∧
      mPath (fig169 k) (k + 4 * m + 2) = prof2 0 1 ∧
      mPath (fig169 k) (k + 4 * m + 3) = prof2 1 0 := by
  have hv : ∀ t, (figSt k t).val = if t < k then t else k + (t - k) % 4 := figSt_val k
  refine ⟨fun t ht => ?_, fun m => ⟨?_, ?_, ?_, ?_⟩⟩
  · simp only [(mPath_fig169 k t).1, hv, ht, ↓reduceIte, figO1_lt ht, figO2_lt ht]
  all_goals
    rw [(mPath_fig169 k _).1, hv]
    simp only [figO1, figO2]
    split_ifs <;> first | rfl | omega

theorem figSt_zero (k : ℕ) : figSt k 0 = ⟨0, by omega⟩ :=
  Fin.ext (by rw [figSt_val, Fin.val_mk]; split_ifs <;> omega)

/-! ### The Figure 169.1 pair is a Nash equilibrium of the repeated game (claim 9.3.f) -/

/-- The value, for the opponent, of the states of a Figure 169.1 machine along the path:
`W r` in `Q_{r+1}` (the discounted value of the cycle from there) and `1 + δ^{k − m}(W 0 − 1)` in
`I_{m+1}` (`(D, D)` until `Q₁`). -/
noncomputable def figV (k : ℕ) (W : ℕ → ℝ) (δ : ℝ) (q : Fin (k + 4)) : ℝ :=
  if q.val < k then 1 + δ ^ (k - q.val) * (W 0 - 1) else W (q.val - k)

theorem figV_zero (k : ℕ) (W : ℕ → ℝ) (δ : ℝ) :
    figV k W δ ⟨0, by omega⟩ = 1 + δ ^ k * (W 0 - 1) := by
  unfold figV
  split_ifs with h
  · simp
  · have hk : k = 0 := by simp at h; omega
    subst hk
    simp

theorem figV_Q {k : ℕ} (W : ℕ → ℝ) (δ : ℝ) (q : Fin (k + 4)) {r : ℕ} (hqr : q.val = k + r) :
    figV k W δ q = W r := by
  unfold figV
  split_ifs with h
  · omega
  · rw [hqr, Nat.add_sub_cancel_left]

/-- On the path, the value of a state is the discounted sum of the conforming payoff and the
value of the successor (the Bellman equation of the opponent's path). -/
theorem figV_conf {k : ℕ} {o e : ℕ → Fin 2} {W : ℕ → ℝ} {δ : ℝ}
    (hI : ∀ n, n < k → o n = 1 ∧ e n = 1)
    (hWc : ∀ r, r < 4 → (1 - δ) * pdTab (e (k + r)) (o (k + r)) +
      δ * W (if r = 3 then 0 else r + 1) = W r) (q : Fin (k + 4)) :
    (1 - δ) * pdTab (e q) (o q) + δ * figV k W δ (figNext k q) = figV k W δ q := by
  have hq := q.isLt
  by_cases h : q.val < k
  · rw [(hI _ h).1, (hI _ h).2]
    have hn : figNext k q = ⟨q.val + 1, by omega⟩ := by
      unfold figNext
      split_ifs with h'
      · omega
      · rfl
    rw [hn]
    unfold figV
    simp only [h, ↓reduceIte]
    by_cases h1 : q.val + 1 < k
    · simp only [h1, ↓reduceIte]
      rw [show k - q.val = (k - (q.val + 1)) + 1 by omega, pow_succ]
      simp only [pdTab, Matrix.cons_val_one, Matrix.cons_val_zero]
      ring
    · simp only [h1, ↓reduceIte, show q.val + 1 - k = 0 by omega, show k - q.val = 1 by omega]
      simp only [pdTab, Matrix.cons_val_one, Matrix.cons_val_zero]
      ring
  · obtain ⟨r, hr, hqr⟩ : ∃ r, r < 4 ∧ q.val = k + r := ⟨q.val - k, by omega, by omega⟩
    have hn : figV k W δ (figNext k q) = W (if r = 3 then 0 else r + 1) := by
      unfold figNext
      split_ifs with h3 h4 h4
      · exact figV_Q W δ _ (by simp)
      · omega
      · omega
      · exact figV_Q W δ _ (by simp; omega)
    rw [hn, figV_Q W δ q hqr, hqr]
    exact hWc r hr

/-- No deviation from the path pays against a Figure 169.1 machine, given the deviation
inequalities at the states `Q₁, …, Q₄`. -/
theorem figV_dev {k : ℕ} {o e : ℕ → Fin 2} {W : ℕ → ℝ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    (hI : ∀ n, n < k → o n = 1 ∧ e n = 1) (hW1 : 1 ≤ W 0)
    (hWd : ∀ r, r < 4 → ∀ x, x ≠ e (k + r) →
      (1 - δ) * pdTab x (o (k + r)) + δ * (1 + δ ^ k * (W 0 - 1)) ≤ W r)
    (q : Fin (k + 4)) (x : Fin 2) (hx : x ≠ e q) :
    (1 - δ) * pdTab x (o q) + δ * figV k W δ ⟨0, by omega⟩ ≤ figV k W δ q := by
  have hq := q.isLt
  rw [figV_zero]
  by_cases h : q.val < k
  · rw [(hI _ h).2] at hx
    have hx0 : x = 0 := by fin_cases x <;> simp_all
    rw [hx0, (hI _ h).1]
    unfold figV
    simp only [h, ↓reduceIte, pdTab, Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero,
      zero_add]
    have hp : δ ^ k ≤ δ ^ (k - q.val) := pow_le_pow_of_le_one h0 h1.le (by omega)
    have hk : 0 ≤ δ ^ k := pow_nonneg h0 k
    have e1 : 0 ≤ (1 - δ) * (1 + δ ^ k * (W 0 - 1)) :=
      mul_nonneg (by linarith) (by nlinarith)
    have e2 : δ ^ k * (W 0 - 1) ≤ δ ^ (k - q.val) * (W 0 - 1) :=
      mul_le_mul_of_nonneg_right hp (by linarith)
    linarith
  · obtain ⟨r, hr, hqr⟩ : ∃ r, r < 4 ∧ q.val = k + r := ⟨q.val - k, by omega, by omega⟩
    rw [figV_Q W δ q hqr, hqr]
    rw [hqr] at hx
    exact hWd r hr x hx

theorem figV_abs {k : ℕ} {W : ℕ → ℝ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (hW1 : 1 ≤ W 0)
    (hWb : ∀ r, r < 4 → |W r| ≤ 5) (q : Fin (k + 4)) : |figV k W δ q| ≤ 5 := by
  have hq := q.isLt
  unfold figV
  split_ifs with h
  · have hp0 : 0 ≤ δ ^ (k - q.val) := pow_nonneg h0 _
    have hp1 : δ ^ (k - q.val) ≤ 1 := pow_le_one₀ h0 h1.le
    have hb := (abs_le.1 (hWb 0 (by norm_num))).2
    rw [abs_le]
    constructor <;> nlinarith
  · exact hWb _ (by omega)

/-- Against the Figure 169.1 machine `figM k o e` of player `i`, no strategy of the opponent `r`
gives more than the value `V(I₁)`. -/
theorem fig_dev_le {k : ℕ} {o e : ℕ → Fin 2} {W : ℕ → ℝ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    (hI : ∀ n, n < k → o n = 1 ∧ e n = 1)
    (hWc : ∀ r, r < 4 → (1 - δ) * pdTab (e (k + r)) (o (k + r)) +
      δ * W (if r = 3 then 0 else r + 1) = W r) (hW1 : 1 ≤ W 0)
    (hWd : ∀ r, r < 4 → ∀ x, x ≠ e (k + r) →
      (1 - δ) * pdTab x (o (k + r)) + δ * (1 + δ ^ k * (W 0 - 1)) ≤ W r)
    (hWb : ∀ r, r < 4 → |W r| ≤ 5) (i r : Fin 2) (hri : opp r = i) (s : RProfile PDA)
    (hs : ∀ h, s i h = (figM k o e).act (h.map fun a => a r)) :
    discValue δ pd5U s r ≤ figV k W δ ⟨0, by omega⟩ := by
  have hb := disc_le_machine (A := PDA) (i := i) (r := r) (B := 5) (BV := 5) h0 h1
    (fun a => pd5U_abs_le _ a) (figM k o e) (figV k W δ) (figV_abs h0 h1 hW1 hWb)
    (fun _ _ => 0) (fun _ _ => le_rfl) (fun q a ha => ?_) s hs 0
  · rw [discValue_eq_discPayoff]
    simp only [pow_zero, one_mul, sub_zero] at hb
    exact hb
  · rw [pd5U_eq, hri, ha, sub_zero]
    change (1 - δ) * pdTab (a r) (o q) + δ * figV k W δ
      (if a r = e q then figNext k q else ⟨0, by omega⟩) ≤ _
    by_cases hx : a r = e q
    · simp only [hx, ↓reduceIte]
      exact (figV_conf hI hWc q).le
    · simp only [hx, ↓reduceIte]
      exact figV_dev h0 h1 hI hW1 hWd q _ hx

/-- The opponent's payoff on the path of the Figure 169.1 pair is `V(I₁)`. -/
theorem fig_path_value {k : ℕ} {o e : ℕ → Fin 2} {W : ℕ → ℝ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    (hI : ∀ n, n < k → o n = 1 ∧ e n = 1)
    (hWc : ∀ r, r < 4 → (1 - δ) * pdTab (e (k + r)) (o (k + r)) +
      δ * W (if r = 3 then 0 else r + 1) = W r) (hW1 : 1 ≤ W 0)
    (hWb : ∀ r, r < 4 → |W r| ≤ 5) (i r : Fin 2) (hri : opp r = i)
    (hpi : ∀ t, mPath (fig169 k) t i = o (figSt k t))
    (hpr : ∀ t, mPath (fig169 k) t r = e (figSt k t)) :
    discPayoff δ (fun t => pd5U r (mPath (fig169 k) t)) = figV k W δ ⟨0, by omega⟩ := by
  rw [← figSt_zero]
  refine disc_eq_of_bellman (V := fun t => figV k W δ (figSt k t)) h0 h1
    ⟨5, fun t => pd5U_abs_le _ _⟩ ⟨5, fun t => figV_abs h0 h1 hW1 hWb _⟩ fun t => ?_
  rw [pd5U_eq, hri, hpi, hpr, figSt_succ]
  exact figV_conf hI hWc _

theorem figO_vals (k : ℕ) :
    figO1 k (k + 0) = 0 ∧ figO1 k (k + 1) = 0 ∧ figO1 k (k + 2) = 0 ∧ figO1 k (k + 3) = 1 ∧
      figO2 k (k + 0) = 0 ∧ figO2 k (k + 1) = 0 ∧ figO2 k (k + 2) = 1 ∧ figO2 k (k + 3) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [figO1, figO2] <;> split_ifs <;>
    first | rfl | omega | simp_all

/-- Player 1's values `W r` of the cycle states against `M₂` (cycle payoffs `3, 3, 0, 5`). -/
noncomputable def figW1 (δ : ℝ) : ℕ → ℝ
  | 0 => (3 + 3 * δ + 5 * δ ^ 3) / (1 + δ + δ ^ 2 + δ ^ 3)
  | 1 => (3 + 5 * δ ^ 2 + 3 * δ ^ 3) / (1 + δ + δ ^ 2 + δ ^ 3)
  | 2 => (5 * δ + 3 * δ ^ 2 + 3 * δ ^ 3) / (1 + δ + δ ^ 2 + δ ^ 3)
  | _ => (5 + 3 * δ + 3 * δ ^ 2) / (1 + δ + δ ^ 2 + δ ^ 3)

/-- Player 2's values `W r` of the cycle states against `M₁` (cycle payoffs `3, 3, 5, 0`). -/
noncomputable def figW2 (δ : ℝ) : ℕ → ℝ
  | 0 => (3 + 3 * δ + 5 * δ ^ 2) / (1 + δ + δ ^ 2 + δ ^ 3)
  | 1 => (3 + 5 * δ + 3 * δ ^ 3) / (1 + δ + δ ^ 2 + δ ^ 3)
  | 2 => (5 + 3 * δ ^ 2 + 3 * δ ^ 3) / (1 + δ + δ ^ 2 + δ ^ 3)
  | _ => (3 * δ + 3 * δ ^ 2 + 5 * δ ^ 3) / (1 + δ + δ ^ 2 + δ ^ 3)

/-- The polynomial form of a deviation inequality at a cycle state. -/
theorem fig_poly {δ D n0 nr d Q : ℝ} (hD : 0 < D) (h1 : δ ≤ 1)
    (hid : nr - (1 - δ) * d * D - δ * D - δ ^ 3 * (n0 - D) = (1 - δ) * Q) (hQ : 0 ≤ Q) :
    (1 - δ) * d + δ * (1 + δ ^ 2 * (n0 / D - 1)) ≤ nr / D := by
  rw [le_div_iff₀ hD]
  have e : ((1 - δ) * d + δ * (1 + δ ^ 2 * (n0 / D - 1))) * D =
      (1 - δ) * d * D + δ * D + δ ^ 3 * (n0 - D) := by
    field_simp
    ring
  rw [e]
  nlinarith [mul_nonneg (sub_nonneg.2 h1) hQ]

/-- The deviation inequalities at the cycle states with `δ^k` replaced by `δ²` (`k ≥ 2`) give
those with `δ^k`, since the value of `Q₁` exceeds `1`. -/
theorem fig_pow_k {δ : ℝ} {k : ℕ} {W0 lhs w : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (hk : 2 ≤ k)
    (hW1 : 1 ≤ W0) (h : lhs + δ * (1 + δ ^ 2 * (W0 - 1)) ≤ w) :
    lhs + δ * (1 + δ ^ k * (W0 - 1)) ≤ w := by
  have hp : δ ^ k ≤ δ ^ 2 := pow_le_pow_of_le_one h0 h1.le hk
  have : δ * (δ ^ k * (W0 - 1)) ≤ δ * (δ ^ 2 * (W0 - 1)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (by linarith)) h0
  nlinarith

/-- Powers of `δ ∈ (9/10, 1)`. -/
theorem fig_pows {δ : ℝ} (hδ : 9 / 10 < δ) (h1 : δ < 1) :
    81 / 100 ≤ δ ^ 2 ∧ 729 / 1000 ≤ δ ^ 3 ∧ 6561 / 10000 ≤ δ ^ 4 ∧ 59049 / 100000 ≤ δ ^ 5 ∧
      δ ^ 2 ≤ 1 ∧ δ ^ 3 ≤ 1 ∧ δ ^ 4 ≤ 1 ∧ δ ^ 5 ≤ 1 := by
  have h0 : (0 : ℝ) ≤ 9 / 10 := by norm_num
  have l : ∀ n, (9 / 10 : ℝ) ^ n ≤ δ ^ n := fun n => pow_le_pow_left₀ h0 hδ.le n
  have u : ∀ n, δ ^ n ≤ 1 := fun n => pow_le_one₀ (by linarith) h1.le
  refine ⟨?_, ?_, ?_, ?_, u 2, u 3, u 4, u 5⟩
  · have := l 2; norm_num at this; linarith
  · have := l 3; norm_num at this; linarith
  · have := l 4; norm_num at this; linarith
  · have := l 5; norm_num at this; linarith

theorem fig_D_pos {δ : ℝ} (h0 : 0 ≤ δ) : 0 < 1 + δ + δ ^ 2 + δ ^ 3 := by positivity

/-- The hypotheses of `fig_dev_le` for player 1 (index 0) against `M₂`, for `δ ∈ (9/10, 1)` and
`k ≥ 2`. -/
theorem figW1_hyps {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ : 9 / 10 < δ) (h1 : δ < 1) :
    (∀ r, r < 4 → (1 - δ) * pdTab (figO1 k (k + r)) (figO2 k (k + r)) +
      δ * figW1 δ (if r = 3 then 0 else r + 1) = figW1 δ r) ∧ 1 ≤ figW1 δ 0 ∧
    (∀ r, r < 4 → ∀ x, x ≠ figO1 k (k + r) →
      (1 - δ) * pdTab x (figO2 k (k + r)) + δ * (1 + δ ^ k * (figW1 δ 0 - 1)) ≤ figW1 δ r) ∧
    ∀ r, r < 4 → |figW1 δ r| ≤ 5 := by
  have h0 : 0 ≤ δ := by linarith
  have hD := fig_D_pos h0
  have hD' := hD.ne'
  obtain ⟨b2, b3, b4, b5, u2, u3, u4, u5⟩ := fig_pows hδ h1
  obtain ⟨a0, a1, a2, a3, c0, c1, c2, c3⟩ := figO_vals k
  have hW1 : 1 ≤ figW1 δ 0 := by
    simp only [figW1]
    rw [le_div_iff₀ hD]
    nlinarith
  refine ⟨fun r hr => ?_, hW1, fun r hr x hx => fig_pow_k h0 h1 hk hW1 ?_, fun r hr => ?_⟩
  · interval_cases r <;> simp only [a0, a1, a2, a3, c0, c1, c2, c3] <;>
      simp [pdTab, figW1] <;> field_simp <;> ring
  · interval_cases r
    · obtain rfl : x = 1 := by rw [a0] at hx; fin_cases x <;> simp_all
      rw [c0, show pdTab 1 0 = 5 by simp [pdTab]]
      exact fig_poly hD h1.le (Q := -2 - δ ^ 2 + δ ^ 3 + 3 * δ ^ 4 + 4 * δ ^ 5) (by ring)
        (by linarith)
    · obtain rfl : x = 1 := by rw [a1] at hx; fin_cases x <;> simp_all
      rw [c1, show pdTab 1 0 = 5 by simp [pdTab]]
      exact fig_poly hD h1.le (Q := -2 - 3 * δ + δ ^ 2 + δ ^ 3 + 3 * δ ^ 4 + 4 * δ ^ 5)
        (by ring) (by linarith)
    · obtain rfl : x = 1 := by rw [a2] at hx; fin_cases x <;> simp_all
      rw [c2, show pdTab 1 1 = 1 by simp [pdTab]]
      exact fig_poly hD h1.le (Q := -1 + 3 * δ + 5 * δ ^ 2 + 5 * δ ^ 3 + 3 * δ ^ 4 + 4 * δ ^ 5)
        (by ring) (by linarith)
    · obtain rfl : x = 0 := by rw [a3] at hx; fin_cases x <;> simp_all
      rw [c3, show pdTab 0 0 = 3 by simp [pdTab]]
      exact fig_poly hD h1.le (Q := 2 + 4 * δ + 6 * δ ^ 2 + 3 * δ ^ 3 + 3 * δ ^ 4 + 4 * δ ^ 5)
        (by ring) (by linarith)
  · interval_cases r <;> simp only [figW1] <;> rw [abs_le] <;> constructor <;>
      first
      | exact le_trans (by norm_num) (div_nonneg (by positivity) hD.le)
      | (rw [div_le_iff₀ hD]; nlinarith)

/-- The hypotheses of `fig_dev_le` for player 2 (index 1) against `M₁`, for `δ ∈ (9/10, 1)` and
`k ≥ 2`. -/
theorem figW2_hyps {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ : 9 / 10 < δ) (h1 : δ < 1) :
    (∀ r, r < 4 → (1 - δ) * pdTab (figO2 k (k + r)) (figO1 k (k + r)) +
      δ * figW2 δ (if r = 3 then 0 else r + 1) = figW2 δ r) ∧ 1 ≤ figW2 δ 0 ∧
    (∀ r, r < 4 → ∀ x, x ≠ figO2 k (k + r) →
      (1 - δ) * pdTab x (figO1 k (k + r)) + δ * (1 + δ ^ k * (figW2 δ 0 - 1)) ≤ figW2 δ r) ∧
    ∀ r, r < 4 → |figW2 δ r| ≤ 5 := by
  have h0 : 0 ≤ δ := by linarith
  have hD := fig_D_pos h0
  have hD' := hD.ne'
  obtain ⟨b2, b3, b4, b5, u2, u3, u4, u5⟩ := fig_pows hδ h1
  obtain ⟨a0, a1, a2, a3, c0, c1, c2, c3⟩ := figO_vals k
  have hW1 : 1 ≤ figW2 δ 0 := by
    simp only [figW2]
    rw [le_div_iff₀ hD]
    nlinarith
  refine ⟨fun r hr => ?_, hW1, fun r hr x hx => fig_pow_k h0 h1 hk hW1 ?_, fun r hr => ?_⟩
  · interval_cases r <;> simp only [a0, a1, a2, a3, c0, c1, c2, c3] <;>
      simp [pdTab, figW2] <;> field_simp <;> ring
  · interval_cases r
    · obtain rfl : x = 1 := by rw [c0] at hx; fin_cases x <;> simp_all
      rw [a0, show pdTab 1 0 = 5 by simp [pdTab]]
      exact fig_poly hD h1.le (Q := -2 + 4 * δ ^ 2 + δ ^ 3 + 3 * δ ^ 4 - δ ^ 5) (by ring)
        (by linarith)
    · obtain rfl : x = 1 := by rw [c1] at hx; fin_cases x <;> simp_all
      rw [a1, show pdTab 1 0 = 5 by simp [pdTab]]
      exact fig_poly hD h1.le (Q := -2 + 2 * δ + δ ^ 2 + δ ^ 3 + 3 * δ ^ 4 - δ ^ 5)
        (by ring) (by linarith)
    · obtain rfl : x = 0 := by rw [c2] at hx; fin_cases x <;> simp_all
      rw [a2, show pdTab 0 0 = 3 by simp [pdTab]]
      exact fig_poly hD h1.le (Q := 2 + δ + 3 * δ ^ 2 + 3 * δ ^ 3 + 3 * δ ^ 4 - δ ^ 5)
        (by ring) (by linarith)
    · obtain rfl : x = 1 := by rw [c3] at hx; fin_cases x <;> simp_all
      rw [a3, show pdTab 1 1 = 1 by simp [pdTab]]
      exact fig_poly hD h1.le (Q := -1 + δ + 3 * δ ^ 2 + 5 * δ ^ 3 + 3 * δ ^ 4 - δ ^ 5)
        (by ring) (by linarith)
  · interval_cases r <;> simp only [figW2] <;> rw [abs_le] <;> constructor <;>
      first
      | exact le_trans (by norm_num) (div_nonneg (by positivity) hD.le)
      | (rw [div_le_iff₀ hD]; nlinarith)

theorem fig_o_lt (k : ℕ) : ∀ n, n < k → figO1 k n = 1 ∧ figO2 k n = 1 :=
  fun _ h => ⟨figO1_lt h, figO2_lt h⟩

theorem fig_o_lt' (k : ℕ) : ∀ n, n < k → figO2 k n = 1 ∧ figO1 k n = 1 :=
  fun _ h => ⟨figO2_lt h, figO1_lt h⟩

/-- **Claim** (O&R, §9.3, p. 169), "as you can check": for `k ≥ 2` the strategy pair executed by
the machines of Figure 169.1 is a Nash equilibrium of the δ-discounted repeated Prisoner's Dilemma
when δ is close enough to 1; explicitly, for every `δ ∈ (9/10, 1)`. Each player's payoff is
`1 + δ^k (W − 1)` with `W` his value of the cycle from `Q₁`. -/
theorem claim_9_3_f {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ : 9 / 10 < δ) (h1 : δ < 1) :
    IsNE (discPrefers δ) pd5U (mStrategies (fig169 k)) ∧
      discValue δ pd5U (mStrategies (fig169 k)) 0 = 1 + δ ^ k * (figW1 δ 0 - 1) ∧
      discValue δ pd5U (mStrategies (fig169 k)) 1 = 1 + δ ^ k * (figW2 δ 0 - 1) := by
  have h0 : 0 ≤ δ := by linarith
  obtain ⟨c1, w1, d1, b1⟩ := figW1_hyps hk hδ h1
  obtain ⟨c2, w2, d2, b2⟩ := figW2_hyps hk hδ h1
  have hp0 : ∀ t, mPath (fig169 k) t 0 = figO1 k (figSt k t) := fun t => by
    rw [(mPath_fig169 k t).1]; rfl
  have hp1 : ∀ t, mPath (fig169 k) t 1 = figO2 k (figSt k t) := fun t => by
    rw [(mPath_fig169 k t).1]; rfl
  have v0 : discValue δ pd5U (mStrategies (fig169 k)) 0 = 1 + δ ^ k * (figW1 δ 0 - 1) := by
    rw [discValue_eq_discPayoff, ← mPath_eq_outcome, ← figV_zero]
    exact fig_path_value (o := figO2 k) (e := figO1 k) h0 h1 (fig_o_lt' k) c1 w1 b1 1 0
      opp_zero hp1 hp0
  have v1 : discValue δ pd5U (mStrategies (fig169 k)) 1 = 1 + δ ^ k * (figW2 δ 0 - 1) := by
    rw [discValue_eq_discPayoff, ← mPath_eq_outcome, ← figV_zero]
    exact fig_path_value (o := figO1 k) (e := figO2 k) h0 h1 (fig_o_lt k) c2 w2 b2 0 1
      opp_one hp0 hp1
  refine ⟨?_, v0, v1⟩
  rw [isNE_disc_iff_discValue (fun k a => pd5U_abs_le k a) h0 h1]
  intro j τ
  rcases eq_or_eq_opp 0 j with rfl | rfl
  · rw [v0, ← figV_zero]
    refine fig_dev_le (o := figO2 k) (e := figO1 k) h0 h1 (fig_o_lt' k) c1 w1 d1 b1 1 0
      opp_zero _ fun h => ?_
    rw [Function.update_of_ne (by decide), mStrategies_apply]
    rfl
  · rw [opp_zero, v1, ← figV_zero]
    refine fig_dev_le (o := figO1 k) (e := figO2 k) h0 h1 (fig_o_lt k) c2 w2 d2 b2 0 1
      opp_one _ fun h => ?_
    rw [Function.update_of_ne (by decide), mStrategies_apply]
    rfl

/-- **Claim** (O&R, §9.3, p. 169), in the book's form: for `k ≥ 2` there is `δ̲ < 1` such that for
every `δ ∈ (δ̲, 1)` the pair of Figure 169.1 is a Nash equilibrium of the repeated game. -/
theorem claim_9_3_f_exists {k : ℕ} (hk : 2 ≤ k) :
    ∃ δ₀ : ℝ, δ₀ < 1 ∧ ∀ δ : ℝ, δ₀ < δ → δ < 1 →
      IsNE (discPrefers δ) pd5U (mStrategies (fig169 k)) :=
  ⟨9 / 10, by norm_num, fun _ hδ h1 => (claim_9_3_f hk hδ h1).1⟩

/-! ### The simpler machine `M₁'` (claims 9.3.g-h) and claim 9.3.j -/

/-- The machine `M₁'` of O&R, p. 170 (`k + 2` states): `I₁, …, I_k` as in `M₁`; then a single state
`Q` (index `k`) playing `C`, staying in `Q` while player 2 plays `C` and moving to `Q₄`
(index `k + 1`) when he plays `D`; `Q₄` plays `D` and moves to `Q` on `C`, to `I₁` on `D`. -/
def fig169M1' (k : ℕ) : Machine (Fin (k + 2)) (Fin 2) (Fin 2) :=
  ⟨⟨0, by omega⟩, fun q => if q.val < k ∨ q.val = k + 1 then 1 else 0, fun q x =>
    if h : q.val < k then (if x = 1 then ⟨q.val + 1, by omega⟩ else ⟨0, by omega⟩)
    else if q.val = k then (if x = 0 then ⟨k, by omega⟩ else ⟨k + 1, by omega⟩)
    else (if x = 0 then ⟨k, by omega⟩ else ⟨0, by omega⟩)⟩

/-- The states `Q₁, Q₂, Q₃` of `M₁` merged into `Q`. -/
def figPi (k : ℕ) (q : Fin (k + 4)) : Fin (k + 2) :=
  if h : q.val < k then ⟨q.val, by omega⟩ else if q.val = k + 3 then ⟨k + 1, by omega⟩
  else ⟨k, by omega⟩

theorem figPi_val (k : ℕ) (q : Fin (k + 4)) :
    (figPi k q).val = if q.val < k then q.val else if q.val = k + 3 then k + 1 else k := by
  unfold figPi
  split_ifs <;> rfl

theorem figNext_val (k : ℕ) (q : Fin (k + 4)) :
    (figNext k q).val = if q.val = k + 3 then k else q.val + 1 := by
  unfold figNext
  split_ifs <;> rfl

theorem fig169M1'_trans_val (k : ℕ) (p : Fin (k + 2)) (x : Fin 2) :
    ((fig169M1' k).trans p x).val = if p.val < k then (if x = 1 then p.val + 1 else 0)
      else if p.val = k then (if x = 0 then k else k + 1) else (if x = 0 then k else 0) := by
  change (if h : p.val < k then _ else _ : Fin (k + 2)).val = _
  split_ifs <;> rfl

theorem figPi_out (k : ℕ) (q : Fin (k + 4)) : (fig169M1' k).out (figPi k q) = figO1 k q.val := by
  have hq := q.isLt
  have hv := figPi_val k q
  change (if (figPi k q).val < k ∨ (figPi k q).val = k + 1 then 1 else 0) = figO1 k q.val
  rw [hv]
  unfold figO1
  split_ifs <;> first | rfl | omega

theorem figPi_trans (k : ℕ) (q : Fin (k + 4)) :
    figPi k (figNext k q) = (fig169M1' k).trans (figPi k q) (figO2 k q.val) := by
  have hq := q.isLt
  apply Fin.ext
  rw [fig169M1'_trans_val, figPi_val, figPi_val, figNext_val]
  unfold figO2
  split_ifs <;> first | rfl | omega

/-- The machine `M₁'` as a finite machine of player 1. -/
noncomputable def fig169N1' (k : ℕ) : FinMachine PDA 0 :=
  toFinMachine (A := PDA) (i := 0) (fig169M1' k)

/-- **Claim** (O&R, §9.3, p. 170). The machine `M₁'` has `k + 2` states (fewer than the `k + 4`
of `M₁`), and `(M₁', M₂)` generates the same outcome path as `(M₁, M₂)`; hence, in every machine
game (any δ, any preferences satisfying Definition 165.1), `(M₁, M₂)` is not a Nash equilibrium. -/
theorem claim_9_3_g (k : ℕ) :
    complexity (fig169N1' k) = k + 2 ∧
    mPath (machinesOf (Function.update (fig169P k) 0 (fig169N1' k))) = mPath (fig169 k) ∧
    ∀ (δ : ℝ) (u : Fin 2 → Profile PDA → ℝ) (G : StrategicGame (Fin 2) (FinMachine PDA)),
      IsMachineGame δ u G → ¬ G.IsNashEquilibrium (fig169P k) := by
  have hc : complexity (fig169N1' k) = k + 2 := by
    simp [fig169N1', complexity, toFinMachine]
  have hpath : mPath (machinesOf (Function.update (fig169P k) 0 (fig169N1' k))) =
      mPath (fig169 k) := by
    refine str_simPath (fig169P k) 0 (fig169M1' k) (fun t => figPi k (figSt k t)) ?_ ?_ ?_
    · rw [figSt_zero]
      apply Fin.ext
      rw [figPi_val]
      change _ = 0
      split_ifs
      all_goals (try dsimp only at *)
      all_goals omega
    · intro t
      rw [figPi_out]
      exact ((mPath_fig169 k t).1 ▸ rfl : mPath (fig169 k) t 0 = _).symm
    · intro t
      rw [figSt_succ, figPi_trans]
      congr 1
      change figO2 k (figSt k t) = mPath (fig169 k) t 1
      rw [(mPath_fig169 k t).1]
      rfl
  refine ⟨hc, hpath, fun δ u G hG hP => ?_⟩
  have hU : mgU δ u (Function.update (fig169P k) 0 (fig169N1' k)) 0 = mgU δ u (fig169P k) 0 := by
    simp only [mgU, payoffU, hpath]
    rfl
  refine hG.no_better_simpler hP 0 (fig169N1' k) ⟨hU.ge, ?_, Or.inr ?_⟩
  · rw [hc]; change k + 2 ≤ k + 4; omega
  · rw [hc]; change k + 2 < k + 4; omega

/-- The Bellman equalities and bounds of player 2's values against `M₁` hold for every
`δ ∈ [0, 1)`. -/
theorem figW2_base (k : ℕ) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) :
    (∀ r, r < 4 → (1 - δ) * pdTab (figO2 k (k + r)) (figO1 k (k + r)) +
      δ * figW2 δ (if r = 3 then 0 else r + 1) = figW2 δ r) ∧ 1 ≤ figW2 δ 0 ∧
    ∀ r, r < 4 → |figW2 δ r| ≤ 5 := by
  have hD := fig_D_pos h0
  have hD' := hD.ne'
  have u2 : δ ^ 2 ≤ 1 := pow_le_one₀ h0 h1.le
  have u3 : δ ^ 3 ≤ 1 := pow_le_one₀ h0 h1.le
  obtain ⟨a0, a1, a2, a3, c0, c1, c2, c3⟩ := figO_vals k
  refine ⟨fun r hr => ?_, ?_, fun r hr => ?_⟩
  · interval_cases r <;> simp only [a0, a1, a2, a3, c0, c1, c2, c3] <;>
      simp [pdTab, figW2] <;> field_simp <;> ring
  · simp only [figW2]
    rw [le_div_iff₀ hD]
    nlinarith
  · interval_cases r <;> simp only [figW2] <;> rw [abs_le] <;> constructor <;>
      first
      | exact le_trans (by norm_num) (div_nonneg (by positivity) hD.le)
      | (rw [div_le_iff₀ hD]; nlinarith)

/-- The machine of player 2 exploiting `M₁'` (`k + 1` states): `D` for `k` periods, then `C`
for ever. -/
def figN2 (k : ℕ) : Machine (Fin (k + 1)) (Fin 2) (Fin 2) :=
  ⟨⟨0, by omega⟩, fun q => if q.val < k then 1 else 0,
    fun q _ => if h : q.val < k then ⟨q.val + 1, by omega⟩ else ⟨k, by omega⟩⟩

/-- The outcome path of two machines in the Prisoner's Dilemma, from state sequences satisfying
the recursion of the joint operation. -/
theorem str_outcome_pd {Q0 Q1 : Type*} (M0 : Machine Q0 (Fin 2) (Fin 2))
    (M1 : Machine Q1 (Fin 2) (Fin 2)) (s : RProfile PDA)
    (hs0 : ∀ h, s 0 h = M0.act (h.map fun a => a 1))
    (hs1 : ∀ h, s 1 h = M1.act (h.map fun a => a 0))
    (r0 : ℕ → Q0) (r1 : ℕ → Q1) (h00 : r0 0 = M0.init) (h10 : r1 0 = M1.init)
    (h0s : ∀ t, r0 (t + 1) = M0.trans (r0 t) (M1.out (r1 t)))
    (h1s : ∀ t, r1 (t + 1) = M1.trans (r1 t) (M0.out (r0 t))) (t : ℕ) :
    outcome s t = prof2 (M0.out (r0 t)) (M1.out (r1 t)) := by
  have m0 := outcome_machine (A := PDA) (i := 0) (r := 1) M0 s hs0
  have m1 := outcome_machine (A := PDA) (i := 1) (r := 0) M1 s hs1
  have key : ∀ t, M0.state ((seqPrefix (outcome s) t).map fun a => a 1) = r0 t ∧
      M1.state ((seqPrefix (outcome s) t).map fun a => a 0) = r1 t := by
    intro t
    induction t with
    | zero => exact ⟨h00.symm, h10.symm⟩
    | succ t ih =>
      refine ⟨?_, ?_⟩
      · rw [(m0 t).2, (m1 t).1, ih.1, ih.2, h0s]
      · rw [(m1 t).2, (m0 t).1, ih.1, ih.2, h1s]
  rw [eq_prof2 (outcome s t), (m0 t).1, (m1 t).1, (key t).1, (key t).2]

/-- **Claim** (O&R, §9.3, p. 170). `M₁'` does not monitor player 2 in `Q₁, Q₂`, and player 2 can
exploit this: against `M₁'`, the machine "`D` for `k` periods, then `C` for ever" yields the path
`(D, D)` for `k` periods and then `(C, C)` for ever, which for every `δ ∈ (2/3, 1)` gives player 2
more than `M₂` (and has fewer states). So `M₂` is not a best response to `M₁'`, and `(M₁', M₂)` is
not a Nash equilibrium of any machine game. -/
theorem claim_9_3_h (k : ℕ) {δ : ℝ} (hδ : 2 / 3 < δ) (h1 : δ < 1) :
    mgU δ pd5U (Function.update (fig169P k) 0 (fig169N1' k)) 1 <
      mgU δ pd5U (Function.update (Function.update (fig169P k) 0 (fig169N1' k)) 1
        ⟨k + 1, figN2 k⟩) 1 ∧
    ∀ G : StrategicGame (Fin 2) (FinMachine PDA),
      IsMachineGame δ pd5U G →
        ¬ G.IsNashEquilibrium (Function.update (fig169P k) 0 (fig169N1' k)) := by
  have h0 : 0 ≤ δ := by linarith
  obtain ⟨c2, w2, b2⟩ := figW2_base k h0 h1
  set P' := Function.update (fig169P k) 0 (fig169N1' k) with hP'
  have hp0 : ∀ t, mPath (fig169 k) t 0 = figO1 k (figSt k t) := fun t => by
    rw [(mPath_fig169 k t).1]; rfl
  have hp1 : ∀ t, mPath (fig169 k) t 1 = figO2 k (figSt k t) := fun t => by
    rw [(mPath_fig169 k t).1]; rfl
  -- player 2's payoff against `M₁'` with `M₂`
  have hL : mgU δ pd5U P' 1 = 1 + δ ^ k * (figW2 δ 0 - 1) := by
    change discPayoff δ (fun t => pd5U 1 (mPath (machinesOf P') t)) = _
    rw [(claim_9_3_g k).2.1, ← figV_zero]
    exact fig_path_value (o := figO1 k) (e := figO2 k) h0 h1 (fig_o_lt k) c2 w2 b2 0 1
      opp_one hp0 hp1
  -- player 2's payoff with the exploiting machine
  have hR : mgU δ pd5U (Function.update P' 1 ⟨k + 1, figN2 k⟩) 1 = 1 + 2 * δ ^ k := by
    rw [mgU_update, discValue_eq_discPayoff]
    set s := Function.update (mStrategies (machinesOf P')) 1
      (fun h => (⟨k + 1, figN2 k⟩ : FinMachine PDA 1).2.act (h.map fun a => a (opp 1))) with hs
    have hs0 : ∀ h, s 0 h = (fig169M1' k).act (h.map fun a => a 1) := fun h => by
      rw [hs, Function.update_of_ne (by decide), hP', mStrategies_update,
        Function.update_self]
      exact congrFun (def_9_2_c (fig169N1' k) (fig169M1' k)).2.2.1 _
    have hs1 : ∀ h, s 1 h = (figN2 k).act (h.map fun a => a 0) := fun h => by
      rw [hs, Function.update_self]
      rfl
    have ho := str_outcome_pd (fig169M1' k) (figN2 k) s hs0 hs1
      (fun t => if h : t < k then ⟨t, by omega⟩ else ⟨k, by omega⟩)
      (fun t => if h : t < k then ⟨t, by omega⟩ else ⟨k, by omega⟩)
      (Fin.ext (by split_ifs <;> simp_all [fig169M1']))
      (Fin.ext (by split_ifs <;> simp_all [figN2]))
      (fun t => by
        apply Fin.ext
        rw [fig169M1'_trans_val]
        by_cases ht : t < k
        · by_cases ht1 : t + 1 < k
          · simp [ht, ht1, figN2]
          · simp [ht, ht1, figN2]
            omega
        · simp [ht, show ¬ t + 1 < k by omega, figN2])
      (fun t => by
        apply Fin.ext
        by_cases ht : t < k
        · by_cases ht1 : t + 1 < k
          · simp [ht, ht1, figN2]
          · simp [ht, ht1, figN2]
            omega
        · simp [ht, show ¬ t + 1 < k by omega, figN2])
    refine (disc_eq_of_bellman (V := fun t => if t < k then 1 + 2 * δ ^ (k - t) else 3) h0 h1
      ⟨5, fun t => pd5U_abs_le _ _⟩ ⟨3, fun t => ?_⟩ fun t => ?_).trans ?_
    · have hp : δ ^ (k - t) ≤ 1 := pow_le_one₀ h0 h1.le
      have hp' : 0 ≤ δ ^ (k - t) := pow_nonneg h0 _
      change |(if t < k then 1 + 2 * δ ^ (k - t) else 3)| ≤ 3
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    · rw [ho, pd5U_eq, opp_one]
      change (1 - δ) * pdTab ((figN2 k).out _) ((fig169M1' k).out _) + _ = _
      by_cases ht : t < k
      · have e1 : (figN2 k).out (if h : t < k then ⟨t, by omega⟩ else ⟨k, by omega⟩) = 1 := by
          simp [figN2, ht]
        have e2 : (fig169M1' k).out (if h : t < k then ⟨t, by omega⟩ else ⟨k, by omega⟩) = 1 := by
          simp [fig169M1', ht]
        rw [e1, e2]
        simp only [ht, ↓reduceIte, pdTab, Matrix.cons_val_one]
        by_cases ht1 : t + 1 < k
        · simp only [ht1, ↓reduceIte]
          rw [show k - t = (k - (t + 1)) + 1 by omega, pow_succ]
          simp
          ring
        · simp only [ht1, ↓reduceIte, show k - t = 1 by omega]
          simp
          ring
      · have e1 : (figN2 k).out (if h : t < k then ⟨t, by omega⟩ else ⟨k, by omega⟩) = 0 := by
          simp [figN2, ht]
        have e2 : (fig169M1' k).out (if h : t < k then ⟨t, by omega⟩ else ⟨k, by omega⟩) = 0 := by
          simp [fig169M1', ht]
        rw [e1, e2]
        simp only [ht, show ¬ t + 1 < k by omega, ↓reduceIte, pdTab, Matrix.cons_val_zero]
        ring
    · split_ifs with hk
      · rfl
      · have : k = 0 := by omega
        subst this
        norm_num
  have hlt : mgU δ pd5U P' 1 < mgU δ pd5U (Function.update P' 1 ⟨k + 1, figN2 k⟩) 1 := by
    rw [hL, hR]
    have hD := fig_D_pos h0
    have hW : figW2 δ 0 < 3 := by
      simp only [figW2]
      rw [div_lt_iff₀ hD]
      nlinarith [mul_pos (mul_pos (by linarith : (0 : ℝ) < δ) (by linarith : (0 : ℝ) < δ))
        (by linarith : (0 : ℝ) < 3 * δ - 2)]
    have hk : 0 < δ ^ k := pow_pos (by linarith) k
    nlinarith
  refine ⟨hlt, fun G hG hP => hG.no_better_simpler hP 1 ⟨k + 1, figN2 k⟩
    ⟨hlt.le, ?_, Or.inl hlt⟩⟩
  change k + 1 ≤ (Function.update (fig169P k) 0 (fig169N1' k) 1).1
  rw [Function.update_of_ne (by decide)]
  change k + 1 ≤ k + 4
  omega

/-- **Claim** (O&R, §9.3, p. 170). On the path of the Figure 169.1 pair player 1 takes the same
action (`C`) in periods `k + 2` and `k + 3` (Lean `k + 1`, `k + 2`) while player 2 takes
different actions (`C`, then `D`), contrary to Lemma 170.1; so for no `δ ∈ (0, 1)` is the pair a
Nash equilibrium of a machine game. -/
theorem claim_9_3_j (k : ℕ) :
    mPath (fig169 k) (k + 1) 0 = mPath (fig169 k) (k + 2) 0 ∧
    mPath (fig169 k) (k + 1) 1 ≠ mPath (fig169 k) (k + 2) 1 ∧
    ∀ (δ : ℝ), 0 < δ → δ < 1 → ∀ (u : Fin 2 → Profile PDA → ℝ)
      (G : StrategicGame (Fin 2) (FinMachine PDA)),
      IsMachineGame δ u G → ¬ G.IsNashEquilibrium (fig169P k) := by
  obtain ⟨-, e1, e2, -⟩ := (claim_9_3_e k).2 0
  simp only [Nat.mul_zero, Nat.add_zero] at e1 e2
  have a0 : mPath (fig169 k) (k + 1) 0 = mPath (fig169 k) (k + 2) 0 := by rw [e1, e2]; rfl
  have a1 : mPath (fig169 k) (k + 1) 1 ≠ mPath (fig169 k) (k + 2) 1 := by
    rw [e1, e2]; decide
  refine ⟨a0, a1, fun δ hδ h1 u G hG hP => a1 ?_⟩
  have := lemma_170_1 hδ h1 hG hP 0 (k + 1) (k + 2) a0
  rw [opp_zero] at this
  exact this

end OR.MachineGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The case of lexicographic preferences (O&R §9.4, pp. 172-174)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 9, §9.4 up to Figure 174.1
(pp. 172-174): the repeated Prisoner's Dilemma of Figure 166.1 (`pd5U`, `C = 0`, `D = 1`) with
lexicographic preferences (`lexGame`). Two players `Fin 2`; book period `t` is Lean index `t - 1`.

## Tools

* `lex_card_le`: a machine reproducing an output sequence needs `n` states when the periods
  before `n` are separated (outputs differ before inputs do).
* `lex_bellman`, `lex_nash_of_values`: a profile is a Nash equilibrium of the lexicographic
  machine game if, for each machine, explicit values of its states for the opponent have
  nonnegative losses, zero exactly for the opponent's path actions, and the path cannot be
  reproduced with fewer states (Bellman verification through `BestResponse`).
* General cycles (`cycSt`, `cycNext`, `cycM`, `cycPair`, `cycP`, run `cyc_run`): machines with
  `K` introductory states and a cycle of `p` states that move on when the opponent plays the
  expected action and to a punishment state otherwise. Path values `cycC`, `cycV` (Bellman
  equations `cycC_bellman`, `cycV_bellman`; bounds `cycC_bounds`; losses `cyc_slack`), the
  deviation inequality `cyc_main` (introductory phase `K = 5p`, `δ^p ≥ 4/5`), separation of
  the periods `cyc_sep`, `cyc_word_min`, and `cyc_isNE_sym`: symmetric cycle machines returning
  to the first state after any deviation are a Nash equilibrium of the lexicographic machine game
  (any payoffs on `Fin 2` actions) for every `δ ∈ (1 − 1/(5p), 1)` under explicit conditions on
  the stage payoffs.

## Results

* Figure 173.1 (`lexM`, `lexP`, `figure_173_1`): path `(D, D)³` then the cycle
  `((D, D), (C, C))`.
* `exercise_173_1_a`: `(M, M)` is a Nash equilibrium of the lexicographic machine game for every
  `δ ∈ (9/10, 1)` (`lexP_isNE`: whenever `1 + δ < δ² + δ³ + δ⁴`).
* `exercise_173_1_b`: with `R₁` playing `C`, `R₂` playing `D` and the transition labels out of
  `R₁, R₂` exchanged (`lexM2`; reading of "reversed", see corrections), `(M', M')` is not a Nash
  equilibrium of any machine game, for every `δ ∈ [0, 1)`: "always `D`" does at least as well
  with one state (`lexP2_allD`).
* `exercise_173_2`: every Nash equilibrium of a machine game (`0 < δ < 1`) whose path contains
  `(C, C)` has an introductory phase (`cycleStart P > 0`).
* `claim_9_4_a` (Lemma 170.1 in the PD), `claim_9_4_b_special` (cycles with `n_C` `(C, C)` and
  `n_D` `(D, D)` when `n_C = 0`, `n_D = 0` or `n_C = n_D = 1`), `claim_9_4_b` (all `n_C, n_D`
  not both `0`: for `n_C, n_D ≥ 1` the symmetric cycle machines `lexBP`, `lexBP_isNE`,
  `lexBP_cycle`, with `5(n_C + n_D)` introductory `(D, D)`, `δ₀ = 1 − 1/(5(n_C + n_D))`),
  `claim_9_4_c`,
  `claim_9_4_d` (additive preferences with `γ > 1/2`: `(M, M)` is not an equilibrium),
  `claim_9_4_e`.
* Figure 174.1 (`giftM`, `giftP`): `claim_9_4_h` (path `((D, C), (C, D))` repeated; Nash
  equilibrium for every `δ ∈ (1/4, 1)`), `claim_9_4_f_one_one` (the case `n₁ = n₂ = 1`, no
  introductory phase: `giftP_cycleStart`), `claim_9_4_f` (all `n₁, n₂ ≥ 1` with
  `5nᵢ/(n₁ + n₂) > 1`: gift machines `giftGP`, `giftGP_isNE`, deviation inequality `gift_key`,
  `δ₀ = 1 − 1/(5(n₁ + n₂)²)`), `claim_9_4_g` (average cycle payoffs
  `5nᵢ/(n₁ + n₂)` against the minmax payoff 1), `claim_9_4_i` (the transitions behind the "gift"
  interpretation).
-/

namespace OR.MachineGames

open OR.StrategicGames OR.PerfectInformation OR.RepeatedGames Kreps.ChoicePreferenceUtility
open MWG.NoncooperativeGames MWG.MarketPower

/-! ## Tools: lexicographic equilibria from value functions -/

/-- A machine that produces the output `y t` after reading `x 0, …, x (t − 1)` has at least `n`
states if, for all `a < b < n`, the two continuations from periods `a` and `b` have different
outputs before they have different inputs. -/
theorem lex_card_le {R I O : Type*} [Finite R] (N : Machine R I O) (x : ℕ → I) (y : ℕ → O)
    (hN : ∀ t, N.act (seqPrefix x t) = y t) (n : ℕ)
    (hsep : ∀ a b, a < b → b < n → ∃ k, (∀ k', k' < k → x (a + k') = x (b + k')) ∧
      y (a + k) ≠ y (b + k)) : n ≤ Nat.card R := by
  set r : ℕ → R := fun t => N.state (seqPrefix x t) with hr
  have hsucc : ∀ t, r (t + 1) = N.trans (r t) (x t) := fun t => by
    simp only [hr, seqPrefix_succ, Machine.state_append_singleton]
  have hout : ∀ t, N.out (r t) = y t := hN
  have hinj : Function.Injective fun k : Fin n => r k := by
    intro a b hab
    by_contra hne
    have key : ∀ a b : Fin n, a.val < b.val → r a = r b → False := by
      intro a b hl he
      obtain ⟨k, hk, hy⟩ := hsep a b hl b.2
      have hall : ∀ m, m ≤ k → r (a + m) = r (b + m) := by
        intro m
        induction m with
        | zero => intro _; exact he
        | succ m ih =>
          intro hm
          rw [← add_assoc, ← add_assoc, hsucc, hsucc, ih (by omega), hk m (by omega)]
      exact hy (by rw [← hout, ← hout, hall k le_rfl])
    rcases lt_or_gt_of_ne (fun e : a.val = b.val => hne (Fin.ext e)) with hl | hl
    · exact key a b hl hab
    · exact key b a hl hab.symm
  simpa using Nat.card_le_card_of_injective _ hinj

variable {i : Fin 2} {Q : Type*} {δ : ℝ} {u : Fin 2 → Profile PDA → ℝ}

/-- A value function whose losses are nonnegative, and zero for the actions of a policy `σ`,
solves the Bellman equation. -/
theorem lex_bellman {M : MMachine PDA i Q} {V : Q → ℝ} (σ : Q → Fin 2)
    (hs0 : ∀ q x, 0 ≤ brSlack δ u M V q x) (hsσ : ∀ q, brSlack δ u M V q (σ q) = 0) :
    bellmanOp δ u M V = V := by
  funext q
  refine le_antisymm (Finset.sup'_le _ _ fun x _ => ?_) ?_
  · have := hs0 q x
    simp only [brSlack] at this
    linarith
  · have h := Finset.le_sup' (brObj δ u M V q) (Finset.mem_univ (σ q))
    have := hsσ q
    simp only [brSlack] at this
    change V q ≤ Finset.univ.sup' Finset.univ_nonempty (brObj δ u M V q)
    linarith

/-- **Lexicographic equilibria by value functions** (Prisoner's-Dilemma-sized action sets). For
each player `i`, let `Vᵢ` be a value function on the states of `Mᵢ` for the opponent `j = opp i`
with nonnegative losses, zero for the actions `σᵢ(q)`, which are the actions `j` takes on the path.
Suppose that either `c(Mⱼ) ≤ 1`, or every other action has a positive loss and the path is such
that a machine of `j` reproducing it needs `c(Mⱼ)` states (separation of the periods before
`c(Mⱼ)`). Then the profile is a Nash equilibrium of the lexicographic machine game. -/
theorem lex_nash_of_values (hδ : 0 < δ) (h1 : δ < 1) (P : MProfile PDA)
    (V : (i : Fin 2) → Fin (P i).1 → ℝ) (σ : (i : Fin 2) → Fin (P i).1 → Fin 2)
    (hs0 : ∀ i q x, 0 ≤ brSlack δ u (machinesOf P i) (V i) q x)
    (hsσ : ∀ i q, brSlack δ u (machinesOf P i) (V i) q (σ i q) = 0)
    (hpath : ∀ i t, σ i (mState (machinesOf P) t i) = mPath (machinesOf P) t (opp i))
    (hcx : ∀ i, complexity (P (opp i)) ≤ 1 ∨
      ((∀ q x, x ≠ σ i q → 0 < brSlack δ u (machinesOf P i) (V i) q x) ∧
        ∀ a b, a < b → b < complexity (P (opp i)) → ∃ k,
          (∀ k', k' < k → mPath (machinesOf P) (a + k') i = mPath (machinesOf P) (b + k') i) ∧
          mPath (machinesOf P) (a + k) (opp i) ≠ mPath (machinesOf P) (b + k) (opp i))) :
    (lexGame δ u).IsNashEquilibrium P := by
  rw [lexGame_isNE_iff]
  intro j N
  obtain ⟨i, rfl⟩ : ∃ i, j = opp i := ⟨opp j, (opp_opp j).symm⟩
  set M := machinesOf P i with hM
  have hV : bellmanOp δ u M (V i) = V i := lex_bellman (σ i) (hs0 i) (hsσ i)
  have hu : ∀ a, |u (opp i) a| ≤ ∑ k', ∑ b, |u k' b| := abs_u_le_sum u (opp i)
  set s := mStrategies (machinesOf P) with hsdef
  have hs : ∀ h, s i h = M.act (h.map fun a => a (opp i)) := mStrategies_apply _ i
  have hst : ∀ t, brState M s t = mState (machinesOf P) t i := fun t => by
    rw [(mState_eq_state (machinesOf P) t i).1, mPath_eq_outcome]
    rfl
  have hval : mgU δ u P (opp i) = V i M.init := by
    rw [mgU_eq_discValue]
    refine br_payoff_eq hδ.le h1 hu hV s hs fun t => ?_
    rw [mem_brActions_iff hV, hst, ← mPath_eq_outcome, ← hpath]
    exact hsσ i _
  set s' := Function.update s (opp i) (fun h => N.2.act (h.map fun a => a (opp (opp i))))
    with hs'
  have hs'M : ∀ h, s' i h = M.act (h.map fun a => a (opp i)) := update_opp_follows s hs _
  have hle : mgU δ u (Function.update P (opp i) N) (opp i) ≤ mgU δ u P (opp i) := by
    rw [mgU_update, hval]
    exact br_payoff_le_value hδ.le h1 hu hV s' hs'M
  refine ⟨hle, fun heq => ?_⟩
  rcases hcx i with hc | ⟨hpos, hsep⟩
  · exact hc.trans (def_9_2_c N N.2).2.1
  have hopt : V i M.init ≤ discValue δ u s' (opp i) := by
    rw [← hval, ← heq, mgU_update]
  have hσ : ∀ t, outcome s' t (opp i) = σ i (brState M s' t) := fun t => by
    have hz := (mem_brActions_iff hV _ _).1 (br_conserving hδ h1 hu hV s' hs'M hopt t)
    by_contra hne
    exact (hpos _ _ hne).ne' hz
  have hind : ∀ t, brState M s' t = mState (machinesOf P) t i ∧
      outcome s' t = mPath (machinesOf P) t := by
    intro t
    induction t with
    | zero =>
      have h0 : brState M s' 0 = mState (machinesOf P) 0 i := rfl
      refine ⟨h0, pd_ext i ?_ ?_⟩
      · rw [(outcome_machine M s' hs'M 0).1, (def_9_2_b _).2.1]
        rfl
      · rw [hσ, h0, hpath]
    | succ t ih =>
      have hb : brState M s' (t + 1) = mState (machinesOf P) (t + 1) i := by
        rw [show brState M s' (t + 1) = M.trans (brState M s' t) (outcome s' t (opp i)) from
          (outcome_machine M s' hs'M t).2, ih.1, ih.2, (def_9_2_b _).2.2.1]
      refine ⟨hb, pd_ext i ?_ ?_⟩
      · rw [(outcome_machine M s' hs'M (t + 1)).1, (def_9_2_b _).2.1]
        change M.out (brState M s' (t + 1)) = _
        rw [hb]
      · rw [hσ, hb, hpath]
  have hout : outcome s' = mPath (machinesOf P) := funext fun t => (hind t).2
  have hN : ∀ t, N.2.act (seqPrefix (fun t => mPath (machinesOf P) t i) t) =
      mPath (machinesOf P) t (opp i) := fun t => by
    have e : outcome s' t (opp i) = N.2.act ((seqPrefix (outcome s') t).map
        fun a => a (opp (opp i))) := by
      change s' (opp i) (histFrom s' [] t) = _
      rw [histFrom_eq, List.nil_append]
      simp only [hs', Function.update_self]
      rfl
    rw [← hout, e, hout]
    congr 1
    simp only [seqPrefix, List.map_map]
    refine List.map_congr_left fun t _ => ?_
    change _ = mPath (machinesOf P) t (opp (opp i))
    rw [opp_opp]
  have := lex_card_le N.2 _ _ hN _ hsep
  simpa [complexity] using this

/-- In the Prisoner's Dilemma, the opponent's period payoff against a machine in state `q`. -/
theorem brReward_pd {Q' : Type*} (M : MMachine PDA i Q') (q : Q') (x : Fin 2) :
    brReward pd5U M q x = pdTab x (M.out q) := by
  unfold brReward
  rw [pd5U_eq, mkProf_opp]
  congr 1
  change mkProf i (M.out q) x (opp (opp i)) = _
  rw [opp_opp, mkProf_self]

/-! ## Figure 173.1 and Exercise 173.1 (a) -/

/-- The machine `M` of Figure 173.1. States `I₁, I₂, I₃, R₁, R₂` are `0, …, 4`; `R₂` plays `C`, the
others `D`. On `D`: `I₁ → I₂ → I₃ → R₁ → R₂` and `R₂ → I₁`; on `C`: `Iₖ → I₁`, `R₁ → I₁` and
`R₂ → R₁`. -/
def lexM : Machine (Fin 5) (Fin 2) (Fin 2) :=
  ⟨0, ![1, 1, 1, 1, 0], fun q x => ![![0, 1], ![0, 2], ![0, 3], ![0, 4], ![3, 0]] q x⟩

/-- Both players use the machine of Figure 173.1. -/
def lexPair : (i : Fin 2) → MMachine PDA i (Fin 5) := fun _ => lexM

/-- The profile `(M, M)` of Figure 173.1 machines in the machine game (five states each). -/
def lexP : MProfile PDA := fun _ => ⟨5, lexM⟩

/-- The common state of the two machines in (Lean) period `t`: `I₁, I₂, I₃`, then `R₁, R₂`
alternately. -/
def lexSt (t : ℕ) : Fin 5 := if h : t < 3 then ⟨t, by omega⟩ else ⟨3 + (t - 3) % 2, by omega⟩

theorem lexSt_ge (m : ℕ) : lexSt (3 + m) = if m % 2 = 0 then 3 else 4 := by
  unfold lexSt
  split_ifs with h1 h2 <;> ext <;> simp <;> omega

theorem lexSt_succ (t : ℕ) : lexSt (t + 1) = lexM.trans (lexSt t) (lexM.out (lexSt t)) := by
  rcases (show t < 3 ∨ 3 ≤ t by omega) with ht | ht
  · interval_cases t <;> decide
  · obtain ⟨m, rfl⟩ : ∃ m, t = 3 + m := ⟨t - 3, by omega⟩
    rw [show 3 + m + 1 = 3 + (m + 1) by omega, lexSt_ge, lexSt_ge]
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · have h' : (m + 1) % 2 = 1 := by omega
      simp only [h, h', ↓reduceIte, one_ne_zero]
      decide
    · have h' : (m + 1) % 2 = 0 := by omega
      simp only [h, h', ↓reduceIte, one_ne_zero]
      decide

/-- The action both players take in (Lean) period `t`. -/
def lexO (t : ℕ) : Fin 2 := lexM.out (lexSt t)

/-- The run of `(M, M)`: both machines are in state `lexSt t` and the outcome is
`(lexO t, lexO t)`. -/
theorem lex_run : mState lexPair = (fun t _ => lexSt t) ∧
    mPath lexPair = fun t => prof2 (lexO t) (lexO t) := by
  have h := def_9_2_b_unique lexPair (fun t _ => lexSt t) (fun t => prof2 (lexO t) (lexO t))
    (fun _ => rfl) (fun t i => prof2_const _ i) (fun t i => by
      change lexSt (t + 1) = lexM.trans (lexSt t) _
      rw [prof2_const, lexSt_succ]
      rfl)
  exact ⟨h.1.symm, h.2.symm⟩

/-- The values (for the opponent of `M`) of the states of `M`, times `1 + δ`. -/
def lexW (δ : ℝ) : Fin 5 → ℝ :=
  ![1 + δ + 2 * δ ^ 4, 1 + δ + 2 * δ ^ 3, 1 + δ + 2 * δ ^ 2, 1 + 3 * δ, 3 + δ]

/-- The values of the states of `M` for its opponent. -/
noncomputable def lexV (δ : ℝ) (q : Fin 5) : ℝ := lexW δ q / (1 + δ)

/-- The loss of action `x` at state `q`, times `1 + δ`. -/
def lexNum (δ : ℝ) (q : Fin 5) (x : Fin 2) : ℝ :=
  lexW δ q - (1 - δ) * (1 + δ) * pdTab x (lexM.out q) - δ * lexW δ (lexM.trans q x)

theorem lex_slack (hδ : 0 < δ) (q : Fin 5) (x : Fin 2) :
    brSlack δ pd5U (i := i) lexM (lexV δ) q x = lexNum δ q x / (1 + δ) := by
  have h : (1 + δ) ≠ 0 := by linarith
  simp only [brSlack, brObj, brReward_pd, lexV, lexNum]
  field_simp
  ring

theorem lexNum_out (δ : ℝ) (q : Fin 5) : lexNum δ q (lexM.out q) = 0 := by
  fin_cases q <;> simp [lexNum, lexW, lexM, pdTab] <;> ring

theorem lexNum_pos (hδ : 0 < δ) (h1 : δ < 1) (hs : 1 + δ < δ ^ 2 + δ ^ 3 + δ ^ 4) (q : Fin 5)
    (x : Fin 2) (hx : x ≠ lexM.out q) : 0 < lexNum δ q x := by
  have k1 : 0 < 1 - δ := by linarith
  have k2 : δ ^ 5 < 1 := pow_lt_one₀ hδ.le h1 (by norm_num)
  have k3 : δ ^ 5 ≤ δ ^ 2 := pow_le_pow_of_le_one hδ.le h1.le (by norm_num)
  have k4 : δ ^ 2 < 1 := pow_lt_one₀ hδ.le h1 (by norm_num)
  have k5 : 0 < δ ^ 3 := pow_pos hδ 3
  have k6 : 0 < δ ^ 4 := pow_pos hδ 4
  fin_cases q <;> fin_cases x
  all_goals first | exact (hx (by decide)).elim | skip
  all_goals simp [lexNum, lexW, lexM, pdTab]
  · nlinarith
  · nlinarith [mul_pos k5 (by linarith : (0 : ℝ) < 1 - δ ^ 2)]
  · nlinarith
  · nlinarith
  · nlinarith [mul_pos k1 (by linarith : (0 : ℝ) < δ ^ 2 + δ ^ 3 + δ ^ 4 - 1 - δ)]

/-- **Figure 173.1** (O&R, p. 173). When both players use `M`, the outcome is `(D, D)` in periods
1-3 and then alternates `(D, D), (C, C)`: the introductory phase `(D, D)³` is followed by the
cycle `((D, D), (C, C))`. -/
theorem figure_173_1 : ∀ t, mPath lexPair t =
    if t < 3 then prof2 1 1 else if (t - 3) % 2 = 0 then prof2 1 1 else prof2 0 0 := by
  intro t
  rw [lex_run.2]
  rcases (show t < 3 ∨ 3 ≤ t by omega) with ht | ht
  · simp only [ht, ↓reduceIte]
    interval_cases t <;> decide
  · obtain ⟨m, rfl⟩ : ∃ m, t = 3 + m := ⟨t - 3, by omega⟩
    simp only [show ¬ 3 + m < 3 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    unfold lexO
    rw [lexSt_ge]
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · simp only [h, ↓reduceIte]
      decide
    · simp only [h, one_ne_zero, ↓reduceIte]
      decide

/-- `δ + 1 < δ² + δ³ + δ⁴` for every `δ ∈ (9/10, 1)`. -/
theorem lex_hs {δ : ℝ} (hδ : 9 / 10 < δ) : 1 + δ < δ ^ 2 + δ ^ 3 + δ ^ 4 := by
  have e : 0 < δ - 9 / 10 := by linarith
  nlinarith [mul_pos e e, mul_pos (mul_pos e e) e, mul_pos (mul_pos e e) (mul_pos e e)]

/-- If `1 + δ < δ² + δ³ + δ⁴` (`0 < δ < 1`), `(M, M)` of Figure 173.1 is a Nash equilibrium of
the lexicographic machine game: against `M` the opponent's best actions are unique, they are
`M`'s own actions, and a machine reproducing them needs five states. -/
theorem lexP_isNE (hδ : 0 < δ) (h1 : δ < 1) (hs : 1 + δ < δ ^ 2 + δ ^ 3 + δ ^ 4) :
    (lexGame δ pd5U).IsNashEquilibrium lexP := by
  have hpos1 : 0 < 1 + δ := by linarith
  have hnn : ∀ i (q : Fin 5) (x : Fin 2), 0 ≤ brSlack δ pd5U (i := i) lexM (lexV δ) q x := by
    intro i q x
    rw [lex_slack hδ]
    by_cases hx : x = lexM.out q
    · rw [hx, lexNum_out, zero_div]
    · exact (div_pos (lexNum_pos hδ h1 hs q x hx) hpos1).le
  have hz : ∀ i (q : Fin 5), brSlack δ pd5U (i := i) lexM (lexV δ) q (lexM.out q) = 0 := by
    intro i q
    rw [lex_slack hδ, lexNum_out, zero_div]
  have hp : ∀ i (q : Fin 5) (x : Fin 2), x ≠ lexM.out q →
      0 < brSlack δ pd5U (i := i) lexM (lexV δ) q x := by
    intro i q x hx
    rw [lex_slack hδ]
    exact div_pos (lexNum_pos hδ h1 hs q x hx) hpos1
  refine lex_nash_of_values hδ h1 lexP (fun _ => lexV δ) (fun _ => lexM.out) hnn hz ?_ ?_
  · intro i t
    change lexM.out (mState lexPair t i) = mPath lexPair t (opp i)
    simp only [lex_run.1, lex_run.2, prof2_const]
    rfl
  · intro i
    refine Or.inr ⟨hp i, ?_⟩
    · change ∀ a b, a < b → b < 5 → ∃ k, (∀ k', k' < k →
        mPath lexPair (a + k') i = mPath lexPair (b + k') i) ∧
        mPath lexPair (a + k) (opp i) ≠ mPath lexPair (b + k) (opp i)
      simp only [lex_run.2, prof2_const]
      intro a b hab hb
      refine ⟨4 - b, ?_⟩
      interval_cases b <;> interval_cases a <;> decide +revert

/-- **Exercise 173.1** (O&R, p. 173), part (a). In the infinitely repeated Prisoner's Dilemma of
Figure 166.1 with lexicographic preferences, if δ is close enough to 1 then `(M, M)` (Figure
173.1) is a Nash equilibrium of the machine game; precisely, for every `δ ∈ (9/10, 1)`. -/
theorem exercise_173_1_a : ∃ δ₀ : ℝ, δ₀ < 1 ∧ ∀ δ : ℝ, δ₀ < δ → δ < 1 →
    (lexGame δ pd5U).IsNashEquilibrium lexP :=
  ⟨9 / 10, by norm_num, fun _ hδ h1 => lexP_isNE (by linarith) h1 (lex_hs hδ)⟩

/-! ## Exercise 173.2: equilibria with `(C, C)` have an introductory phase -/

/-- **Exercise 173.2** (O&R, p. 173). In the repeated Prisoner's Dilemma of Figure 166.1, every
Nash equilibrium of a machine game (Definition 165.1; `0 < δ < 1`) in which `(C, C)` is one of
the outcomes has an introductory phase: O&R's `t₀` is not the first period (`cycleStart P > 0`).

Proof: otherwise every state of player 1's machine (all are used, Lemma 168.1) recurs in the
cycle and so has a predecessor on the path. Let `qₘ` minimise player 2's value `V` (Bellman
equation against player 1's machine). The value is at least the minmax payoff 1 (play `D`). The
period before `qₘ` is reached cannot be `(C, C)` (player 2 would gain by playing `D`), so it is
`(D, D)` (the path lies in `{(C, C), (D, D)}`, claim 9.3.k), whence `V(qₘ) = 1`; then all
outcomes from that period on give 1, i.e. are `(D, D)`, contradicting the periodic occurrence of
`(C, C)`. -/
theorem exercise_173_2 (hδ : 0 < δ) (h1 : δ < 1) {G : StrategicGame (Fin 2) (FinMachine PDA)}
    (hG : IsMachineGame δ pd5U G) {P : MProfile PDA} (hP : G.IsNashEquilibrium P)
    (hC : ∃ t, mPath (machinesOf P) t = prof2 0 0) : 0 < cycleStart P := by
  by_contra h0
  have hcs : cycleStart P = 0 := by omega
  obtain ⟨hlt, -, -, -, hper, -⟩ := def_9_3_a P
  set L := cycleEnd P - cycleStart P with hL
  have hL1 : 1 ≤ L := by omega
  have hst : ∀ t n, mState (machinesOf P) (t + L * n) = mState (machinesOf P) t := by
    intro t n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, ← add_assoc, hper _ (by omega), ih]
  have hpa : ∀ t n, mPath (machinesOf P) (t + L * n) = mPath (machinesOf P) t := by
    intro t n
    funext k
    rw [(def_9_2_b _).2.1, (def_9_2_b _).2.1, hst]
  have hd : ∀ t, mPath (machinesOf P) t ∈ ({prof2 0 0, prof2 1 1} : Set (Profile PDA)) := by
    rcases claim_9_3_k_pd hδ h1 hG hP with h | h
    · exact h
    · obtain ⟨t, ht⟩ := hC
      have := h t
      rw [ht] at this
      rcases this with e | e
      · exact absurd (congrFun e 1) (by decide)
      · exact absurd (congrFun e 0) (by decide)
  set M := machinesOf P 0 with hM
  set q := fun t => mState (machinesOf P) t 0 with hq
  obtain ⟨V, hV⟩ := exists_bellman_fixedPoint (u := pd5U) (M := M) hδ.le h1
  obtain ⟨-, hbr⟩ := lemma_168_2_br hδ.le h1 hG hP 0 hV
  have hobj : ∀ r x, brObj δ pd5U M V r x = (1 - δ) * pdTab x (M.out r) + δ * V (M.trans r x) :=
    fun r x => by simp only [brObj, brReward_pd]
  have hge : ∀ r x, (1 - δ) * pdTab x (M.out r) + δ * V (M.trans r x) ≤ V r := fun r x => by
    have := brSlack_nonneg hV r x
    simp only [brSlack, hobj] at this
    linarith
  have hon : ∀ t, (1 - δ) * pdTab (mPath (machinesOf P) t (opp 0)) (mPath (machinesOf P) t 0) +
      δ * V (q (t + 1)) = V (q t) := fun t => by
    have := (mem_brActions_iff hV _ _).1 (hbr hδ t)
    simp only [brSlack, hobj] at this
    rw [show q (t + 1) = M.trans (q t) (mPath (machinesOf P) t (opp 0)) from
      (def_9_2_b _).2.2.1 t 0, (def_9_2_b _).2.1 t 0]
    linarith
  obtain ⟨qm, -, hqm⟩ := Finset.exists_min_image Finset.univ V ⟨M.init, Finset.mem_univ _⟩
  have hmin : ∀ r, V qm ≤ V r := fun r => hqm r (Finset.mem_univ r)
  have hm1 : 1 ≤ V qm := by
    have h := hge qm 1
    have hD : 1 ≤ pdTab 1 (M.out qm) := by
      generalize M.out qm = y
      fin_cases y <;> norm_num [pdTab]
    nlinarith [hmin (M.trans qm 1)]
  obtain ⟨t0, ht0⟩ := lemma_168_1 hG hP 0 qm
  have hq0 : q t0 = qm := ht0
  have hpred : q (t0 + L - 1 + 1) = qm := by
    rw [show t0 + L - 1 + 1 = t0 + L * 1 by omega]
    simp only [hq, hst]
    exact ht0
  have hm : V qm = 1 := by
    refine le_antisymm ?_ hm1
    have hp := hon (t0 + L - 1)
    rw [hpred] at hp
    rcases hd (t0 + L - 1) with e | e
    · have h5 := hge (q (t0 + L - 1)) 1
      have e1 : mPath (machinesOf P) (t0 + L - 1) (opp 0) = 0 := by rw [e]; rfl
      have e0 : mPath (machinesOf P) (t0 + L - 1) 0 = 0 := by rw [e]; rfl
      have eo : M.out (q (t0 + L - 1)) = 0 := by
        have := (def_9_2_b (machinesOf P)).2.1 (t0 + L - 1) 0
        rw [e] at this
        exact this.symm
      rw [e1, e0] at hp
      rw [eo] at h5
      have := hmin (M.trans (q (t0 + L - 1)) 1)
      norm_num [pdTab] at hp h5
      nlinarith
    · have e1 : mPath (machinesOf P) (t0 + L - 1) (opp 0) = 1 := by rw [e]; rfl
      have e0 : mPath (machinesOf P) (t0 + L - 1) 0 = 1 := by rw [e]; rfl
      rw [e1, e0] at hp
      have := hmin (q (t0 + L - 1))
      norm_num [pdTab] at hp
      nlinarith
  have hall : ∀ k, V (q (t0 + k)) = 1 ∧ mPath (machinesOf P) (t0 + k) = prof2 1 1 := by
    have hV1 : ∀ k, V (q (t0 + k)) = 1 → V (q (t0 + k + 1)) = 1 ∧
        mPath (machinesOf P) (t0 + k) = prof2 1 1 := by
      intro k hk
      have hp := hon (t0 + k)
      have hn := hmin (q (t0 + k + 1))
      rw [hk] at hp
      rw [hm] at hn
      rcases hd (t0 + k) with e | e
      · have e1 : mPath (machinesOf P) (t0 + k) (opp 0) = 0 := by rw [e]; rfl
        have e0 : mPath (machinesOf P) (t0 + k) 0 = 0 := by rw [e]; rfl
        rw [e1, e0] at hp
        norm_num [pdTab] at hp
        nlinarith
      · have e1 : mPath (machinesOf P) (t0 + k) (opp 0) = 1 := by rw [e]; rfl
        have e0 : mPath (machinesOf P) (t0 + k) 0 = 1 := by rw [e]; rfl
        rw [e1, e0] at hp
        norm_num [pdTab] at hp
        refine ⟨by nlinarith, e⟩
    intro k
    induction k with
    | zero => exact ⟨by rw [Nat.add_zero, hq0, hm], (hV1 0 (by rw [Nat.add_zero, hq0, hm])).2⟩
    | succ k ih =>
      have h' := (hV1 k ih.1).1
      exact ⟨h', (hV1 (k + 1) h').2⟩
  obtain ⟨t1, ht1⟩ := hC
  have hLt : t0 ≤ L * t0 := Nat.le_mul_of_pos_left t0 hL1
  have := (hall (t1 + L * t0 - t0)).2
  rw [show t0 + (t1 + L * t0 - t0) = t1 + L * t0 by omega, hpa, ht1] at this
  exact absurd (congrFun this 0) (by decide)

/-! ## Exercise 173.1 (b) and claim 9.4.d -/

/-- Against a machine of player `i`, if the opponent always plays `c`, the outcome is `c` for the
opponent and the machine's plan after `c, …, c` for player `i`. -/
theorem lex_outcome_const (s : RProfile PDA) (i : Fin 2) {Q' : Type*}
    (M : Machine Q' (Fin 2) (Fin 2)) (c : Fin 2) (hc : ∀ h, s (opp i) h = c)
    (hs : ∀ h, s i h = M.act (h.map fun a => a (opp i))) (t : ℕ) :
    outcome s t (opp i) = c ∧ outcome s t i = M.act (List.replicate t c) := by
  have h1 : ∀ t, outcome s t (opp i) = c := fun t => by
    change s (opp i) (histFrom s [] t) = c
    exact hc _
  refine ⟨h1 t, ?_⟩
  rw [(outcome_machine M s hs t).1]
  change M.out (M.state _) = M.out (M.state _)
  congr 2
  simp only [seqPrefix, List.map_map, List.eq_replicate_iff, List.length_map, List.length_range,
    List.mem_map, List.mem_range, Function.comp_apply, true_and]
  rintro _ ⟨k, -, rfl⟩
  exact h1 k

/-- Player 1's payoff in the Prisoner's Dilemma. -/
theorem lex_pd0 (a : Profile PDA) : pd5U 0 a = pdTab (a 0) (a 1) := by
  rw [pd5U_eq]
  rfl

/-- Playing `D` gives at least `1`. -/
theorem lex_pdTab_D (y : Fin 2) : (1 : ℝ) ≤ pdTab 1 y := by
  fin_cases y <;> norm_num [pdTab]

/-- Player 1 switching to the one-state machine that always plays `D`. -/
theorem lex_allD_outcome (P : MProfile PDA) (t : ℕ) :
    outcome (Function.update (mStrategies (machinesOf P)) 0
      (fun h => (allDN 0).2.act (h.map fun a => a (opp 0)))) t 0 = 1 ∧
    outcome (Function.update (mStrategies (machinesOf P)) 0
      (fun h => (allDN 0).2.act (h.map fun a => a (opp 0)))) t 1 =
        (machinesOf P 1).act (List.replicate t 1) := by
  have h := lex_outcome_const (Function.update (mStrategies (machinesOf P)) 0
      (fun h => (allDN 0).2.act (h.map fun a => a (opp 0)))) 1 (machinesOf P 1) 1
    (fun h => by
      rw [opp_one, Function.update_self]
      rfl)
    (fun h => by
      rw [Function.update_of_ne (by decide)]
      exact mStrategies_apply _ 1 h) t
  rw [opp_one] at h
  exact h

/-- **Claim** (O&R, §9.4, p. 173). For preferences that are not lexicographic, `(M, M)` of Figure
173.1 is a Nash equilibrium only if the players do not put too much weight on complexity: with
additive preferences `Uᵢ − γ c(Mᵢ)` it is not a Nash equilibrium for any `γ > 1/2` (any
`δ ∈ [0, 1)`), since the one-state machine "always `D`" loses at most `2` in payoff and saves
four states. -/
theorem claim_9_4_d {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) {γ : ℝ} (hγ : 1 / 2 < γ) :
    ¬ (additiveGame δ pd5U γ).IsNashEquilibrium lexP := by
  rw [additiveGame_isNE_iff]
  intro h
  have hN := h 0 (allDN 0)
  have hU : mgU δ pd5U lexP 0 ≤ 3 := by
    change discPayoff δ (fun t => pd5U 0 (mPath lexPair t)) ≤ 3
    calc discPayoff δ (fun t => pd5U 0 (mPath lexPair t)) ≤ discPayoff δ (fun _ => (3 : ℝ)) :=
          discPayoff_mono h0 h1 ⟨5, fun t => pd5U_abs_le _ _⟩ ⟨3, fun _ => by norm_num⟩
            fun t => by
              rw [lex_run.2, pd5U_eq]
              simp only [prof2_const]
              generalize lexO t = x
              fin_cases x <;> norm_num [pdTab]
      _ = 3 := discPayoff_const h0 h1 3
  have hU' : 1 ≤ mgU δ pd5U (Function.update lexP 0 (allDN 0)) 0 := by
    rw [mgU_update, discValue_eq_discPayoff]
    calc (1 : ℝ) = discPayoff δ (fun _ => (1 : ℝ)) := (discPayoff_const h0 h1 1).symm
      _ ≤ _ := discPayoff_mono h0 h1 ⟨1, fun _ => by norm_num⟩ ⟨5, fun t => pd5U_abs_le _ _⟩
            fun t => by
              rw [lex_pd0, (lex_allD_outcome lexP t).1]
              exact lex_pdTab_D _
  change _ - γ * ((1 : ℕ) : ℝ) ≤ _ - γ * ((5 : ℕ) : ℝ) at hN
  push_cast at hN
  linarith

/-- The machine `M'` of Exercise 173.1 (b): `M` of Figure 173.1 with `R₁` playing `C`, `R₂` playing
`D`, and the labels `C`, `D` of the transitions out of `R₁` and `R₂` exchanged (`R₁ → R₂` on `C`,
`R₁ → I₁` on `D`; `R₂ → R₁` on `D`, `R₂ → I₁` on `C`). -/
def lexM2 : Machine (Fin 5) (Fin 2) (Fin 2) :=
  ⟨0, ![1, 1, 1, 0, 1], fun q x => ![![0, 1], ![0, 2], ![0, 3], ![4, 0], ![0, 3]] q x⟩

/-- Both players use `M'`. -/
def lexPair2 : (i : Fin 2) → MMachine PDA i (Fin 5) := fun _ => lexM2

/-- The profile `(M', M')` in the machine game. -/
def lexP2 : MProfile PDA := fun _ => ⟨5, lexM2⟩

theorem lexSt_succ2 (t : ℕ) : lexSt (t + 1) = lexM2.trans (lexSt t) (lexM2.out (lexSt t)) := by
  rcases (show t < 3 ∨ 3 ≤ t by omega) with ht | ht
  · interval_cases t <;> decide
  · obtain ⟨m, rfl⟩ : ∃ m, t = 3 + m := ⟨t - 3, by omega⟩
    rw [show 3 + m + 1 = 3 + (m + 1) by omega, lexSt_ge, lexSt_ge]
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · have h' : (m + 1) % 2 = 1 := by omega
      simp only [h, h', ↓reduceIte, one_ne_zero]
      decide
    · have h' : (m + 1) % 2 = 0 := by omega
      simp only [h, h', ↓reduceIte, one_ne_zero]
      decide

/-- The run of `(M', M')`: the states are those of `(M, M)`, the actions those of `M'`. -/
theorem lex_run2 : mPath lexPair2 = fun t => prof2 (lexM2.out (lexSt t)) (lexM2.out (lexSt t)) :=
  (def_9_2_b_unique lexPair2 (fun t _ => lexSt t)
    (fun t => prof2 (lexM2.out (lexSt t)) (lexM2.out (lexSt t)))
    (fun _ => rfl) (fun t i => prof2_const _ i) (fun t i => by
      change lexSt (t + 1) = lexM2.trans (lexSt t) _
      rw [prof2_const, lexSt_succ2])).2.symm

/-- The values along the path of `(M', M')`, times `1 + δ`. -/
def lexW2 (δ : ℝ) : Fin 5 → ℝ :=
  ![1 + δ + 2 * δ ^ 3, 1 + δ + 2 * δ ^ 2, 1 + 3 * δ, 3 + δ, 1 + 3 * δ]

/-- `Uᵢ(M', M') = (1 + δ + 2δ³)/(1 + δ)`. -/
theorem mgU_lexP2 (h0 : 0 ≤ δ) (h1 : δ < 1) (i : Fin 2) :
    mgU δ pd5U lexP2 i = lexW2 δ 0 / (1 + δ) := by
  have hp : 0 < 1 + δ := by linarith
  change discPayoff δ (fun t => pd5U i (mPath lexPair2 t)) = lexW2 δ (lexSt 0) / (1 + δ)
  refine disc_eq_of_bellman (V := fun t => lexW2 δ (lexSt t) / (1 + δ)) h0 h1
    ⟨5, fun t => pd5U_abs_le _ _⟩ ⟨(∑ q, |lexW2 δ q|) / (1 + δ), fun t => ?_⟩ fun t => ?_
  · rw [abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right (Finset.single_le_sum (f := fun q => |lexW2 δ q|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ _)) hp.le
  · simp only [lex_run2, pd5U_eq, prof2_const]
    rw [lexSt_succ2]
    generalize lexSt t = q
    field_simp
    fin_cases q <;> simp [lexW2, lexM2, pdTab] <;> ring

/-- The state of `M'` when its opponent always plays `D`: `I₁, I₂, I₃, R₁` cyclically. -/
def lexDevSt (t : ℕ) : Fin 5 := ⟨t % 4, by omega⟩

theorem lexDevSt_succ (t : ℕ) : lexDevSt (t + 1) = lexM2.trans (lexDevSt t) 1 := by
  have e : ∀ k : Fin 5, lexDevSt t = k → lexDevSt (t + 1) = lexM2.trans k 1 := by
    intro k hk
    rw [Fin.ext_iff] at hk
    change t % 4 = k.val at hk
    fin_cases k <;> ext <;> simp [lexDevSt, lexM2] at hk ⊢ <;> omega
  exact e _ rfl

theorem lexM2_state_rep (t : ℕ) : lexM2.state (List.replicate t 1) = lexDevSt t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [List.replicate_succ', Machine.state_append_singleton, ih, lexDevSt_succ]

/-- The values of always playing `D` against `M'`, times `(1 + δ)(1 + δ²)`. -/
def lexX (δ : ℝ) : Fin 5 → ℝ :=
  ![(1 + δ) * (1 + δ ^ 2) + 4 * δ ^ 3, (1 + δ) * (1 + δ ^ 2) + 4 * δ ^ 2,
    (1 + δ) * (1 + δ ^ 2) + 4 * δ, (1 + δ) * (1 + δ ^ 2) + 4, (1 + δ) * (1 + δ ^ 2) + 4 * δ]

/-- Against `M'`, always playing `D` gives `1 + 4δ³/((1 + δ)(1 + δ²))`, at least
`Uᵢ(M', M')`. -/
theorem lexP2_allD (h0 : 0 ≤ δ) (h1 : δ < 1) :
    mgU δ pd5U lexP2 0 ≤ mgU δ pd5U (Function.update lexP2 0 (allDN 0)) 0 := by
  have hp : 0 < (1 + δ) * (1 + δ ^ 2) := by positivity
  have hval : mgU δ pd5U (Function.update lexP2 0 (allDN 0)) 0 =
      lexX δ 0 / ((1 + δ) * (1 + δ ^ 2)) := by
    rw [mgU_update, discValue_eq_discPayoff]
    change _ = lexX δ (lexDevSt 0) / _
    refine disc_eq_of_bellman (V := fun t => lexX δ (lexDevSt t) / ((1 + δ) * (1 + δ ^ 2))) h0 h1
      ⟨5, fun t => pd5U_abs_le _ _⟩ ⟨(∑ q, |lexX δ q|) / ((1 + δ) * (1 + δ ^ 2)), fun t => ?_⟩
      fun t => ?_
    · rw [abs_div, abs_of_pos hp]
      exact div_le_div_of_nonneg_right (Finset.single_le_sum (f := fun q => |lexX δ q|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ _)) hp.le
    · have ho := lex_allD_outcome lexP2 t
      rw [lex_pd0, ho.1, ho.2]
      change (1 - δ) * pdTab 1 (lexM2.act (List.replicate t 1)) + _ = _
      simp only [Machine.act, lexM2_state_rep, lexDevSt_succ]
      generalize lexDevSt t = q
      field_simp
      fin_cases q <;> simp [lexX, lexM2, pdTab] <;> ring
  rw [hval, mgU_lexP2 h0 h1, div_le_div_iff₀ (by linarith) hp]
  simp only [lexW2, lexX, Matrix.cons_val_zero]
  nlinarith [pow_nonneg h0 3, mul_nonneg (pow_nonneg h0 3) (pow_nonneg h0 2),
    mul_nonneg (pow_nonneg h0 3) (mul_nonneg h0 (pow_nonneg h0 2)),
    mul_nonneg (pow_nonneg h0 3) (sub_nonneg.2 h1.le)]

/-- **Exercise 173.1** (O&R, p. 173), part (b). If `M` is modified so that `R₁` plays `C`, `R₂`
plays `D`, and the transitions out of `R₁` and `R₂` are reversed (`M'`, `lexM2`), then `(M', M')`
is not a Nash equilibrium of the machine game: for every `δ ∈ [0, 1)` and every machine game of
Definition 165.1 (in particular the lexicographic one), the one-state machine that always plays
`D` gives player 1 at least `Uᵢ(M', M')` (strictly more for `δ > 0`: from period 4 on it earns
`5, 1, 1, 1` per four periods against `3, 1, 3, 1`) with one state instead of five. -/
theorem exercise_173_1_b {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    {G : StrategicGame (Fin 2) (FinMachine PDA)} (hG : IsMachineGame δ pd5U G) :
    ¬ G.IsNashEquilibrium lexP2 := fun hP =>
  hG.no_better_simpler hP 0 (allDN 0)
    ⟨lexP2_allD h0 h1, by change 1 ≤ 5; norm_num, Or.inr (by change 1 < 5; norm_num)⟩

/-! ## Figure 174.1: alternating gifts (claims 9.4.f-i) -/

/-- The machines of Figure 174.1, with initial state `q0`: state `0` is `𝒟` (plays `D`; stays on
`D`, moves to `𝒞` on `C`) and state `1` is `𝒞` (plays `C`; moves to `𝒟` whatever the opponent
plays). `M₁` starts in `𝒟`, `M₂` in `𝒞`. -/
def giftM (q0 : Fin 2) : Machine (Fin 2) (Fin 2) (Fin 2) :=
  ⟨q0, ![1, 0], fun q x => ![![1, 0], ![0, 0]] q x⟩

/-- Player `i` uses `giftM i`: player 1 (`0`) starts in `𝒟`, player 2 (`1`) in `𝒞`. -/
def giftPair : (i : Fin 2) → MMachine PDA i (Fin 2) := fun i => giftM i

/-- The profile `(M₁, M₂)` of Figure 174.1 (two states each). -/
def giftP : MProfile PDA := fun i => ⟨2, giftM i⟩

/-- The state of player `i`'s machine in (Lean) period `t`. -/
def giftSt (t : ℕ) (i : Fin 2) : Fin 2 := ⟨(i.val + t) % 2, Nat.mod_lt _ two_pos⟩

theorem giftSt_cases (t : ℕ) :
    (giftSt t 0 = 0 ∧ giftSt t 1 = 1) ∨ (giftSt t 0 = 1 ∧ giftSt t 1 = 0) := by
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · left
    refine ⟨Fin.ext ?_, Fin.ext ?_⟩ <;> simp [giftSt] <;> omega
  · right
    refine ⟨Fin.ext ?_, Fin.ext ?_⟩ <;> simp [giftSt] <;> omega

theorem giftSt_succ (t : ℕ) (i : Fin 2) :
    giftSt (t + 1) i = (giftM i).trans (giftSt t i) ((giftM (opp i)).out (giftSt t (opp i))) := by
  rcases giftSt_cases t with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, opp_zero, opp_one, h0, h1] <;>
    simp [giftSt, Fin.ext_iff] at h0 h1 ⊢ <;> simp [giftM] <;> omega

/-- The run of `(M₁, M₂)`. -/
theorem gift_run : mState giftPair = giftSt ∧
    mPath giftPair = fun t k => (giftM k).out (giftSt t k) := by
  have h := def_9_2_b_unique giftPair giftSt (fun t k => (giftM k).out (giftSt t k))
    (fun i => by
      change giftSt 0 i = i
      fin_cases i <;> rfl)
    (fun t i => rfl) (fun t i => giftSt_succ t i)
  exact ⟨h.1.symm, h.2.symm⟩

/-- The values of the states `𝒟, 𝒞` of `giftM` for its opponent, times `1 + δ`. -/
def giftW (δ : ℝ) : Fin 2 → ℝ := ![5 * δ, 5]

/-- The values of the states of `giftM` for its opponent. -/
noncomputable def giftV (δ : ℝ) (q : Fin 2) : ℝ := giftW δ q / (1 + δ)

/-- The opponent's best actions: `C` when the machine is in `𝒟`, `D` when it is in `𝒞`. -/
def giftσ : Fin 2 → Fin 2 := ![0, 1]

/-- The loss of action `x` at state `q`, times `1 + δ`. -/
def giftNum (δ : ℝ) (q x : Fin 2) : ℝ :=
  giftW δ q - (1 - δ) * (1 + δ) * pdTab x ((giftM 0).out q) - δ * giftW δ ((giftM 0).trans q x)

theorem gift_slack (hδ : 0 < δ) (q0 q x : Fin 2) :
    brSlack δ pd5U (i := i) (giftM q0) (giftV δ) q x = giftNum δ q x / (1 + δ) := by
  have h : (1 + δ) ≠ 0 := by linarith
  have e1 : (giftM q0).out = (giftM 0).out := rfl
  have e2 : (giftM q0).trans = (giftM 0).trans := rfl
  simp only [brSlack, brObj, brReward_pd, giftV, giftNum, e1, e2]
  field_simp
  ring

theorem giftNum_σ (δ : ℝ) (q : Fin 2) : giftNum δ q (giftσ q) = 0 := by
  fin_cases q <;> simp [giftNum, giftW, giftM, giftσ, pdTab] <;> ring

theorem giftNum_pos (hδ : 1 / 4 < δ) (h1 : δ < 1) (q x : Fin 2) (hx : x ≠ giftσ q) :
    0 < giftNum δ q x := by
  fin_cases q <;> fin_cases x
  all_goals first | exact (hx (by decide)).elim | skip
  all_goals simp [giftNum, giftW, giftM, pdTab]
  · nlinarith
  · nlinarith

/-- For `δ ∈ (1/4, 1)` the pair `(M₁, M₂)` of Figure 174.1 is a Nash equilibrium of the
lexicographic machine game. -/
theorem giftP_isNE (hδ : 1 / 4 < δ) (h1 : δ < 1) : (lexGame δ pd5U).IsNashEquilibrium giftP := by
  have hδ0 : 0 < δ := by linarith
  have hpos1 : 0 < 1 + δ := by linarith
  have hnn : ∀ i (q : Fin 2) (x : Fin 2),
      0 ≤ brSlack δ pd5U (i := i) (giftM i) (giftV δ) q x := by
    intro i q x
    rw [gift_slack hδ0]
    by_cases hx : x = giftσ q
    · rw [hx, giftNum_σ, zero_div]
    · exact (div_pos (giftNum_pos hδ h1 q x hx) hpos1).le
  have hz : ∀ i (q : Fin 2), brSlack δ pd5U (i := i) (giftM i) (giftV δ) q (giftσ q) = 0 := by
    intro i q
    rw [gift_slack hδ0, giftNum_σ, zero_div]
  have hp : ∀ i (q : Fin 2) (x : Fin 2), x ≠ giftσ q →
      0 < brSlack δ pd5U (i := i) (giftM i) (giftV δ) q x := by
    intro i q x hx
    rw [gift_slack hδ0]
    exact div_pos (giftNum_pos hδ h1 q x hx) hpos1
  refine lex_nash_of_values hδ0 h1 giftP (fun _ => giftV δ) (fun _ => giftσ) hnn hz ?_ ?_
  · intro i t
    change giftσ (mState giftPair t i) = mPath giftPair t (opp i)
    rw [gift_run.1, gift_run.2]
    rcases giftSt_cases t with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, opp_zero, opp_one, h0, h1] <;> decide
  · intro i
    refine Or.inr ⟨hp i, ?_⟩
    change ∀ a b, a < b → b < 2 → ∃ k, (∀ k', k' < k →
      mPath giftPair (a + k') i = mPath giftPair (b + k') i) ∧
      mPath giftPair (a + k) (opp i) ≠ mPath giftPair (b + k) (opp i)
    intro a b hab hb
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 1 := by omega
    refine ⟨0, fun k' hk' => absurd hk' (Nat.not_lt_zero _), ?_⟩
    rw [gift_run.2]
    have e0 : giftSt 0 0 = 0 ∧ giftSt 0 1 = 1 := ⟨rfl, rfl⟩
    have e1 : giftSt 1 0 = 1 ∧ giftSt 1 1 = 0 := ⟨rfl, rfl⟩
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, opp_zero, opp_one, Nat.add_zero,
      zero_add, e0.1, e0.2, e1.1, e1.2] <;> decide

/-- **Claim** (O&R, §9.4, pp. 173-174, Figure 174.1). The machines `M₁, M₂` of Figure 174.1
generate the path consisting of repetitions of the cycle `((D, C), (C, D))` from the first
period, and for δ large enough (precisely, every `δ ∈ (1/4, 1)`) the pair is a Nash equilibrium
of the lexicographic machine game. -/
theorem claim_9_4_h :
    (∀ t, mPath giftPair t = if t % 2 = 0 then prof2 1 0 else prof2 0 1) ∧
    ∃ δ₀ : ℝ, δ₀ < 1 ∧ ∀ δ : ℝ, δ₀ < δ → δ < 1 → (lexGame δ pd5U).IsNashEquilibrium giftP := by
  refine ⟨fun t => ?_, 1 / 4, by norm_num, fun δ hδ h1 => giftP_isNE hδ h1⟩
  rw [gift_run.2]
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · have e : giftSt t 0 = 0 ∧ giftSt t 1 = 1 := by
      refine ⟨Fin.ext ?_, Fin.ext ?_⟩ <;> simp [giftSt] <;> omega
    simp only [h, ↓reduceIte]
    funext k
    fin_cases k
    · simp only [Fin.zero_eta, e.1, prof2_zero]; rfl
    · simp only [Fin.mk_one, e.2, prof2_one]; rfl
  · have e : giftSt t 0 = 1 ∧ giftSt t 1 = 0 := by
      refine ⟨Fin.ext ?_, Fin.ext ?_⟩ <;> simp [giftSt] <;> omega
    simp only [h, one_ne_zero, ↓reduceIte]
    funext k
    fin_cases k
    · simp only [Fin.zero_eta, e.1, prof2_zero]; rfl
    · simp only [Fin.mk_one, e.2, prof2_one]; rfl

/-- The pair of Figure 174.1 has no introductory phase: the state pair of period 1 recurs in
period 3, so O&R's `t₀` is the first period. -/
theorem giftP_cycleStart : cycleStart giftP = 0 := by
  have h : mState (machinesOf giftP) 2 = mState (machinesOf giftP) 0 := by
    change mState giftPair 2 = mState giftPair 0
    rw [gift_run.1]
    funext k
    fin_cases k <;> rfl
  exact Nat.le_zero.1 ((def_9_3_a giftP).2.2.1 0 2 (by norm_num) h)

/-- **Claim** (O&R, §9.4, p. 173), the special case `n₁ = n₂ = 1` of "for all positive `n₁, n₂`
with `5nᵢ/(n₁ + n₂) > 1` there is, for δ large enough, an equilibrium of the machine game whose
cycle is `n₁` plays of `(D, C)` followed by `n₂` plays of `(C, D)`, without introductory phase"
(lexicographic preferences, the standing assumption of §9.4). The general case is
`claim_9_4_f`. -/
theorem claim_9_4_f_one_one : ∃ δ₀ : ℝ, δ₀ < 1 ∧ ∀ δ : ℝ, δ₀ < δ → δ < 1 →
    (lexGame δ pd5U).IsNashEquilibrium giftP ∧ cycleStart giftP = 0 ∧
      ∀ t, mPath (machinesOf giftP) t = if t % 2 < 1 then prof2 1 0 else prof2 0 1 := by
  obtain ⟨hp, δ₀, hδ₀, h⟩ := claim_9_4_h
  refine ⟨δ₀, hδ₀, fun δ hδ h1 => ⟨h δ hδ h1, giftP_cycleStart, fun t => ?_⟩⟩
  change mPath giftPair t = _
  rw [hp]
  rcases Nat.mod_two_eq_zero_or_one t with e | e <;> simp [e]

/-- **Claim** (O&R, §9.4, p. 173). For the cycle of `n₁` plays of `(D, C)` followed by `n₂` plays
of `(C, D)`, the average payoffs over the cycle are `5n₁/(n₁ + n₂)` for player 1 and
`5n₂/(n₁ + n₂)` for player 2, and each player's minmax payoff is `1`; so the condition
`5nᵢ/(n₁ + n₂) > 1` says that each player's average payoff exceeds his minmax payoff. -/
theorem claim_9_4_g (n₁ n₂ : ℕ) :
    let c : ℕ → Profile PDA := fun k => if k < n₁ then prof2 1 0 else prof2 0 1
    (∑ k ∈ Finset.range (n₁ + n₂), pd5U 0 (c k)) / (n₁ + n₂) = 5 * n₁ / (n₁ + n₂) ∧
    (∑ k ∈ Finset.range (n₁ + n₂), pd5U 1 (c k)) / (n₁ + n₂) = 5 * n₂ / (n₁ + n₂) ∧
    ((∑ k ∈ Finset.range (n₁ + n₂), pd5U 0 (c k)) / (n₁ + n₂) > minimaxValue pd5U 0 ↔
      5 * (n₁ : ℝ) / (n₁ + n₂) > 1) ∧
    ((∑ k ∈ Finset.range (n₁ + n₂), pd5U 1 (c k)) / (n₁ + n₂) > minimaxValue pd5U 1 ↔
      5 * (n₂ : ℝ) / (n₁ + n₂) > 1) := by
  intro c
  have h0 : ∑ k ∈ Finset.range (n₁ + n₂), pd5U 0 (c k) = 5 * n₁ := by
    rw [Finset.sum_range_add]
    have e1 : ∀ k ∈ Finset.range n₁, pd5U 0 (c k) = 5 := fun k hk => by
      simp only [c, Finset.mem_range.1 hk, ↓reduceIte]
      norm_num [pd5U]
    have e2 : ∀ k ∈ Finset.range n₂, pd5U 0 (c (n₁ + k)) = 0 := fun k _ => by
      simp only [c, show ¬ n₁ + k < n₁ by omega, ↓reduceIte]
      norm_num [pd5U]
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
    simp [mul_comm]
  have h1 : ∑ k ∈ Finset.range (n₁ + n₂), pd5U 1 (c k) = 5 * n₂ := by
    rw [Finset.sum_range_add]
    have e1 : ∀ k ∈ Finset.range n₁, pd5U 1 (c k) = 0 := fun k hk => by
      simp only [c, Finset.mem_range.1 hk, ↓reduceIte]
      norm_num [pd5U]
    have e2 : ∀ k ∈ Finset.range n₂, pd5U 1 (c (n₁ + k)) = 5 := fun k _ => by
      simp only [c, show ¬ n₁ + k < n₁ by omega, ↓reduceIte]
      norm_num [pd5U]
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
    simp [mul_comm]
  rw [h0, h1, ((pd5U_minmax).2 0).1, ((pd5U_minmax).2 1).1]
  exact ⟨rfl, rfl, Iff.rfl, Iff.rfl⟩

/-- **Claim** (O&R, §9.4, pp. 173-174), the formal kernel of the "gift" interpretation of Figure
174.1 (the interpretation itself is verbal). In the generous state `𝒞` a player plays `C` (gives
a gift) and moves to `𝒟` whether or not the opponent accepts it (plays `D`) or declines it (plays
`C`): he does not punish a declined gift. In the state `𝒟` he plays `D` and moves to the generous
state only if he receives a gift (the opponent plays `C`); otherwise he stays ungenerous. -/
theorem claim_9_4_i (q0 : Fin 2) :
    (giftM q0).out 1 = 0 ∧ (giftM q0).trans 1 0 = 0 ∧ (giftM q0).trans 1 1 = 0 ∧
    (giftM q0).out 0 = 1 ∧ (giftM q0).trans 0 0 = 1 ∧ (giftM q0).trans 0 1 = 0 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Claims 9.4.a-c and e -/

/-- **Claim** (O&R, §9.4, p. 172). With lexicographic preferences, by Lemma 170.1 the outcomes on
the path of a Nash equilibrium of the machine game of the Prisoner's Dilemma are all in
`{(C, C), (D, D)}` or all in `{(C, D), (D, C)}` (`0 < δ < 1`; any machine game of Definition
165.1 in `claim_9_3_k_pd`). -/
theorem claim_9_4_a (hδ : 0 < δ) (h1 : δ < 1) {P : MProfile PDA}
    (hP : (lexGame δ pd5U).IsNashEquilibrium P) :
    (∀ t, mPath (machinesOf P) t ∈ ({prof2 0 0, prof2 1 1} : Set (Profile PDA))) ∨
      ∀ t, mPath (machinesOf P) t ∈ ({prof2 0 1, prof2 1 0} : Set (Profile PDA)) :=
  claim_9_3_k_pd hδ h1 (definition_165_1_lex δ pd5U) hP

/-- The cycle with `(C, C)` in its first `n_C` places and `(D, D)` in its last `n_D` places,
repeated. -/
def lexCycle (nC nD k : ℕ) : Profile PDA := if k % (nC + nD) < nC then prof2 0 0 else prof2 1 1

/-- The path of `(M, M)` of Figure 173.1 from (Lean) period 4 on is the cycle `((C, C), (D, D))`
repeated. -/
theorem lexP_cycle (k : ℕ) : mPath (machinesOf lexP) (4 + k) = lexCycle 1 1 k := by
  change mPath lexPair (4 + k) = _
  rw [figure_173_1]
  simp only [show ¬ 4 + k < 3 by omega, ↓reduceIte, lexCycle, Nat.reduceAdd]
  rcases Nat.mod_two_eq_zero_or_one k with e | e
  · have e' : (4 + k - 3) % 2 = 1 := by omega
    simp [e, e']
  · have e' : (4 + k - 3) % 2 = 0 := by omega
    simp [e, e']

/-- **Claim** (O&R, §9.4, p. 173), for `n_C = n_D = 1`: there is a symmetric equilibrium in which
each player uses the machine `M` of Figure 173.1, for δ close to 1 (every `δ ∈ (9/10, 1)`), and
its cycle is `((C, C), (D, D))`. -/
theorem claim_9_4_c : (∃ δ₀ : ℝ, δ₀ < 1 ∧ ∀ δ : ℝ, δ₀ < δ → δ < 1 →
    (lexGame δ pd5U).IsNashEquilibrium lexP) ∧
    ∀ k, mPath (machinesOf lexP) (4 + k) = lexCycle 1 1 k :=
  ⟨exercise_173_1_a, lexP_cycle⟩

/-- **Claim** (O&R, §9.4, pp. 172-173), the cases proved: for nonnegative `n_C, n_D`, not both
`0`, with `n_C = 0`, or `n_D = 0`, or `n_C = n_D = 1`, there is `δ₀ < 1` such that for every
`δ ∈ (δ₀, 1)` the lexicographic machine game has a Nash equilibrium whose path ends in the cycle
with `(C, C)` `n_C` times and `(D, D)` `n_D` times. (`n_C = 0`: both always play `D`; `n_D = 0`:
the machines of Figure 167.1; `n_C = n_D = 1`: Figure 173.1.) The general case is
`claim_9_4_b`. -/
theorem claim_9_4_b_special (nC nD : ℕ) (hn : 0 < nC + nD)
    (hc : nC = 0 ∨ nD = 0 ∨ (nC = 1 ∧ nD = 1)) :
    ∃ δ₀ : ℝ, δ₀ < 1 ∧ ∀ δ : ℝ, δ₀ < δ → δ < 1 → ∃ P : MProfile PDA,
      (lexGame δ pd5U).IsNashEquilibrium P ∧
        ∃ t₀, ∀ k, mPath (machinesOf P) (t₀ + k) = lexCycle nC nD k := by
  rcases hc with rfl | rfl | ⟨rfl, rfl⟩
  · refine ⟨0, by norm_num, fun δ hδ h1 => ⟨strAllD,
      strAllD_isNashAfterEveryHistory hδ.le h1 [], 0, fun k => ?_⟩⟩
    simp only [lexCycle, Nat.zero_add, Nat.not_lt_zero, ↓reduceIte]
    funext l
    rw [(def_9_2_b _).2.1]
    fin_cases l <;> rfl
  · obtain ⟨δ₀, hδ₀, h⟩ := example_166_2_ii_delta
    refine ⟨max δ₀ 0, max_lt hδ₀ (by norm_num), fun δ hδ h1 => ⟨pmP,
      (example_166_2_iv ((le_max_right _ _).trans hδ.le) h1
        (h δ ((le_max_left _ _).trans_lt hδ) h1)).1, 3, fun k => ?_⟩⟩
    change mPath pmPair (3 + k) = _
    rw [example_166_2_i.1]
    simp only [show ¬ 3 + k < 3 by omega, ↓reduceIte, lexCycle, Nat.add_zero,
      Nat.mod_lt k (by omega : 0 < nC)]
  · obtain ⟨δ₀, hδ₀, h⟩ := exercise_173_1_a
    exact ⟨δ₀, hδ₀, fun δ hδ h1 => ⟨lexP, h δ hδ h1, 4, lexP_cycle⟩⟩

/-- **Claim** (O&R, §9.4, p. 173). In these equilibria the introductory phase is nonempty (for
`(M, M)` of Figure 173.1: `t₀ > 1`, every `δ ∈ (9/10, 1)`), and so it is for every equilibrium
whose path contains `(C, C)` (Exercise 173.2). -/
theorem claim_9_4_e : (∀ δ : ℝ, 9 / 10 < δ → δ < 1 → 0 < cycleStart lexP) ∧
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ (G : StrategicGame (Fin 2) (FinMachine PDA)),
      IsMachineGame δ pd5U G → ∀ P, G.IsNashEquilibrium P →
        (∃ t, mPath (machinesOf P) t = prof2 0 0) → 0 < cycleStart P := by
  refine ⟨fun δ hδ h1 => exercise_173_2 (by linarith) h1 (definition_165_1_lex δ pd5U)
    (lexP_isNE (by linarith) h1 (lex_hs hδ)) ⟨4, ?_⟩,
    fun δ hδ h1 G hG P hP hC => exercise_173_2 hδ h1 hG hP hC⟩
  have := lexP_cycle 0
  rw [Nat.add_zero] at this
  rw [this]
  rfl

/-! ## General cycles: machines that follow an eventually periodic path -/

/-- The common state, in (Lean) period `t`, of a pair of machines with `K` introductory states
followed by a cycle of `p` states: `t` for `t < K`, then `K + (t − K) mod p`. -/
def cycSt (K p t : ℕ) : ℕ := if t < K then t else K + (t - K) % p

theorem cycSt_lt {K p : ℕ} (hp : 0 < p) (t : ℕ) : cycSt K p t < K + p := by
  unfold cycSt
  split_ifs
  · omega
  · have := Nat.mod_lt (t - K) hp
    omega

theorem cycSt_of_lt {K p t : ℕ} (ht : t < K + p) : cycSt K p t = t := by
  unfold cycSt
  split_ifs with h
  · rfl
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem cycSt_add {K p t : ℕ} (ht : K ≤ t) : cycSt K p (t + p) = cycSt K p t := by
  unfold cycSt
  simp only [show ¬ t + p < K by omega, show ¬ t < K by omega, ↓reduceIte]
  rw [show t + p - K = t - K + p by omega, Nat.add_mod_right]

theorem cycSt_succ {K p : ℕ} (hp : 0 < p) (t : ℕ) :
    cycSt K p (t + 1) = if cycSt K p t + 1 = K + p then K else cycSt K p t + 1 := by
  by_cases ht : t < K
  · have e : cycSt K p t = t := by simp [cycSt, ht]
    rw [e]
    by_cases h1 : t + 1 < K
    · simp [cycSt, h1]
      omega
    · have e1 : cycSt K p (t + 1) = K := by
        simp [cycSt, h1, show t + 1 - K = 0 by omega]
      rw [e1]
      simp only [show t + 1 = K by omega]
      split_ifs <;> omega
  · obtain ⟨m, rfl⟩ : ∃ m, t = K + m := ⟨t - K, by omega⟩
    have e : ∀ n, cycSt K p (K + n) = K + n % p := fun n => by
      simp [cycSt]
    rw [show K + m + 1 = K + (m + 1) by omega, e, e]
    have hd := Nat.mod_add_div m p
    have hr := Nat.mod_lt m hp
    have hm : (m + 1) % p = (m % p + 1) % p := by
      conv_lhs => rw [← hd]
      rw [show m % p + p * (m / p) + 1 = m % p + 1 + p * (m / p) by omega,
        Nat.add_mul_mod_self_left]
    rw [hm]
    by_cases h : m % p + 1 = p
    · rw [h, Nat.mod_self]
      simp only [show K + m % p + 1 = K + p by omega, ↓reduceIte, Nat.add_zero]
    · rw [Nat.mod_eq_of_lt (by omega)]
      simp only [show K + m % p + 1 ≠ K + p by omega, ↓reduceIte]
      omega

/-- The state as an element of `Fin (K + p)`. -/
def cycStF (K p : ℕ) (hp : 0 < p) (t : ℕ) : Fin (K + p) := ⟨cycSt K p t, cycSt_lt hp t⟩

/-- The successor state: `q + 1`, and from the last state `K + p − 1` back to `K`. -/
def cycNext (K p : ℕ) (hp : 0 < p) (q : Fin (K + p)) : Fin (K + p) :=
  if h : q.val + 1 = K + p then ⟨K, by omega⟩ else ⟨q.val + 1, by have := q.isLt; omega⟩

theorem cycNext_val {K p : ℕ} (hp : 0 < p) (q : Fin (K + p)) :
    (cycNext K p hp q).val = cycSt K p (q.val + 1) := by
  rw [cycSt_succ hp, cycSt_of_lt q.isLt]
  unfold cycNext
  split_ifs <;> rfl

/-- A machine following a cycle: in state `q` it plays `o q`; if the opponent plays the expected
action `e q` it moves to the successor state, otherwise to `pun q`. Initial state `0`. -/
def cycM (K p : ℕ) (hp : 0 < p) (o e : ℕ → Fin 2) (pun : Fin (K + p) → Fin (K + p)) :
    Machine (Fin (K + p)) (Fin 2) (Fin 2) :=
  ⟨⟨0, by omega⟩, fun q => o q.val, fun q x => if x = e q.val then cycNext K p hp q else pun q⟩

/-- The pair of cycle machines: player 1 plays `o₀` and expects `o₁`, player 2 the reverse. -/
def cycPair (K p : ℕ) (hp : 0 < p) (o0 o1 : ℕ → Fin 2) (pun0 pun1 : Fin (K + p) → Fin (K + p)) :
    (i : Fin 2) → MMachine PDA i (Fin (K + p)) :=
  fun i => ![cycM K p hp o0 o1 pun0, cycM K p hp o1 o0 pun1] i

/-- The pair of cycle machines as a profile of the machine game (`K + p` states each). -/
def cycP (K p : ℕ) (hp : 0 < p) (o0 o1 : ℕ → Fin 2) (pun0 pun1 : Fin (K + p) → Fin (K + p)) :
    MProfile PDA := fun i => ⟨K + p, cycPair K p hp o0 o1 pun0 pun1 i⟩

/-- The run of a pair of cycle machines: both are in state `cycSt K p t` in period `t`. -/
theorem cyc_run {K p : ℕ} (hp : 0 < p) (o0 o1 : ℕ → Fin 2)
    (pun0 pun1 : Fin (K + p) → Fin (K + p)) (t : ℕ) :
    mPath (cycPair K p hp o0 o1 pun0 pun1) t = prof2 (o0 (cycSt K p t)) (o1 (cycSt K p t)) ∧
      ∀ i, mState (cycPair K p hp o0 o1 pun0 pun1) t i = cycStF K p hp t := by
  have hs : ∀ t, cycStF K p hp (t + 1) = cycNext K p hp (cycStF K p hp t) := fun t => by
    apply Fin.ext
    change cycSt K p (t + 1) = (cycNext K p hp (cycStF K p hp t)).val
    rw [cycSt_succ hp]
    simp only [cycNext, cycStF]
    split_ifs <;> simp [*]
  have h0 : ∀ i, cycStF K p hp 0 = (cycPair K p hp o0 o1 pun0 pun1 i).init := by
    intro i
    have : cycStF K p hp 0 = ⟨0, by omega⟩ := Fin.ext (cycSt_of_lt (by omega))
    fin_cases i <;> exact this
  have ha : ∀ t i, prof2 (o0 (cycSt K p t)) (o1 (cycSt K p t)) i =
      (cycPair K p hp o0 o1 pun0 pun1 i).out (cycStF K p hp t) := by
    intro t i
    fin_cases i <;> rfl
  have hq : ∀ t i, cycStF K p hp (t + 1) = (cycPair K p hp o0 o1 pun0 pun1 i).trans
      (cycStF K p hp t) (prof2 (o0 (cycSt K p t)) (o1 (cycSt K p t)) (opp i)) := by
    intro t i
    fin_cases i
    · change cycStF K p hp (t + 1) = if o1 (cycSt K p t) = o1 (cycSt K p t) then _ else _
      simp [hs]
    · change cycStF K p hp (t + 1) = if o0 (cycSt K p t) = o0 (cycSt K p t) then _ else _
      simp [hs]
  have h := def_9_2_b_unique (cycPair K p hp o0 o1 pun0 pun1) (fun t _ => cycStF K p hp t)
    (fun t => prof2 (o0 (cycSt K p t)) (o1 (cycSt K p t))) h0 ha hq
  exact ⟨(congrFun h.2 t).symm, fun i => (congrFun (congrFun h.1 t) i).symm⟩

/-- The value of a cycle of period `p` from period `s`, for a reward stream `r`:
`(∑_{k<p} δ^k r(s + k)) / ∑_{k<p} δ^k`. -/
noncomputable def cycC (δ : ℝ) (p : ℕ) (r : ℕ → ℝ) (s : ℕ) : ℝ :=
  (∑ k ∈ Finset.range p, δ ^ k * r (s + k)) / ∑ k ∈ Finset.range p, δ ^ k

/-- The value of the path from period `t` when the reward is `m₀` in the `K` introductory
periods and the stream `r` cycles with period `p` from period `K`. -/
noncomputable def cycV (δ m0 : ℝ) (K p : ℕ) (r : ℕ → ℝ) (t : ℕ) : ℝ :=
  if t < K then m0 + δ ^ (K - t) * (cycC δ p r K - m0) else cycC δ p r t

theorem cyc_geom_pos {δ : ℝ} (h0 : 0 ≤ δ) {p : ℕ} (hp : 0 < p) :
    0 < ∑ k ∈ Finset.range p, δ ^ k := by
  have h := Finset.single_le_sum (f := fun k => δ ^ k) (s := Finset.range p)
    (fun k _ => pow_nonneg h0 k) (Finset.mem_range.2 hp)
  simp only [pow_zero] at h
  linarith

theorem cyc_geom_mul (δ : ℝ) (p : ℕ) :
    (∑ k ∈ Finset.range p, δ ^ k) * (1 - δ) = 1 - δ ^ p := by
  have := geom_sum_mul δ p
  linear_combination -this

/-- Shifting a weighted window by one period. -/
theorem cyc_shift (δ : ℝ) (f : ℕ → ℝ) (a p : ℕ) :
    ∑ k ∈ Finset.range p, δ ^ k * f (a + k) + δ ^ p * f (a + p) =
      f a + δ * ∑ k ∈ Finset.range p, δ ^ k * f (a + 1 + k) := by
  rw [← Finset.sum_range_succ (fun k => δ ^ k * f (a + k)), Finset.sum_range_succ',
    Finset.mul_sum]
  simp only [pow_zero, one_mul, Nat.add_zero, pow_succ]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show a + (k + 1) = a + 1 + k by omega]
  ring

/-- The cycle value satisfies the Bellman equation of the path. -/
theorem cycC_bellman {δ : ℝ} (h0 : 0 ≤ δ) {K p : ℕ} (hp : 0 < p) {r : ℕ → ℝ}
    (hper : ∀ s, K ≤ s → r (s + p) = r s) {s : ℕ} (hs : K ≤ s) :
    cycC δ p r s = (1 - δ) * r s + δ * cycC δ p r (s + 1) := by
  have hG := cyc_geom_pos h0 hp
  have hN := cyc_shift δ r s p
  have hm := cyc_geom_mul δ p
  have hr := hper s hs
  unfold cycC
  rw [div_eq_iff hG.ne', add_mul, mul_assoc δ, div_mul_cancel₀ _ hG.ne']
  linear_combination hN - δ ^ p * hr - r s * hm

theorem cycC_add {δ : ℝ} {K p : ℕ} {r : ℕ → ℝ} (hper : ∀ s, K ≤ s → r (s + p) = r s) {s : ℕ}
    (hs : K ≤ s) : cycC δ p r (s + p) = cycC δ p r s := by
  unfold cycC
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show s + p + k = s + k + p by omega, hper _ (by omega)]

theorem cycC_add_mul {δ : ℝ} {K p : ℕ} {r : ℕ → ℝ} (hper : ∀ s, K ≤ s → r (s + p) = r s)
    {s : ℕ} (hs : K ≤ s) (m : ℕ) : cycC δ p r (s + p * m) = cycC δ p r s := by
  induction m with
  | zero => simp
  | succ m ih => rw [mul_add, mul_one, ← add_assoc, cycC_add hper (by omega), ih]

theorem cycV_cycSt {δ m0 : ℝ} {K p : ℕ} {r : ℕ → ℝ} (hper : ∀ s, K ≤ s → r (s + p) = r s)
    (t : ℕ) : cycV δ m0 K p r (cycSt K p t) = cycV δ m0 K p r t := by
  unfold cycSt
  split_ifs with ht
  · rfl
  · unfold cycV
    simp only [show ¬ K + (t - K) % p < K by omega, ht, ↓reduceIte]
    have hd := Nat.mod_add_div (t - K) p
    conv_rhs => rw [show t = K + (t - K) % p + p * ((t - K) / p) by omega]
    exact (cycC_add_mul hper (by omega) _).symm

theorem cycV_zero (δ m0 : ℝ) (K p : ℕ) (r : ℕ → ℝ) :
    cycV δ m0 K p r 0 = m0 + δ ^ K * (cycC δ p r K - m0) := by
  unfold cycV
  split_ifs with h
  · simp
  · obtain rfl : K = 0 := by omega
    simp

/-- The path value satisfies the Bellman equation of the path in every period. -/
theorem cycV_bellman {δ m0 : ℝ} (h0 : 0 ≤ δ) {K p : ℕ} (hp : 0 < p) {r : ℕ → ℝ}
    (hI : ∀ t, t < K → r t = m0) (hper : ∀ s, K ≤ s → r (s + p) = r s) (t : ℕ) :
    cycV δ m0 K p r t = (1 - δ) * r t + δ * cycV δ m0 K p r (t + 1) := by
  unfold cycV
  by_cases ht : t < K
  · rw [hI t ht]
    simp only [ht, ↓reduceIte]
    by_cases h1 : t + 1 < K
    · simp only [h1, ↓reduceIte]
      rw [show K - t = (K - (t + 1)) + 1 by omega, pow_succ]
      ring
    · rw [show K - t = 1 by omega, show t + 1 = K by omega]
      simp only [lt_irrefl, ↓reduceIte]
      ring
  · simp only [ht, show ¬ t + 1 < K by omega, ↓reduceIte]
    exact cycC_bellman h0 hp hper (by omega)

/-- The reward stream of the opponent of a cycle machine on the path: in period `t` the
machine plays `o` and the opponent `e` of the state `cycSt K p t`. -/
def cycRew (K p : ℕ) (rew : Fin 2 → Fin 2 → ℝ) (o e : ℕ → Fin 2) (t : ℕ) : ℝ :=
  rew (e (cycSt K p t)) (o (cycSt K p t))

theorem cycRew_add {K p : ℕ} (rew : Fin 2 → Fin 2 → ℝ) (o e : ℕ → Fin 2) {s : ℕ} (hs : K ≤ s) :
    cycRew K p rew o e (s + p) = cycRew K p rew o e s := by
  simp only [cycRew, cycSt_add hs]

theorem cycRew_of_lt {K p : ℕ} (rew : Fin 2 → Fin 2 → ℝ) (o e : ℕ → Fin 2) {t : ℕ}
    (ht : t < K + p) : cycRew K p rew o e t = rew (e t) (o t) := by
  simp only [cycRew, cycSt_of_lt ht]

theorem cycSt_ge {K p s : ℕ} (hs : K ≤ s) : K ≤ cycSt K p s := by
  unfold cycSt
  split_ifs <;> omega

/-- The loss of action `x` at state `q` of a cycle machine, for the path values `cycV`: zero for
the expected action; otherwise the period loss plus `δ` times the drop in value from the
successor state to the punishment state. -/
theorem cyc_slack {i : Fin 2} {K p : ℕ} (hp : 0 < p) {o e : ℕ → Fin 2}
    {pun : Fin (K + p) → Fin (K + p)} {M : MMachine PDA i (Fin (K + p))}
    (hM : M = cycM K p hp o e pun) {u : Fin 2 → Profile PDA → ℝ} {rew : Fin 2 → Fin 2 → ℝ}
    (hrew : ∀ q x, brReward u M q x = rew x (o q.val)) {δ m0 : ℝ} (h0 : 0 ≤ δ)
    (hI : ∀ t, t < K → rew (e t) (o t) = m0) (q : Fin (K + p)) (x : Fin 2) :
    brSlack δ u M (fun q => cycV δ m0 K p (cycRew K p rew o e) q.val) q x =
      if x = e q.val then 0 else
        (1 - δ) * (rew (e q.val) (o q.val) - rew x (o q.val)) +
          δ * (cycV δ m0 K p (cycRew K p rew o e) (q.val + 1) -
            cycV δ m0 K p (cycRew K p rew o e) (pun q).val) := by
  have hI' : ∀ t, t < K → cycRew K p rew o e t = m0 := fun t ht => by
    rw [cycRew_of_lt rew o e (by omega), hI t ht]
  have hb := cycV_bellman h0 hp hI' (fun s hs => cycRew_add rew o e hs) q.val
  rw [cycRew_of_lt rew o e q.isLt] at hb
  subst hM
  simp only [brSlack, brObj, hrew]
  change _ - (_ + δ * cycV δ m0 K p (cycRew K p rew o e)
    (if x = e q.val then cycNext K p hp q else pun q).val) = _
  split_ifs with hx
  · rw [cycNext_val, cycV_cycSt (fun s hs => cycRew_add rew o e hs), hx]
    linarith
  · linarith

/-- A window of length `p` of a sequence that is `p`-periodic from `K` has the same sum from
every `K + m`. -/
theorem cyc_window {K p : ℕ} {f : ℕ → ℝ} (hper : ∀ s, K ≤ s → f (s + p) = f s) (m : ℕ) :
    ∑ k ∈ Finset.range p, f (K + m + k) = ∑ k ∈ Finset.range p, f (K + k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := cyc_shift 1 f (K + m) p
    simp only [one_pow, one_mul] at h
    rw [hper _ (by omega)] at h
    rw [← ih, show K + (m + 1) = K + m + 1 by omega]
    linarith

/-- Bounds on the cycle value: with `G = ∑_{k<p} δ^k` and `T` the excess of the rewards over `m₀`
in one cycle, `δ^{p−1} T ≤ G (C(s) − m₀) ≤ T`. -/
theorem cycC_bounds {δ m0 : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) {K p : ℕ} (hp : 0 < p) {r : ℕ → ℝ}
    (hper : ∀ s, K ≤ s → r (s + p) = r s) (hlo : ∀ s, K ≤ s → m0 ≤ r s) {s : ℕ} (hs : K ≤ s) :
    δ ^ (p - 1) * ∑ k ∈ Finset.range p, (r (K + k) - m0) ≤
      (∑ k ∈ Finset.range p, δ ^ k) * (cycC δ p r s - m0) ∧
    (∑ k ∈ Finset.range p, δ ^ k) * (cycC δ p r s - m0) ≤
      ∑ k ∈ Finset.range p, (r (K + k) - m0) := by
  have hG := cyc_geom_pos h0 hp
  have hw : ∑ k ∈ Finset.range p, (r (s + k) - m0) = ∑ k ∈ Finset.range p, (r (K + k) - m0) := by
    have := cyc_window (f := fun t => r t - m0) (fun t ht => by rw [hper t ht]) (s - K)
    simp only [show K + (s - K) = s by omega] at this
    exact this
  have he : (∑ k ∈ Finset.range p, δ ^ k) * (cycC δ p r s - m0) =
      ∑ k ∈ Finset.range p, δ ^ k * (r (s + k) - m0) := by
    unfold cycC
    rw [mul_sub, mul_div_cancel₀ _ hG.ne']
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [he, ← hw]
  constructor
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right ?_ ?_
    · exact pow_le_pow_of_le_one h0 h1 (by have := Finset.mem_range.1 hk; omega)
    · exact sub_nonneg.2 (hlo _ (by omega))
  · refine Finset.sum_le_sum fun k _ => ?_
    exact mul_le_of_le_one_left (sub_nonneg.2 (hlo _ (by omega))) (pow_le_one₀ h0 h1)

/-- The main deviation inequality for a cycle with an introductory phase of length `K = 5p`:
for `δ^p ≥ 4/5` and at least one unit of excess per cycle, the gain from being in a cycle state
rather than in the first state outweighs twice the period weight `1 − δ`. -/
theorem cyc_main {δ m0 : ℝ} (hδ : 0 < δ) (h1 : δ < 1) {K p : ℕ} (hp : 0 < p) (hK : K = 5 * p)
    (hx : 4 / 5 ≤ δ ^ p) {r : ℕ → ℝ} (hper : ∀ s, K ≤ s → r (s + p) = r s)
    (hlo : ∀ s, K ≤ s → m0 ≤ r s) (hT : 1 ≤ ∑ k ∈ Finset.range p, (r (K + k) - m0)) {s : ℕ}
    (hs : K ≤ s) :
    2 * (1 - δ) < δ * (cycC δ p r s - (m0 + δ ^ K * (cycC δ p r K - m0))) := by
  have hG := cyc_geom_pos hδ.le hp
  have hm := cyc_geom_mul δ p
  obtain ⟨a1, -⟩ := cycC_bounds hδ.le h1.le hp hper hlo hs
  obtain ⟨-, b2⟩ := cycC_bounds hδ.le h1.le hp hper hlo le_rfl
  set G := ∑ k ∈ Finset.range p, δ ^ k
  set T := ∑ k ∈ Finset.range p, (r (K + k) - m0)
  set A := G * (cycC δ p r s - m0)
  set B := G * (cycC δ p r K - m0)
  set x := δ ^ p
  have hx1 : x < 1 := pow_lt_one₀ hδ.le h1 (by omega)
  have hpp : δ * δ ^ (p - 1) = x := by
    rw [← pow_succ']
    congr 1
    omega
  have hKx : δ ^ K = x ^ 5 := by rw [hK, ← pow_mul, mul_comm]
  have hK1 : δ ^ (K + 1) ≤ δ ^ K := pow_le_pow_of_le_one hδ.le h1.le (by omega)
  have e1 : x * T ≤ δ * A := by
    rw [← hpp, mul_assoc]
    exact mul_le_mul_of_nonneg_left a1 hδ.le
  have e2 : δ * (δ ^ K * B) ≤ x ^ 5 * T := by
    rw [← mul_assoc, ← pow_succ']
    calc δ ^ (K + 1) * B ≤ δ ^ (K + 1) * T := mul_le_mul_of_nonneg_left b2 (by positivity)
      _ ≤ x ^ 5 * T := mul_le_mul_of_nonneg_right (hK1.trans_eq hKx) (by linarith)
  have hx0 : 0 ≤ x - x ^ 5 := by
    have : x ^ 5 ≤ x := by
      calc x ^ 5 ≤ x ^ 1 := pow_le_pow_of_le_one (by linarith) hx1.le (by norm_num)
        _ = x := pow_one x
    linarith
  have e4 : x - x ^ 5 ≤ (x - x ^ 5) * T := le_mul_of_one_le_right hx0 hT
  have hx2 : 16 / 25 ≤ x ^ 2 := by nlinarith
  have hx3 : 64 / 125 ≤ x ^ 3 := by nlinarith
  have hx4 : 256 / 625 ≤ x ^ 4 := by nlinarith
  have e5 : 2 * (1 - x) < x - x ^ 5 := by
    have hf : x - x ^ 5 - 2 * (1 - x) = (1 - x) * (x + x ^ 2 + x ^ 3 + x ^ 4 - 2) := by ring
    have : 0 < (1 - x) * (x + x ^ 2 + x ^ 3 + x ^ 4 - 2) :=
      mul_pos (by linarith) (by linarith)
    linarith
  have key : 2 * (1 - δ) * G < δ * (A - δ ^ K * B) := by
    have : 2 * (1 - δ) * G = 2 * (1 - x) := by rw [mul_assoc, mul_comm (1 - δ), hm]
    rw [this]
    nlinarith
  have eq : G * (δ * (cycC δ p r s - (m0 + δ ^ K * (cycC δ p r K - m0)))) =
      δ * (A - δ ^ K * B) := by
    simp only [A, B]
    ring
  rw [← eq] at key
  have k2 : G * (2 * (1 - δ)) <
      G * (δ * (cycC δ p r s - (m0 + δ ^ K * (cycC δ p r K - m0)))) := by linarith
  exact lt_of_mul_lt_mul_left k2 hG.le

/-- In the introductory phase the successor state is worth strictly more than the first. -/
theorem cyc_intro {δ m0 : ℝ} (hδ : 0 < δ) (h1 : δ < 1) {K p : ℕ} {r : ℕ → ℝ} {t : ℕ}
    (ht : t < K) (hc : 0 < cycC δ p r K - m0) :
    0 < cycV δ m0 K p r (t + 1) - cycV δ m0 K p r 0 := by
  rw [cycV_zero]
  have hK : δ ^ K < δ ^ (K - (t + 1)) := pow_lt_pow_right_of_lt_one₀ hδ h1 (by omega)
  unfold cycV
  split_ifs with h
  · nlinarith
  · have hK1 : δ ^ K < 1 := pow_lt_one₀ hδ.le h1 (by omega)
    rw [show t + 1 = K by omega]
    nlinarith

/-- Two suffixes of a sequence that is `p`-periodic from `K`, with `p` its least period there and
the introductory phase not part of the cycle, starting at different periods before `K + p`,
first differ somewhere. -/
theorem cyc_sep {X : Type*} (y : ℕ → X) {K p : ℕ} (hp : 0 < p)
    (hper : ∀ t, K ≤ t → y (t + p) = y t)
    (hmin : ∀ d, 0 < d → d < p → ∃ t, K ≤ t ∧ y (t + d) ≠ y t)
    (hK : 0 < K → y (K - 1) ≠ y (K - 1 + p)) :
    ∀ a b, a < b → b < K + p → ∃ k, (∀ k', k' < k → y (a + k') = y (b + k')) ∧
      y (a + k) ≠ y (b + k) := by
  intro a b hab hb
  by_contra H
  have hall : ∀ k, y (a + k) = y (b + k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_contra hne
      exact H ⟨k, fun k' hk' => ih k' hk', hne⟩
  have hd : ∀ n, a ≤ n → y (n + (b - a)) = y n := fun n hn => by
    have := hall (n - a)
    rw [show a + (n - a) = n by omega, show b + (n - a) = n + (b - a) by omega] at this
    exact this.symm
  have hdm : ∀ m n, a ≤ n → y (n + (b - a) * m) = y n := by
    intro m
    induction m with
    | zero => intro n _; simp
    | succ m ih =>
      intro n hn
      rw [mul_add, mul_one, ← add_assoc, hd _ (by omega), ih n hn]
  have hpm : ∀ m n, K ≤ n → y (n + p * m) = y n := by
    intro m
    induction m with
    | zero => intro n _; simp
    | succ m ih =>
      intro n hn
      rw [mul_add, mul_one, ← add_assoc, hper _ (by omega), ih n hn]
  by_cases haK : K ≤ a
  · obtain ⟨t, ht, hne⟩ := hmin (b - a) (by omega) (by omega)
    apply hne
    rw [← hpm a (t + (b - a)) (by omega), ← hpm a t ht,
      show t + (b - a) + p * a = t + p * a + (b - a) by ring]
    exact hd _ (by nlinarith)
  · apply hK (by omega)
    rw [← hdm p (K - 1) (by omega), ← hpm (b - a - 1) (K - 1 + p) (by omega)]
    congr 1
    have : 1 ≤ b - a := by omega
    obtain ⟨c, hc⟩ : ∃ c, b - a = c + 1 := ⟨b - a - 1, by omega⟩
    rw [hc, show c + 1 - 1 = c by omega]
    ring

/-- Bernoulli's inequality in the form used for the thresholds: `δ > 1 − c/p` gives
`δ^p > 1 − c`. -/
theorem cyc_bernoulli {δ c : ℝ} {p : ℕ} (hp : 0 < p) (h0 : 0 ≤ δ) (hδ : 1 - c / p < δ) :
    1 - c < δ ^ p := by
  have hb := one_add_mul_le_pow (a := δ - 1) (by linarith) p
  rw [show 1 + (δ - 1) = δ by ring] at hb
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have : (p : ℝ) * (1 - δ) < c := by
    have h2 : 1 - δ < c / p := by linarith
    rw [lt_div_iff₀ hpr] at h2
    linarith
  linarith

/-- The punishment map of the symmetric cycle machines: back to the first state. -/
def cycZero (K p : ℕ) (hp : 0 < p) (_q : Fin (K + p)) : Fin (K + p) := ⟨0, by omega⟩

theorem cycPair_sym {K p : ℕ} (hp : 0 < p) (o : ℕ → Fin 2) (i : Fin 2) :
    cycPair K p hp o o (cycZero K p hp) (cycZero K p hp) i = cycM K p hp o o (cycZero K p hp) := by
  fin_cases i <;> rfl

/-- **Symmetric cycle equilibria.** Both players use the cycle machine with `K = 5p` introductory
states playing `o` (punishment), then a cycle of `p` states, returning to the first state after any
unexpected action. Suppose, for each machine `i` and its opponent's rewards `rew i`: the
introductory reward is `m₀ i`, cycle rewards are at least `m₀ i`, at least one cycle state gives
`m₀ i + 1`, a deviation gains nothing in the introductory phase and at most `2` in the cycle; and
the path has least period `p` from `K` and its last introductory action differs from the last
cycle action. Then for every `δ ∈ (1 − 1/(5p), 1)` the pair is a Nash equilibrium of the
lexicographic machine game. -/
theorem cyc_isNE_sym {u : Fin 2 → Profile PDA → ℝ} {K p : ℕ} (hp : 0 < p) (hK : K = 5 * p)
    (o : ℕ → Fin 2) (rew : Fin 2 → Fin 2 → Fin 2 → ℝ)
    (hrew : ∀ i (q : Fin (K + p)) x,
      brReward u (cycPair K p hp o o (cycZero K p hp) (cycZero K p hp) i) q x = rew i x (o q.val))
    (m0 : Fin 2 → ℝ) (hI : ∀ i t, t < K → rew i (o t) (o t) = m0 i)
    (hlo : ∀ i t, K ≤ t → t < K + p → m0 i ≤ rew i (o t) (o t))
    (hT : ∀ i, ∃ t, K ≤ t ∧ t < K + p ∧ m0 i + 1 ≤ rew i (o t) (o t))
    (hgI : ∀ i t x, t < K → x ≠ o t → 0 ≤ rew i (o t) (o t) - rew i x (o t))
    (hgC : ∀ i t x, K ≤ t → t < K + p → x ≠ o t → -2 ≤ rew i (o t) (o t) - rew i x (o t))
    (hmin : ∀ d, 0 < d → d < p → ∃ t, K ≤ t ∧ o (cycSt K p (t + d)) ≠ o (cycSt K p t))
    (hlast : o (K - 1) ≠ o (K + p - 1)) {δ : ℝ} (hδ : 1 - 1 / (5 * p) < δ) (h1 : δ < 1) :
    (lexGame δ u).IsNashEquilibrium (cycP K p hp o o (cycZero K p hp) (cycZero K p hp)) := by
  have hpr : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hδ0 : 0 < δ := by
    have : 1 / (5 * (p : ℝ)) ≤ 1 / 5 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hx45 : 4 / 5 ≤ δ ^ p := by
    have := cyc_bernoulli (c := 1 / 5) hp hδ0.le (by
      rw [show (1 : ℝ) / 5 / p = 1 / (5 * p) by field_simp]
      exact hδ)
    linarith
  have hper : ∀ i s, K ≤ s → cycRew K p (rew i) o o (s + p) = cycRew K p (rew i) o o s :=
    fun i s hs => cycRew_add _ o o hs
  have hlo' : ∀ i s, K ≤ s → m0 i ≤ cycRew K p (rew i) o o s := fun i s hs =>
    hlo i _ (cycSt_ge hs) (cycSt_lt hp s)
  have hT' : ∀ i, 1 ≤ ∑ k ∈ Finset.range p, (cycRew K p (rew i) o o (K + k) - m0 i) := by
    intro i
    obtain ⟨t, ht1, ht2, ht⟩ := hT i
    have hk := Finset.single_le_sum (f := fun k => cycRew K p (rew i) o o (K + k) - m0 i)
      (s := Finset.range p) (fun k _ => sub_nonneg.2 (hlo' i _ (by omega)))
      (Finset.mem_range.2 (by omega : t - K < p))
    have e : cycRew K p (rew i) o o (K + (t - K)) = rew i (o t) (o t) := by
      rw [show K + (t - K) = t by omega]
      exact cycRew_of_lt _ o o ht2
    simp only [e] at hk
    linarith
  have hc : ∀ i, 0 < cycC δ p (cycRew K p (rew i) o o) K - m0 i := by
    intro i
    obtain ⟨b1, -⟩ := cycC_bounds hδ0.le h1.le hp (hper i) (hlo' i) le_rfl
    have hG := cyc_geom_pos hδ0.le hp
    have : 0 < (∑ k ∈ Finset.range p, δ ^ k) * (cycC δ p (cycRew K p (rew i) o o) K - m0 i) :=
      lt_of_lt_of_le (mul_pos (pow_pos hδ0 _) (by linarith [hT' i])) b1
    exact pos_of_mul_pos_right this hG.le
  have hsl := fun i => cyc_slack (i := i) hp (cycPair_sym hp o i) (hrew i) hδ0.le (hI i)
  have hpos : ∀ i (q : Fin (K + p)) x, x ≠ o q.val →
      0 < brSlack δ u (cycPair K p hp o o (cycZero K p hp) (cycZero K p hp) i)
        (fun q : Fin (K + p) => cycV δ (m0 i) K p (cycRew K p (rew i) o o) q.val) q x := by
    intro i q x hx
    rw [hsl i q x, show (cycZero K p hp q).val = 0 from rfl]
    simp only [hx, ↓reduceIte]
    by_cases hq : q.val < K
    · have h2 := cyc_intro (p := p) (m0 := m0 i) (r := cycRew K p (rew i) o o) hδ0 h1 hq (hc i)
      have h3 := hgI i q.val x hq hx
      nlinarith
    · have h2 := cyc_main hδ0 h1 hp hK hx45 (hper i) (hlo' i) (hT' i) (s := q.val + 1) (by omega)
      have h3 := hgC i q.val x (by omega) q.isLt hx
      have e : cycV δ (m0 i) K p (cycRew K p (rew i) o o) (q.val + 1) =
          cycC δ p (cycRew K p (rew i) o o) (q.val + 1) := by
        simp [cycV, show ¬ q.val + 1 < K by omega]
      rw [e, cycV_zero]
      nlinarith
  have hnn : ∀ i (q : Fin (K + p)) x,
      0 ≤ brSlack δ u (cycPair K p hp o o (cycZero K p hp) (cycZero K p hp) i)
        (fun q : Fin (K + p) => cycV δ (m0 i) K p (cycRew K p (rew i) o o) q.val) q x := by
    intro i q x
    by_cases hx : x = o q.val
    · rw [hsl i q x]
      simp [hx]
    · exact (hpos i q x hx).le
  have hz : ∀ i (q : Fin (K + p)),
      brSlack δ u (cycPair K p hp o o (cycZero K p hp) (cycZero K p hp) i)
        (fun q : Fin (K + p) => cycV δ (m0 i) K p (cycRew K p (rew i) o o) q.val) q
          (o q.val) = 0 := fun i q => by
    rw [hsl i q _]
    simp
  have hrun := cyc_run hp o o (cycZero K p hp) (cycZero K p hp)
  refine lex_nash_of_values hδ0 h1 (cycP K p hp o o (cycZero K p hp) (cycZero K p hp))
    (fun i q => cycV δ (m0 i) K p (cycRew K p (rew i) o o) q.val) (fun _ q => o q.val)
    hnn hz ?_ fun i => Or.inr ⟨hpos i, ?_⟩
  · intro i t
    change o (mState (cycPair K p hp o o (cycZero K p hp) (cycZero K p hp)) t i).val =
      mPath (cycPair K p hp o o (cycZero K p hp) (cycZero K p hp)) t (opp i)
    rw [(hrun t).2 i, (hrun t).1, prof2_const]
    rfl
  · change ∀ a b, a < b → b < K + p → ∃ k, (∀ k', k' < k →
      mPath (cycPair K p hp o o (cycZero K p hp) (cycZero K p hp)) (a + k') i =
        mPath (cycPair K p hp o o (cycZero K p hp) (cycZero K p hp)) (b + k') i) ∧
      mPath (cycPair K p hp o o (cycZero K p hp) (cycZero K p hp)) (a + k) (opp i) ≠
        mPath (cycPair K p hp o o (cycZero K p hp) (cycZero K p hp)) (b + k) (opp i)
    simp only [fun t => (hrun t).1, prof2_const]
    refine cyc_sep (fun t => o (cycSt K p t)) hp (fun t ht => by simp only [cycSt_add ht])
      hmin fun hK0 => ?_
    rw [show K - 1 + p = K + p - 1 by omega, cycSt_of_lt (show K - 1 < K + p by omega),
      cycSt_of_lt (show K + p - 1 < K + p by omega)]
    exact hlast

theorem cycSt_K_add (K p j : ℕ) : cycSt K p (K + j) = K + j % p := by
  simp [cycSt]

/-- A cycle consisting of `a ≥ 1` plays of one action followed by `b ≥ 1` plays of the other has
least period `a + b`. -/
theorem cyc_word_min {K a b : ℕ} (ha : 0 < a) (hb : 0 < b) (w : ℕ → Fin 2) {c c' : Fin 2}
    (hc : c ≠ c') (hw : ∀ j, j < a + b → w (K + j) = if j < a then c else c') :
    ∀ d, 0 < d → d < a + b → ∃ t, K ≤ t ∧ w (cycSt K (a + b) (t + d)) ≠ w (cycSt K (a + b) t) := by
  intro d hd0 hd
  by_cases hdb : d ≤ b
  · refine ⟨K + (a - 1), by omega, ?_⟩
    rw [cycSt_K_add, add_assoc, cycSt_K_add, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), hw _ (by omega), hw _ (by omega)]
    simp only [show ¬ a - 1 + d < a by omega, show a - 1 < a by omega, ↓reduceIte]
    exact hc.symm
  · refine ⟨K + a, by omega, ?_⟩
    have e : (a + d) % (a + b) = d - b := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [cycSt_K_add, add_assoc, cycSt_K_add, e, Nat.mod_eq_of_lt (by omega), hw _ (by omega),
      hw _ (by omega)]
    simp only [show d - b < a by omega, lt_irrefl, ↓reduceIte]
    exact hc

theorem pdTab_diag_ge (y : Fin 2) : 1 ≤ pdTab y y := by
  fin_cases y <;> simp [pdTab]

theorem pdTab_dev_ge (x y : Fin 2) : -2 ≤ pdTab y y - pdTab x y := by
  fin_cases x <;> fin_cases y <;> simp [pdTab] <;> norm_num

/-- The outputs of the machine of claim 9.4.b: `D` in the `K` introductory states and the first
`n_D` cycle states, then `C` in the last `n_C` cycle states. -/
def lexBO (K nD n : ℕ) : Fin 2 := if n < K + nD then 1 else 0

/-- The symmetric profile of claim 9.4.b: `K = 5(n_C + n_D)` introductory states playing `D`, then
the cycle `(D, D)^{n_D} (C, C)^{n_C}`; any unexpected action sends a machine back to its first
state. -/
def lexBP (nC nD : ℕ) (hp : 0 < nC + nD) : MProfile PDA :=
  cycP (5 * (nC + nD)) (nC + nD) hp (lexBO (5 * (nC + nD)) nD) (lexBO (5 * (nC + nD)) nD)
    (cycZero _ _ hp) (cycZero _ _ hp)

/-- For `n_C, n_D ≥ 1` and every `δ ∈ (1 − 1/(5(n_C + n_D)), 1)` the profile `lexBP` is a Nash
equilibrium of the lexicographic machine game of the Prisoner's Dilemma. -/
theorem lexBP_isNE {nC nD : ℕ} (hC : 0 < nC) (hD : 0 < nD) {δ : ℝ}
    (hδ : 1 - 1 / (5 * ((nC + nD : ℕ) : ℝ)) < δ) (h1 : δ < 1) :
    (lexGame δ pd5U).IsNashEquilibrium (lexBP nC nD (by omega)) := by
  have hp : 0 < nC + nD := by omega
  set K := 5 * (nC + nD) with hK
  have ho : ∀ n, lexBO K nD n = if n < K + nD then 1 else 0 := fun n => rfl
  refine cyc_isNE_sym (u := pd5U) hp hK (lexBO K nD) (fun _ x y => pdTab x y)
    (fun i q x => by rw [brReward_pd, cycPair_sym]; rfl) (fun _ => 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hδ h1
  · intro i t ht
    simp [ho, show t < K + nD by omega, pdTab]
  · exact fun i t _ _ => pdTab_diag_ge _
  · intro i
    refine ⟨K + (nC + nD) - 1, by omega, by omega, ?_⟩
    simp only [ho, show ¬ K + (nC + nD) - 1 < K + nD by omega, ↓reduceIte]
    simp [pdTab]
    norm_num
  · intro i t x ht hx
    rw [ho] at hx ⊢
    simp only [show t < K + nD by omega, ↓reduceIte] at hx ⊢
    obtain rfl : x = 0 := by fin_cases x <;> simp_all
    simp [pdTab]
  · exact fun i t x _ _ _ => pdTab_dev_ge x _
  · rw [show nC + nD = nD + nC by omega]
    exact cyc_word_min (c := 1) (c' := 0) hD hC _ (by decide) fun j hj => by
      simp only [ho, show K + j < K + nD ↔ j < nD by omega]
  · simp only [ho, show K - 1 < K + nD by omega, show ¬ K + (nC + nD) - 1 < K + nD by omega,
      ↓reduceIte]
    decide

/-- The path of `lexBP`: from (Lean) period `K + n_D`, `K = 5(n_C + n_D)`, it is the cycle with
`(C, C)` `n_C` times followed by `(D, D)` `n_D` times. -/
theorem lexBP_cycle (nC nD : ℕ) (hC : 0 < nC) (k : ℕ) :
    mPath (machinesOf (lexBP nC nD (by omega))) (5 * (nC + nD) + nD + k) = lexCycle nC nD k := by
  have hp : 0 < nC + nD := by omega
  change mPath (cycPair _ _ hp _ _ _ _) _ = _
  rw [(cyc_run hp _ _ _ _ _).1, add_assoc, cycSt_K_add]
  have hk := Nat.mod_lt k hp
  have e : (nD + k) % (nC + nD) = (nD + k % (nC + nD)) % (nC + nD) :=
    (Nat.add_mod_mod nD k _).symm
  have hres : ((nD + k) % (nC + nD) < nD) ↔ ¬ (k % (nC + nD) < nC) := by
    rw [e]
    by_cases h : k % (nC + nD) < nC
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  simp only [lexBO, lexCycle, add_lt_add_iff_left]
  by_cases h : k % (nC + nD) < nC
  · simp only [h, ↓reduceIte, show ¬ (nD + k) % (nC + nD) < nD from fun h' => hres.1 h' h]
  · simp only [h, ↓reduceIte, hres.2 h]

/-- **Claim** (O&R, §9.4, pp. 172-173). "It can be shown": for all `n_C, n_D ≥ 0`, not both `0`,
there is `δ₀ < 1` such that for every `δ ∈ (δ₀, 1)` the lexicographic machine game of the
Prisoner's Dilemma has a Nash equilibrium whose path ends in the cycle with `(C, C)` `n_C` times and
`(D, D)` `n_D` times. For `n_C, n_D ≥ 1`: the symmetric machines `lexBP` (introductory phase of
`5(n_C + n_D)` plays of `(D, D)`, `δ₀ = 1 − 1/(5(n_C + n_D))`); for `n_C = 0` or `n_D = 0`:
`claim_9_4_b_special`. -/
theorem claim_9_4_b (nC nD : ℕ) (hn : 0 < nC + nD) :
    ∃ δ₀ : ℝ, δ₀ < 1 ∧ ∀ δ : ℝ, δ₀ < δ → δ < 1 → ∃ P : MProfile PDA,
      (lexGame δ pd5U).IsNashEquilibrium P ∧
        ∃ t₀, ∀ k, mPath (machinesOf P) (t₀ + k) = lexCycle nC nD k := by
  rcases Nat.eq_zero_or_pos nC with hC | hC
  · exact claim_9_4_b_special nC nD hn (Or.inl hC)
  rcases Nat.eq_zero_or_pos nD with hD | hD
  · exact claim_9_4_b_special nC nD hn (Or.inr (Or.inl hD))
  refine ⟨1 - 1 / (5 * ((nC + nD : ℕ) : ℝ)), by
    have : (0 : ℝ) < 5 * ((nC + nD : ℕ) : ℝ) := by positivity
    have := one_div_pos.2 this
    linarith, fun δ hδ h1 => ⟨lexBP nC nD hn, lexBP_isNE hC hD hδ h1, 5 * (nC + nD) + nD,
      lexBP_cycle nC nD hC⟩⟩

/-! ### Claim 9.4.f: alternating gifts -/

/-- Along a stretch of periods with reward `m₀`, the cycle value moves geometrically. -/
theorem cycC_run {δ m0 : ℝ} (h0 : 0 ≤ δ) {K p : ℕ} (hp : 0 < p) {r : ℕ → ℝ}
    (hper : ∀ s, K ≤ s → r (s + p) = r s) {a : ℕ} (ha : K ≤ a) (n : ℕ)
    (hz : ∀ t, a ≤ t → t < a + n → r t = m0) :
    cycC δ p r a - m0 = δ ^ n * (cycC δ p r (a + n) - m0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih fun t h1 h2 => hz t h1 (by omega)]
    have hb := cycC_bellman h0 hp hper (s := a + n) (by omega)
    rw [hz (a + n) (by omega) (by omega)] at hb
    rw [show a + (n + 1) = a + n + 1 by omega, pow_succ]
    linear_combination δ ^ n * hb

/-- The deviation inequality of the gift machines: if the rewards are zero on `[a, b)` (the
deviator is sent back from `b` to the start `a` of his receiving stretch), the value of `b` exceeds
that of `a` by enough to outweigh a one-period gain of `1`, provided
`p < δ^p · ∑_{k<p} r(k)`. -/
theorem gift_key {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1) {p : ℕ} (hp : 0 < p) {r : ℕ → ℝ}
    (hper : ∀ s, 0 ≤ s → r (s + p) = r s) (hnn : ∀ s, 0 ≤ r s)
    (hT : (p : ℝ) < δ ^ p * ∑ k ∈ Finset.range p, r k) {a b : ℕ} (hab : a < b)
    (hz : ∀ t, a ≤ t → t < b → r t = 0) :
    1 - δ < δ * (cycC δ p r b - cycC δ p r a) := by
  have hrun := cycC_run (m0 := 0) hδ.le hp hper (Nat.zero_le a) (b - a)
    fun t h1 h2 => hz t h1 (by omega)
  rw [show a + (b - a) = b by omega, sub_zero, sub_zero] at hrun
  obtain ⟨hb1, -⟩ := cycC_bounds (m0 := 0) hδ.le h1.le hp hper (fun s _ => hnn s)
    (Nat.zero_le b)
  simp only [zero_add, sub_zero] at hb1
  have hG := cyc_geom_pos hδ.le hp
  have hGp : ∑ k ∈ Finset.range p, δ ^ k ≤ p := by
    have : ∑ k ∈ Finset.range p, δ ^ k ≤ ∑ _k ∈ Finset.range p, (1 : ℝ) :=
      Finset.sum_le_sum fun k _ => pow_le_one₀ hδ.le h1.le
    simpa using this
  set G := ∑ k ∈ Finset.range p, δ ^ k
  set T := ∑ k ∈ Finset.range p, r k
  set C := cycC δ p r b
  have hpp : δ * δ ^ (p - 1) = δ ^ p := by
    rw [← pow_succ']
    congr 1
    omega
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun k _ => hnn k
  have hC0 : 0 ≤ C := by
    have : 0 ≤ G * C := le_trans (mul_nonneg (pow_nonneg hδ.le _) hT0) hb1
    exact nonneg_of_mul_nonneg_right (by linarith) hG
  have hδC : 1 < δ * C := by
    have e : δ ^ p * T ≤ G * (δ * C) := by
      rw [← hpp, mul_assoc]
      nlinarith
    have : G * 1 < G * (δ * C) := by linarith
    exact lt_of_mul_lt_mul_left this hG.le
  have hpow : δ ^ (b - a) ≤ δ := by
    calc δ ^ (b - a) ≤ δ ^ 1 := pow_le_pow_of_le_one hδ.le h1.le (by omega)
      _ = δ := pow_one δ
  rw [hrun]
  nlinarith [mul_le_mul_of_nonneg_left hpow (by nlinarith : (0 : ℝ) ≤ δ * C)]

/-- The thresholds of claim 9.4.f: if `p < 5n`, `n ≤ p` and `δ > 1 − 1/(5p²)` then
`p < δ^p · 5n`. -/
theorem gift_thr {δ : ℝ} {p n : ℕ} (hp : 0 < p) (hn : n ≤ p) (h5 : p < 5 * n) (h0 : 0 ≤ δ)
    (hδ : 1 - 1 / (5 * (p : ℝ) ^ 2) < δ) : (p : ℝ) < δ ^ p * (5 * n) := by
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hb := cyc_bernoulli (c := 1 / (5 * p)) hp h0 (by
    rw [show 1 / (5 * (p : ℝ)) / p = 1 / (5 * (p : ℝ) ^ 2) by field_simp]
    exact hδ)
  have hnr : (n : ℝ) ≤ p := by exact_mod_cast hn
  have h5r : (p : ℝ) + 1 ≤ 5 * n := by exact_mod_cast h5
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have e : (1 - 1 / (5 * (p : ℝ))) * (5 * n) = 5 * n - n / p := by
    field_simp
  have hdiv : (n : ℝ) / p ≤ 1 := (div_le_one hpr).2 hnr
  have : (1 - 1 / (5 * (p : ℝ))) * (5 * n) < δ ^ p * (5 * n) :=
    mul_lt_mul_of_pos_right hb (by positivity)
  linarith

/-- Player 1's outputs in the gift cycle: `D` in the first `n₁` states, then `C`. -/
def giftO0 (n1 n : ℕ) : Fin 2 := if n < n1 then 1 else 0

/-- Player 2's outputs in the gift cycle: `C` in the first `n₁` states, then `D`. -/
def giftO1 (n1 n : ℕ) : Fin 2 := if n < n1 then 0 else 1

/-- Player 1's transitions off the path: in his receiving states (`D`, expecting `C`) a missing
gift sends him back to the first state; in his giving states he does not monitor. -/
def giftPun0 (n1 n2 : ℕ) (hp : 0 < n1 + n2) (q : Fin (0 + (n1 + n2))) : Fin (0 + (n1 + n2)) :=
  if q.val < n1 then ⟨0, by omega⟩ else cycNext 0 (n1 + n2) hp q

/-- Player 2's transitions off the path: in his giving states he does not monitor; in his
receiving states a missing gift sends him back to the first receiving state `n₁`. -/
def giftPun1 (n1 n2 : ℕ) (hp : 0 < n1 + n2) (q : Fin (0 + (n1 + n2))) : Fin (0 + (n1 + n2)) :=
  if q.val < n1 then cycNext 0 (n1 + n2) hp q
  else ⟨n1 % (n1 + n2), by have := Nat.mod_lt n1 hp; omega⟩

/-- The gift machines of claim 9.4.f (`n₁ + n₂` states each, no introductory phase); for
`n₁ = n₂ = 1` they are the machines of Figure 174.1. -/
def giftGP (n1 n2 : ℕ) (hp : 0 < n1 + n2) : MProfile PDA :=
  cycP 0 (n1 + n2) hp (giftO0 n1) (giftO1 n1) (giftPun0 n1 n2 hp) (giftPun1 n1 n2 hp)

theorem pdTab_nonneg (x y : Fin 2) : 0 ≤ pdTab x y := by
  fin_cases x <;> fin_cases y <;> simp [pdTab]

theorem gift_sum (n1 n2 : ℕ) (c c' : ℝ) (f : ℕ → ℝ)
    (hf : ∀ k, k < n1 + n2 → f k = if k < n1 then c else c') :
    ∑ k ∈ Finset.range (n1 + n2), f k = n1 * c + n2 * c' := by
  rw [Finset.sum_range_add]
  have e1 : ∀ k ∈ Finset.range n1, f k = c := fun k hk => by
    have := Finset.mem_range.1 hk
    rw [hf k (by omega)]
    simp [this]
  have e2 : ∀ k ∈ Finset.range n2, f (n1 + k) = c' := fun k hk => by
    have := Finset.mem_range.1 hk
    rw [hf _ (by omega)]
    simp
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
  simp

theorem cycV_K0 (δ m0 : ℝ) (p : ℕ) (r : ℕ → ℝ) (t : ℕ) : cycV δ m0 0 p r t = cycC δ p r t := by
  simp [cycV]

theorem giftO_vals (n1 n : ℕ) :
    (n < n1 → giftO0 n1 n = 1 ∧ giftO1 n1 n = 0) ∧ (n1 ≤ n → giftO0 n1 n = 0 ∧ giftO1 n1 n = 1) :=
  ⟨fun h => by simp [giftO0, giftO1, h], fun h => by simp [giftO0, giftO1, show ¬ n < n1 by omega]⟩

/-- Player 2's losses against player 1's gift machine are positive for every action off the
path. -/
theorem gift_pos0 {n1 n2 : ℕ} (hn1 : 0 < n1) (hn2 : 0 < n2) {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1)
    (hT : ((n1 + n2 : ℕ) : ℝ) < δ ^ (n1 + n2) * (5 * n2)) (q : Fin (0 + (n1 + n2))) (x : Fin 2)
    (hx : x ≠ giftO1 n1 q.val) :
    0 < brSlack δ pd5U (i := 0)
      (cycM 0 (n1 + n2) (by omega) (giftO0 n1) (giftO1 n1) (giftPun0 n1 n2 (by omega)))
      (fun q => cycV δ 0 0 (n1 + n2) (cycRew 0 (n1 + n2) pdTab (giftO0 n1) (giftO1 n1)) q.val)
      q x := by
  have hp : 0 < n1 + n2 := by omega
  have hq' := q.isLt
  rw [cyc_slack (i := 0) hp rfl (fun q x => brReward_pd _ q x) (m0 := 0) hδ.le
    (fun t ht => absurd ht (Nat.not_lt_zero t)) q x]
  simp only [hx, ↓reduceIte, cycV_K0]
  have hper : ∀ s, 0 ≤ s → cycRew 0 (n1 + n2) pdTab (giftO0 n1) (giftO1 n1) (s + (n1 + n2)) =
      cycRew 0 (n1 + n2) pdTab (giftO0 n1) (giftO1 n1) s := fun s hs => cycRew_add _ _ _ hs
  by_cases hq : q.val < n1
  · obtain ⟨ho0, ho1⟩ := (giftO_vals n1 q.val).1 hq
    obtain rfl : x = 1 := by rw [ho1] at hx; fin_cases x <;> simp_all
    have hpun : (giftPun0 n1 n2 hp q).val = 0 := by simp [giftPun0, hq]
    have key := gift_key hδ h1 hp hper (fun s => pdTab_nonneg _ _) (by
      rw [gift_sum n1 n2 0 5 _ fun k hk => by
        rw [cycRew_of_lt _ _ _ (by omega)]
        by_cases hk1 : k < n1
        · simp [giftO0, giftO1, hk1, pdTab]
        · simp [giftO0, giftO1, hk1, pdTab]]
      linarith) (a := 0) (b := q.val + 1) (by omega) fun t _ ht => by
        rw [cycRew_of_lt _ _ _ (by omega)]
        simp [giftO0, giftO1, show t < n1 by omega, pdTab]
    rw [hpun, ho0, ho1]
    simp only [pdTab, Matrix.cons_val_one, Matrix.cons_val_zero]
    linarith
  · obtain ⟨ho0, ho1⟩ := (giftO_vals n1 q.val).2 (by omega)
    obtain rfl : x = 0 := by rw [ho1] at hx; fin_cases x <;> simp_all
    have hpun : (giftPun0 n1 n2 hp q).val = cycSt 0 (n1 + n2) (q.val + 1) := by
      simp only [giftPun0, hq, ↓reduceIte]
      exact cycNext_val hp q
    have hcv := cycV_cycSt (δ := δ) (m0 := 0) hper (q.val + 1)
    rw [cycV_K0, cycV_K0] at hcv
    rw [hpun, hcv, ho0, ho1]
    simp only [pdTab, Matrix.cons_val_one, Matrix.cons_val_zero]
    linarith

/-- Player 1's losses against player 2's gift machine are positive for every action off the
path. -/
theorem gift_pos1 {n1 n2 : ℕ} (hn1 : 0 < n1) (hn2 : 0 < n2) {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1)
    (hT : ((n1 + n2 : ℕ) : ℝ) < δ ^ (n1 + n2) * (5 * n1)) (q : Fin (0 + (n1 + n2))) (x : Fin 2)
    (hx : x ≠ giftO0 n1 q.val) :
    0 < brSlack δ pd5U (i := 1)
      (cycM 0 (n1 + n2) (by omega) (giftO1 n1) (giftO0 n1) (giftPun1 n1 n2 (by omega)))
      (fun q => cycV δ 0 0 (n1 + n2) (cycRew 0 (n1 + n2) pdTab (giftO1 n1) (giftO0 n1)) q.val)
      q x := by
  have hp : 0 < n1 + n2 := by omega
  have hq' := q.isLt
  rw [cyc_slack (i := 1) hp rfl (fun q x => brReward_pd _ q x) (m0 := 0) hδ.le
    (fun t ht => absurd ht (Nat.not_lt_zero t)) q x]
  simp only [hx, ↓reduceIte, cycV_K0]
  have hper : ∀ s, 0 ≤ s → cycRew 0 (n1 + n2) pdTab (giftO1 n1) (giftO0 n1) (s + (n1 + n2)) =
      cycRew 0 (n1 + n2) pdTab (giftO1 n1) (giftO0 n1) s := fun s hs => cycRew_add _ _ _ hs
  by_cases hq : q.val < n1
  · obtain ⟨ho0, ho1⟩ := (giftO_vals n1 q.val).1 hq
    obtain rfl : x = 0 := by rw [ho0] at hx; fin_cases x <;> simp_all
    have hpun : (giftPun1 n1 n2 hp q).val = cycSt 0 (n1 + n2) (q.val + 1) := by
      simp only [giftPun1, hq, ↓reduceIte]
      exact cycNext_val hp q
    have hcv := cycV_cycSt (δ := δ) (m0 := 0) hper (q.val + 1)
    rw [cycV_K0, cycV_K0] at hcv
    rw [hpun, hcv, ho0, ho1]
    simp only [pdTab, Matrix.cons_val_one, Matrix.cons_val_zero]
    linarith
  · obtain ⟨ho0, ho1⟩ := (giftO_vals n1 q.val).2 (by omega)
    obtain rfl : x = 1 := by rw [ho0] at hx; fin_cases x <;> simp_all
    have hpun : (giftPun1 n1 n2 hp q).val = n1 := by
      simp only [giftPun1, hq, ↓reduceIte]
      exact Nat.mod_eq_of_lt (by omega)
    have hsum := gift_sum n1 n2 5 0
      (cycRew 0 (n1 + n2) pdTab (giftO1 n1) (giftO0 n1)) fun k hk => by
        rw [cycRew_of_lt _ _ _ (by omega)]
        by_cases hk1 : k < n1
        · simp [giftO0, giftO1, hk1, pdTab]
        · simp [giftO0, giftO1, hk1, pdTab]
    have key := gift_key hδ h1 hp hper (fun s => pdTab_nonneg _ _) (by rw [hsum]; linarith)
      (a := n1) (b := q.val + 1) (by omega) fun t h1 ht => by
        rw [cycRew_of_lt _ _ _ (by omega)]
        simp [giftO0, giftO1, show ¬ t < n1 by omega, pdTab]
    rw [hpun, ho0, ho1]
    simp only [pdTab, Matrix.cons_val_one, Matrix.cons_val_zero]
    linarith

theorem giftO_flip (n1 m n : ℕ) :
    giftO0 n1 m ≠ giftO0 n1 n ↔ giftO1 n1 m ≠ giftO1 n1 n := by
  unfold giftO0 giftO1
  split_ifs <;> decide

/-- For `n₁, n₂ ≥ 1` the gift machines `giftGP` form a Nash equilibrium of the lexicographic
machine game whenever `n₁ + n₂ < δ^{n₁+n₂} · 5nᵢ` for both players. -/
theorem giftGP_isNE {n1 n2 : ℕ} (hn1 : 0 < n1) (hn2 : 0 < n2) {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1)
    (hT1 : ((n1 + n2 : ℕ) : ℝ) < δ ^ (n1 + n2) * (5 * n1))
    (hT2 : ((n1 + n2 : ℕ) : ℝ) < δ ^ (n1 + n2) * (5 * n2)) :
    (lexGame δ pd5U).IsNashEquilibrium (giftGP n1 n2 (by omega)) := by
  have hp : 0 < n1 + n2 := by omega
  have hrun := cyc_run hp (giftO0 n1) (giftO1 n1) (giftPun0 n1 n2 hp) (giftPun1 n1 n2 hp)
  have z0 : ∀ q : Fin (0 + (n1 + n2)), brSlack δ pd5U (i := 0)
      (cycM 0 (n1 + n2) hp (giftO0 n1) (giftO1 n1) (giftPun0 n1 n2 hp))
      (fun q => cycV δ 0 0 (n1 + n2) (cycRew 0 (n1 + n2) pdTab (giftO0 n1) (giftO1 n1)) q.val)
      q (giftO1 n1 q.val) = 0 := fun q => by
    rw [cyc_slack (i := 0) hp rfl (fun q x => brReward_pd _ q x) (m0 := 0) hδ.le
      (fun t ht => absurd ht (Nat.not_lt_zero t)) q _]
    simp
  have z1 : ∀ q : Fin (0 + (n1 + n2)), brSlack δ pd5U (i := 1)
      (cycM 0 (n1 + n2) hp (giftO1 n1) (giftO0 n1) (giftPun1 n1 n2 hp))
      (fun q => cycV δ 0 0 (n1 + n2) (cycRew 0 (n1 + n2) pdTab (giftO1 n1) (giftO0 n1)) q.val)
      q (giftO0 n1 q.val) = 0 := fun q => by
    rw [cyc_slack (i := 1) hp rfl (fun q x => brReward_pd _ q x) (m0 := 0) hδ.le
      (fun t ht => absurd ht (Nat.not_lt_zero t)) q _]
    simp
  have hper : ∀ t, 0 ≤ t → ∀ w : ℕ → Fin 2, w (cycSt 0 (n1 + n2) (t + (n1 + n2))) =
      w (cycSt 0 (n1 + n2) t) := fun t ht w => by rw [cycSt_add ht]
  refine lex_nash_of_values hδ h1 (giftGP n1 n2 hp)
    (fun i q => cycV δ 0 0 (n1 + n2) (cycRew 0 (n1 + n2) pdTab (![giftO0 n1, giftO1 n1] i)
      (![giftO1 n1, giftO0 n1] i)) q.val)
    (fun i q => ![giftO1 n1, giftO0 n1] i q.val) ?_ ?_ ?_ fun i => Or.inr ⟨?_, ?_⟩
  · intro i q x
    fin_cases i
    · by_cases hx : x = giftO1 n1 q.val
      · subst hx
        exact (z0 q).ge
      · exact (gift_pos0 hn1 hn2 hδ h1 hT2 q x hx).le
    · by_cases hx : x = giftO0 n1 q.val
      · subst hx
        exact (z1 q).ge
      · exact (gift_pos1 hn1 hn2 hδ h1 hT1 q x hx).le
  · intro i q
    fin_cases i
    · exact z0 q
    · exact z1 q
  · intro i t
    fin_cases i
    · change giftO1 n1 (mState (cycPair 0 (n1 + n2) hp _ _ _ _) t 0).val =
        mPath (cycPair 0 (n1 + n2) hp _ _ _ _) t 1
      rw [(hrun t).2, (hrun t).1]
      rfl
    · change giftO0 n1 (mState (cycPair 0 (n1 + n2) hp _ _ _ _) t 1).val =
        mPath (cycPair 0 (n1 + n2) hp _ _ _ _) t 0
      rw [(hrun t).2, (hrun t).1]
      rfl
  · intro q x hx
    fin_cases i
    · exact gift_pos0 hn1 hn2 hδ h1 hT2 q x hx
    · exact gift_pos1 hn1 hn2 hδ h1 hT1 q x hx
  · fin_cases i
    · change ∀ a b, a < b → b < 0 + (n1 + n2) → ∃ k, (∀ k', k' < k →
        mPath (cycPair 0 (n1 + n2) hp _ _ _ _) (a + k') 0 =
          mPath (cycPair 0 (n1 + n2) hp _ _ _ _) (b + k') 0) ∧
        mPath (cycPair 0 (n1 + n2) hp _ _ _ _) (a + k) 1 ≠
          mPath (cycPair 0 (n1 + n2) hp _ _ _ _) (b + k) 1
      intro a b hab hb
      obtain ⟨k, hk1, hk2⟩ := cyc_sep (fun t => giftO0 n1 (cycSt 0 (n1 + n2) t)) hp
        (fun t ht => hper t ht _)
        (cyc_word_min (c := 1) (c' := 0) hn1 hn2 _ (by decide) fun j _ => by simp [giftO0])
        (fun h => absurd h (lt_irrefl 0)) a b hab hb
      refine ⟨k, fun k' hk' => ?_, ?_⟩
      · rw [(hrun _).1, (hrun _).1]
        exact hk1 k' hk'
      · rw [(hrun _).1, (hrun _).1]
        exact (giftO_flip n1 _ _).1 hk2
    · change ∀ a b, a < b → b < 0 + (n1 + n2) → ∃ k, (∀ k', k' < k →
        mPath (cycPair 0 (n1 + n2) hp _ _ _ _) (a + k') 1 =
          mPath (cycPair 0 (n1 + n2) hp _ _ _ _) (b + k') 1) ∧
        mPath (cycPair 0 (n1 + n2) hp _ _ _ _) (a + k) 0 ≠
          mPath (cycPair 0 (n1 + n2) hp _ _ _ _) (b + k) 0
      intro a b hab hb
      obtain ⟨k, hk1, hk2⟩ := cyc_sep (fun t => giftO1 n1 (cycSt 0 (n1 + n2) t)) hp
        (fun t ht => hper t ht _)
        (cyc_word_min (c := 0) (c' := 1) hn1 hn2 _ (by decide) fun j _ => by simp [giftO1])
        (fun h => absurd h (lt_irrefl 0)) a b hab hb
      refine ⟨k, fun k' hk' => ?_, ?_⟩
      · rw [(hrun _).1, (hrun _).1]
        exact hk1 k' hk'
      · rw [(hrun _).1, (hrun _).1]
        exact (giftO_flip n1 _ _).2 hk2

/-- **Claim** (O&R, §9.4, p. 173), "precisely": for all positive integers `n₁, n₂` with
`5nᵢ/(n₁ + n₂) > 1` for `i = 1, 2` there is `δ₀ < 1` such that for every `δ ∈ (δ₀, 1)` the
lexicographic machine game of the Prisoner's Dilemma has a Nash equilibrium whose path is the
cycle of `n₁` plays of `(D, C)` followed by `n₂` plays of `(C, D)` from the first period, without
introductory phase (`cycleStart P = 0`). The equilibrium: the gift machines `giftGP`
(`δ₀ = 1 − 1/(5(n₁ + n₂)²)`). -/
theorem claim_9_4_f (n₁ n₂ : ℕ) (h₁ : 0 < n₁) (h₂ : 0 < n₂)
    (hc₁ : 5 * (n₁ : ℝ) / (n₁ + n₂) > 1) (hc₂ : 5 * (n₂ : ℝ) / (n₁ + n₂) > 1) :
    ∃ δ₀ : ℝ, δ₀ < 1 ∧ ∀ δ : ℝ, δ₀ < δ → δ < 1 → ∃ P : MProfile PDA,
      (lexGame δ pd5U).IsNashEquilibrium P ∧ cycleStart P = 0 ∧
        ∀ t, mPath (machinesOf P) t = if t % (n₁ + n₂) < n₁ then prof2 1 0 else prof2 0 1 := by
  have hp : 0 < n₁ + n₂ := by omega
  have hpr : (0 : ℝ) < ((n₁ + n₂ : ℕ) : ℝ) := by exact_mod_cast hp
  have hn : ∀ n : ℕ, 5 * (n : ℝ) / (n₁ + n₂) > 1 → n₁ + n₂ < 5 * n := fun n hc => by
    have h' : ((n₁ + n₂ : ℕ) : ℝ) < 5 * n := by
      rw [gt_iff_lt, one_lt_div (by positivity)] at hc
      push_cast
      linarith
    exact_mod_cast h'
  refine ⟨1 - 1 / (5 * ((n₁ + n₂ : ℕ) : ℝ) ^ 2), by
    have : (0 : ℝ) < 1 / (5 * ((n₁ + n₂ : ℕ) : ℝ) ^ 2) := by positivity
    linarith, fun δ hδ h1 => ?_⟩
  have hδ0 : 0 < δ := by
    have : 1 / (5 * ((n₁ + n₂ : ℕ) : ℝ) ^ 2) ≤ 1 / 5 := by
      have h1p : (1 : ℝ) ≤ ((n₁ + n₂ : ℕ) : ℝ) := by exact_mod_cast hp
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hrun := cyc_run hp (giftO0 n₁) (giftO1 n₁) (giftPun0 n₁ n₂ hp) (giftPun1 n₁ n₂ hp)
  refine ⟨giftGP n₁ n₂ hp, giftGP_isNE h₁ h₂ hδ0 h1
    (gift_thr hp (by omega) (hn n₁ hc₁) hδ0.le hδ)
    (gift_thr hp (by omega) (hn n₂ hc₂) hδ0.le hδ), ?_, fun t => ?_⟩
  · have h : mState (machinesOf (giftGP n₁ n₂ hp)) (n₁ + n₂) =
        mState (machinesOf (giftGP n₁ n₂ hp)) 0 := by
      change mState (cycPair 0 (n₁ + n₂) hp _ _ _ _) _ = mState (cycPair 0 (n₁ + n₂) hp _ _ _ _) _
      funext i
      rw [(hrun _).2, (hrun _).2]
      exact Fin.ext (by simp [cycStF, cycSt])
    exact Nat.le_zero.1 ((def_9_3_a _).2.2.1 0 (n₁ + n₂) hp h)
  · change mPath (cycPair 0 (n₁ + n₂) hp _ _ _ _) t = _
    rw [(hrun t).1]
    have e : cycSt 0 (n₁ + n₂) t = t % (n₁ + n₂) := by simp [cycSt]
    rw [e]
    by_cases h : t % (n₁ + n₂) < n₁ <;> simp [giftO0, giftO1, h]

end OR.MachineGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# An extensive constituent game (O&R §9.4, Exercise 174.1, pp. 174-175)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 9, §9.4, Exercise 174.1 and the
surrounding text (pp. 174-175): the repeated game of Figure 174.2 (actions `A = 0`, `B = 1`,
`u174`), first as a strategic constituent game, then as an extensive one.

* `exercise_174_1_a`: in every Nash equilibrium of a machine game (Definition 165.1,
  `0 < δ < 1`) the path contains only `(A, A)` and `(B, B)` (Lemma 170.1 via `claim_9_3_k_pd`,
  then player 1's value against player 2's machine is identically `2`, which neither `(A, B)` nor
  `(B, A)` in the first period allows).
* `exercise_174_1_b_special`: with lexicographic preferences, the constant cycles `(A, A)ⁿ`
  (machines of Figure 167.1, `δ ∈ (9/10, 1)`: `pmP_isNE_174`) and `(B, B)ⁿ` (always `B`:
  `strAllD_isNE_174`) are cycling phases of equilibrium paths; `exercise_174_1_b`: every nonempty
  finite sequence over `{(A, A), (B, B)}` is (symmetric cycle machines `cyc_isNE_sym` of
  Lexicographic with `5p` introductory `B` states, `p` the least period of the sequence rotated to
  end in `(A, A)`, `δ₀ = 1 − 1/(5p)`).
* Part (c): terminal histories `Term174` (`termOf`, payoffs `uExt`;
  `exercise_174_1_c_strategicForm`: Figure 174.2 is the strategic form), machines reading
  terminal histories (`EMachine`, `EFinMachine`, `EProfile`, embedded by `toMM`/`toMP`, run
  `ext_run`), payoffs `eU`, lexicographic Nash equilibrium `IsExtLexNE` (instance:
  `extAllB`). `exercise_174_1_c`: for every `δ ∈ (0, 1)` the unique equilibrium is "always `B`"
  for both players, with payoffs `(2, 0)` in every period. Proof: player 2 needs no more states
  than player 1 (`ext_c_le`); player 1 plays optimally against player 2's machine
  (`ext_value`); in the periods where player 1 plays `A` player 2 always takes the same action,
  else player 1 merges two of his states (`extMergeM`, `ext_merge`); so player 2 can use one
  state without changing any terminal history (`ext_terms`; the hint: after `B` player 1 cannot
  monitor his plan), and then the one-state cases are settled by payoffs (`ext_unique`).
* `claim_9_4_j`: the formal kernel of "the Nash equilibria of the machine game are quite
  different" with an extensive constituent game.
-/

namespace OR.MachineGames

open OR.StrategicGames OR.PerfectInformation OR.RepeatedGames Kreps.ChoicePreferenceUtility

/-! ## The game of Figure 174.2 -/

/-- The constituent game of Figure 174.2 (actions `A = 0`, `B = 1`; player 1 is `0`):
`(A, A) ↦ (3, 1)`, `(A, B) ↦ (1, 3)`, `(B, A) ↦ (2, 0)`, `(B, B) ↦ (2, 0)`. -/
def u174 (k : Fin 2) (a : Profile PDA) : ℝ :=
  if k = 0 then ![![3, 1], ![2, 2]] (a 0) (a 1) else ![![1, 3], ![0, 0]] (a 0) (a 1)

/-- **Figure 174.2** (O&R, p. 174). -/
theorem figure_174_2 :
    (u174 0 (prof2 0 0) = 3 ∧ u174 1 (prof2 0 0) = 1) ∧
    (u174 0 (prof2 0 1) = 1 ∧ u174 1 (prof2 0 1) = 3) ∧
    (u174 0 (prof2 1 0) = 2 ∧ u174 1 (prof2 1 0) = 0) ∧
    (u174 0 (prof2 1 1) = 2 ∧ u174 1 (prof2 1 1) = 0) := by
  simp [u174]

theorem mkProf_zero_eq (y x : Fin 2) : (mkProf 0 y x : Profile PDA) = prof2 y x :=
  pd_ext 0 (mkProf_self _ _ _) (mkProf_opp _ _ _)

theorem mkProf_one_eq (y x : Fin 2) : (mkProf 1 y x : Profile PDA) = prof2 x y :=
  pd_ext 1 (mkProf_self _ _ _) (mkProf_opp _ _ _)

theorem u174_abs_le (k : Fin 2) (a : Profile PDA) : |u174 k a| ≤ 3 := by
  rw [eq_prof2 a]
  generalize a 0 = x
  generalize a 1 = y
  fin_cases k <;> fin_cases x <;> fin_cases y <;> norm_num [u174]

/-! ## Exercise 174.1 (a) -/

/-- **Exercise 174.1** (O&R, p. 174), part (a). For the repeated game of Figure 174.2, the path of
every Nash equilibrium of a machine game (Definition 165.1, `0 < δ < 1`) contains only the
outcomes `(A, A)` and `(B, B)`.

Proof: by Lemma 170.1 the path lies in `{(A, A), (B, B)}` or in `{(A, B), (B, A)}`. In the second
case, player 1's value `V` against player 2's machine is at least `2` at every state (play `B`)
and at most `2` at every state (all states are used, Lemma 168.1, and on the path player 1 gets
at most `2`); but in the first period `(A, B)` gives her less than `2` and `(B, A)` leaves her the
deviation `A`, worth `3` now and at least `2` later. -/
theorem exercise_174_1_a {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1)
    {G : StrategicGame (Fin 2) (FinMachine PDA)} (hG : IsMachineGame δ u174 G)
    {P : MProfile PDA} (hP : G.IsNashEquilibrium P) :
    ∀ t, mPath (machinesOf P) t ∈ ({prof2 0 0, prof2 1 1} : Set (Profile PDA)) := by
  rcases claim_9_3_k_pd hδ h1 hG hP with h | h
  · exact h
  exfalso
  set M := machinesOf P 1 with hM
  set q := fun t => mState (machinesOf P) t 1 with hq
  obtain ⟨V, hV⟩ := exists_bellman_fixedPoint (u := u174) (M := M) hδ.le h1
  obtain ⟨-, hbr⟩ := lemma_168_2_br hδ.le h1 hG hP 1 hV
  have hobj : ∀ r x, brObj δ u174 M V r x =
      (1 - δ) * u174 0 (prof2 x (M.out r)) + δ * V (M.trans r x) := fun r x => by
    simp only [brObj, brReward, opp_one, mkProf_one_eq]
  have hge : ∀ r x, (1 - δ) * u174 0 (prof2 x (M.out r)) + δ * V (M.trans r x) ≤ V r :=
    fun r x => by
      have := brSlack_nonneg hV r x
      simp only [brSlack, hobj] at this
      linarith
  have hon : ∀ t, (1 - δ) * u174 0 (mPath (machinesOf P) t) + δ * V (q (t + 1)) = V (q t) :=
    fun t => by
      have := (mem_brActions_iff hV _ _).1 (hbr hδ t)
      simp only [brSlack, hobj] at this
      have e1 : prof2 (mPath (machinesOf P) t (opp 1)) (M.out (q t)) =
          mPath (machinesOf P) t := by
        rw [show M.out (q t) = mPath (machinesOf P) t 1 from ((def_9_2_b _).2.1 t 1).symm]
        exact (eq_prof2 _).symm
      rw [e1] at this
      rw [show q (t + 1) = M.trans (q t) (mPath (machinesOf P) t (opp 1)) from
        (def_9_2_b _).2.2.1 t 1]
      linarith
  have hp2 : ∀ t, u174 0 (mPath (machinesOf P) t) ≤ 2 := fun t => by
    rcases h t with e | e <;> rw [e] <;> norm_num [u174]
  obtain ⟨qm, -, hqm⟩ := Finset.exists_min_image Finset.univ V ⟨M.init, Finset.mem_univ _⟩
  obtain ⟨qM, -, hqM⟩ := Finset.exists_max_image Finset.univ V ⟨M.init, Finset.mem_univ _⟩
  have hm2 : 2 ≤ V qm := by
    have := hge qm 1
    have hu : u174 0 (prof2 1 (M.out qm)) = 2 := by
      generalize M.out qm = y
      fin_cases y <;> norm_num [u174]
    rw [hu] at this
    nlinarith [hqm (M.trans qm 1) (Finset.mem_univ _)]
  have hM2 : V qM ≤ 2 := by
    obtain ⟨t, ht⟩ := lemma_168_1 hG hP 1 qM
    have := hon t
    have e : q t = qM := ht
    rw [e] at this
    nlinarith [hqM (q (t + 1)) (Finset.mem_univ _), hp2 t]
  have hlo : ∀ r, 2 ≤ V r := fun r => hm2.trans (hqm r (Finset.mem_univ r))
  have hhi : ∀ r, V r ≤ 2 := fun r => (hqM r (Finset.mem_univ r)).trans hM2
  rcases h 0 with e | e
  · have := hon 0
    rw [e] at this
    norm_num [u174] at this
    nlinarith [hhi (q 1), hlo (q 0)]
  · have := hge (q 0) 0
    have eo : M.out (q 0) = 0 := by
      have := (def_9_2_b (machinesOf P)).2.1 0 1
      rw [e] at this
      exact this.symm
    rw [eo] at this
    norm_num [u174] at this
    nlinarith [hhi (q 0), hlo (M.trans (q 0) 0)]

/-! ## Exercise 174.1 (b): the cases of constant cycles -/

/-- The opponent's period payoff against a machine in the game of Figure 174.2. -/
theorem brReward_174 {i : Fin 2} {Q : Type*} (M : MMachine PDA i Q) (q : Q) (x : Fin 2) :
    brReward u174 M q x =
      if i = 0 then u174 1 (prof2 (M.out q) x) else u174 0 (prof2 x (M.out q)) := by
  unfold brReward
  fin_cases i
  · simp only [Fin.zero_eta, opp_zero, mkProf_zero_eq, ↓reduceIte]
  · simp only [Fin.mk_one, opp_one, mkProf_one_eq, one_ne_zero, ↓reduceIte]

/-- The run of the Figure 167.1 pair (any payoffs): both machines are in state `pmState t`. -/
theorem pm_run : mState pmPair = fun t _ => pmState t :=
  (def_9_2_b_unique pmPair (fun t _ => pmState t)
    (fun t => prof2 (pmM.out (pmState t)) (pmM.out (pmState t))) (fun _ => rfl)
    (fun t i => prof2_const _ i) (fun t i => by
      change pmState (t + 1) = pmM.trans (pmState t) _
      rw [prof2_const, pmState_succ])).1.symm

/-- The values of the states of `pmM` for the opponent of player `i`'s machine in the game of
Figure 174.2: player 2 gets `0` during the punishment, player 1 gets `2`. -/
def exV (δ : ℝ) (i : Fin 2) : Fin 4 → ℝ :=
  if i = 0 then ![δ ^ 3, δ ^ 2, δ, 1] else ![2 + δ ^ 3, 2 + δ ^ 2, 2 + δ, 3]

theorem ex_slack_out (δ : ℝ) (i : Fin 2) (q : Fin 4) :
    brSlack δ u174 (i := i) pmM (exV δ i) q (pmM.out q) = 0 := by
  simp only [brSlack, brObj, brReward_174]
  fin_cases i <;> fin_cases q <;> simp [exV, pmM, u174] <;> ring

theorem ex_slack_pos {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1) (hs : 2 < δ + δ ^ 2 + δ ^ 3) (i : Fin 2)
    (q : Fin 4) (x : Fin 2) (hx : x ≠ pmM.out q) :
    0 < brSlack δ u174 (i := i) pmM (exV δ i) q x := by
  have k1 : 0 < 1 - δ := by linarith
  have k2 : δ ^ 4 < δ ^ 3 := pow_lt_pow_right_of_lt_one₀ hδ h1 (by norm_num)
  have k3 : δ ^ 4 < δ ^ 2 := pow_lt_pow_right_of_lt_one₀ hδ h1 (by norm_num)
  have k4 : δ ^ 4 < δ := by simpa using pow_lt_pow_right_of_lt_one₀ hδ h1 (by norm_num : 1 < 4)
  have k5 : δ ^ 4 < 1 := pow_lt_one₀ hδ.le h1 (by norm_num)
  simp only [brSlack, brObj, brReward_174]
  fin_cases i <;> fin_cases q <;> fin_cases x
  all_goals first | exact (hx (by decide)).elim | skip
  all_goals simp [exV, pmM, u174]
  all_goals nlinarith [mul_pos k1 (by linarith : (0 : ℝ) < δ + δ ^ 2 + δ ^ 3 - 2)]

theorem ex_slack_nonneg {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1) (hs : 2 < δ + δ ^ 2 + δ ^ 3)
    (i : Fin 2) (q : Fin 4) (x : Fin 2) : 0 ≤ brSlack δ u174 (i := i) pmM (exV δ i) q x := by
  by_cases hx : x = pmM.out q
  · rw [hx, ex_slack_out]
  · exact (ex_slack_pos hδ h1 hs i q x hx).le

/-- In the game of Figure 174.2, if `δ + δ² + δ³ > 2` the machines of Figure 167.1 (`(B, B)` for
three periods, then `(A, A)` for ever) form a Nash equilibrium of the lexicographic machine
game. -/
theorem pmP_isNE_174 {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1) (hs : 2 < δ + δ ^ 2 + δ ^ 3) :
    (lexGame δ u174).IsNashEquilibrium pmP := by
  refine lex_nash_of_values hδ h1 pmP (exV δ) (fun _ => pmM.out)
    (fun i q x => ex_slack_nonneg hδ h1 hs i q x) (fun i q => ex_slack_out δ i q) ?_ ?_
  · intro i t
    change pmM.out (mState pmPair t i) = mPath pmPair t (opp i)
    rw [pm_run, mPath_pmPair, prof2_const]
  · intro i
    refine Or.inr ⟨fun q x hx => ex_slack_pos hδ h1 hs i q x hx, ?_⟩
    change ∀ a b, a < b → b < 4 → ∃ k, (∀ k', k' < k →
      mPath pmPair (a + k') i = mPath pmPair (b + k') i) ∧
      mPath pmPair (a + k) (opp i) ≠ mPath pmPair (b + k) (opp i)
    simp only [example_166_2_i.1]
    intro a b hab hb
    refine ⟨3 - b, ?_⟩
    interval_cases b <;> interval_cases a <;> fin_cases i <;> decide +revert

/-- In the game of Figure 174.2, the pair of one-state machines that always play `B` is a Nash
equilibrium of the lexicographic machine game (every `δ ∈ (0, 1)`). -/
theorem strAllD_isNE_174 {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1) :
    (lexGame δ u174).IsNashEquilibrium strAllD := by
  refine lex_nash_of_values hδ h1 strAllD (fun i _ => if i = 0 then 0 else 2) (fun _ _ => 1)
    ?_ ?_ ?_ fun i => Or.inl le_rfl
  · intro i q x
    simp only [brSlack, brObj, brReward_174]
    change 0 ≤ _ - ((1 - δ) * (if i = 0 then u174 1 (prof2 1 x) else u174 0 (prof2 x 1)) + _)
    fin_cases i <;> fin_cases x <;> simp [u174] <;> nlinarith
  · intro i q
    simp only [brSlack, brObj, brReward_174]
    change _ - ((1 - δ) * (if i = 0 then u174 1 (prof2 1 1) else u174 0 (prof2 1 1)) + _) = 0
    fin_cases i
    · simp [u174]
    · simp [u174]
      ring
  · intro i t
    exact ((def_9_2_b (machinesOf strAllD)).2.1 t (opp i)).symm

/-- **Exercise 174.1** (O&R, pp. 174-175), part (b), the cases proved: with lexicographic
preferences, every nonempty finite sequence of outcomes that is constant, all `(A, A)` or all
`(B, B)`, is the cycling phase of the path of a Nash equilibrium of the machine game for δ large
enough (`(A, A)`: the machines of Figure 167.1, `δ ∈ (9/10, 1)`; `(B, B)`: always `B`, every
`δ ∈ (0, 1)`). The general statement is `exercise_174_1_b`. -/
theorem exercise_174_1_b_special (σ : List (Profile PDA)) (hσ : σ ≠ [])
    (hc : (∀ a ∈ σ, a = prof2 0 0) ∨ ∀ a ∈ σ, a = prof2 1 1) :
    ∃ δ₀ : ℝ, δ₀ < 1 ∧ ∀ δ : ℝ, δ₀ < δ → δ < 1 → ∃ P : MProfile PDA,
      (lexGame δ u174).IsNashEquilibrium P ∧
        ∃ t₀, ∀ k, mPath (machinesOf P) (t₀ + k) = σ.getD (k % σ.length) (prof2 0 0) := by
  have hmem : ∀ k, σ.getD (k % σ.length) (prof2 0 0) ∈ σ := fun k => by
    have hl : k % σ.length < σ.length := Nat.mod_lt _ (List.length_pos_of_ne_nil hσ)
    rw [List.getD_eq_getElem _ _ hl]
    exact List.getElem_mem hl
  rcases hc with hc | hc
  · refine ⟨9 / 10, by norm_num, fun δ hδ h1 => ⟨pmP, pmP_isNE_174 (by linarith) h1 ?_, 3,
      fun k => ?_⟩⟩
    · have e : 0 < δ - 9 / 10 := by linarith
      nlinarith [mul_pos e e, mul_pos (mul_pos e e) e]
    · change mPath pmPair (3 + k) = _
      rw [hc _ (hmem k), example_166_2_i.1]
      simp only [show ¬ 3 + k < 3 by omega, ↓reduceIte]
  · refine ⟨0, by norm_num, fun δ hδ h1 => ⟨strAllD, strAllD_isNE_174 hδ h1, 0, fun k => ?_⟩⟩
    rw [hc _ (hmem k)]
    funext l
    rw [(def_9_2_b _).2.1]
    fin_cases l <;> rfl

/-- **Exercise 174.1** (O&R, pp. 174-175), part (b): with lexicographic preferences, every
nonempty finite sequence of outcomes from `{(A, A), (B, B)}` is the cycling phase of the path of a
Nash equilibrium of the machine game of Figure 174.2 for δ large enough. Construction: if the
sequence contains `(A, A)`, both players use the symmetric cycle machine with `5p` introductory
states playing `B`, followed by the sequence rotated to end in `(A, A)` and cut to its least
period `p`, returning to the first state after any unexpected action (`cyc_isNE_sym`,
`δ₀ = 1 − 1/(5p)`); otherwise both always play `B` (`exercise_174_1_b_special`). -/
theorem exercise_174_1_b (σ : List (Profile PDA)) (hσ : σ ≠ [])
    (hc : ∀ x ∈ σ, x = prof2 0 0 ∨ x = prof2 1 1) :
    ∃ δ₀ : ℝ, δ₀ < 1 ∧ ∀ δ : ℝ, δ₀ < δ → δ < 1 → ∃ P : MProfile PDA,
      (lexGame δ u174).IsNashEquilibrium P ∧
        ∃ t₀, ∀ k, mPath (machinesOf P) (t₀ + k) = σ.getD (k % σ.length) (prof2 0 0) := by
  have hL : 0 < σ.length := List.length_pos_of_ne_nil hσ
  have hmem : ∀ k, σ.getD (k % σ.length) (prof2 0 0) ∈ σ := fun k => by
    have hl : k % σ.length < σ.length := Nat.mod_lt _ hL
    rw [List.getD_eq_getElem _ _ hl]
    exact List.getElem_mem hl
  by_cases hA : ∃ x ∈ σ, x = prof2 0 0
  swap
  · refine exercise_174_1_b_special σ hσ (Or.inr fun x hx => ?_)
    rcases hc x hx with h | h
    · exact absurd ⟨x, hx, h⟩ hA
    · exact h
  obtain ⟨a, ha⟩ : ∃ a : ℕ → Fin 2, ∀ k, σ.getD (k % σ.length) (prof2 0 0) = prof2 (a k) (a k) :=
    ⟨fun k => σ.getD (k % σ.length) (prof2 0 0) 0, fun k => by
      rcases hc _ (hmem k) with h | h <;> simp only [h, prof2_zero]⟩
  have haL : ∀ n, a (n + σ.length) = a n := fun n => by
    have := ha (n + σ.length)
    rw [Nat.add_mod_right, ha n] at this
    exact (congrFun this 0).symm
  obtain ⟨j, hj⟩ : ∃ j, a j = 0 := by
    obtain ⟨x, hx, rfl⟩ := hA
    obtain ⟨j, hjl, hjx⟩ := List.mem_iff_getElem.1 hx
    refine ⟨j, ?_⟩
    have := ha j
    rw [Nat.mod_eq_of_lt hjl, List.getD_eq_getElem _ _ hjl, hjx] at this
    exact (congrFun this 0).symm
  have hex : ∃ p, 0 < p ∧ ∀ n, a (n + p) = a n := ⟨σ.length, hL, haL⟩
  obtain ⟨p, ⟨hp, hpp⟩, hpmin⟩ : ∃ p, (0 < p ∧ ∀ n, a (n + p) = a n) ∧
      ∀ m, m < p → ¬ (0 < m ∧ ∀ n, a (n + m) = a n) := by
    classical
    exact ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hpm : ∀ m n, a (n + p * m) = a n := by
    intro m
    induction m with
    | zero => intro n; simp
    | succ m ih => intro n; rw [mul_add, mul_one, ← add_assoc, hpp, ih]
  have hmod : ∀ n, a (n % p) = a n := fun n => by
    conv_rhs => rw [← Nat.mod_add_div n p]
    rw [hpm]
  set j0 := j % p with hj0
  have hj0p : j0 < p := Nat.mod_lt _ hp
  have haj0 : a j0 = 0 := by rw [hj0, hmod, hj]
  -- the outputs: `B` in the `5p` introductory states, then the cycle `a (j0 + 1), …`
  set K := 5 * p with hK
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  refine ⟨1 - 1 / (5 * (p : ℝ)), by
    have : (0 : ℝ) < 1 / (5 * (p : ℝ)) := by positivity
    linarith, fun δ hδ h1 => ?_⟩
  set o : ℕ → Fin 2 := fun n => if n < K then 1 else a (j0 + 1 + (n - K)) with ho
  have hoK : ∀ m, o (cycSt K p (K + m)) = a (j0 + 1 + m) := fun m => by
    rw [cycSt_K_add]
    simp only [ho, show ¬ K + m % p < K by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [← hmod (j0 + 1 + m % p), ← hmod (j0 + 1 + m), Nat.add_mod_mod]
  have hoI : ∀ t, t < K → o t = 1 := fun t ht => by simp [ho, ht]
  have hoL : o (K + p - 1) = 0 := by
    simp only [ho, show ¬ K + p - 1 < K by omega, ↓reduceIte]
    rw [show j0 + 1 + (K + p - 1 - K) = j0 + p by omega, hpp, haj0]
  refine ⟨cycP K p hp o o (cycZero K p hp) (cycZero K p hp), cyc_isNE_sym (u := u174) hp hK o
    (fun i x y => if i = 0 then u174 1 (prof2 y x) else u174 0 (prof2 x y))
    (fun i q x => by rw [brReward_174, cycPair_sym]; rfl) (fun i => if i = 0 then 0 else 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hδ h1, K + (p - 1 - j0), fun k => ?_⟩
  · intro i t ht
    rw [hoI t ht]
    fin_cases i <;> simp [u174]
  · intro i t _ _
    generalize o t = y
    fin_cases i <;> fin_cases y <;> norm_num [u174]
  · intro i
    refine ⟨K + p - 1, by omega, by omega, ?_⟩
    rw [hoL]
    fin_cases i <;> norm_num [u174]
  · intro i t x ht hx
    rw [hoI t ht] at hx ⊢
    obtain rfl : x = 0 := by fin_cases x <;> simp_all
    fin_cases i <;> simp [u174]
  · intro i t x _ _ _
    generalize o t = y
    fin_cases i <;> fin_cases x <;> fin_cases y <;> simp [u174] <;> norm_num
  · intro d hd0 hd
    obtain ⟨n, hn⟩ : ∃ n, a (n + d) ≠ a n := by
      by_contra h
      exact hpmin d hd ⟨hd0, fun n => by
        by_contra h'
        exact h ⟨n, h'⟩⟩
    refine ⟨K + (n + (p - 1) * (j0 + 1)), by omega, ?_⟩
    rw [add_assoc, hoK, hoK]
    have e : ∀ c, j0 + 1 + (n + (p - 1) * (j0 + 1) + c) = n + c + p * (j0 + 1) := fun c => by
      obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    have e0 := e 0
    simp only [Nat.add_zero] at e0
    rw [e d, e0, hpm, hpm]
    exact hn
  · rw [hoI _ (by omega), hoL]
    decide
  · change mPath (cycPair K p hp o o _ _) _ = _
    rw [(cyc_run hp o o _ _ _).1, add_assoc, hoK, ha k,
      show j0 + 1 + (p - 1 - j0 + k) = k + p by omega, hpp]

/-! ## Exercise 174.1 (c): the extensive constituent game -/

/-- The terminal histories of the extensive game of Exercise 174.1 (c): `none` is `B` (player 1
chooses `B` and the game ends); `some x` is `(A, x)` (player 1 chooses `A`, then player 2
chooses `x`). -/
abbrev Term174 := Option (Fin 2)

/-- The terminal history reached when player 1 takes `a 0` and player 2's plan is `a 1`. -/
def termOf (a : Profile PDA) : Term174 := if a 0 = 0 then some (a 1) else none

/-- The payoffs at the terminal histories: `B ↦ (2, 0)`, `(A, A) ↦ (3, 1)`, `(A, B) ↦ (1, 3)`. -/
def uExt (k : Fin 2) (h : Term174) : ℝ :=
  h.elim (if k = 0 then 2 else 0) fun x => u174 k (prof2 0 x)

/-- **Exercise 174.1** (O&R, p. 175), part (c), first sentence: the game of Figure 174.2 is the
strategic form of the extensive game with perfect information in which player 1 chooses `A` or
`B`, the game ends after `B` with payoffs `(2, 0)`, and after `A` player 2 chooses `A` (payoffs
`(3, 1)`) or `B` (payoffs `(1, 3)`). -/
theorem exercise_174_1_c_strategicForm (k : Fin 2) (a : Profile PDA) :
    u174 k a = uExt k (termOf a) := by
  rw [eq_prof2 a]
  generalize a 0 = x
  generalize a 1 = y
  fin_cases k <;> fin_cases x <;> fin_cases y <;> simp [u174, uExt, termOf]

/-- A machine of either player in the repeated extensive game: its transitions read the terminal
history of each round (O&R: the players learn "at the end of each round the terminal history
that occurs"); its output is the player's action (for player 2, his plan in case player 1
chooses `A`). -/
abbrev EMachine (Q : Type*) := Machine Q Term174 (Fin 2)

/-- The finite machines of the repeated extensive game (`⟨n, M⟩`, `M` with states `Fin n`). -/
abbrev EFinMachine := Σ n : ℕ, EMachine (Fin n)

/-- Profiles of finite machines of the repeated extensive game. -/
abbrev EProfile := Fin 2 → EFinMachine

/-- A machine reading terminal histories as a machine of the strategic constituent game that
reads the opponent's action (the terminal history is a function of both actions, and the
player's own action is the output of the current state). -/
def toMM (i : Fin 2) {Q : Type*} (M : EMachine Q) : MMachine PDA i Q :=
  ⟨M.init, M.out, fun q x => M.trans q (termOf (mkProf i (M.out q) x))⟩

/-- The profile of strategic-game machines of a profile of extensive-game machines. -/
def toMP (E : EProfile) : MProfile PDA := fun i => ⟨(E i).1, toMM i (E i).2⟩

/-- Player `i`'s payoff `Uᵢ` in the repeated extensive game. -/
noncomputable def eU (δ : ℝ) (E : EProfile) (i : Fin 2) : ℝ := mgU δ u174 (toMP E) i

/-- The operation of a pair of extensive-game machines: states `qᵢᵗ`, actions `fᵢ(qᵢᵗ)`, and
`qᵢᵗ⁺¹ = τᵢ(qᵢᵗ, zᵗ)` with `zᵗ` the terminal history of round `t`; `Uᵢ` is the discounted sum of
the payoffs of the terminal histories. -/
theorem ext_run (δ : ℝ) (E : EProfile) (t : ℕ) (i : Fin 2) :
    mState (machinesOf (toMP E)) 0 i = (E i).2.init ∧
    mPath (machinesOf (toMP E)) t i = (E i).2.out (mState (machinesOf (toMP E)) t i) ∧
    mState (machinesOf (toMP E)) (t + 1) i = (E i).2.trans (mState (machinesOf (toMP E)) t i)
      (termOf (mPath (machinesOf (toMP E)) t)) ∧
    eU δ E i = discPayoff δ (fun t => uExt i (termOf (mPath (machinesOf (toMP E)) t))) := by
  refine ⟨(def_9_2_b _).1 i, (def_9_2_b _).2.1 t i, ?_, ?_⟩
  · rw [(def_9_2_b _).2.2.1 t i]
    change (E i).2.trans _ (termOf (mkProf i ((E i).2.out (mState (machinesOf (toMP E)) t i))
      (mPath (machinesOf (toMP E)) t (opp i)))) = _
    rw [show (E i).2.out (mState (machinesOf (toMP E)) t i) = mPath (machinesOf (toMP E)) t i
      from ((def_9_2_b (machinesOf (toMP E))).2.1 t i).symm, mkProf_eq]
  · simp only [eU, mgU, payoffU, exercise_174_1_c_strategicForm]

/-- Nash equilibrium of the machine game of the repeated extensive game with lexicographic
preferences (the standing assumption of §9.4): no machine gives a higher `Uᵢ`, and every machine
giving the same `Uᵢ` has at least as many states. -/
def IsExtLexNE (δ : ℝ) (E : EProfile) : Prop :=
  ∀ i (N : EFinMachine), eU δ (Function.update E i N) i ≤ eU δ E i ∧
    (eU δ (Function.update E i N) i = eU δ E i → (E i).1 ≤ N.1)

theorem toMP_update (E : EProfile) (i : Fin 2) (N : EFinMachine) :
    toMP (Function.update E i N) = Function.update (toMP E) i ⟨N.1, toMM i N.2⟩ := by
  funext k
  by_cases h : k = i
  · subst h
    simp only [toMP, Function.update_self]
    rw [Function.update_self]
  · simp only [toMP, Function.update_of_ne h]
    rw [Function.update_of_ne h]

/-- A Nash equilibrium of the lexicographic machine game of the strategic form, whose machines
read terminal histories, is a Nash equilibrium of the machine game of the extensive game (which
has fewer machines). -/
theorem isExtLexNE_of_lex {δ : ℝ} {E : EProfile}
    (h : (lexGame δ u174).IsNashEquilibrium (toMP E)) : IsExtLexNE δ E := by
  intro i N
  have := (lexGame_isNE_iff δ u174 (toMP E)).1 h i ⟨N.1, toMM i N.2⟩
  simp only [eU, toMP_update]
  exact this

/-- The one-state machine that always takes `c`. -/
def extK (c : Fin 2) : EMachine (Fin 1) := ⟨0, fun _ => c, fun _ _ => 0⟩

/-- Both players' one-state machines always take `B`. -/
def extAllB : EProfile := fun _ => ⟨1, extK 1⟩

theorem toMP_extAllB : toMP extAllB = strAllD := rfl

/-- A machine of player 2 of the strategic game as a machine reading terminal histories (after
`B` it moves as after player 1's `B`, after `(A, x)` as after player 1's `A`). -/
def fromMM1 {Q : Type*} (N : MMachine PDA 1 Q) : EMachine Q :=
  ⟨N.init, N.out, fun r h => h.elim (N.trans r 1) fun _ => N.trans r 0⟩

theorem toMM_fromMM1 {Q : Type*} (N : MMachine PDA 1 Q) : toMM 1 (fromMM1 N) = N := by
  obtain ⟨init, out, trans⟩ := N
  simp only [toMM, fromMM1, mkProf_one_eq, Machine.mk.injEq, true_and]
  funext r x
  fin_cases x <;> rfl

/-- A machine with one state, as a finite machine, is `extK` of its action. -/
theorem ext_eq_K (N : EFinMachine) (h : N.1 = 1) {c : Fin 2} (hc : N.2.out N.2.init = c) :
    N = ⟨1, extK c⟩ := by
  obtain ⟨n, init, out, trans⟩ := N
  simp only at h hc
  subst h
  have hi : init = 0 := Subsingleton.elim _ _
  subst hi
  simp only [extK, Sigma.mk.injEq, heq_eq_eq, Machine.mk.injEq, true_and]
  refine ⟨funext fun q => ?_, funext fun q => funext fun _ => Subsingleton.elim _ _⟩
  rw [Subsingleton.elim q 0]
  exact hc

/-- In an equilibrium of the extensive machine game, player 2's machine has at most as many states
as player 1's: otherwise player 2 has a best response with `c(M₁)` states (it reads terminal
histories, since any machine of player 2 does; `claim_9_3_d`). -/
theorem ext_c_le {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) {E : EProfile} (hE : IsExtLexNE δ E) :
    (E 1).1 ≤ (E 0).1 := by
  obtain ⟨N, hN, hbr⟩ := exists_brFinMachine h0 h1 u174 (toMP E) 0
  revert N
  rw [opp_zero]
  intro N hN hbr
  by_contra hlt
  have hdev := hE 1 ⟨N.1, fromMM1 N.2⟩
  have e : (⟨N.1, toMM 1 (fromMM1 N.2)⟩ : FinMachine PDA 1) = N := by rw [toMM_fromMM1]
  simp only [eU, toMP_update, e] at hdev
  have hge := hbr (mStrategies (machinesOf (toMP E)) 1)
  rw [Function.update_eq_self, ← mgU_eq_discValue] at hge
  have := hdev.2 (le_antisymm hdev.1 hge)
  change N.1 = (E 0).1 at hN
  omega

/-- Player 1's value against player 2's machine in an equilibrium of the extensive machine game:
`U₁ = V(q₂⁰)`, and player 1's action in every period is in `A₁(q₂ᵗ)` (O&R's sets of best
actions). Player 1's best-response machine `brMachine` does not monitor player 2, so it is a
machine of the extensive game. -/
theorem ext_value {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1) {E : EProfile} (hE : IsExtLexNE δ E)
    {V : Fin (E 1).1 → ℝ} (hV : bellmanOp δ u174 (machinesOf (toMP E) 1) V = V) :
    eU δ E 0 = V (E 1).2.init ∧ ∀ t, mPath (machinesOf (toMP E)) t 0 ∈
      brActions δ u174 (machinesOf (toMP E) 1) V (mState (machinesOf (toMP E)) t 1) := by
  set P := toMP E with hP
  set M2 := machinesOf P 1 with hM2
  set s := mStrategies (machinesOf P) with hsdef
  have hs : ∀ h, s 1 h = M2.act (h.map fun a => a (opp 1)) := mStrategies_apply _ 1
  have hu : ∀ a, |u174 (opp 1) a| ≤ 3 := fun a => u174_abs_le _ a
  obtain ⟨σ0, hσ0⟩ := exists_brPolicy (δ := δ) (u := u174) (M := M2) V
  have hbrv := br_payoff_brMachine hδ.le h1 hu hV hσ0 s hs
  set B : EMachine (Fin (E 1).1) := ⟨M2.init, σ0, fun r _ => M2.trans r (σ0 r)⟩ with hB
  have hdev := (hE 0 ⟨(E 1).1, B⟩).1
  simp only [eU, toMP_update, mgU_update] at hdev
  have hlow : V M2.init ≤ eU δ E 0 := by
    rw [← hbrv]
    exact hdev
  have hup : eU δ E 0 ≤ V M2.init := by
    have := br_payoff_le_value hδ.le h1 hu hV s hs
    rw [eU, mgU_eq_discValue]
    exact this
  have heq : eU δ E 0 = V M2.init := le_antisymm hup hlow
  refine ⟨heq, fun t => ?_⟩
  have hc := br_conserving hδ h1 hu hV s hs (by
    have := heq.symm.le
    rw [eU, mgU_eq_discValue] at this
    exact this) t
  have hst : brState M2 s t = mState (machinesOf P) t 1 := by
    rw [(mState_eq_state (machinesOf P) t 1).1, mPath_eq_outcome]
    rfl
  rw [hst, ← mPath_eq_outcome] at hc
  exact hc

/-- Player 1's merged machine (the device of the proof of Lemma 170.1): it carries out the policy
`σ` against player 2's machine `M₂` with the states of `M₂` other than `qs`; the states `qt` and
`qs` (where `σ` plays `A`, so that player 1 sees player 2's action) are merged into `qt`, and the
terminal history `(A, f₂(qs))` tells them apart. It reads terminal histories, so it is a machine
of the extensive game. -/
def extMergeM {n : ℕ} (M2 : MMachine PDA 1 (Fin n)) (σ : Fin n → Fin 2) (qt qs : Fin n)
    (hts : qt ≠ qs) : EMachine {q : Fin n // q ≠ qs} :=
  ⟨strMerge qt qs hts M2.init, fun q => σ q, fun q h =>
    strMerge qt qs hts (M2.trans (if (q : Fin n) = qt ∧ h = some (M2.out qs) then qs else q)
      (σ q))⟩

/-- In an equilibrium of the extensive machine game, player 2 takes the same action in all periods
in which player 1 takes `A`. Otherwise player 1 merges the two corresponding states of player 2's
machine (she monitors player 2 there, since she plays `A`), and gets her best payoff with fewer
states than player 2's machine, hence fewer than her own (`ext_c_le`). -/
theorem ext_merge {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1) {E : EProfile} (hE : IsExtLexNE δ E)
    (t s : ℕ) (ht : mPath (machinesOf (toMP E)) t 0 = 0)
    (hs : mPath (machinesOf (toMP E)) s 0 = 0) :
    mPath (machinesOf (toMP E)) t 1 = mPath (machinesOf (toMP E)) s 1 := by
  by_contra hne
  set P := toMP E with hP
  set M2 := machinesOf P 1 with hM2
  set qt := mState (machinesOf P) t 1 with hqt
  set qs := mState (machinesOf P) s 1 with hqs
  have hout : ∀ t, mPath (machinesOf P) t 1 = M2.out (mState (machinesOf P) t 1) :=
    fun t => (def_9_2_b _).2.1 t 1
  have hoo : M2.out qt ≠ M2.out qs := by rw [← hout, ← hout]; exact hne
  have hts : qt ≠ qs := fun e => hoo (by rw [e])
  obtain ⟨V, hV⟩ := exists_bellman_fixedPoint (u := u174) (M := M2) hδ.le h1
  obtain ⟨hU, hbr⟩ := ext_value hδ h1 hE hV
  obtain ⟨σ0, hσ0⟩ := exists_brPolicy (δ := δ) (u := u174) (M := M2) V
  set σ : Fin (P 1).1 → Fin 2 := fun q => if q = qt ∨ q = qs then 0 else σ0 q with hσdef
  have hσ : ∀ q, σ q ∈ brActions δ u174 M2 V q := by
    intro q
    simp only [hσdef]
    split_ifs with hq
    · rcases hq with rfl | rfl
      · have := hbr t
        rw [ht] at this
        exact this
      · have := hbr s
        rw [hs] at this
        exact this
    · exact hσ0 q
  have hσt : σ qt = 0 := by simp [hσdef]
  have hσs : σ qs = 0 := by simp [hσdef]
  have hσm : ∀ q, σ (strMerge qt qs hts q) = σ q := by
    intro q
    rw [strMerge_val]
    split_ifs with hq
    · rw [hq, hσt, hσs]
    · rfl
  set NM := extMergeM M2 σ qt qs hts with hNM
  set N := toMM 0 NM with hN
  set s0 := mStrategies (machinesOf P) with hs0
  set s' := Function.update s0 (opp 1) (fun h => N.act (h.map fun a => a (opp (opp 1))))
    with hs'
  have hsM : ∀ h, s' 1 h = M2.act (h.map fun a => a (opp 1)) :=
    update_opp_follows s0 (mStrategies_apply _ 1) _
  have hsN : ∀ h, s' (opp 1) h = N.act (h.map fun a => a (opp (opp 1))) := fun h => by
    simp only [hs', Function.update_self]
  have key : ∀ t, N.state ((seqPrefix (outcome s') t).map fun a => a (opp (opp 1))) =
      strMerge qt qs hts (brState M2 s' t) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have hN1 := outcome_machine (i := opp 1) (r := opp (opp 1)) N s' hsN t
      have hM1 := outcome_machine M2 s' hsM t
      have e1 : brState M2 s' (t + 1) = M2.trans (brState M2 s' t) (outcome s' t (opp 1)) :=
        hM1.2
      have hy : outcome s' t (opp (opp 1)) = M2.out (brState M2 s' t) := hM1.1
      rw [hN1.2, ih, e1, hN1.1, ih, hy]
      generalize brState M2 s' t = r
      change strMerge qt qs hts (M2.trans (if ((strMerge qt qs hts r : Fin _) = qt ∧
          termOf (mkProf 0 (σ (strMerge qt qs hts r)) (M2.out r)) = some (M2.out qs)) then qs
          else (strMerge qt qs hts r : Fin _)) (σ (strMerge qt qs hts r))) =
        strMerge qt qs hts (M2.trans r (σ (strMerge qt qs hts r)))
      rw [hσm, mkProf_zero_eq]
      congr 2
      by_cases hr : r = qs
      · subst hr
        simp [strMerge_val, hσs, termOf]
      · by_cases hrt : r = qt
        · subst hrt
          simp [strMerge_val, hσt, termOf, hoo, hr]
        · simp [strMerge_val, hr, hrt]
  have hact : ∀ t, outcome s' t (opp 1) = σ (brState M2 s' t) := by
    intro t
    rw [(outcome_machine (i := opp 1) (r := opp (opp 1)) N s' hsN t).1, key]
    exact hσm _
  have hval : discValue δ u174 s' (opp 1) = V M2.init :=
    br_payoff_eq hδ.le h1 (fun a => u174_abs_le _ a) hV s' hsM fun t => by
      rw [hact]
      exact hσ _
  set e := Finite.equivFin {q : Fin (P 1).1 // q ≠ qs} with he
  have hdv : eU δ (Function.update E 0 ⟨Nat.card {q : Fin (P 1).1 // q ≠ qs}, relabel NM e⟩) 0 =
      V M2.init := by
    simp only [eU, toMP_update, mgU_update]
    have ha : (toMM 0 (relabel NM e)).act = N.act := (relabel_act N e).1
    rw [ha]
    exact hval
  have hle := (hE 0 ⟨Nat.card {q : Fin (P 1).1 // q ≠ qs}, relabel NM e⟩).2 (by rw [hdv, hU]; rfl)
  have hc : Nat.card {q : Fin (P 1).1 // q ≠ qs} < (P 1).1 := by
    have := Finite.card_subtype_lt (p := fun q : Fin (P 1).1 => q ≠ qs) (x := qs) (by simp)
    rwa [Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin] at this
  change Nat.card {q : Fin (P 1).1 // q ≠ qs} < (E 1).1 at hc
  have := ext_c_le hδ.le h1 hE
  change (E 0).1 ≤ Nat.card {q : Fin (P 1).1 // q ≠ qs} at hle
  omega

/-- If player 2 takes `y₀` in every period of the path in which player 1 takes `A`, replacing his
machine by the one-state machine that always takes `y₀` changes no terminal history, and so no
payoff: player 1 cannot tell the difference, since after `B` she does not see his plan. -/
theorem ext_terms (δ : ℝ) (E : EProfile) (y0 : Fin 2)
    (hy : ∀ t, mPath (machinesOf (toMP E)) t 0 = 0 → mPath (machinesOf (toMP E)) t 1 = y0)
    (k : Fin 2) : eU δ (Function.update E 1 ⟨1, extK y0⟩) k = eU δ E k := by
  set P := toMP E with hP
  set M1 := machinesOf P 0 with hM1
  set s0 := mStrategies (machinesOf P) with hs0def
  set s' := Function.update s0 1 (fun h => (toMM 1 (extK y0)).act (h.map fun a => a (opp 1)))
    with hs'
  have hs'0 : ∀ h, s' 0 h = M1.act (h.map fun a => a (opp 0)) := fun h => by
    rw [hs', Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    exact mStrategies_apply _ 0 h
  have hs0 : ∀ h, s0 0 h = M1.act (h.map fun a => a (opp 0)) := mStrategies_apply _ 0
  have hy' : ∀ t, outcome s' t 1 = y0 := fun t => by
    change s' 1 (histFrom s' [] t) = y0
    rw [hs', Function.update_self]
    rfl
  have hpo : outcome s0 = mPath (machinesOf P) := (mPath_eq_outcome _).symm
  have hstep : ∀ σ : RProfile PDA, (∀ h, σ 0 h = M1.act (h.map fun a => a (opp 0))) → ∀ t,
      M1.state ((seqPrefix (outcome σ) (t + 1)).map fun a => a (opp 0)) =
        (E 0).2.trans (M1.state ((seqPrefix (outcome σ) t).map fun a => a (opp 0)))
          (termOf (outcome σ t)) := by
    intro σ hσ t
    have hm := outcome_machine M1 σ hσ t
    rw [hm.2]
    change (E 0).2.trans _ (termOf (mkProf 0 (M1.out (M1.state ((seqPrefix (outcome σ) t).map
      fun a => a (opp 0)))) (outcome σ t (opp 0)))) = _
    rw [← hm.1, mkProf_eq]
  have hterm : ∀ t, M1.state ((seqPrefix (outcome s') t).map fun a => a (opp 0)) =
      M1.state ((seqPrefix (outcome s0) t).map fun a => a (opp 0)) →
      termOf (outcome s' t) = termOf (outcome s0 t) := by
    intro t h
    have a0 : outcome s' t 0 = outcome s0 t 0 := by
      rw [(outcome_machine M1 s' hs'0 t).1, (outcome_machine M1 s0 hs0 t).1, h]
    unfold termOf
    rw [a0]
    split_ifs with hA
    · rw [hy', hpo]
      rw [hpo] at hA
      rw [hy t hA]
    · rfl
  have hall : ∀ t, M1.state ((seqPrefix (outcome s') t).map fun a => a (opp 0)) =
      M1.state ((seqPrefix (outcome s0) t).map fun a => a (opp 0)) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [hstep s' hs'0, hstep s0 hs0, ih, hterm t ih]
  rw [eU, toMP_update, mgU_update, eU, mgU_eq_discValue, discValue_eq_discPayoff,
    discValue_eq_discPayoff]
  congr 1
  funext t
  rw [exercise_174_1_c_strategicForm, exercise_174_1_c_strategicForm, hterm t (hall t)]

/-- If player `j = opp i`'s machine has one state and player `i` switches to the one-state machine
always taking `c`, the outcome is `(c, fⱼ)` in every period, and `Uᵢ` is its payoff. -/
theorem ext_dev_eU {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (E : EProfile) (i c : Fin 2)
    (hsub : Subsingleton (Fin (E (opp i)).1)) :
    eU δ (Function.update E i ⟨1, extK c⟩) i =
      u174 i (mkProf i c ((E (opp i)).2.out (E (opp i)).2.init)) := by
  set s' := Function.update (mStrategies (machinesOf (toMP E))) i
    (fun h => (toMM i (extK c)).act (h.map fun a => a (opp i))) with hs'
  have ho : ∀ t, outcome s' t = mkProf i c ((E (opp i)).2.out (E (opp i)).2.init) := by
    intro t
    refine pd_ext i ?_ ?_
    · rw [mkProf_self]
      change s' i (histFrom s' [] t) = c
      rw [hs', Function.update_self]
      rfl
    · rw [mkProf_opp]
      change s' (opp i) (histFrom s' [] t) = _
      rw [hs', Function.update_of_ne (opp_ne i), mStrategies_apply]
      change (E (opp i)).2.out _ = _
      have : Subsingleton (Fin (toMP E (opp i)).1) := hsub
      rw [Subsingleton.elim ((machinesOf (toMP E) (opp i)).state _) (E (opp i)).2.init]
  rw [eU, toMP_update, mgU_update, discValue_eq_discPayoff]
  simp only [← hs', ho]
  exact discPayoff_const h0 h1 _

/-- If both machines have one state, the outcome is constant. -/
theorem ext_both_eU {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (E : EProfile)
    (hs0 : Subsingleton (Fin (E 0).1)) (hs1 : Subsingleton (Fin (E 1).1)) (k : Fin 2) :
    eU δ E k = u174 k (prof2 ((E 0).2.out (E 0).2.init) ((E 1).2.out (E 1).2.init)) := by
  have hp : ∀ t, mPath (machinesOf (toMP E)) t =
      prof2 ((E 0).2.out (E 0).2.init) ((E 1).2.out (E 1).2.init) := by
    intro t
    have : Subsingleton (Fin (toMP E 0).1) := hs0
    have : Subsingleton (Fin (toMP E 1).1) := hs1
    have e0 : mPath (machinesOf (toMP E)) t 0 = (E 0).2.out (E 0).2.init := by
      rw [(def_9_2_b _).2.1 t 0]
      change (E 0).2.out _ = _
      rw [Subsingleton.elim (mState (machinesOf (toMP E)) t 0) (E 0).2.init]
    have e1 : mPath (machinesOf (toMP E)) t 1 = (E 1).2.out (E 1).2.init := by
      rw [(def_9_2_b _).2.1 t 1]
      change (E 1).2.out _ = _
      rw [Subsingleton.elim (mState (machinesOf (toMP E)) t 1) (E 1).2.init]
    rw [eq_prof2 (mPath (machinesOf (toMP E)) t), e0, e1]
  change discPayoff δ (fun t => u174 k (mPath (machinesOf (toMP E)) t)) = _
  simp only [hp]
  exact discPayoff_const h0 h1 _

/-- A machine of the extensive game has at least one state. -/
theorem ext_pos (N : EFinMachine) : 1 ≤ N.1 := Fin.pos N.2.init

/-- **Uniqueness** in Exercise 174.1 (c): every Nash equilibrium of the machine game of the
repeated extensive game (lexicographic preferences, `0 < δ < 1`) is the pair of one-state machines
that always take `B`. -/
theorem ext_unique {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1) {E : EProfile} (hE : IsExtLexNE δ E) :
    E = extAllB := by
  have h0 := hδ.le
  -- player 2's machine has one state
  have hc1 : (E 1).1 = 1 := by
    obtain ⟨y0, hy⟩ : ∃ y0 : Fin 2, ∀ t, mPath (machinesOf (toMP E)) t 0 = 0 →
        mPath (machinesOf (toMP E)) t 1 = y0 := by
      by_cases hA : ∃ t, mPath (machinesOf (toMP E)) t 0 = 0
      · obtain ⟨t0, ht0⟩ := hA
        exact ⟨_, fun t ht => ext_merge hδ h1 hE t t0 ht ht0⟩
      · exact ⟨1, fun t ht => absurd ⟨t, ht⟩ hA⟩
    have := (hE 1 ⟨1, extK y0⟩).2 (ext_terms δ E y0 hy 1)
    have := ext_pos (E 1)
    simp only at *
    omega
  have hs1 : Subsingleton (Fin (E 1).1) := by rw [hc1]; infer_instance
  set y := (E 1).2.out (E 1).2.init with hy
  have hpath1 : ∀ t, mPath (machinesOf (toMP E)) t 1 = y := fun t => by
    rw [(def_9_2_b _).2.1 t 1]
    change (E 1).2.out _ = _
    have : Subsingleton (Fin (toMP E 1).1) := hs1
    rw [Subsingleton.elim (mState (machinesOf (toMP E)) t 1) (E 1).2.init]
  have hdev0 : ∀ c, eU δ (Function.update E 0 ⟨1, extK c⟩) 0 = u174 0 (prof2 c y) := fun c => by
    rw [ext_dev_eU h0 h1 E 0 c hs1, mkProf_zero_eq]
    rfl
  -- player 1's payoff is at most her payoff against the constant `y` with the best action
  have hup : ∀ b : ℝ, (∀ x, u174 0 (prof2 x y) ≤ b) → eU δ E 0 ≤ b := fun b hb => by
    rw [(ext_run δ E 0 0).2.2.2]
    calc discPayoff δ (fun t => uExt 0 (termOf (mPath (machinesOf (toMP E)) t)))
        ≤ discPayoff δ (fun _ => b) := discPayoff_mono h0 h1
          ⟨3, fun t => by
            change |uExt 0 (termOf _)| ≤ 3
            rw [← exercise_174_1_c_strategicForm]
            exact u174_abs_le _ _⟩
          ⟨|b|, fun _ => le_rfl⟩ fun t => by
            rw [← exercise_174_1_c_strategicForm, eq_prof2 (mPath _ t), hpath1]
            exact hb _
      _ = b := discPayoff_const h0 h1 b
  have hone0 : ∀ c, u174 0 (prof2 c y) = eU δ E 0 → (E 0).1 = 1 := fun c he => by
    have := (hE 0 ⟨1, extK c⟩).2 (by rw [hdev0, he])
    have := ext_pos (E 0)
    simp only at *
    omega
  rcases (by decide : ∀ z : Fin 2, z = 0 ∨ z = 1) y with hy0 | hy1
  · -- player 2 always takes `A`: player 1 takes `A`, then player 2 deviates to `B`
    exfalso
    have hge := (hE 0 ⟨1, extK 0⟩).1
    rw [hdev0, hy0] at hge
    have hle := hup 3 fun x => by rw [hy0]; fin_cases x <;> norm_num [u174]
    have heq : u174 0 (prof2 0 y) = eU δ E 0 := by rw [hy0]; norm_num [u174] at hge ⊢; linarith
    have hc0 := hone0 0 heq
    have hs0 : Subsingleton (Fin (E 0).1) := by rw [hc0]; infer_instance
    have hb := ext_both_eU h0 h1 E hs0 hs1
    have hx : (E 0).2.out (E 0).2.init = 0 := by
      have := hb 0
      rw [← heq, ← hy, hy0] at this
      revert this
      generalize (E 0).2.out (E 0).2.init = x
      fin_cases x <;> norm_num [u174]
    have hd1 := (hE 1 ⟨1, extK 1⟩).1
    have hx' : (E (opp 1)).2.out (E (opp 1)).2.init = 0 := hx
    rw [ext_dev_eU h0 h1 E 1 1 hs0, mkProf_one_eq, hb 1, hx, hx', ← hy, hy0] at hd1
    norm_num [u174] at hd1
  · -- player 2 always takes `B`: player 1 takes `B`
    have hge := (hE 0 ⟨1, extK 1⟩).1
    rw [hdev0, hy1] at hge
    have hle := hup 2 fun x => by rw [hy1]; fin_cases x <;> norm_num [u174]
    have heq : u174 0 (prof2 1 y) = eU δ E 0 := by rw [hy1]; norm_num [u174] at hge ⊢; linarith
    have hc0 := hone0 1 heq
    have hs0 : Subsingleton (Fin (E 0).1) := by rw [hc0]; infer_instance
    have hx : (E 0).2.out (E 0).2.init = 1 := by
      have := ext_both_eU h0 h1 E hs0 hs1 0
      rw [← heq, ← hy, hy1] at this
      revert this
      generalize (E 0).2.out (E 0).2.init = x
      fin_cases x <;> norm_num [u174]
    funext k
    fin_cases k
    · exact ext_eq_K (E 0) hc0 hx
    · exact ext_eq_K (E 1) hc1 (by rw [← hy]; exact hy1)

/-- **Exercise 174.1** (O&R, p. 175), part (c). In the infinitely repeated game whose constituent
game is the extensive game of part (c) (the players learn the terminal history of each round, so
their machines read terminal histories), the machine game (lexicographic preferences, every
`δ ∈ (0, 1)`) has a unique Nash equilibrium: both players use the one-state machine that always
takes `B`; the terminal history is `B` in every period, so the payoff profile is `(2, 0)` in every
period. -/
theorem exercise_174_1_c {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1) :
    IsExtLexNE δ extAllB ∧ (∀ E, IsExtLexNE δ E → E = extAllB) ∧
      ∀ t, termOf (mPath (machinesOf (toMP extAllB)) t) = none ∧
        uExt 0 (termOf (mPath (machinesOf (toMP extAllB)) t)) = 2 ∧
        uExt 1 (termOf (mPath (machinesOf (toMP extAllB)) t)) = 0 := by
  refine ⟨isExtLexNE_of_lex (by rw [toMP_extAllB]; exact strAllD_isNE_174 hδ h1),
    fun E hE => ext_unique hδ h1 hE, fun t => ?_⟩
  have e : termOf (mPath (machinesOf (toMP extAllB)) t) = none := by
    have h0 : mPath (machinesOf (toMP extAllB)) t 0 = 1 := (def_9_2_b _).2.1 t 0
    simp only [termOf, h0, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
  rw [e]
  exact ⟨rfl, by simp [uExt], by simp [uExt]⟩

/-- **Claim** (O&R, §9.4, p. 174), the formal kernel: with an extensive constituent game the Nash
equilibria of the machine game are quite different. For the game of Figure 174.2 and
`δ = 19/20`, the machines of Figure 167.1 form a Nash equilibrium of the machine game of the
strategic form whose path ends in `(A, A)` for ever, while in the machine game of the extensive
game every Nash equilibrium has the path `B, B, …`. (That the Nash equilibria of the repeated game
are unchanged, and that the subgame perfect equilibria may differ, is verbal.) -/
theorem claim_9_4_j : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ (lexGame δ u174).IsNashEquilibrium pmP ∧
    (∀ t, 3 ≤ t → mPath (machinesOf pmP) t = prof2 0 0) ∧
    ∀ E, IsExtLexNE δ E → ∀ t, termOf (mPath (machinesOf (toMP E)) t) = none := by
  refine ⟨19 / 20, by norm_num, by norm_num, pmP_isNE_174 (by norm_num) (by norm_num)
    (by norm_num), fun t ht => ?_, fun E hE t => ?_⟩
  · change mPath pmPair t = _
    rw [example_166_2_i.1]
    simp only [show ¬ t < 3 by omega, ↓reduceIte]
  · rw [ext_unique (by norm_num) (by norm_num) hE]
    exact ((exercise_174_1_c (δ := 19 / 20) (by norm_num) (by norm_num)).2.2 t).1

end OR.MachineGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The structure of machine-game equilibria for arbitrary action sets (O&R §9.3, pp. 168-172)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 9, §9.3 (pp. 168-172). Lemma 168.2,
Lemma 170.1, Proposition 171.1 and claims 9.3.k, 9.3.l, 9.3.n were proved in the previous modules
for finite action sets. Here they are proved for ARBITRARY action sets `A₁, A₂`, by reduction to
the finite case. (O&R's standing assumption, §8.3 pp. 137-138, is compact action sets with
continuous preferences and payoffs in a bounded set; only the boundedness of the payoffs is used,
and only for the repeated-game part of Lemma 168.2.)

## The reduction

* Restriction (`arbRestrict`): a profile `P` of finite machines uses only the finitely many
  actions in the ranges of its output functions. For sets `S k ⊇ range fₖ` the machines are
  machines of the game with action sets `S k` (`arbB S`) and payoffs `arbU S u`.
* Extension (`arbExt`): a machine over `S` is a machine over `A` (inputs outside `S` leave the
  state unchanged), with the same number of states.
* Simulation (`arbSim`, `arb_run`, `arb_sim`): machines related by a map of states compatible with
  the initial states, the outputs and the transitions on `S` produce the same outcome path
  (through `Subtype.val`) and the same payoffs.
* An equilibrium of a machine game is undominated (`arbUndominated`: the conclusion of
  `IsMachineGame.no_better_simpler`); the restriction of an undominated profile is undominated
  (`arbUndominated_restrict`); and an undominated profile is a Nash equilibrium of the machine
  game `arbGame` (`arbGame_isMachineGame`, `arbGame_nash`), whose preferences rank first whether
  a profile dominates `P` weakly in payoff and complexity and then lexicographically. Hence the
  restricted profile is a Nash equilibrium of a machine game with FINITE action sets
  (`arb_reduce`), to which the finite theorems apply; states, complexities and (through the
  injective `Subtype.val`) actions transfer back (`arb_restrict_run`).

## Results

* `lemma_168_2_arbitrary_complexity` (`0 ≤ δ < 1`, no bound on payoffs) and
  `lemma_168_2_arbitrary` (bounded payoffs): `c(M₁*) = c(M₂*)` and the executed strategies form a
  Nash equilibrium of the δ-discounted repeated game. A deviation `τ` of player `j` is compared
  with the finite machine that copies the first `T + 1` actions of `τ`'s outcome path
  (`arbCount`); a best response over the finitely many actions involved does at least as well
  and, by the equilibrium property, no better than `Mⱼ*`; the discounted payoffs differ by at
  most `2 M δᵀ` (`arb_discPayoff_le_of_eq`), and `T → ∞`.
* `lemma_170_1_arbitrary`, `proposition_171_1_arbitrary`, `claim_9_3_k_arbitrary`,
  `claim_9_3_l_arbitrary`, `claim_9_3_n_arbitrary`.
* `arb_hyp_instance`: the hypotheses have an instance with the infinite action sets `ℝ`.
-/

namespace OR.MachineGames

open OR.StrategicGames OR.PerfectInformation OR.RepeatedGames Kreps.ChoicePreferenceUtility

variable {A : Fin 2 → Type*}

/-! ## Restricted action sets -/

/-- The action sets `S k ⊆ A k` as types. -/
abbrev arbB (S : (k : Fin 2) → Set (A k)) : Fin 2 → Type _ := fun k => S k

/-- The payoffs of the game with action sets `S k`: `u` restricted. -/
def arbU (S : (k : Fin 2) → Set (A k)) (u : Fin 2 → Profile A → ℝ) :
    Fin 2 → Profile (arbB S) → ℝ :=
  fun k b => u k (fun l => (b l).val)

/-- A machine `M` over `A` simulates the machine `N` over `S` through a map `g` of states:
`g` maps the initial state to the initial state, `M` plays the action `N` plays at the image
state, and transitions on inputs in `S` commute with `g`. -/
def arbSim (S : (k : Fin 2) → Set (A k)) {k : Fin 2} (M : FinMachine A k)
    (N : FinMachine (arbB S) k) : Prop :=
  ∃ g : Fin M.1 → Fin N.1, g M.2.init = N.2.init ∧ (∀ q, M.2.out q = (N.2.out (g q)).val) ∧
    ∀ q (x : arbB S (opp k)), g (M.2.trans q x.val) = N.2.trans (g q) x

/-- Simulation of machine pairs: the image of the states of the machines over `A` are the states
of the machines over `S`, and the outcome paths agree (through `Subtype.val`). -/
theorem arb_run {S : (k : Fin 2) → Set (A k)} {QA QB : Fin 2 → Type*}
    (MA : (k : Fin 2) → MMachine A k (QA k)) (MB : (k : Fin 2) → MMachine (arbB S) k (QB k))
    (g : (k : Fin 2) → QA k → QB k) (hi : ∀ k, g k (MA k).init = (MB k).init)
    (ho : ∀ k q, (MA k).out q = ((MB k).out (g k q)).val)
    (ht : ∀ k q (x : arbB S (opp k)), g k ((MA k).trans q x.val) = (MB k).trans (g k q) x)
    (t : ℕ) :
    (∀ k, g k (mState MA t k) = mState MB t k) ∧ ∀ k, mPath MA t k = (mPath MB t k).val := by
  have hp : ∀ t, (∀ k, g k (mState MA t k) = mState MB t k) →
      ∀ k, mPath MA t k = (mPath MB t k).val := by
    intro t ih k
    rw [(def_9_2_b MA).2.1, (def_9_2_b MB).2.1, ho, ih]
  have hs : ∀ t k, g k (mState MA t k) = mState MB t k := by
    intro t
    induction t with
    | zero => intro k; rw [(def_9_2_b MA).1, (def_9_2_b MB).1]; exact hi k
    | succ t ih =>
      intro k
      rw [(def_9_2_b MA).2.2.1, (def_9_2_b MB).2.2.1, hp t ih (opp k), ht, ih]
  exact ⟨hs t, hp t (hs t)⟩

/-- Profiles related by simulation have the same outcome paths (through `Subtype.val`) and the
same payoffs. -/
theorem arb_sim {S : (k : Fin 2) → Set (A k)} {PA : MProfile A} {PB : MProfile (arbB S)}
    (h : ∀ k, arbSim S (PA k) (PB k)) :
    (∀ t k, mPath (machinesOf PA) t k = (mPath (machinesOf PB) t k).val) ∧
      ∀ (δ : ℝ) (u : Fin 2 → Profile A → ℝ) k, mgU δ u PA k = mgU δ (arbU S u) PB k := by
  choose g hg using h
  have hr := arb_run (machinesOf PA) (machinesOf PB) g (fun k => (hg k).1)
    (fun k => (hg k).2.1) (fun k => (hg k).2.2)
  refine ⟨fun t => (hr t).2, fun δ u k => ?_⟩
  unfold mgU payoffU
  congr 1
  funext t
  unfold arbU
  congr 1
  funext l
  exact (hr t).2 l

/-- Replacing player `j`'s machines by simulating machines keeps simulation. -/
theorem arbSim_update {S : (k : Fin 2) → Set (A k)} {PA : MProfile A} {PB : MProfile (arbB S)}
    (h : ∀ k, arbSim S (PA k) (PB k)) (j : Fin 2) {X : FinMachine A j}
    {Y : FinMachine (arbB S) j} (hXY : arbSim S X Y) (k : Fin 2) :
    arbSim S (Function.update PA j X k) (Function.update PB j Y k) := by
  by_cases hk : k = j
  · subst hk
    rw [Function.update_self, Function.update_self]
    exact hXY
  · rw [Function.update_of_ne hk, Function.update_of_ne hk]
    exact h k

/-- The profile `P` as a profile of machines over sets `S k` containing the actions its machines
play: same states and transitions. -/
def arbRestrict (P : MProfile A) (S : (k : Fin 2) → Set (A k))
    (hS : ∀ k, Set.range (P k).2.out ⊆ S k) : MProfile (arbB S) :=
  fun k => ⟨(P k).1, ⟨(P k).2.init, fun q => ⟨(P k).2.out q, hS k ⟨q, rfl⟩⟩,
    fun q x => (P k).2.trans q x.val⟩⟩

/-- A profile simulates its restriction (identity on states). -/
theorem arbSim_restrict (P : MProfile A) (S : (k : Fin 2) → Set (A k))
    (hS : ∀ k, Set.range (P k).2.out ⊆ S k) (k : Fin 2) : arbSim S (P k) (arbRestrict P S hS k) :=
  ⟨id, rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- The restriction runs through the same states, plays the same actions (through
`Subtype.val`), has the same complexities and gives the same payoffs. -/
theorem arb_restrict_run (P : MProfile A) (S : (k : Fin 2) → Set (A k))
    (hS : ∀ k, Set.range (P k).2.out ⊆ S k) :
    (∀ t k, mState (machinesOf (arbRestrict P S hS)) t k = mState (machinesOf P) t k) ∧
    (∀ t k, mPath (machinesOf P) t k = (mPath (machinesOf (arbRestrict P S hS)) t k).val) ∧
    (∀ k, complexity (arbRestrict P S hS k) = complexity (P k)) ∧
    ∀ (δ : ℝ) (u : Fin 2 → Profile A → ℝ) k,
      mgU δ u P k = mgU δ (arbU S u) (arbRestrict P S hS) k :=
  ⟨fun t k => ((arb_run (machinesOf P) (machinesOf (arbRestrict P S hS)) (fun _ => id)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) t).1 k).symm,
    (arb_sim (arbSim_restrict P S hS)).1, fun _ => rfl, (arb_sim (arbSim_restrict P S hS)).2⟩

open Classical in
/-- A machine over `S` as a machine over `A`: same states and outputs; an input outside `S` leaves
the state unchanged. -/
noncomputable def arbExt {S : (k : Fin 2) → Set (A k)} {k : Fin 2} (N : FinMachine (arbB S) k) :
    FinMachine A k :=
  ⟨N.1, ⟨N.2.init, fun q => (N.2.out q).val,
    fun q a => if h : a ∈ S (opp k) then N.2.trans q ⟨a, h⟩ else q⟩⟩

/-- The extension of `N` simulates `N` and has the same complexity. -/
theorem arbSim_ext {S : (k : Fin 2) → Set (A k)} {k : Fin 2} (N : FinMachine (arbB S) k) :
    arbSim S (arbExt N) N ∧ complexity (arbExt N) = complexity N := by
  refine ⟨⟨id, rfl, fun _ => rfl, fun q x => ?_⟩, rfl⟩
  simp [arbExt, x.2]
  rfl

/-! ## Undominated profiles and an auxiliary machine game -/

/-- No player has a machine that is at most as complex and gives at least the same payoff, one of
the two strictly (the conclusion of `IsMachineGame.no_better_simpler`). -/
def arbUndominated (δ : ℝ) (u : Fin 2 → Profile A → ℝ) (P : MProfile A) : Prop :=
  ∀ j (N : FinMachine A j), ¬ (mgU δ u P j ≤ mgU δ u (Function.update P j N) j ∧
    complexity N ≤ complexity (P j) ∧
      (mgU δ u P j < mgU δ u (Function.update P j N) j ∨ complexity N < complexity (P j)))

/-- A Nash equilibrium of a machine game is undominated. -/
theorem arbUndominated_of_nash {δ : ℝ} {u : Fin 2 → Profile A → ℝ}
    {G : StrategicGame (Fin 2) (FinMachine A)} (hG : IsMachineGame δ u G) {P : MProfile A}
    (hP : G.IsNashEquilibrium P) : arbUndominated δ u P :=
  fun j N => hG.no_better_simpler hP j N

/-- The restriction of an undominated profile is undominated (a deviation over `S` extends to a
deviation over `A` with the same complexity and payoffs). -/
theorem arbUndominated_restrict {δ : ℝ} {u : Fin 2 → Profile A → ℝ} {P : MProfile A}
    (hU : arbUndominated δ u P) (S : (k : Fin 2) → Set (A k))
    (hS : ∀ k, Set.range (P k).2.out ⊆ S k) :
    arbUndominated δ (arbU S u) (arbRestrict P S hS) := by
  intro j N h
  have hs := arbSim_restrict P S hS
  have e1 := (arb_sim hs).2 δ u j
  have e2 := (arb_sim (arbSim_update hs j (arbSim_ext N).1)).2 δ u j
  refine hU j (arbExt N) ?_
  rw [e1, e2]
  exact h

/-- `Q` weakly dominates `P₀` for player `i`: `Uᵢ` at least as high and `c(Qᵢ)` at most
`c(P₀ᵢ)`. -/
def arbDom (δ : ℝ) (u : Fin 2 → Profile A → ℝ) (P0 : MProfile A) (i : Fin 2) (Q : MProfile A) :
    Prop :=
  mgU δ u P0 i ≤ mgU δ u Q i ∧ complexity (Q i) ≤ complexity (P0 i)

/-- The preference of player `i` in `arbGame`: profiles that weakly dominate `P₀` are ranked above
those that do not; within each class the ranking is lexicographic. -/
def arbPref (δ : ℝ) (u : Fin 2 → Profile A → ℝ) (P0 : MProfile A) (i : Fin 2)
    (Q R : MProfile A) : Prop :=
  (arbDom δ u P0 i Q ∧ ¬ arbDom δ u P0 i R) ∨
    ((arbDom δ u P0 i Q ↔ arbDom δ u P0 i R) ∧ lexMachinePref δ u i Q R)

/-- `arbPref` is a preference ordering. -/
theorem isPreference_arbPref (δ : ℝ) (u : Fin 2 → Profile A → ℝ) (P0 : MProfile A)
    (i : Fin 2) : IsPreference (arbPref δ u P0 i) where
  complete Q R := by
    have hl := (isPreference_lexMachinePref δ u i).complete Q R
    by_cases hQ : arbDom δ u P0 i Q <;> by_cases hR : arbDom δ u P0 i R
    · rcases hl with h | h
      · exact Or.inl (Or.inr ⟨iff_of_true hQ hR, h⟩)
      · exact Or.inr (Or.inr ⟨iff_of_true hR hQ, h⟩)
    · exact Or.inl (Or.inl ⟨hQ, hR⟩)
    · exact Or.inr (Or.inl ⟨hR, hQ⟩)
    · rcases hl with h | h
      · exact Or.inl (Or.inr ⟨iff_of_false hQ hR, h⟩)
      · exact Or.inr (Or.inr ⟨iff_of_false hR hQ, h⟩)
  refl Q := Or.inr ⟨Iff.rfl, (isPreference_lexMachinePref δ u i).refl Q⟩
  trans Q R W h1 h2 := by
    rcases h1 with ⟨hQ, hR⟩ | ⟨e1, l1⟩ <;> rcases h2 with ⟨hR', hW⟩ | ⟨e2, l2⟩
    · exact absurd hR' hR
    · exact Or.inl ⟨hQ, fun hW => hR (e2.2 hW)⟩
    · exact Or.inl ⟨e1.2 hR', hW⟩
    · exact Or.inr ⟨e1.trans e2, (isPreference_lexMachinePref δ u i).trans Q R W l1 l2⟩

/-- The machine game with the preferences `arbPref` (relative to the profile `P₀`). -/
def arbGame (δ : ℝ) (u : Fin 2 → Profile A → ℝ) (P0 : MProfile A) :
    StrategicGame (Fin 2) (FinMachine A) :=
  ⟨arbPref δ u P0, isPreference_arbPref δ u P0⟩

/-- `arbGame` is a machine game (Definition 165.1): weak domination of `P₀` is monotone, and the
lexicographic part is strict whenever the printed clause applies. -/
theorem arbGame_isMachineGame (δ : ℝ) (u : Fin 2 → Profile A → ℝ) (P0 : MProfile A) :
    IsMachineGame δ u (arbGame δ u P0) := by
  intro i P P' h
  have hlex : Strict (lexMachinePref δ u i) P P' := definition_165_1_lex δ u i P P' h
  have hmono : arbDom δ u P0 i P' → arbDom δ u P0 i P := by
    rintro ⟨hU, hc⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨hU.trans h1.le, h2.le.trans hc⟩
    · exact ⟨hU.trans h1.ge, h2.le.trans hc⟩
  change Strict (arbPref δ u P0 i) P P'
  by_cases hP : arbDom δ u P0 i P <;> by_cases hP' : arbDom δ u P0 i P'
  · refine ⟨Or.inr ⟨iff_of_true hP hP', hlex.1⟩, ?_⟩
    rintro (⟨-, h⟩ | ⟨-, h⟩)
    · exact h hP
    · exact hlex.2 h
  · refine ⟨Or.inl ⟨hP, hP'⟩, ?_⟩
    rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact hP' h
    · exact hP' (h.2 hP)
  · exact absurd (hmono hP') hP
  · refine ⟨Or.inr ⟨iff_of_false hP hP', hlex.1⟩, ?_⟩
    rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact hP' h
    · exact hlex.2 h

/-- An undominated profile `P₀` is a Nash equilibrium of `arbGame δ u P₀`. -/
theorem arbGame_nash {δ : ℝ} {u : Fin 2 → Profile A → ℝ} {P0 : MProfile A}
    (hU : arbUndominated δ u P0) : (arbGame δ u P0).IsNashEquilibrium P0 := by
  rw [definition_165_1_nash]
  intro i N hs
  change Strict (arbPref δ u P0 i) (Function.update P0 i N) P0 at hs
  have hd0 : arbDom δ u P0 i P0 := ⟨le_rfl, le_rfl⟩
  rcases hs.1 with ⟨-, h⟩ | ⟨e, hl⟩
  · exact h hd0
  · obtain ⟨hU1, hc1⟩ := e.2 hd0
    have hsl : Strict (lexMachinePref δ u i) (Function.update P0 i N) P0 :=
      ⟨hl, fun h' => hs.2 (Or.inr ⟨e.symm, h'⟩)⟩
    rw [strict_lexMachinePref_iff] at hsl
    rw [Function.update_self] at hc1
    refine hU i N ⟨hU1, hc1, ?_⟩
    rcases hsl with h | ⟨-, h'⟩
    · exact Or.inl h
    · rw [Function.update_self] at h'
      exact Or.inr h'

/-- The reduction: the restriction of a Nash equilibrium of a machine game to sets `S k`
containing the actions its machines play is a Nash equilibrium of a machine game with action
sets `S k` (finite when the `S k` are). -/
theorem arb_reduce {δ : ℝ} {u : Fin 2 → Profile A → ℝ}
    {G : StrategicGame (Fin 2) (FinMachine A)} (hG : IsMachineGame δ u G) {P : MProfile A}
    (hP : G.IsNashEquilibrium P) (S : (k : Fin 2) → Set (A k))
    (hS : ∀ k, Set.range (P k).2.out ⊆ S k) :
    IsMachineGame δ (arbU S u) (arbGame δ (arbU S u) (arbRestrict P S hS)) ∧
      (arbGame δ (arbU S u) (arbRestrict P S hS)).IsNashEquilibrium (arbRestrict P S hS) :=
  ⟨arbGame_isMachineGame _ _ _,
    arbGame_nash (arbUndominated_restrict (arbUndominated_of_nash hG hP) S hS)⟩

/-- The ranges of the output functions of a profile, finite sets containing all actions played. -/
def arbRanges (P : MProfile A) : (k : Fin 2) → Set (A k) := fun k => Set.range (P k).2.out

/-- The ranges are finite (machines have finitely many states). -/
theorem arbRanges_finite (P : MProfile A) (k : Fin 2) : Finite (arbB (arbRanges P) k) :=
  (Set.finite_range (P k).2.out).to_subtype

/-! ## Lemma 170.1 and Proposition 171.1 -/

/-- **Lemma 170.1** (O&R, p. 170), for arbitrary action sets. If `(M₁*, M₂*)` is a Nash
equilibrium of a machine game (`0 < δ < 1`) and `aᵢᵗ = aᵢˢ` then `aⱼᵗ = aⱼˢ`. -/
theorem lemma_170_1_arbitrary {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1)
    {u : Fin 2 → Profile A → ℝ} {G : StrategicGame (Fin 2) (FinMachine A)}
    (hG : IsMachineGame δ u G) {P : MProfile A} (hP : G.IsNashEquilibrium P) (i : Fin 2)
    (t s : ℕ) (h : mPath (machinesOf P) t i = mPath (machinesOf P) s i) :
    mPath (machinesOf P) t (opp i) = mPath (machinesOf P) s (opp i) := by
  have hfin := arbRanges_finite P
  have hS : ∀ k, Set.range (P k).2.out ⊆ arbRanges P k := fun _ => subset_rfl
  obtain ⟨hG', hP'⟩ := arb_reduce hG hP (arbRanges P) hS
  have hp := (arb_restrict_run P (arbRanges P) hS).2.1
  have e := lemma_170_1 hδ h1 hG' hP' i t s (Subtype.val_injective (by rw [← hp, ← hp]; exact h))
  rw [hp, hp, e]

/-- **Proposition 171.1** (O&R, pp. 171-172), for arbitrary action sets (with `ℓ ≥ 1` stated, as
in `proposition_171_1`). In a Nash equilibrium of a machine game (`0 < δ < 1`) there are `T`
(O&R's `t* − 1`) and `1 ≤ ℓ ≤ T` such that, for both players, the states of Lean periods
`0, …, T − 1` are distinct, `qᵢᵗ = qᵢᵗ⁻ℓ` from period `T` on, and `c(Mᵢ*) = T`. -/
theorem proposition_171_1_arbitrary {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1)
    {u : Fin 2 → Profile A → ℝ} {G : StrategicGame (Fin 2) (FinMachine A)}
    (hG : IsMachineGame δ u G) {P : MProfile A} (hP : G.IsNashEquilibrium P) :
    ∃ T ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ T ∧ ∀ k : Fin 2, complexity (P k) = T ∧
      (∀ t t', t < T → t' < T →
        mState (machinesOf P) t k = mState (machinesOf P) t' k → t = t') ∧
      ∀ t, T ≤ t → mState (machinesOf P) t k = mState (machinesOf P) (t - ℓ) k := by
  have hfin := arbRanges_finite P
  have hS : ∀ k, Set.range (P k).2.out ⊆ arbRanges P k := fun _ => subset_rfl
  obtain ⟨hG', hP'⟩ := arb_reduce hG hP (arbRanges P) hS
  have hst := (arb_restrict_run P (arbRanges P) hS).1
  obtain ⟨T, ℓ, hℓ1, hℓ, h⟩ := proposition_171_1 hδ h1 hG' hP'
  refine ⟨T, ℓ, hℓ1, hℓ, fun k => ⟨(h k).1, fun t t' ht ht' he => ?_, fun t ht => ?_⟩⟩
  · refine (h k).2.1 t t' ht ht' ?_
    rw [hst, hst]
    exact he
  · rw [← hst, ← hst]
    exact (h k).2.2 t ht

/-- **Claim** (O&R, §9.3, p. 171), first part for arbitrary action sets, second part for two
actions per player (`0 < δ < 1`): in a Nash equilibrium of a machine game, two different outcomes
on the path differ in both players' actions; if each player has two actions, at most two
different outcomes appear on the path. -/
theorem claim_9_3_k_arbitrary {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1)
    {u : Fin 2 → Profile A → ℝ} {G : StrategicGame (Fin 2) (FinMachine A)}
    (hG : IsMachineGame δ u G) {P : MProfile A} (hP : G.IsNashEquilibrium P) :
    (∀ t s, mPath (machinesOf P) t ≠ mPath (machinesOf P) s →
      ∀ k, mPath (machinesOf P) t k ≠ mPath (machinesOf P) s k) ∧
    ((∀ k, Nat.card (A k) = 2) → ∀ t s r, mPath (machinesOf P) t = mPath (machinesOf P) s ∨
      mPath (machinesOf P) s = mPath (machinesOf P) r ∨
      mPath (machinesOf P) t = mPath (machinesOf P) r) := by
  refine ⟨fun t s hne k hk => hne (pd_ext k hk (lemma_170_1_arbitrary hδ h1 hG hP k t s hk)),
    fun h2 => ?_⟩
  have hfin : ∀ k, Finite (A k) := fun k => Nat.finite_of_card_ne_zero (by rw [h2 k]; norm_num)
  let _ : ∀ k, Fintype (A k) := fun k => Fintype.ofFinite _
  exact (claim_9_3_k hδ h1 hG hP).2 fun k => by rw [← Nat.card_eq_fintype_card]; exact h2 k

/-- **Claim** (O&R, §9.3, p. 171), the consequences of Proposition 171.1, for arbitrary action
sets (`0 < δ < 1`). In a Nash equilibrium of a machine game, for each player: each state of the
introductory phase is entered only once (so the states of the introductory and cycling phases
are disjoint); each state of the cycling phase appears once in each cycle; `c(Mᵢ*)` is the number
of periods before `t*`; and there is a one-to-one correspondence between the states of the two
machines matching the states in each period. -/
theorem claim_9_3_l_arbitrary {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1)
    {u : Fin 2 → Profile A → ℝ} {G : StrategicGame (Fin 2) (FinMachine A)}
    (hG : IsMachineGame δ u G) {P : MProfile A} (hP : G.IsNashEquilibrium P) :
    (∀ k t t', t < cycleStart P → t' ≠ t →
      mState (machinesOf P) t' k ≠ mState (machinesOf P) t k) ∧
    (∀ k t t', t < cycleStart P → cycleStart P ≤ t' →
      mState (machinesOf P) t' k ≠ mState (machinesOf P) t k) ∧
    (∀ k t t', cycleStart P ≤ t → t < t' → t' < t + (cycleEnd P - cycleStart P) →
      mState (machinesOf P) t k ≠ mState (machinesOf P) t' k) ∧
    (∀ k, complexity (P k) = cycleEnd P) ∧
    ∃ e : Fin (P 0).1 ≃ Fin (P 1).1, ∀ t,
      e (mState (machinesOf P) t 0) = mState (machinesOf P) t 1 := by
  obtain ⟨T, ℓ, hℓ1, hℓ, h⟩ := proposition_171_1_arbitrary hδ h1 hG hP
  obtain ⟨hs, he⟩ := str_cycle_eq hℓ1 hℓ fun k => (h k).2
  have hintro : ∀ k t t', t < cycleStart P → t' ≠ t →
      mState (machinesOf P) t' k ≠ mState (machinesOf P) t k := fun k t t' ht =>
    str_intro_once (fun t => mState (machinesOf P) t k) hℓ1 (h k).2.1 (h k).2.2 t t'
      (by omega)
  refine ⟨hintro, fun k t t' ht ht' => hintro k t t' ht (by omega), fun k t t' ht htt' ht' =>
    str_cycle_once (fun t => mState (machinesOf P) t k) hℓ1 hℓ (h k).2.1 (h k).2.2 t t'
      (by omega) htt' (by omega), fun k => by rw [he]; exact (h k).1, ?_⟩
  have hbij : ∀ k : Fin 2, Function.Bijective fun x : Fin T => mState (machinesOf P) x k := by
    intro k
    refine (Fintype.bijective_iff_injective_and_card _).2
      ⟨fun x y hxy => Fin.ext ((h k).2.1 x y x.2 y.2 hxy), ?_⟩
    simp only [Fintype.card_fin]
    exact ((h k).1).symm
  refine ⟨(Equiv.ofBijective _ (hbij 0)).symm.trans (Equiv.ofBijective _ (hbij 1)),
    fun t => ?_⟩
  obtain ⟨s, hsT, e0, e1⟩ := str_reduce2 (fun t => mState (machinesOf P) t 0)
    (fun t => mState (machinesOf P) t 1) hℓ1 hℓ (h 0).2.2 (h 1).2.2 t
  simp only [Equiv.trans_apply]
  rw [e0, e1]
  have : (Equiv.ofBijective _ (hbij 0)).symm (mState (machinesOf P) s 0) = ⟨s, hsT⟩ :=
    (Equiv.ofBijective _ (hbij 0)).symm_apply_eq.2 rfl
  rw [this]
  rfl

/-- **Claim** (O&R, §9.3, p. 172), for arbitrary action sets (`0 < δ < 1`). If the pair of
machines is a Nash equilibrium of the machine game after every history, then there is no
introductory phase: `t₀` is the first period and the state pairs cycle from the start. -/
theorem claim_9_3_n_arbitrary {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1)
    {u : Fin 2 → Profile A → ℝ} {G : StrategicGame (Fin 2) (FinMachine A)}
    (hG : IsMachineGame δ u G) {P : MProfile A} (hPh : IsNashAfterEveryHistory G P) :
    cycleStart P = 0 ∧ ∀ t, mState (machinesOf P) (t + cycleEnd P) = mState (machinesOf P) t := by
  have hP : G.IsNashEquilibrium P := hPh []
  obtain ⟨T, ℓ, hℓ1, hℓ, h⟩ := proposition_171_1_arbitrary hδ h1 hG hP
  obtain ⟨hs, he⟩ := str_cycle_eq hℓ1 hℓ fun k => (h k).2
  have h0 : T - ℓ = 0 := by
    by_contra hne
    obtain ⟨t, ht⟩ := lemma_168_1 hG (hPh (seqPrefix (mPath (machinesOf P)) T)) 0
      (mState (machinesOf P) 0 0)
    rw [mState_restartAt] at ht
    exact str_intro_once (fun t => mState (machinesOf P) t 0) hℓ1 (h 0).2.1 (h 0).2.2 0 (T + t)
      (by omega) (by omega) ht
  refine ⟨by rw [hs, h0], fun t => funext fun k => ?_⟩
  rw [he, (h k).2.2 (t + T) (by omega), show t + T - ℓ = t + (T - ℓ) by omega, h0, Nat.add_zero]

/-! ## Lemma 168.2 -/

/-- **Lemma 168.2** (O&R, pp. 168-169), first part, for arbitrary action sets (`0 ≤ δ < 1`, no
bound on payoffs): in a Nash equilibrium of a machine game `c(M₁*) = c(M₂*)`. -/
theorem lemma_168_2_arbitrary_complexity {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    {u : Fin 2 → Profile A → ℝ} {G : StrategicGame (Fin 2) (FinMachine A)}
    (hG : IsMachineGame δ u G) {P : MProfile A} (hP : G.IsNashEquilibrium P) :
    complexity (P 0) = complexity (P 1) := by
  have hfin := arbRanges_finite P
  have hS : ∀ k, Set.range (P k).2.out ⊆ arbRanges P k := fun _ => subset_rfl
  obtain ⟨hG', hP'⟩ := arb_reduce hG hP (arbRanges P) hS
  exact (lemma_168_2 h0 h1 hG' hP').1

/-- Discounted payoffs of two streams bounded by `M` that agree in the first `T` periods differ
by at most `2 M δᵀ`. -/
theorem arb_discPayoff_le_of_eq {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) {M : ℝ} (T : ℕ) :
    ∀ {v w : ℕ → ℝ}, (∀ t, |v t| ≤ M) → (∀ t, |w t| ≤ M) → (∀ t < T, v t = w t) →
      discPayoff δ v ≤ discPayoff δ w + 2 * M * δ ^ T := by
  induction T with
  | zero =>
    intro v w hv hw _
    have e1 : discPayoff δ v ≤ discPayoff δ (fun _ => M) :=
      discPayoff_mono h0 h1 ⟨M, hv⟩ (boundedStream_const M) fun t => (le_abs_self _).trans (hv t)
    have e2 : discPayoff δ (fun _ => -M) ≤ discPayoff δ w :=
      discPayoff_mono h0 h1 (boundedStream_const _) ⟨M, hw⟩ fun t => neg_le_of_abs_le (hw t)
    rw [discPayoff_const h0 h1] at e1 e2
    rw [pow_zero]
    linarith
  | succ T ih =>
    intro v w hv hw hvw
    have e := ih (v := fun t => v (t + 1)) (w := fun t => w (t + 1)) (fun t => hv (t + 1))
      (fun t => hw (t + 1)) fun t ht => hvw (t + 1) (by omega)
    rw [discPayoff_head h0 h1 ⟨M, hv⟩, discPayoff_head h0 h1 ⟨M, hw⟩, hvw 0 (by omega), pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left e h0]

/-- A change of player `i`'s strategy that agrees with it at the histories of the outcome path of
the first `T + 1` periods does not change the outcomes of these periods. -/
theorem arb_outcome_update_of_le (s : RProfile A) (i : Fin 2) (f : RStrategy A i) (T : ℕ)
    (hf : ∀ t ≤ T, f (seqPrefix (outcome s) t) = s i (seqPrefix (outcome s) t)) :
    ∀ t ≤ T, outcome (Function.update s i f) t = outcome s t := by
  have hp : ∀ t ≤ T, play (Function.update s i f) (seqPrefix (outcome s) t) = outcome s t := by
    intro t ht
    have e : outcome s t = play s (seqPrefix (outcome s) t) := by
      change play s (histFrom s [] t) = _
      rw [histFrom_eq, List.nil_append]
      rfl
    rw [e]
    funext k
    by_cases hk : k = i
    · subst hk
      simp only [play, Function.update_self]
      exact hf t ht
    · simp only [play, Function.update_of_ne hk]
  have hh : ∀ t ≤ T, histFrom (Function.update s i f) [] t = seqPrefix (outcome s) t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      have hq : pathFrom (Function.update s i f) [] t = outcome s t := by
        unfold pathFrom
        rw [ih (by omega), hp t (by omega)]
      rw [histFrom_succ', ih (by omega), seqPrefix_succ, hq]
  intro t ht
  change play _ (histFrom _ [] t) = _
  rw [hh t ht, hp t ht]

/-- The machine with states `0, …, T` that ignores its input, moves from `q` to `min (q + 1) T`
and plays `f q`: it plays `f 0, f 1, …, f T, f T, …`. -/
def arbCount {I O : Type*} (T : ℕ) (f : Fin (T + 1) → O) : Machine (Fin (T + 1)) I O :=
  ⟨0, f, fun q _ => ⟨min (q.val + 1) T, by omega⟩⟩

/-- After a history of length `n` the counting machine is in state `min n T`. -/
theorem arbCount_state {I O : Type*} (T : ℕ) (f : Fin (T + 1) → O) (l : List I) :
    ((arbCount T f).state l).val = min l.length T := by
  have key : ∀ (l : List I) (q : Fin (T + 1)),
      (l.foldl (arbCount T f).trans q).val = min (q.val + l.length) T := by
    intro l
    induction l with
    | nil =>
      intro q
      have := q.isLt
      simp only [List.foldl_nil, List.length_nil]
      omega
    | cons x l ih =>
      intro q
      rw [List.foldl_cons, ih]
      simp only [arbCount, List.length_cons]
      omega
  rw [Machine.state, key]
  simp [arbCount]

/-- After a history of length `n` the counting machine plays `f (min n T)`. -/
theorem arbCount_act {I O : Type*} (T : ℕ) (f : Fin (T + 1) → O) (l : List I) :
    (arbCount T f).act l = f ⟨min l.length T, by omega⟩ := by
  change f ((arbCount T f).state l) = _
  congr 1
  exact Fin.ext (arbCount_state T f l)

/-- The key estimate of Lemma 168.2 for arbitrary action sets: a deviation `τ` of player `j`
from a Nash equilibrium of a machine game (with `c(Mᵢ*) = c(Mⱼ*)`) gains at most `2 M δᵀ`.
The machine copying the first `T + 1` actions of `τ`'s path uses finitely many actions; over them
a best response with `c(Mᵢ*)` states does at least as well, and its extension to `A` does no
better than `Mⱼ*`. -/
theorem arb_dev_le {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) {u : Fin 2 → Profile A → ℝ} {M : ℝ}
    (hu : ∀ k a, |u k a| ≤ M) {G : StrategicGame (Fin 2) (FinMachine A)}
    (hG : IsMachineGame δ u G) {P : MProfile A} (hP : G.IsNashEquilibrium P) (i : Fin 2)
    (hci : complexity (P i) = complexity (P (opp i))) (τ : RStrategy A (opp i)) (T : ℕ) :
    discValue δ u (Function.update (mStrategies (machinesOf P)) (opp i) τ) (opp i) ≤
      mgU δ u P (opp i) + 2 * M * δ ^ T := by
  set s := mStrategies (machinesOf P) with hs
  set o := outcome (Function.update s (opp i) τ) with ho
  let S : (k : Fin 2) → Set (A k) := fun k =>
    Set.range (P k).2.out ∪ Set.range (fun t : Fin (T + 1) => o t k)
  have hS : ∀ k, Set.range (P k).2.out ⊆ S k := fun _ => Set.subset_union_left
  have hfin : ∀ k, Finite (arbB S k) := fun k =>
    ((Set.finite_range _).union (Set.finite_range _)).to_subtype
  have hsim := arbSim_restrict P S hS
  let NA : FinMachine A (opp i) := ⟨T + 1, arbCount T fun q => o q (opp i)⟩
  let NB : FinMachine (arbB S) (opp i) :=
    ⟨T + 1, arbCount T fun q => ⟨o q (opp i), Set.mem_union_right _ ⟨q, rfl⟩⟩⟩
  have hN : arbSim S NA NB := ⟨id, rfl, fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨N, hNc, hbr⟩ :=
    exists_brFinMachine (A := arbB S) h0 h1 (arbU S u) (arbRestrict P S hS) i
  have hf : ∀ t ≤ T, (fun h : RHist A => NA.2.act (h.map fun a => a (opp (opp i))))
      (seqPrefix o t) = Function.update s (opp i) τ (opp i) (seqPrefix o t) := by
    intro t ht
    have e : o t = play (Function.update s (opp i) τ) (seqPrefix o t) := by
      change play _ (histFrom _ [] t) = _
      rw [histFrom_eq, List.nil_append]
      rfl
    change (arbCount T fun q => o q (opp i)).act _ = _
    rw [arbCount_act]
    change o (min ((seqPrefix o t).map fun a => a (opp (opp i))).length T) (opp i) =
      play (Function.update s (opp i) τ) (seqPrefix o t) (opp i)
    rw [← e, List.length_map, length_seqPrefix, Nat.min_eq_left ht]
  have hpath : ∀ t ≤ T, mPath (machinesOf (Function.update P (opp i) NA)) t = o t := by
    intro t ht
    have e := arb_outcome_update_of_le (Function.update s (opp i) τ) (opp i)
      (fun h : RHist A => NA.2.act (h.map fun a => a (opp (opp i)))) T hf t ht
    rw [Function.update_idem] at e
    rw [mPath_eq_outcome, mStrategies_update]
    exact e
  have hstep1 : discValue δ u (Function.update s (opp i) τ) (opp i) ≤
      mgU δ u (Function.update P (opp i) NA) (opp i) + 2 * M * δ ^ T := by
    rw [discValue_eq_discPayoff]
    change discPayoff δ (fun t => u (opp i) (o t)) ≤ discPayoff δ
      (fun t => u (opp i) (mPath (machinesOf (Function.update P (opp i) NA)) t)) + _
    exact arb_discPayoff_le_of_eq h0 h1 T (fun t => hu _ _) (fun t => hu _ _)
      fun t ht => congrArg (u (opp i)) (hpath t ht.le).symm
  have h3 : mgU δ (arbU S u) (Function.update (arbRestrict P S hS) (opp i) NB) (opp i) ≤
      mgU δ (arbU S u) (Function.update (arbRestrict P S hS) (opp i) N) (opp i) := by
    rw [mgU_update]
    exact hbr _
  have h5 : mgU δ u (Function.update P (opp i) (arbExt N)) (opp i) ≤ mgU δ u P (opp i) := by
    refine not_lt.1 fun hlt => hG.no_better_simpler hP (opp i) (arbExt N) ⟨hlt.le, ?_, Or.inl hlt⟩
    rw [(arbSim_ext N).2, hNc]
    exact hci.le
  rw [(arb_sim (arbSim_update hsim (opp i) hN)).2 δ u (opp i)] at hstep1
  rw [(arb_sim (arbSim_update hsim (opp i) (arbSim_ext N).1)).2 δ u (opp i)] at h5
  linarith

/-- **Lemma 168.2** (O&R, pp. 168-169), for arbitrary action sets with bounded payoffs (O&R's
standing assumption, §8.3, pp. 137-138). If `(M₁*, M₂*)` is a Nash equilibrium of a machine game
(`0 ≤ δ < 1`) then `c(M₁*) = c(M₂*)`, and the pair of strategies of the repeated game executed by
`(M₁*, M₂*)` is a Nash equilibrium of the δ-discounted repeated game. -/
theorem lemma_168_2_arbitrary {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) {u : Fin 2 → Profile A → ℝ}
    {M : ℝ} (hu : ∀ k a, |u k a| ≤ M) {G : StrategicGame (Fin 2) (FinMachine A)}
    (hG : IsMachineGame δ u G) {P : MProfile A} (hP : G.IsNashEquilibrium P) :
    complexity (P 0) = complexity (P 1) ∧ IsNE (discPrefers δ) u (mStrategies (machinesOf P)) := by
  have hc := lemma_168_2_arbitrary_complexity h0 h1 hG hP
  refine ⟨hc, ?_⟩
  rw [isNE_disc_iff_discValue hu h0 h1]
  intro k τ
  obtain ⟨i, rfl⟩ : ∃ i, k = opp i := ⟨opp k, (opp_opp k).symm⟩
  have h01 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have hci : complexity (P i) = complexity (P (opp i)) := by
    rcases h01 i with rfl | rfl
    · rw [opp_zero]
      exact hc
    · rw [opp_one]
      exact hc.symm
  have hlim : Filter.Tendsto (fun T : ℕ => mgU δ u P (opp i) + 2 * M * δ ^ T) Filter.atTop
      (nhds (mgU δ u P (opp i))) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul (2 * M)).const_add
      (mgU δ u P (opp i))
    simpa using this
  rw [← mgU_eq_discValue]
  exact ge_of_tendsto' hlim fun T => arb_dev_le h0 h1 hu hG hP i hci τ T

/-! ## An instance with infinite action sets -/

/-- Zero payoffs in the game with action sets `ℝ`. -/
def arbZeroU : Fin 2 → Profile (fun _ : Fin 2 => ℝ) → ℝ := fun _ _ => 0

/-- Both players use a one-state machine that always plays `0`. -/
def arbConstP : MProfile (fun _ : Fin 2 => ℝ) := fun _ => ⟨1, ⟨0, fun _ => 0, fun _ _ => 0⟩⟩

/-- The hypotheses of the theorems of this module have an instance with infinite action sets: in
the lexicographic machine game with action sets `ℝ` and zero (bounded) payoffs, the pair of
one-state machines playing `0` is a Nash equilibrium (every `δ`). -/
theorem arb_hyp_instance (δ : ℝ) : Infinite ℝ ∧ (∀ k a, |arbZeroU k a| ≤ 0) ∧
    IsMachineGame δ arbZeroU (lexGame δ arbZeroU) ∧
      (lexGame δ arbZeroU).IsNashEquilibrium arbConstP := by
  have hU : ∀ Q k, mgU δ arbZeroU Q k = 0 := fun Q k => by
    simp [mgU, payoffU, discPayoff, arbZeroU]
  refine ⟨inferInstance, fun _ _ => by simp [arbZeroU], definition_165_1_lex δ arbZeroU, ?_⟩
  rw [lexGame_isNE_iff]
  intro i N
  refine ⟨by rw [hU, hU], fun _ => (def_9_2_c N N.2).2.1⟩

end OR.MachineGames

set_option linter.style.longLine false
#print axioms OR.MachineGames.opp
#print axioms OR.MachineGames.opp_zero
#print axioms OR.MachineGames.opp_one
#print axioms OR.MachineGames.opp_ne
#print axioms OR.MachineGames.opp_opp
#print axioms OR.MachineGames.eq_or_eq_opp
#print axioms OR.MachineGames.MMachine
#print axioms OR.MachineGames.def_9_2_a
#print axioms OR.MachineGames.claim_9_2_a
#print axioms OR.MachineGames.machine_hom_act
#print axioms OR.MachineGames.relabel
#print axioms OR.MachineGames.relabel_act
#print axioms OR.MachineGames.pad
#print axioms OR.MachineGames.pad_act
#print axioms OR.MachineGames.toRMachines
#print axioms OR.MachineGames.mState
#print axioms OR.MachineGames.mPath
#print axioms OR.MachineGames.def_9_2_b
#print axioms OR.MachineGames.def_9_2_b_unique
#print axioms OR.MachineGames.mState_eq_state
#print axioms OR.MachineGames.mPath_congr
#print axioms OR.MachineGames.payoffU
#print axioms OR.MachineGames.payoffU_eq
#print axioms OR.MachineGames.payoffU_congr
#print axioms OR.MachineGames.FinMachine
#print axioms OR.MachineGames.complexity
#print axioms OR.MachineGames.MProfile
#print axioms OR.MachineGames.machinesOf
#print axioms OR.MachineGames.mgU
#print axioms OR.MachineGames.toFinMachine
#print axioms OR.MachineGames.def_9_2_c
#print axioms OR.MachineGames.mgU_update_of_act_eq
#print axioms OR.MachineGames.exists_pad
#print axioms OR.MachineGames.PrintedClause
#print axioms OR.MachineGames.JointlyMonotone
#print axioms OR.MachineGames.printedClause_iff_jointlyMonotone
#print axioms OR.MachineGames.IsMachineGame
#print axioms OR.MachineGames.definition_165_1
#print axioms OR.MachineGames.definition_165_1_nash
#print axioms OR.MachineGames.IsMachineGame.no_better_simpler
#print axioms OR.MachineGames.additiveGame
#print axioms OR.MachineGames.definition_165_1_additive
#print axioms OR.MachineGames.additiveGame_isNE_iff
#print axioms OR.MachineGames.lexMachinePref
#print axioms OR.MachineGames.isPreference_lexMachinePref
#print axioms OR.MachineGames.lexGame
#print axioms OR.MachineGames.strict_lexMachinePref_iff
#print axioms OR.MachineGames.definition_165_1_lex
#print axioms OR.MachineGames.lexGame_isNE_iff
#print axioms OR.MachineGames.payoffGame
#print axioms OR.MachineGames.payoffGame_isNE_iff
#print axioms OR.MachineGames.payoffGame_not_isMachineGame
#print axioms OR.MachineGames.claim_9_2_e
#print axioms OR.MachineGames.pd5U
#print axioms OR.MachineGames.figure_166_1
#print axioms OR.MachineGames.pd5U_minmax
#print axioms OR.MachineGames.tendsto_bellmanSum
#print axioms OR.MachineGames.disc_le_of_bellman
#print axioms OR.MachineGames.disc_eq_of_bellman
#print axioms OR.MachineGames.mStrategies
#print axioms OR.MachineGames.mStrategies_apply
#print axioms OR.MachineGames.mPath_eq_outcome
#print axioms OR.MachineGames.mgU_eq_discValue
#print axioms OR.MachineGames.mStrategies_update
#print axioms OR.MachineGames.mgU_update
#print axioms OR.MachineGames.payoffGame_isNE_of_isNE
#print axioms OR.MachineGames.outcome_machine
#print axioms OR.MachineGames.disc_le_machine
#print axioms OR.MachineGames.four_le_card_of_replicate
#print axioms OR.MachineGames.PDA
#print axioms OR.MachineGames.pdTab
#print axioms OR.MachineGames.pd5U_eq
#print axioms OR.MachineGames.pd5U_abs_le
#print axioms OR.MachineGames.prof2_const
#print axioms OR.MachineGames.pd_ext
#print axioms OR.MachineGames.discValue_eq_discPayoff
#print axioms OR.MachineGames.grimM
#print axioms OR.MachineGames.grimPair
#print axioms OR.MachineGames.grimP
#print axioms OR.MachineGames.allCM
#print axioms OR.MachineGames.allCN
#print axioms OR.MachineGames.mPath_grimPair
#print axioms OR.MachineGames.outcome_allC_grim
#print axioms OR.MachineGames.mgU_grimP
#print axioms OR.MachineGames.example_166_1_i
#print axioms OR.MachineGames.example_166_1_i_sharp
#print axioms OR.MachineGames.example_166_1_ii
#print axioms OR.MachineGames.example_166_1_iii
#print axioms OR.MachineGames.example_166_1
#print axioms OR.MachineGames.pmM
#print axioms OR.MachineGames.pmPair
#print axioms OR.MachineGames.pmP
#print axioms OR.MachineGames.pmState
#print axioms OR.MachineGames.pmState_of_ge
#print axioms OR.MachineGames.pm_cases
#print axioms OR.MachineGames.pmState_succ
#print axioms OR.MachineGames.pmM_out_pmState
#print axioms OR.MachineGames.mPath_pmPair
#print axioms OR.MachineGames.pmV
#print axioms OR.MachineGames.pmE
#print axioms OR.MachineGames.pmGap
#print axioms OR.MachineGames.pmE_out
#print axioms OR.MachineGames.pmE_ge
#print axioms OR.MachineGames.pmGap_pos
#print axioms OR.MachineGames.pmE_nonneg
#print axioms OR.MachineGames.pmV_abs
#print axioms OR.MachineGames.pm_hyp_iff
#print axioms OR.MachineGames.mgU_pmP
#print axioms OR.MachineGames.discValue_pmPair
#print axioms OR.MachineGames.pm_bound
#print axioms OR.MachineGames.pm_four
#print axioms OR.MachineGames.pm_gap
#print axioms OR.MachineGames.pm_le
#print axioms OR.MachineGames.example_166_2_i
#print axioms OR.MachineGames.example_166_2_ii
#print axioms OR.MachineGames.example_166_2_ii_delta
#print axioms OR.MachineGames.pm_pos
#print axioms OR.MachineGames.example_166_2_iii
#print axioms OR.MachineGames.example_166_2_iv
#print axioms OR.MachineGames.allDM
#print axioms OR.MachineGames.allDN
#print axioms OR.MachineGames.example_166_2_iii_boundary
#print axioms OR.MachineGames.example_166_2
#print axioms OR.MachineGames.oppTrigger
#print axioms OR.MachineGames.oppTrigger_state_on
#print axioms OR.MachineGames.oppTrigger_state_off
#print axioms OR.MachineGames.trigPair
#print axioms OR.MachineGames.outcome_trigPair
#print axioms OR.MachineGames.trigPair_deviation
#print axioms OR.MachineGames.claim_9_2_b
#print axioms OR.MachineGames.mkProf
#print axioms OR.MachineGames.mkProf_self
#print axioms OR.MachineGames.mkProf_opp
#print axioms OR.MachineGames.mkProf_eq
#print axioms OR.MachineGames.outcome_update_of_onPath
#print axioms OR.MachineGames.brReward
#print axioms OR.MachineGames.brObj
#print axioms OR.MachineGames.bellmanOp
#print axioms OR.MachineGames.brActions
#print axioms OR.MachineGames.brSlack
#print axioms OR.MachineGames.brState
#print axioms OR.MachineGames.bellmanOp_dist_le
#print axioms OR.MachineGames.bellmanOp_contracting
#print axioms OR.MachineGames.exists_bellman_fixedPoint
#print axioms OR.MachineGames.bellman_fixedPoint_unique
#print axioms OR.MachineGames.brSlack_nonneg
#print axioms OR.MachineGames.mem_brActions_iff
#print axioms OR.MachineGames.exists_brPolicy
#print axioms OR.MachineGames.abs_le_sum_abs
#print axioms OR.MachineGames.br_payoff_le
#print axioms OR.MachineGames.br_payoff_le_value
#print axioms OR.MachineGames.br_payoff_eq
#print axioms OR.MachineGames.br_conserving
#print axioms OR.MachineGames.brMachine
#print axioms OR.MachineGames.outcome_brMachine
#print axioms OR.MachineGames.br_payoff_brMachine
#print axioms OR.MachineGames.update_opp_follows
#print axioms OR.MachineGames.br_isGreatest
#print axioms OR.MachineGames.claim_9_3_b
#print axioms OR.MachineGames.claim_9_3_c_if
#print axioms OR.MachineGames.claim_9_3_c
#print axioms OR.MachineGames.claim_9_3_d
#print axioms OR.MachineGames.bookObj
#print axioms OR.MachineGames.bookM
#print axioms OR.MachineGames.uB
#print axioms OR.MachineGames.followAndZero
#print axioms OR.MachineGames.followAndZero_zero
#print axioms OR.MachineGames.followAndZero_opp
#print axioms OR.MachineGames.outcome_followAndZero
#print axioms OR.MachineGames.brReward_uB
#print axioms OR.MachineGames.claim_9_3_c_book_set_false
#print axioms OR.MachineGames.grim0
#print axioms OR.MachineGames.claim_9_3_c_printed_false
#print axioms OR.MachineGames.discPayoff_lt_of_le
#print axioms OR.MachineGames.UI
#print axioms OR.MachineGames.uI
#print axioms OR.MachineGames.trapM
#print axioms OR.MachineGames.claim_9_3_b_printed_false
#print axioms OR.MachineGames.restrictM
#print axioms OR.MachineGames.restrictM_trans_val
#print axioms OR.MachineGames.claim_9_3_a
#print axioms OR.MachineGames.lemma_168_1
#print axioms OR.MachineGames.abs_u_le_sum
#print axioms OR.MachineGames.exists_brFinMachine
#print axioms OR.MachineGames.lemma_168_2
#print axioms OR.MachineGames.lemma_168_2_br
#print axioms OR.MachineGames.Others
#print axioms OR.MachineGames.othersOf
#print axioms OR.MachineGames.NMachine
#print axioms OR.MachineGames.NFinMachine
#print axioms OR.MachineGames.NProfile
#print axioms OR.MachineGames.nStrat
#print axioms OR.MachineGames.nPath
#print axioms OR.MachineGames.nU
#print axioms OR.MachineGames.nComplexity
#print axioms OR.MachineGames.nPath_eq
#print axioms OR.MachineGames.nStrat_update
#print axioms OR.MachineGames.IsNMachineGame
#print axioms OR.MachineGames.nLexPref
#print axioms OR.MachineGames.isPreference_nLexPref
#print axioms OR.MachineGames.nLexGame
#print axioms OR.MachineGames.strict_nLexPref_iff
#print axioms OR.MachineGames.nLexGame_isNMachineGame
#print axioms OR.MachineGames.nLexGame_isNE_iff
#print axioms OR.MachineGames.B3
#print axioms OR.MachineGames.u3
#print axioms OR.MachineGames.altM
#print axioms OR.MachineGames.constM
#print axioms OR.MachineGames.P3
#print axioms OR.MachineGames.par
#print axioms OR.MachineGames.altM_act
#print axioms OR.MachineGames.outcome_alt
#print axioms OR.MachineGames.outcome_one
#print axioms OR.MachineGames.u3_abs_le
#print axioms OR.MachineGames.u3_lt
#print axioms OR.MachineGames.exercise_169_1
#print axioms OR.MachineGames.str_simPath
#print axioms OR.MachineGames.str_not_nash_of_sim
#print axioms OR.MachineGames.str_cast_app
#print axioms OR.MachineGames.strCast
#print axioms OR.MachineGames.strCast_app
#print axioms OR.MachineGames.strMerge
#print axioms OR.MachineGames.strMerge_val
#print axioms OR.MachineGames.strMergeM
#print axioms OR.MachineGames.lemma_170_1_swapped
#print axioms OR.MachineGames.lemma_170_1
#print axioms OR.MachineGames.str_mState_add
#print axioms OR.MachineGames.str_reduce
#print axioms OR.MachineGames.str_repeat
#print axioms OR.MachineGames.str_no_skip
#print axioms OR.MachineGames.proposition_171_1
#print axioms OR.MachineGames.proposition_171_1_printed_trivial
#print axioms OR.MachineGames.str_exists_repeat
#print axioms OR.MachineGames.cycleStart
#print axioms OR.MachineGames.cycleEnd
#print axioms OR.MachineGames.def_9_3_a
#print axioms OR.MachineGames.str_intro_once
#print axioms OR.MachineGames.str_cycle_once
#print axioms OR.MachineGames.str_reduce2
#print axioms OR.MachineGames.str_cycle_eq
#print axioms OR.MachineGames.claim_9_3_l
#print axioms OR.MachineGames.claim_9_3_k
#print axioms OR.MachineGames.str_fin2
#print axioms OR.MachineGames.claim_9_3_k_pd
#print axioms OR.MachineGames.restartAt
#print axioms OR.MachineGames.IsNashAfterEveryHistory
#print axioms OR.MachineGames.restartAt_nil
#print axioms OR.MachineGames.mState_restartAt
#print axioms OR.MachineGames.claim_9_3_n
#print axioms OR.MachineGames.strAllD
#print axioms OR.MachineGames.restartAt_strAllD
#print axioms OR.MachineGames.strAllD_isNashAfterEveryHistory
#print axioms OR.MachineGames.str_hyp_instance
#print axioms OR.MachineGames.figNext
#print axioms OR.MachineGames.figM
#print axioms OR.MachineGames.figO1
#print axioms OR.MachineGames.figO2
#print axioms OR.MachineGames.fig169M1
#print axioms OR.MachineGames.fig169M2
#print axioms OR.MachineGames.fig169
#print axioms OR.MachineGames.fig169P
#print axioms OR.MachineGames.figSt
#print axioms OR.MachineGames.figSt_val
#print axioms OR.MachineGames.figSt_succ
#print axioms OR.MachineGames.figO1_lt
#print axioms OR.MachineGames.figO2_lt
#print axioms OR.MachineGames.mPath_fig169
#print axioms OR.MachineGames.claim_9_3_e
#print axioms OR.MachineGames.figSt_zero
#print axioms OR.MachineGames.figV
#print axioms OR.MachineGames.figV_zero
#print axioms OR.MachineGames.figV_Q
#print axioms OR.MachineGames.figV_conf
#print axioms OR.MachineGames.figV_dev
#print axioms OR.MachineGames.figV_abs
#print axioms OR.MachineGames.fig_dev_le
#print axioms OR.MachineGames.fig_path_value
#print axioms OR.MachineGames.figO_vals
#print axioms OR.MachineGames.figW1
#print axioms OR.MachineGames.figW2
#print axioms OR.MachineGames.fig_poly
#print axioms OR.MachineGames.fig_pow_k
#print axioms OR.MachineGames.fig_pows
#print axioms OR.MachineGames.fig_D_pos
#print axioms OR.MachineGames.figW1_hyps
#print axioms OR.MachineGames.figW2_hyps
#print axioms OR.MachineGames.fig_o_lt
#print axioms OR.MachineGames.fig_o_lt'
#print axioms OR.MachineGames.claim_9_3_f
#print axioms OR.MachineGames.claim_9_3_f_exists
#print axioms OR.MachineGames.fig169M1'
#print axioms OR.MachineGames.figPi
#print axioms OR.MachineGames.figPi_val
#print axioms OR.MachineGames.figNext_val
#print axioms OR.MachineGames.fig169M1'_trans_val
#print axioms OR.MachineGames.figPi_out
#print axioms OR.MachineGames.figPi_trans
#print axioms OR.MachineGames.fig169N1'
#print axioms OR.MachineGames.claim_9_3_g
#print axioms OR.MachineGames.figW2_base
#print axioms OR.MachineGames.figN2
#print axioms OR.MachineGames.str_outcome_pd
#print axioms OR.MachineGames.claim_9_3_h
#print axioms OR.MachineGames.claim_9_3_j
#print axioms OR.MachineGames.lex_card_le
#print axioms OR.MachineGames.lex_bellman
#print axioms OR.MachineGames.lex_nash_of_values
#print axioms OR.MachineGames.brReward_pd
#print axioms OR.MachineGames.lexM
#print axioms OR.MachineGames.lexPair
#print axioms OR.MachineGames.lexP
#print axioms OR.MachineGames.lexSt
#print axioms OR.MachineGames.lexSt_ge
#print axioms OR.MachineGames.lexSt_succ
#print axioms OR.MachineGames.lexO
#print axioms OR.MachineGames.lex_run
#print axioms OR.MachineGames.lexW
#print axioms OR.MachineGames.lexV
#print axioms OR.MachineGames.lexNum
#print axioms OR.MachineGames.lex_slack
#print axioms OR.MachineGames.lexNum_out
#print axioms OR.MachineGames.lexNum_pos
#print axioms OR.MachineGames.figure_173_1
#print axioms OR.MachineGames.lex_hs
#print axioms OR.MachineGames.lexP_isNE
#print axioms OR.MachineGames.exercise_173_1_a
#print axioms OR.MachineGames.exercise_173_2
#print axioms OR.MachineGames.lex_outcome_const
#print axioms OR.MachineGames.lex_pd0
#print axioms OR.MachineGames.lex_pdTab_D
#print axioms OR.MachineGames.lex_allD_outcome
#print axioms OR.MachineGames.claim_9_4_d
#print axioms OR.MachineGames.lexM2
#print axioms OR.MachineGames.lexPair2
#print axioms OR.MachineGames.lexP2
#print axioms OR.MachineGames.lexSt_succ2
#print axioms OR.MachineGames.lex_run2
#print axioms OR.MachineGames.lexW2
#print axioms OR.MachineGames.mgU_lexP2
#print axioms OR.MachineGames.lexDevSt
#print axioms OR.MachineGames.lexDevSt_succ
#print axioms OR.MachineGames.lexM2_state_rep
#print axioms OR.MachineGames.lexX
#print axioms OR.MachineGames.lexP2_allD
#print axioms OR.MachineGames.exercise_173_1_b
#print axioms OR.MachineGames.giftM
#print axioms OR.MachineGames.giftPair
#print axioms OR.MachineGames.giftP
#print axioms OR.MachineGames.giftSt
#print axioms OR.MachineGames.giftSt_cases
#print axioms OR.MachineGames.giftSt_succ
#print axioms OR.MachineGames.gift_run
#print axioms OR.MachineGames.giftW
#print axioms OR.MachineGames.giftV
#print axioms OR.MachineGames.giftσ
#print axioms OR.MachineGames.giftNum
#print axioms OR.MachineGames.gift_slack
#print axioms OR.MachineGames.giftNum_σ
#print axioms OR.MachineGames.giftNum_pos
#print axioms OR.MachineGames.giftP_isNE
#print axioms OR.MachineGames.claim_9_4_h
#print axioms OR.MachineGames.giftP_cycleStart
#print axioms OR.MachineGames.claim_9_4_f_one_one
#print axioms OR.MachineGames.claim_9_4_g
#print axioms OR.MachineGames.claim_9_4_i
#print axioms OR.MachineGames.claim_9_4_a
#print axioms OR.MachineGames.lexCycle
#print axioms OR.MachineGames.lexP_cycle
#print axioms OR.MachineGames.claim_9_4_c
#print axioms OR.MachineGames.claim_9_4_b_special
#print axioms OR.MachineGames.claim_9_4_e
#print axioms OR.MachineGames.cycSt
#print axioms OR.MachineGames.cycSt_lt
#print axioms OR.MachineGames.cycSt_of_lt
#print axioms OR.MachineGames.cycSt_add
#print axioms OR.MachineGames.cycSt_succ
#print axioms OR.MachineGames.cycStF
#print axioms OR.MachineGames.cycNext
#print axioms OR.MachineGames.cycNext_val
#print axioms OR.MachineGames.cycM
#print axioms OR.MachineGames.cycPair
#print axioms OR.MachineGames.cycP
#print axioms OR.MachineGames.cyc_run
#print axioms OR.MachineGames.cycC
#print axioms OR.MachineGames.cycV
#print axioms OR.MachineGames.cyc_geom_pos
#print axioms OR.MachineGames.cyc_geom_mul
#print axioms OR.MachineGames.cyc_shift
#print axioms OR.MachineGames.cycC_bellman
#print axioms OR.MachineGames.cycC_add
#print axioms OR.MachineGames.cycC_add_mul
#print axioms OR.MachineGames.cycV_cycSt
#print axioms OR.MachineGames.cycV_zero
#print axioms OR.MachineGames.cycV_bellman
#print axioms OR.MachineGames.cycRew
#print axioms OR.MachineGames.cycRew_add
#print axioms OR.MachineGames.cycRew_of_lt
#print axioms OR.MachineGames.cycSt_ge
#print axioms OR.MachineGames.cyc_slack
#print axioms OR.MachineGames.cyc_window
#print axioms OR.MachineGames.cycC_bounds
#print axioms OR.MachineGames.cyc_main
#print axioms OR.MachineGames.cyc_intro
#print axioms OR.MachineGames.cyc_sep
#print axioms OR.MachineGames.cyc_bernoulli
#print axioms OR.MachineGames.cycZero
#print axioms OR.MachineGames.cycPair_sym
#print axioms OR.MachineGames.cyc_isNE_sym
#print axioms OR.MachineGames.cycSt_K_add
#print axioms OR.MachineGames.cyc_word_min
#print axioms OR.MachineGames.pdTab_diag_ge
#print axioms OR.MachineGames.pdTab_dev_ge
#print axioms OR.MachineGames.lexBO
#print axioms OR.MachineGames.lexBP
#print axioms OR.MachineGames.lexBP_isNE
#print axioms OR.MachineGames.lexBP_cycle
#print axioms OR.MachineGames.claim_9_4_b
#print axioms OR.MachineGames.cycC_run
#print axioms OR.MachineGames.gift_key
#print axioms OR.MachineGames.gift_thr
#print axioms OR.MachineGames.giftO0
#print axioms OR.MachineGames.giftO1
#print axioms OR.MachineGames.giftPun0
#print axioms OR.MachineGames.giftPun1
#print axioms OR.MachineGames.giftGP
#print axioms OR.MachineGames.pdTab_nonneg
#print axioms OR.MachineGames.gift_sum
#print axioms OR.MachineGames.cycV_K0
#print axioms OR.MachineGames.giftO_vals
#print axioms OR.MachineGames.gift_pos0
#print axioms OR.MachineGames.gift_pos1
#print axioms OR.MachineGames.giftO_flip
#print axioms OR.MachineGames.giftGP_isNE
#print axioms OR.MachineGames.claim_9_4_f
#print axioms OR.MachineGames.u174
#print axioms OR.MachineGames.figure_174_2
#print axioms OR.MachineGames.mkProf_zero_eq
#print axioms OR.MachineGames.mkProf_one_eq
#print axioms OR.MachineGames.u174_abs_le
#print axioms OR.MachineGames.exercise_174_1_a
#print axioms OR.MachineGames.brReward_174
#print axioms OR.MachineGames.pm_run
#print axioms OR.MachineGames.exV
#print axioms OR.MachineGames.ex_slack_out
#print axioms OR.MachineGames.ex_slack_pos
#print axioms OR.MachineGames.ex_slack_nonneg
#print axioms OR.MachineGames.pmP_isNE_174
#print axioms OR.MachineGames.strAllD_isNE_174
#print axioms OR.MachineGames.exercise_174_1_b_special
#print axioms OR.MachineGames.exercise_174_1_b
#print axioms OR.MachineGames.Term174
#print axioms OR.MachineGames.termOf
#print axioms OR.MachineGames.uExt
#print axioms OR.MachineGames.exercise_174_1_c_strategicForm
#print axioms OR.MachineGames.EMachine
#print axioms OR.MachineGames.EFinMachine
#print axioms OR.MachineGames.EProfile
#print axioms OR.MachineGames.toMM
#print axioms OR.MachineGames.toMP
#print axioms OR.MachineGames.eU
#print axioms OR.MachineGames.ext_run
#print axioms OR.MachineGames.IsExtLexNE
#print axioms OR.MachineGames.toMP_update
#print axioms OR.MachineGames.isExtLexNE_of_lex
#print axioms OR.MachineGames.extK
#print axioms OR.MachineGames.extAllB
#print axioms OR.MachineGames.toMP_extAllB
#print axioms OR.MachineGames.fromMM1
#print axioms OR.MachineGames.toMM_fromMM1
#print axioms OR.MachineGames.ext_eq_K
#print axioms OR.MachineGames.ext_c_le
#print axioms OR.MachineGames.ext_value
#print axioms OR.MachineGames.extMergeM
#print axioms OR.MachineGames.ext_merge
#print axioms OR.MachineGames.ext_terms
#print axioms OR.MachineGames.ext_dev_eU
#print axioms OR.MachineGames.ext_both_eU
#print axioms OR.MachineGames.ext_pos
#print axioms OR.MachineGames.ext_unique
#print axioms OR.MachineGames.exercise_174_1_c
#print axioms OR.MachineGames.claim_9_4_j
#print axioms OR.MachineGames.arbB
#print axioms OR.MachineGames.arbU
#print axioms OR.MachineGames.arbSim
#print axioms OR.MachineGames.arb_run
#print axioms OR.MachineGames.arb_sim
#print axioms OR.MachineGames.arbSim_update
#print axioms OR.MachineGames.arbRestrict
#print axioms OR.MachineGames.arbSim_restrict
#print axioms OR.MachineGames.arb_restrict_run
#print axioms OR.MachineGames.arbExt
#print axioms OR.MachineGames.arbSim_ext
#print axioms OR.MachineGames.arbUndominated
#print axioms OR.MachineGames.arbUndominated_of_nash
#print axioms OR.MachineGames.arbUndominated_restrict
#print axioms OR.MachineGames.arbDom
#print axioms OR.MachineGames.arbPref
#print axioms OR.MachineGames.isPreference_arbPref
#print axioms OR.MachineGames.arbGame
#print axioms OR.MachineGames.arbGame_isMachineGame
#print axioms OR.MachineGames.arbGame_nash
#print axioms OR.MachineGames.arb_reduce
#print axioms OR.MachineGames.arbRanges
#print axioms OR.MachineGames.arbRanges_finite
#print axioms OR.MachineGames.lemma_170_1_arbitrary
#print axioms OR.MachineGames.proposition_171_1_arbitrary
#print axioms OR.MachineGames.claim_9_3_k_arbitrary
#print axioms OR.MachineGames.claim_9_3_l_arbitrary
#print axioms OR.MachineGames.claim_9_3_n_arbitrary
#print axioms OR.MachineGames.lemma_168_2_arbitrary_complexity
#print axioms OR.MachineGames.arb_discPayoff_le_of_eq
#print axioms OR.MachineGames.arb_outcome_update_of_le
#print axioms OR.MachineGames.arbCount
#print axioms OR.MachineGames.arbCount_state
#print axioms OR.MachineGames.arbCount_act
#print axioms OR.MachineGames.arb_dev_le
#print axioms OR.MachineGames.lemma_168_2_arbitrary
#print axioms OR.MachineGames.arbZeroU
#print axioms OR.MachineGames.arbConstP
#print axioms OR.MachineGames.arb_hyp_instance
