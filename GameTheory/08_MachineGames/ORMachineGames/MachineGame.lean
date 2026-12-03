/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORRepeatedGames.NashFolk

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
