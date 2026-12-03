/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORMachineGames.MachineGame
import Mathlib.Topology.Order.IntermediateValue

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
