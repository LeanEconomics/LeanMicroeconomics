/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORShapleyValue.RandomProposer

/-!
# The random-proposer game with ejection as a stochastic extensive game (O&R, p. 296)

**Exercise 296.1(a), (c)**: subgame perfection of the stationary profile in a model of the game
itself, with chance moves.

* **Histories.** A period is recorded as an `RPEvent`: the active set `S`, the proposer `i` (a
  chance move, uniform on `S`), the proposal `y`, the answers of all players and the chance move
  after a rejection (`stay = true`: the active set stays `S`, probability `ρ`; `stay = false`:
  `i` is ejected with payoff `v({i})`, probability `1 − ρ`). A history is the list of past
  periods (latest first).
* **Strategies** (`RPStrategy`) are pure and depend on the whole history: a player proposes
  `propose h S` when he is the proposer at active set `S` after history `h`, and answers
  `respond h S i y` to the proposal `y` of `i`. (Within a period the answer does not depend on
  the earlier answers of that period: the outcome only depends on whether all accept, and against
  the stationary profile the earlier answers are a function of `(h, S, i, y)`.)
* **Expected payoffs.** `rpPay σ F T h S k` is player `k`'s expected payoff over the next `T`
  periods from the start of a period with active set `S` after history `h`, a play still running
  after `T` periods being assigned `F h' S' k` (chance moves averaged with their probabilities:
  `1/|S|` per proposer, `ρ` and `1 − ρ` after a rejection). There is no discounting.
* **The stationary profile** (`rpStationary`): `i` proposes `x^{S,i}`, `j` accepts iff the offer
  is at least `ρ x^S_j + (1 − ρ) x^{S∖{i}}_j`.

Results, for a collection `x` meeting (a)'s conditions, `0 ≤ ρ ≤ 1` and
`v(S ∪ {i}) ≥ v(S) + v({i})`:

* every node: at a proposer's node and at a responder's node (any proposal, on or off the path),
  no deviation over finitely many periods (arbitrary history-dependent strategies, then the
  stationary continuation) gains (`rp_proposer_node`, `rp_responder_node`); from the start of
  every period after every history, `rpPay` of any deviation with the stationary continuation
  `x^S` after `T` periods is at most `x^S_k` (`rp_deviation_le`);
* infinite deviations (`ρ < 1`): play is cut off with probability at most `rpTail ρ (|S|−1) T`,
  which tends to `0` (`rpTail_tendsto`), so for any fallback bounded above the expected payoff of
  any deviation over `T` periods is eventually at most `x^S_k + ε` (`rp_deviation_eventually`,
  and `rp_deviation_eventually_zero` with fallback `0`): no strategy, whatever its dependence on
  the history, gains in the limit (`exercise_296_1_a_spe`);
* on the path every proposal is accepted at once, the expected payoff is `x^S` for every horizon
  `T ≥ 1` (`rpPay_stationary`), and with the Shapley collection of (b) it is `φₖ(N, v)`
  (`exercise_296_1_c_spe`);
* the hypotheses: `v(S) ≥ 0` is never used; superadditivity at `(S, i)` is necessary for the
  stationary profile (with `ρ < 1`, if `v(S) < v(S∖{i}) + v({i})` then proposing a vector that is
  rejected gives the proposer more than `x^{S,i}_i`: `exercise_296_1_a_needs_superadditive`).

What is not formalised: the probability measure on infinite plays (the expected payoff of an
infinite play is taken as the limit of the `T`-period expected payoffs, which is what the
eventual bound controls), mixed or behaviour strategies (O&R's subgame perfect equilibrium in
extensive games with chance moves, §6.3.1, uses pure strategies), and part (e) (that every
stationary SPE has payoffs `φ`), for which only `exercise_296_1_e_unique` is proved.
-/

namespace OR.ShapleyValue

universe u

open OR.Core

variable {U : Type u} [DecidableEq U]

/-- **Exercise 296.1** (O&R, p. 296). The record of one period of the random-proposer game:
the active set, the proposer, the proposal, everybody's answer, and the chance move after a
rejection (`stay`: the active set stays, otherwise the proposer is ejected). -/
structure RPEvent (U : Type u) where
  /-- The active set `S` of the period. -/
  active : Finset U
  /-- The proposer, chosen by chance uniformly from `S`. -/
  proposer : U
  /-- The proposal. -/
  offer : U → ℝ
  /-- The answers (`true` = accept). -/
  answers : U → Bool
  /-- After a rejection: `true` if the active set stays, `false` if the proposer is ejected. -/
  stay : Bool

/-- **Exercise 296.1** (O&R, p. 296). A pure strategy in the random-proposer game: the proposal
at active set `S` after history `h` (latest period first), and the answer to `i`'s proposal `y`
at `S` after `h`. -/
structure RPStrategy (U : Type u) where
  /-- The proposal made when proposing at active set `S` after history `h`. -/
  propose : List (RPEvent U) → Finset U → U → ℝ
  /-- The answer to the proposal `y` of `i` at active set `S` after history `h`. -/
  respond : List (RPEvent U) → Finset U → U → (U → ℝ) → Bool

/-- **Exercise 296.1** (O&R, p. 296). Player `k`'s payoff at the node where `i` has proposed `y`
at active set `S` after history `h`, when the players answer by `σ` and `W` gives `k`'s expected
payoff from the start of the next period: `yₖ` if all other active players accept; after a
rejection `W` at `S` with probability `ρ`, and with probability `1 − ρ` the proposer is ejected
(payoff `v({k})` if `k` is the proposer, `W` at `S ∖ {i}` otherwise). -/
noncomputable def rpOutcome (G : TUGame U) (ρ : ℝ) (σ : U → RPStrategy U)
    (W : List (RPEvent U) → Finset U → U → ℝ) (h : List (RPEvent U)) (S : Finset U)
    (i : U) (y : U → ℝ) (k : U) : ℝ :=
  if ∀ j ∈ S.erase i, (σ j).respond h S i y = true then y k
  else ρ * W (⟨S, i, y, fun j => (σ j).respond h S i y, true⟩ :: h) S k +
    (1 - ρ) * (if i = k then G.v {k}
      else W (⟨S, i, y, fun j => (σ j).respond h S i y, false⟩ :: h) (S.erase i) k)

/-- **Exercise 296.1** (O&R, p. 296). Player `k`'s expected payoff over the next `T` periods
from the start of a period with active set `S` after history `h`, under the profile `σ`; a play
still running after `T` periods gets `F`. The proposer is uniform on `S`. -/
noncomputable def rpPay (G : TUGame U) (ρ : ℝ) (σ : U → RPStrategy U)
    (F : List (RPEvent U) → Finset U → U → ℝ) :
    ℕ → List (RPEvent U) → Finset U → U → ℝ
  | 0, h, S, k => F h S k
  | T + 1, h, S, k => (1 / (S.card : ℝ)) *
      ∑ i ∈ S, rpOutcome G ρ σ (rpPay G ρ σ F T) h S i ((σ i).propose h S) k

/-- **Exercise 296.1** (O&R, p. 296). The stationary profile of (a): player `j` proposes
`x^{S,j}` at `S` and accepts `i`'s proposal `y` iff `yⱼ ≥ ρ x^S_j + (1 − ρ) x^{S∖{i}}_j`,
whatever the history. -/
noncomputable def rpStationary (ρ : ℝ) (x : Finset U → U → U → ℝ) (j : U) : RPStrategy U where
  propose := fun _ S => x S j
  respond := fun _ S i y => decide (rejectValue ρ x S i j ≤ y j)

/-- The stationary continuation value `x^S_k` as a fallback (independent of the history). -/
noncomputable def rpStatValue (x : Finset U → U → U → ℝ) :
    List (RPEvent U) → Finset U → U → ℝ :=
  fun _ S k => avgProposal x S k

/-- **Exercise 296.1(a)** (O&R, p. 296), the proposer's node. If `k` proposes any `S`-feasible
`y` while the others follow the stationary profile and `k`'s continuation payoff is at most
`x^{S'}_k` at every later period start, then `k` gets at most `x^{S,k}_k`, his payoff from
proposing `x^{S,k}` (which is accepted). -/
theorem rp_proposer_node {G : TUGame U} {ρ : ℝ} {x : Finset U → U → U → ℝ}
    (hsup : ∀ S ⊆ G.N, ∀ i ∈ G.N, i ∉ S → G.v S + G.v {i} ≤ G.v (insert i S))
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hx : IsHMCFamily G ρ x) {k : U} (τ : RPStrategy U)
    {W : List (RPEvent U) → Finset U → U → ℝ} {S : Finset U} (hS : S ⊆ G.N) (hk : k ∈ S)
    (hW : ∀ h', W h' S k ≤ avgProposal x S k) (h : List (RPEvent U)) {y : U → ℝ}
    (hy : G.IsSFeasible S y) :
    rpOutcome G ρ (Function.update (rpStationary ρ x) k τ) W h S k y k ≤ x S k k ∧
      rpOutcome G ρ (rpStationary ρ x) W h S k (x S k) k = x S k k := by
  have hacc0 := exercise_296_1_a_accepted hx hS hk
  have hprop := (exercise_296_1_a_proposer hsup hρ1 hx hS hk).2 y hy
  have hresp : ∀ j ∈ S.erase k, (Function.update (rpStationary ρ x) k τ j).respond h S k y =
      decide (rejectValue ρ x S k j ≤ y j) := fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rfl
  refine ⟨?_, ?_⟩
  · unfold rpOutcome
    split_ifs with hacc hkk
    · have hall : ∀ j ∈ S.erase k, rejectValue ρ x S k j ≤ y j := fun j hj => by
        have := hacc j hj
        rw [hresp j hj] at this
        exact of_decide_eq_true this
      unfold proposerPayoff at hprop
      rwa [ite_eq_left_of_eq_true _ _ (eq_true hall)] at hprop
    · have hnot : ¬ ∀ j ∈ S.erase k, rejectValue ρ x S k j ≤ y j := fun hall =>
        hacc fun j hj => by rw [hresp j hj]; exact decide_eq_true (hall j hj)
      unfold proposerPayoff at hprop
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), proposerRejectValue] at hprop
      have h1 := mul_le_mul_of_nonneg_left
        (hW (⟨S, k, y, fun j => (Function.update (rpStationary ρ x) k τ j).respond h S k y,
          true⟩ :: h)) hρ0
      linarith
    · exact absurd rfl hkk
  · unfold rpOutcome
    have hall : ∀ j ∈ S.erase k, (rpStationary ρ x j).respond h S k (x S k) = true :=
      fun j hj => decide_eq_true (hacc0 j hj)
    rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]

/-- **Exercise 296.1(a)** (O&R, p. 296), a responder's node. After ANY proposal `y` of `i ≠ k`
at `S` (on or off the path), if `k` answers by `τ` while the others follow the stationary
profile, and `k`'s continuation payoff is at most `x^{S'}_k` at every later period start, then
`k` gets at most what the stationary profile gives him at that node. -/
theorem rp_responder_node {G : TUGame U} {ρ : ℝ} {x : Finset U → U → U → ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {k : U} (τ : RPStrategy U)
    {W : List (RPEvent U) → Finset U → U → ℝ} {S : Finset U} {i : U} (hik : i ≠ k)
    (hW : ∀ h', W h' S k ≤ avgProposal x S k)
    (hW' : ∀ h', W h' (S.erase i) k ≤ avgProposal x (S.erase i) k)
    (h : List (RPEvent U)) (y : U → ℝ) (hk : k ∈ S) :
    rpOutcome G ρ (Function.update (rpStationary ρ x) k τ) W h S i y k ≤
      rpOutcome G ρ (rpStationary ρ x) (rpStatValue x) h S i y k := by
  have hkS : k ∈ S.erase i := Finset.mem_erase.2 ⟨hik.symm, hk⟩
  have hoth : ∀ j ∈ S.erase i, j ≠ k →
      (Function.update (rpStationary ρ x) k τ j).respond h S i y =
        (rpStationary ρ x j).respond h S i y := fun j _ hjk => by
    rw [Function.update_of_ne hjk]
  set A := fun j => (Function.update (rpStationary ρ x) k τ j).respond h S i y
  have hrej : ρ * W (⟨S, i, y, A, true⟩ :: h) S k + (1 - ρ) * W (⟨S, i, y, A, false⟩ :: h)
      (S.erase i) k ≤ rejectValue ρ x S i k := by
    have h1 := mul_le_mul_of_nonneg_left (hW (⟨S, i, y, A, true⟩ :: h)) hρ0
    have h2 := mul_le_mul_of_nonneg_left (hW' (⟨S, i, y, A, false⟩ :: h))
      (by linarith : (0 : ℝ) ≤ 1 - ρ)
    rw [rejectValue]
    linarith
  have hstat : rpOutcome G ρ (rpStationary ρ x) (rpStatValue x) h S i y k =
      if ∀ j ∈ S.erase i, (rpStationary ρ x j).respond h S i y = true then y k
      else rejectValue ρ x S i k := by
    unfold rpOutcome
    simp only [hik, ↓reduceIte, rpStatValue, rejectValue]
  rw [hstat]
  unfold rpOutcome
  simp only [hik, ↓reduceIte]
  by_cases hothers : ∀ j ∈ S.erase i, j ≠ k → (rpStationary ρ x j).respond h S i y = true
  · by_cases hkacc : rejectValue ρ x S i k ≤ y k
    · have hall : ∀ j ∈ S.erase i, (rpStationary ρ x j).respond h S i y = true := by
        intro j hj
        by_cases hjk : j = k
        · subst hjk
          exact decide_eq_true hkacc
        · exact hothers j hj hjk
      rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
      split_ifs
      · exact le_rfl
      · linarith
    · have hnot : ¬ ∀ j ∈ S.erase i, (rpStationary ρ x j).respond h S i y = true :=
        fun hall => hkacc (of_decide_eq_true (hall k hkS))
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
      split_ifs
      · linarith
      · exact hrej
  · have hnot : ¬ ∀ j ∈ S.erase i, (rpStationary ρ x j).respond h S i y = true :=
      fun hall => hothers fun j hj _ => hall j hj
    have hnot' : ¬ ∀ j ∈ S.erase i, A j = true := by
      intro hall
      apply hothers
      intro j hj hjk
      rw [← hoth j hj hjk]
      exact hall j hj
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot')]
    exact hrej

/-- **Exercise 296.1(a)** (O&R, p. 296), deviations over finitely many periods. From the start of
every period, after every history, at every active set `S ⊆ N` containing `k`: if `k` follows an
arbitrary (history-dependent) strategy `τ` with `S`-feasible proposals for `T` periods and the
stationary continuation value applies afterwards, while the others follow the stationary
profile, his expected payoff is at most `x^S_k`. -/
theorem rp_deviation_le {G : TUGame U} {ρ : ℝ} {x : Finset U → U → U → ℝ}
    (hsup : ∀ S ⊆ G.N, ∀ i ∈ G.N, i ∉ S → G.v S + G.v {i} ≤ G.v (insert i S))
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hx : IsHMCFamily G ρ x) {k : U} (τ : RPStrategy U)
    (hτ : ∀ h S, S ⊆ G.N → k ∈ S → G.IsSFeasible S (τ.propose h S)) (T : ℕ) :
    ∀ h S, S ⊆ G.N → k ∈ S →
      rpPay G ρ (Function.update (rpStationary ρ x) k τ) (rpStatValue x) T h S k ≤
        avgProposal x S k := by
  induction T with
  | zero => intro h S _ _; exact le_rfl
  | succ T ih =>
    intro h S hS hk
    have hterm : ∀ i ∈ S, rpOutcome G ρ (Function.update (rpStationary ρ x) k τ)
        (rpPay G ρ (Function.update (rpStationary ρ x) k τ) (rpStatValue x) T) h S i
        ((Function.update (rpStationary ρ x) k τ i).propose h S) k ≤ x S i k := by
      intro i hi
      by_cases hik : i = k
      · subst hik
        rw [Function.update_self]
        exact (rp_proposer_node hsup hρ0 hρ1 hx τ hS hi (fun h' => ih h' S hS hi) h
          (hτ h S hS hi)).1
      · rw [Function.update_of_ne hik]
        have hle := rp_responder_node (G := G) hρ0 hρ1 τ hik (fun h' => ih h' S hS hk)
          (fun h' => ih h' (S.erase i) ((Finset.erase_subset i S).trans hS)
            (Finset.mem_erase.2 ⟨Ne.symm hik, hk⟩)) h (x S i) hk
        have hacc := exercise_296_1_a_accepted hx hS hi
        have hall : ∀ j ∈ S.erase i, (rpStationary ρ x j).respond h S i (x S i) = true :=
          fun j hj => decide_eq_true (hacc j hj)
        have hst : rpOutcome G ρ (rpStationary ρ x) (rpStatValue x) h S i (x S i) k =
            x S i k := by
          unfold rpOutcome
          rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
        rw [hst] at hle
        exact hle
    have hnn : (0 : ℝ) ≤ 1 / (S.card : ℝ) := by positivity
    simp only [rpPay]
    rw [avgProposal]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hnn

/-- **Exercise 296.1(a)** (O&R, p. 296), the path of the stationary profile: every proposal is
accepted in the first period, so for every horizon `T ≥ 1`, history and fallback the expected
payoff of `k ∈ S` from a period start with active set `S ⊆ N` is `x^S_k`. -/
theorem rpPay_stationary {G : TUGame U} {ρ : ℝ} {x : Finset U → U → U → ℝ}
    (hx : IsHMCFamily G ρ x) (F : List (RPEvent U) → Finset U → U → ℝ) (T : ℕ)
    (h : List (RPEvent U)) {S : Finset U} (hS : S ⊆ G.N) (k : U) :
    rpPay G ρ (rpStationary ρ x) F (T + 1) h S k = avgProposal x S k := by
  simp only [rpPay, avgProposal]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hacc := exercise_296_1_a_accepted hx hS hi
  have hall : ∀ j ∈ S.erase i, (rpStationary ρ x j).respond h S i (x S i) = true :=
    fun j hj => decide_eq_true (hacc j hj)
  unfold rpOutcome
  exact ite_eq_left_of_eq_true _ _ (eq_true hall)

/-! ### Plays that do not end: the cut-off probability -/

/-- **Exercise 296.1** (O&R, p. 296). A bound on the probability that a play from a period start
with `n + 1` active players is still running after `T` periods: `1` for `T = 0`; `0` after one
period with a single active player (his proposal needs no acceptance); otherwise a rejection
keeps the active set with probability `ρ` and ejects someone with probability `1 − ρ`. -/
noncomputable def rpTail (ρ : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, T + 1 => ρ * rpTail ρ (n + 1) T + (1 - ρ) * rpTail ρ n T

omit [DecidableEq U] in
/-- `0 ≤ rpTail ρ n T ≤ 1` for `0 ≤ ρ ≤ 1`. -/
theorem rpTail_mem {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∀ T n, 0 ≤ rpTail ρ n T ∧ rpTail ρ n T ≤ 1 := by
  intro T
  induction T with
  | zero => intro n; cases n <;> simp [rpTail]
  | succ T ih =>
    intro n
    cases n with
    | zero => simp [rpTail]
    | succ n =>
      simp only [rpTail]
      obtain ⟨a0, a1⟩ := ih (n + 1)
      obtain ⟨b0, b1⟩ := ih n
      have h1 : 0 ≤ 1 - ρ := by linarith
      constructor
      · positivity
      · nlinarith [mul_le_mul_of_nonneg_left a1 hρ0, mul_le_mul_of_nonneg_left b1 h1]

omit [DecidableEq U] in
/-- **Exercise 296.1** (O&R, p. 296). For `0 ≤ ρ < 1` the cut-off bound tends to `0`: play ends
with probability one. -/
theorem rpTail_tendsto {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (n : ℕ) :
    Filter.Tendsto (rpTail ρ n) Filter.atTop (nhds 0) := by
  induction n with
  | zero =>
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨1, fun T hT => ?_⟩
    obtain ⟨T', rfl⟩ := Nat.exists_eq_add_of_le hT
    rw [add_comm]
    simp [rpTail, hε]
  | succ n ih =>
    rw [Metric.tendsto_atTop] at ih ⊢
    intro ε hε
    obtain ⟨T0, hT0⟩ := ih (ε / 2) (by linarith)
    obtain ⟨m0, hm0⟩ := exists_pow_lt_of_lt_one (by linarith : (0 : ℝ) < ε / 2) hρ1
    have hmem := rpTail_mem hρ0 hρ1.le
    have hstep : ∀ m, rpTail ρ (n + 1) (T0 + m) ≤ ρ ^ m + ε / 2 := by
      intro m
      induction m with
      | zero =>
        have := (hmem T0 (n + 1)).2
        simp only [add_zero, pow_zero]
        linarith
      | succ m ihm =>
        have he : rpTail ρ n (T0 + m) ≤ ε / 2 := by
          have := hT0 (T0 + m) (Nat.le_add_right _ _)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (hmem _ _).1] at this
          exact this.le
        rw [← add_assoc]
        simp only [rpTail]
        have h1 : 0 ≤ 1 - ρ := by linarith
        rw [pow_succ]
        nlinarith [mul_le_mul_of_nonneg_left ihm hρ0, mul_le_mul_of_nonneg_left he h1]
    refine ⟨T0 + m0, fun T hT => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hT
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hmem _ _).1, add_assoc]
    have hpow : ρ ^ (m0 + m) ≤ ρ ^ m0 := pow_le_pow_of_le_one hρ0 hρ1.le (Nat.le_add_right _ _)
    linarith [hstep (m0 + m)]

/-- **Exercise 296.1** (O&R, p. 296). Changing the payoff of unfinished plays: if `F ≤ F' + M`
(`M ≥ 0`) at every period start with `S ⊆ N` and `k ∈ S`, then for any profile `σ` the
`T`-period payoffs satisfy `rpPay F ≤ rpPay F' + M · rpTail ρ (|S| − 1) T` (a play is cut off
with probability at most `rpTail`). -/
theorem rpPay_le_of_fallback {G : TUGame U} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (σ : U → RPStrategy U) {F F' : List (RPEvent U) → Finset U → U → ℝ} {M : ℝ} (hM : 0 ≤ M)
    {k : U} (hF : ∀ h S, S ⊆ G.N → k ∈ S → F h S k ≤ F' h S k + M) (T : ℕ) :
    ∀ h S, S ⊆ G.N → k ∈ S → rpPay G ρ σ F T h S k ≤
      rpPay G ρ σ F' T h S k + M * rpTail ρ (S.card - 1) T := by
  have hmem := rpTail_mem hρ0 hρ1
  induction T with
  | zero => intro h S hS hk; simpa [rpPay, rpTail] using hF h S hS hk
  | succ T ih =>
    intro h S hS hk
    have hpos : 0 < S.card := Finset.card_pos.2 ⟨k, hk⟩
    have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hb0 := (hmem (T + 1) (S.card - 1)).1
    have key : ∀ i ∈ S, rpOutcome G ρ σ (rpPay G ρ σ F T) h S i ((σ i).propose h S) k ≤
        rpOutcome G ρ σ (rpPay G ρ σ F' T) h S i ((σ i).propose h S) k +
          M * rpTail ρ (S.card - 1) (T + 1) := by
      intro i hi
      unfold rpOutcome
      by_cases hacc : ∀ j ∈ S.erase i, (σ j).respond h S i ((σ i).propose h S) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hacc), ite_eq_left_of_eq_true _ _ (eq_true hacc)]
        nlinarith [mul_nonneg hM hb0]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hacc),
          ite_eq_right_of_eq_false _ _ (eq_false hacc)]
        obtain ⟨j0, hj0⟩ : (S.erase i).Nonempty := by
          by_contra hne
          rw [Finset.not_nonempty_iff_eq_empty] at hne
          exact hacc fun j hj => absurd hj (by rw [hne]; exact Finset.notMem_empty j)
        have hcard : (S.erase i).card = S.card - 1 := Finset.card_erase_of_mem hi
        have hcpos : 0 < (S.erase i).card := Finset.card_pos.2 ⟨j0, hj0⟩
        obtain ⟨n, hn⟩ : ∃ n, S.card - 1 = n + 1 := ⟨S.card - 1 - 1, by omega⟩
        have hn' : (S.erase i).card - 1 = n := by omega
        rw [hn]
        simp only [rpTail]
        set A := fun j => (σ j).respond h S i ((σ i).propose h S)
        set y := (σ i).propose h S
        have h1 := ih (⟨S, i, y, A, true⟩ :: h) S hS hk
        rw [hn] at h1
        have hr : 0 ≤ 1 - ρ := by linarith
        have hbn := (hmem T n).1
        have hbn1 := (hmem T (n + 1)).1
        by_cases hik : i = k
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hik), ite_eq_left_of_eq_true _ _ (eq_true hik)]
          nlinarith [mul_le_mul_of_nonneg_left h1 hρ0, mul_nonneg hr (mul_nonneg hM hbn)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hik),
            ite_eq_right_of_eq_false _ _ (eq_false hik)]
          have h2 := ih (⟨S, i, y, A, false⟩ :: h) (S.erase i)
            ((Finset.erase_subset i S).trans hS)
            (Finset.mem_erase.2 ⟨Ne.symm hik, hk⟩)
          rw [hn'] at h2
          nlinarith [mul_le_mul_of_nonneg_left h1 hρ0, mul_le_mul_of_nonneg_left h2 hr]
    have hsum := Finset.sum_le_sum key
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
    simp only [rpPay]
    have hinv : (0 : ℝ) ≤ 1 / (S.card : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_left hsum hinv
    rw [mul_add, ← mul_assoc, one_div_mul_cancel hc, one_mul] at this
    exact this

/-! ### Infinite deviations and the equilibrium -/

/-- **Exercise 296.1(a)** (O&R, p. 296), deviations over infinitely many periods. For `ρ < 1`
and any payoff `F ≤ x^S + M` assigned to plays still running after `T` periods, the `T`-period
expected payoff of any history-dependent deviation `τ` of `k` is eventually at most
`x^S_k + ε`: no deviation gains in the limit. -/
theorem rp_deviation_eventually {G : TUGame U} {ρ : ℝ} {x : Finset U → U → U → ℝ}
    (hsup : ∀ S ⊆ G.N, ∀ i ∈ G.N, i ∉ S → G.v S + G.v {i} ≤ G.v (insert i S))
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hx : IsHMCFamily G ρ x) {k : U} (τ : RPStrategy U)
    (hτ : ∀ h S, S ⊆ G.N → k ∈ S → G.IsSFeasible S (τ.propose h S))
    {F : List (RPEvent U) → Finset U → U → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ h S, S ⊆ G.N → k ∈ S → F h S k ≤ avgProposal x S k + M)
    (h : List (RPEvent U)) {S : Finset U} (hS : S ⊆ G.N) (hk : k ∈ S) :
    ∀ ε > 0, ∃ T0, ∀ T ≥ T0,
      rpPay G ρ (Function.update (rpStationary ρ x) k τ) F T h S k ≤ avgProposal x S k + ε := by
  intro ε hε
  have ht : Filter.Tendsto (fun T => M * rpTail ρ (S.card - 1) T) Filter.atTop (nhds 0) := by
    simpa using (rpTail_tendsto hρ0 hρ1 (S.card - 1)).const_mul M
  obtain ⟨T0, hT0⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 ht).2 ε hε)
  refine ⟨T0, fun T hT => ?_⟩
  have h1 := rpPay_le_of_fallback (G := G) hρ0 hρ1.le
    (Function.update (rpStationary ρ x) k τ) (F' := rpStatValue x) hM hF T h S hS hk
  have h2 := rp_deviation_le hsup hρ0 hρ1.le hx τ hτ T h S hS hk
  linarith [hT0 T hT]

/-- **Exercise 296.1(a)** (O&R, p. 296), the same with payoff `0` for plays that never end. -/
theorem rp_deviation_eventually_zero {G : TUGame U} {ρ : ℝ} {x : Finset U → U → U → ℝ}
    (hsup : ∀ S ⊆ G.N, ∀ i ∈ G.N, i ∉ S → G.v S + G.v {i} ≤ G.v (insert i S))
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hx : IsHMCFamily G ρ x) {k : U} (τ : RPStrategy U)
    (hτ : ∀ h S, S ⊆ G.N → k ∈ S → G.IsSFeasible S (τ.propose h S))
    (h : List (RPEvent U)) {S : Finset U} (hS : S ⊆ G.N) (hk : k ∈ S) :
    ∀ ε > 0, ∃ T0, ∀ T ≥ T0, rpPay G ρ (Function.update (rpStationary ρ x) k τ)
      (fun _ _ _ => 0) T h S k ≤ avgProposal x S k + ε := by
  refine rp_deviation_eventually hsup hρ0 hρ1 hx τ hτ
    (M := ∑ S' ∈ G.N.powerset, |avgProposal x S' k|)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun _ S' hS' _ => ?_) h hS hk
  have h1 : |avgProposal x S' k| ≤ ∑ S' ∈ G.N.powerset, |avgProposal x S' k| :=
    Finset.single_le_sum (f := fun S' => |avgProposal x S' k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_powerset.2 hS')
  linarith [neg_abs_le (avgProposal x S' k)]

/-- **Exercise 296.1(a)** (O&R, p. 296), subgame perfection. Let `x` meet (a)'s conditions,
`0 ≤ ρ < 1`, and `v(S ∪ {i}) ≥ v(S) + v({i})`. In every subgame starting a period (after any
history, at any active set `S ⊆ N`), for every player `k ∈ S` and every history-dependent
strategy `τ` of `k` with feasible proposals: (i) deviating for any `T` periods and following
the stationary profile afterwards gives at most the stationary profile's expected payoff; (ii)
with payoff `0` for unended plays, the `T`-period expected payoff of the deviation is eventually
at most that of the stationary profile plus any `ε > 0`. (Proposer's and responders' nodes:
`rp_proposer_node`, `rp_responder_node`.) -/
theorem exercise_296_1_a_spe {G : TUGame U} {ρ : ℝ} {x : Finset U → U → U → ℝ}
    (hsup : ∀ S ⊆ G.N, ∀ i ∈ G.N, i ∉ S → G.v S + G.v {i} ≤ G.v (insert i S))
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hx : IsHMCFamily G ρ x) (k : U) (τ : RPStrategy U)
    (hτ : ∀ h S, S ⊆ G.N → k ∈ S → G.IsSFeasible S (τ.propose h S))
    (h : List (RPEvent U)) {S : Finset U} (hS : S ⊆ G.N) (hk : k ∈ S) :
    (∀ T, rpPay G ρ (Function.update (rpStationary ρ x) k τ) (rpStatValue x) T h S k ≤
        rpPay G ρ (rpStationary ρ x) (rpStatValue x) T h S k) ∧
      ∀ ε > 0, ∃ T0, ∀ T ≥ T0, rpPay G ρ (Function.update (rpStationary ρ x) k τ)
        (fun _ _ _ => 0) T h S k ≤ rpPay G ρ (rpStationary ρ x) (fun _ _ _ => 0) T h S k + ε := by
  refine ⟨fun T => ?_, fun ε hε => ?_⟩
  · have h1 := rp_deviation_le hsup hρ0 hρ1.le hx τ hτ T h S hS hk
    cases T with
    | zero => exact le_rfl
    | succ T => rw [rpPay_stationary hx _ T h hS k]; exact h1
  · obtain ⟨T0, hT0⟩ := rp_deviation_eventually_zero hsup hρ0 hρ1 hx τ hτ h hS hk ε hε
    refine ⟨T0 + 1, fun T hT => ?_⟩
    obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
    rw [rpPay_stationary hx _ T' h hS k]
    exact hT0 _ (by omega)

/-- **Exercise 296.1(c)** (O&R, p. 296). With the Shapley collection of (b), `0 ≤ ρ < 1` and
`v(S ∪ {i}) ≥ v(S) + v({i})`, the stationary profile has the subgame-perfection properties of
`exercise_296_1_a_spe` in every period-start subgame, and its expected payoff (for every horizon
`T ≥ 1`, after every history) is the Shapley value `φₖ(N, v)` of every player `k ∈ N`. -/
theorem exercise_296_1_c_spe (G : TUGame U) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hsup : ∀ S ⊆ G.N, ∀ i ∈ G.N, i ∉ S → G.v S + G.v {i} ≤ G.v (insert i S)) :
    (∀ k (τ : RPStrategy U), (∀ h S, S ⊆ G.N → k ∈ S → G.IsSFeasible S (τ.propose h S)) →
      ∀ h S, S ⊆ G.N → k ∈ S →
        (∀ T, rpPay G ρ (Function.update (rpStationary ρ (hmcShapleyFamily G ρ)) k τ)
            (rpStatValue (hmcShapleyFamily G ρ)) T h S k ≤
          rpPay G ρ (rpStationary ρ (hmcShapleyFamily G ρ))
            (rpStatValue (hmcShapleyFamily G ρ)) T h S k) ∧
        ∀ ε > 0, ∃ T0, ∀ T ≥ T0,
          rpPay G ρ (Function.update (rpStationary ρ (hmcShapleyFamily G ρ)) k τ)
              (fun _ _ _ => 0) T h S k ≤
            rpPay G ρ (rpStationary ρ (hmcShapleyFamily G ρ)) (fun _ _ _ => 0) T h S k + ε) ∧
      ∀ (F : List (RPEvent U) → Finset U → U → ℝ) T h, ∀ k ∈ G.N,
        rpPay G ρ (rpStationary ρ (hmcShapleyFamily G ρ)) F (T + 1) h G.N k = shapley G k := by
  have hx := (exercise_296_1_b G ρ).1
  refine ⟨fun k τ hτ h S hS hk => exercise_296_1_a_spe hsup hρ0 hρ1 hx k τ hτ h hS hk,
    fun F T h k hk => ?_⟩
  rw [rpPay_stationary hx F T h subset_rfl k, avgProposal_hmcShapleyFamily G ρ hk, subgame_self]

/-! ### What the hypotheses are needed for -/

/-- **Exercise 296.1(a)** (O&R, p. 296), the superadditivity hypothesis is needed. If `ρ < 1`
and `v(S) < v(S ∖ {i}) + v({i})` for some `S ⊆ N`, `i ∈ S`, then for any collection meeting
(a)'s conditions the proposer `i` does better by a rejected proposal than by `x^{S,i}`, and in
the game a deviation of `i` (propose at `S` a vector everybody else rejects, otherwise follow the
stationary profile) raises his expected payoff from `x^S_i` already over one period. (The
hypothesis `v(S) ≥ 0` is used nowhere.) -/
theorem exercise_296_1_a_needs_superadditive {G : TUGame U} {ρ : ℝ}
    {x : Finset U → U → U → ℝ} (hρ1 : ρ < 1) (hx : IsHMCFamily G ρ x) {S : Finset U}
    (hS : S ⊆ G.N) {i : U} (hi : i ∈ S) (hv : G.v S < G.v (S.erase i) + G.v {i}) :
    x S i i < proposerRejectValue G ρ x S i ∧
      ∃ τ : RPStrategy U, (∀ h S', S' ⊆ G.N → i ∈ S' → G.IsSFeasible S' (τ.propose h S')) ∧
        ∀ h, avgProposal x S i <
          rpPay G ρ (Function.update (rpStationary ρ x) i τ) (rpStatValue x) 1 h S i := by
  have hxi := proposer_payoff_eq hx hS hi
  have hlt : x S i i < proposerRejectValue G ρ x S i := by
    rw [hxi, proposerRejectValue]
    have : (1 - ρ) * (G.v S - G.v (S.erase i)) < (1 - ρ) * G.v {i} :=
      mul_lt_mul_of_pos_left (by linarith) (by linarith)
    linarith
  refine ⟨hlt, ?_⟩
  set y : U → ℝ := fun j => if j = i then
      G.v S - ∑ l ∈ S.erase i, (rejectValue ρ x S i l - 1) else rejectValue ρ x S i j - 1
  have hyf : G.IsSFeasible S y := by
    change ∑ j ∈ S, y j = G.v S
    rw [← Finset.add_sum_erase S _ hi]
    have h2 : ∑ j ∈ S.erase i, y j = ∑ l ∈ S.erase i, (rejectValue ρ x S i l - 1) :=
      Finset.sum_congr rfl fun j hj => by
        simp only [y, Finset.ne_of_mem_erase hj, ↓reduceIte]
    rw [h2]
    simp only [y, ↓reduceIte]
    ring
  let τ : RPStrategy U :=
    { propose := fun _ S' => if S' = S then y else x S' i
      respond := (rpStationary ρ x i).respond }
  have hresp : ∀ l, (Function.update (rpStationary ρ x) i τ l).respond =
      (rpStationary ρ x l).respond := by
    intro l
    by_cases hl : l = i
    · subst hl
      rw [Function.update_self]
    · rw [Function.update_of_ne hl]
  refine ⟨τ, fun h S' hS' hiS' => ?_, fun h => ?_⟩
  · change G.IsSFeasible S' (if S' = S then y else x S' i)
    split_ifs with e
    · subst e
      exact hyf
    · exact hx.1 S' hS' i hiS'
  obtain ⟨l0, hl0⟩ : (S.erase i).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff] at hne
    rcases hne with rfl | rfl
    · exact Finset.notMem_empty i hi
    · rw [Finset.erase_singleton, G.v_empty] at hv
      linarith
  have hterm : ∀ j ∈ S, x S j i ≤ rpOutcome G ρ (Function.update (rpStationary ρ x) i τ)
      (rpStatValue x) h S j ((Function.update (rpStationary ρ x) i τ j).propose h S) i := by
    intro j hj
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self]
      have hp : τ.propose h S = y := by
        change (if S = S then y else x S j) = y
        simp
      rw [hp]
      unfold rpOutcome
      have hnot : ¬ ∀ l ∈ S.erase j, (Function.update (rpStationary ρ x) j τ l).respond h S j y
          = true := by
        intro hall
        have := hall l0 hl0
        rw [hresp l0] at this
        have h3 := of_decide_eq_true this
        simp only [y, Finset.ne_of_mem_erase hl0, ↓reduceIte] at h3
        linarith
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot),
        ite_eq_left_of_eq_true _ _ (eq_self j)]
      exact hlt.le
    · rw [Function.update_of_ne hji]
      unfold rpOutcome
      have hall : ∀ l ∈ S.erase j, (Function.update (rpStationary ρ x) i τ l).respond h S j
          ((rpStationary ρ x j).propose h S) = true := by
        intro l hl
        rw [hresp l]
        exact decide_eq_true (exercise_296_1_a_accepted hx hS hj l hl)
      rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
      exact le_rfl
  have hstrict : x S i i < rpOutcome G ρ (Function.update (rpStationary ρ x) i τ)
      (rpStatValue x) h S i ((Function.update (rpStationary ρ x) i τ i).propose h S) i := by
    rw [Function.update_self]
    have hp : τ.propose h S = y := by
      change (if S = S then y else x S i) = y
      simp
    rw [hp]
    unfold rpOutcome
    have hnot : ¬ ∀ l ∈ S.erase i, (Function.update (rpStationary ρ x) i τ l).respond h S i y
        = true := by
      intro hall
      have := hall l0 hl0
      rw [hresp l0] at this
      have h3 := of_decide_eq_true this
      simp only [y, Finset.ne_of_mem_erase hl0, ↓reduceIte] at h3
      linarith
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), ite_eq_left_of_eq_true _ _ (eq_self i)]
    exact hlt
  have hsum := Finset.sum_lt_sum hterm ⟨i, hi, hstrict⟩
  have hpos : (0 : ℝ) < 1 / (S.card : ℝ) := by
    have : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.2 ⟨i, hi⟩
    positivity
  simp only [rpPay]
  rw [avgProposal]
  exact mul_lt_mul_of_pos_left hsum hpos

end OR.ShapleyValue
