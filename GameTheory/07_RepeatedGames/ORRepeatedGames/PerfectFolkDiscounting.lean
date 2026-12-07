/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORRepeatedGames.PerfectFolkOvertaking

/-!
# Rewarding players who punish: a perfect folk theorem for the discounting criterion

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 8, §8.8 "Rewarding Players Who
Punish: A Perfect Folk Theorem for the Discounting Criterion" (pp. 150-153), Lemma 153.1 and
Exercise 153.2 of §8.9, and the discounting kernels of claims 8.1 (b), 8.2 (b) and notes (b).
Book period `t = 1, 2, …` is Lean index `t = 0, 1, …`.

## Lemma 153.1 (the one-deviation property for discounting)
`lemma_153_1` (O&R form: no player gains by a one-period deviation `oneDev s i h a` after any
history `h`) and `lemma_153_1_value` (the same, as an inequality of discounted sums), for any
bounded stage payoffs and `0 ≤ δ < 1` (no finiteness of the action sets is needed); obtained from
MWG Chapter 9's `oneShot_deviation_principle_discounted_iff` through the reversal bridge
`isSPE_disc_iff_isRepeatedSPNE`. `exercise_153_2` is the same statement.

## Proposition 151.1
* States `RWState ι = Option ι ⊕ (ι × ℕ)`: `inl none` is `C(0)`, `inl (some j)` is `C(j)`,
  `inr (j, n)` is `P(j, n + 1)`; output `rwOut` (`a(j)ᵢ` in `C(j)`, `punProf u j` in `P(j, t)`),
  common transitions `rwTrans`, machines `rwMachine`, profile `rwProfile`; only `n < L` is
  reachable (`rwState_good`); the path after any history is the conforming run from the current
  state (`pathFrom_rwProfile`); `outcome_rwProfile`.
* Values of the states (`rwValue_inl`, `rwValue_inr`), the one-deviation check in every state
  (`rw_oneShot`, using the conditions on `L` and `δ`), hence `rwProfile_isSPE` by Lemma 153.1.
* `claim_8_8_c` (the numbers `L`, `δ*`, `δ̲` exist; `rw_cond1_iff`, `rw_cond2_iff` give the
  displayed inequalities in normalised form), `proposition_151_1_machine`, `proposition_151_1`.
* `claim_8_9_a`: after a lone deviation by `k` (not during `k`'s own punishment) the subsequent
  path is the path from `P(k, L)`; `claim_8_9_a_self`: the punished player's own deviation is
  ignored.

## The Prisoner's Dilemma and Exercise 152.1
* `claim_8_1_b` (grim profile is an SPE iff `δ ≥ 1/3`), `claim_8_2_b_disc` (`(3, 3)` is an SPE
  payoff for `δ ≥ 1/3`), `allDProfile_isSPE`, `pd_cc_efficient`, `claim_8_notes_b`.
* Exercise 152.1 with `Aᵢ = [0, 1]` (infinite action sets): `exr_minimaxValue` (`vᵢ = 0`),
  `exercise_152_1_a`, `exercise_152_1_b` (every SPE payoff is `≥ 1/4`, after every history),
  `exercise_152_1_c` (the hypothesis of Proposition 151.1 fails, and the strictly enforceable
  `a* = (9/10, 1/10, 1/2)` is not an SPE path for any `δ`).
* Claims 8.8 (a) (the Prop 149.1 profile may fail under discounting) and 8.8 (b) ("full
  dimensionality") are verbal.

Departures (corrections file): the transitions from `P(j, t)` count deviations among the
punishers only, as in the bullets of p. 152 (the prose says any deviation leads to `P(i, L)`);
claim 8.9 (a) holds for deviants other than the currently punished player; `M` may be any upper
bound on the payoffs, and one threshold `δ̲` serves both conditions of p. 152.
-/

namespace OR.RepeatedGames

open OR.StrategicGames OR.PerfectInformation MWG.MarketPower

variable {ι : Type*} {A : ι → Type*}

/-! ## Lemma 153.1 -/

/-- **Lemma 153.1** (O&R, p. 153; value form). For bounded stage payoffs and `0 ≤ δ < 1`, a
strategy profile `s` is a subgame perfect equilibrium of the δ-discounted infinitely repeated
game iff after every history `h` no player `i` gains by playing any action `a` in the next period
and following `sᵢ` thereafter: `uᵢ(x) + δ ∑ₙ δⁿ uᵢ(path of s after (h, x))ₙ ≤ ∑ₙ δⁿ uᵢ(path of
s after h)ₙ` with `x = (s₋ᵢ(h), a)`. -/
theorem lemma_153_1_value [DecidableEq ι] {u : ι → Profile A → ℝ} {δ M : ℝ}
    (hu : ∀ i a, |u i a| ≤ M) (h0 : 0 ≤ δ) (h1 : δ < 1) (s : RProfile A) :
    IsSPE (discPrefers δ) u s ↔ ∀ (h : RHist A) (i : ι) (a : A i),
      u i (Function.update (play s h) i a) +
          δ * ∑' n, δ ^ n * stream u s (h ++ [Function.update (play s h) i a]) i n ≤
        ∑' n, δ ^ n * stream u s h i n := by
  rw [isSPE_disc_iff_isRepeatedSPNE hu h0 h1, IsRepeatedSPNE,
    MWG.DynamicGames.oneShot_deviation_principle_discounted_iff (u := stageU u) (M := M) h0 h1
      (fun i _ x => hu i x)]
  constructor
  · intro H h i a
    have := H i h.reverse a
    rw [osPlay_toOS, osValue_toOS, show Function.update (play s h) i a :: h.reverse =
      (h ++ [Function.update (play s h) i a]).reverse by simp, osValue_toOS] at this
    exact this
  · intro H i h a
    have := H h.reverse i a
    rw [← List.reverse_reverse h, osPlay_toOS, osValue_toOS, show
      Function.update (play s h.reverse) i a :: h.reverse.reverse =
        (h.reverse ++ [Function.update (play s h.reverse) i a]).reverse by simp, osValue_toOS]
    exact this

open Classical in
/-- The one-period deviation of player `i` after `h`: play `a` at `h`, follow `sᵢ` elsewhere. -/
noncomputable def oneDev [DecidableEq ι] (s : RProfile A) (i : ι) (h : RHist A) (a : A i) :
    RProfile A :=
  Function.update s i (Function.update (s i) h a)

theorem play_oneDev [DecidableEq ι] (s : RProfile A) (i : ι) (h : RHist A) (a : A i) :
    play (oneDev s i h a) h = Function.update (play s h) i a := by
  classical
  rw [oneDev, play_update, Function.update_self]

/-- After the deviation period, the one-period deviation follows `s`. -/
theorem pathFrom_oneDev [DecidableEq ι] (s : RProfile A) (i : ι) (h : RHist A) (a : A i)
    (x : Profile A) : pathFrom (oneDev s i h a) (h ++ [x]) = pathFrom s (h ++ [x]) := by
  classical
  refine pathFrom_congr fun g => ?_
  have hne : h ++ [x] ++ g ≠ h := by
    intro he
    have := congrArg List.length he
    simp at this
  rw [oneDev, play_update, Function.update_of_ne hne]
  exact Function.update_eq_self _ _

theorem stream_oneDev_zero [DecidableEq ι] (u : ι → Profile A → ℝ) (s : RProfile A) (i : ι)
    (h : RHist A) (a : A i) :
    stream u (oneDev s i h a) h i 0 = u i (Function.update (play s h) i a) := by
  simp only [stream, pathFrom_zero, play_oneDev]

theorem stream_oneDev_succ [DecidableEq ι] (u : ι → Profile A → ℝ) (s : RProfile A) (i : ι)
    (h : RHist A) (a : A i) (n : ℕ) :
    stream u (oneDev s i h a) h i (n + 1) =
      stream u s (h ++ [Function.update (play s h) i a]) i n := by
  simp only [stream, pathFrom_succ, play_oneDev, pathFrom_oneDev]

/-- **Lemma 153.1** (O&R, p. 153; the one-deviation property for the discounting criterion). For
bounded stage payoffs (finite action sets are not needed) and `0 ≤ δ < 1`, a strategy profile is
a subgame perfect equilibrium of the δ-discounted infinitely repeated game iff no player can gain
by deviating in a single period after any history: for every history `h`, player `i` and action
`a`, the profile in which `i` plays `a` after `h` and follows `sᵢ` otherwise is not
discount-preferred by `i` (after `h`) to `s`. -/
theorem lemma_153_1 [DecidableEq ι] {u : ι → Profile A → ℝ} {δ M : ℝ}
    (hu : ∀ i a, |u i a| ≤ M) (h0 : 0 ≤ δ) (h1 : δ < 1) (s : RProfile A) :
    IsSPE (discPrefers δ) u s ↔ ∀ (h : RHist A) (i : ι) (a : A i),
      ¬ discPrefers δ (stream u (oneDev s i h a) h i) (stream u s h i) := by
  rw [lemma_153_1_value hu h0 h1 s]
  refine forall_congr' fun h => forall_congr' fun i => forall_congr' fun a => ?_
  have hb := boundedStream_stream hu (oneDev s i h a) h i
  unfold discPrefers
  rw [disc_tsum_sub hb (boundedStream_stream hu s h i) h0 h1,
    (summable_disc hb h0 h1).tsum_eq_zero_add]
  have : ∑' n, δ ^ (n + 1) * stream u (oneDev s i h a) h i (n + 1) =
      δ * ∑' n, δ ^ n * stream u s (h ++ [Function.update (play s h) i a]) i n := by
    rw [← tsum_mul_left]
    exact tsum_congr fun n => by rw [stream_oneDev_succ, pow_succ]; ring
  rw [this, stream_oneDev_zero]
  simp only [pow_zero, one_mul, sub_pos, not_lt]

/-- **Exercise 153.2** (O&R, p. 153). "Prove this result" (Lemma 153.1): the statement of
`lemma_153_1`, in O&R's form (one-period deviations after any history), for bounded payoffs. -/
theorem exercise_153_2 [DecidableEq ι] {u : ι → Profile A → ℝ} {δ M : ℝ}
    (hu : ∀ i a, |u i a| ≤ M) (h0 : 0 ≤ δ) (h1 : δ < 1) (s : RProfile A) :
    IsSPE (discPrefers δ) u s ↔ ∀ (h : RHist A) (i : ι) (a : A i),
      ¬ discPrefers δ (stream u (oneDev s i h a) h i) (stream u s h i) :=
  lemma_153_1 hu h0 h1 s

/-! ## The machine of Proposition 151.1 -/

/-- The states of the machine of Proposition 151.1: `inl none` is `C(0)`, `inl (some j)` is the
reconciliation state `C(j)`, and `inr (j, n)` is `P(j, n + 1)` (player `j` is to be punished for
`n + 1` more periods). Only `n < L` is reachable (`rwState_good`). -/
abbrev RWState (ι : Type*) := Option ι ⊕ (ι × ℕ)

/-- The outcome `a(c)` chosen in `C(c)`, with `a(0) = a*`. -/
def rwTarget (a0 : Profile A) (a : ι → Profile A) : Option ι → Profile A
  | none => a0
  | some j => a j

/-- The transition function of Proposition 151.1 (common to all players). From `C(c)` stay in
`C(c)` unless a single player `k` deviated from `a(c)`, in which case move to `P(k, L)`. From
`P(j, t)`: if a single player `k ≠ j` deviated from `p₋ⱼ` move to `P(k, L)`, otherwise move to
`P(j, t − 1)`, or to `C(j)` if `t = 1`. The punished player's own action is irrelevant: it is
copied into the reference profile. -/
noncomputable def rwTrans [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (L : ℕ) :
    RWState ι → Profile A → RWState ι
  | .inl c, b => (aloneDeviant (rwTarget a0 a c) b).elim (.inl c) fun k => .inr (k, L - 1)
  | .inr (j, n), b =>
    (aloneDeviant (Function.update (punish u j) j (b j)) b).elim
      (if n = 0 then .inl (some j) else .inr (j, n - 1)) fun k => .inr (k, L - 1)

/-- The output function of player `i` in Proposition 151.1: `a(c)ᵢ` in `C(c)`; in `P(j, t)` the
`i`th component of `punProf u j`, i.e. `(p₋ⱼ)ᵢ` if `i ≠ j` and `bᵢ(p₋ᵢ)` if `i = j`. -/
noncomputable def rwOut [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (i : ι) : RWState ι → A i
  | .inl c => rwTarget a0 a c i
  | .inr (j, _) => punProf u j i

/-- **The machine of Proposition 151.1** (O&R, pp. 151-152) for player `i`, with punishment
length `L` (`a0` is `a*`, `a j` is the reconciliation outcome `a(j)`). -/
noncomputable def rwMachine [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (L : ℕ)
    (i : ι) : RMachine A i (RWState ι) where
  init := .inl none
  out := rwOut u a0 a i
  trans := rwTrans u a0 a L

/-- The strategy profile executed by the machines of Proposition 151.1. -/
noncomputable def rwProfile [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A)
    (L : ℕ) : RProfile A :=
  execProfile (rwMachine u a0 a L)

/-- The (common) state of the machines after the history `h`. -/
noncomputable def rwState [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A)
    (L : ℕ) (h : RHist A) : RWState ι :=
  h.foldl (rwTrans u a0 a L) (.inl none)

/-- The action profile the machines prescribe in state `q`. -/
noncomputable def rwOutP [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A)
    (q : RWState ι) : Profile A :=
  fun k => rwOut u a0 a k q

/-- The next state when every player follows the machines. -/
def rwDec : RWState ι → RWState ι
  | .inl c => .inl c
  | .inr (j, n) => if n = 0 then .inl (some j) else .inr (j, n - 1)

theorem rwMachine_state [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (L : ℕ) (i : ι)
    (h : RHist A) : (rwMachine u a0 a L i).state h = rwState u a0 a L h := rfl

theorem rwProfile_apply [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (L : ℕ) (i : ι)
    (h : RHist A) : rwProfile u a0 a L i h = rwOut u a0 a i (rwState u a0 a L h) := rfl

/-- Each machine executes its component of the profile. -/
theorem rwMachine_executes [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (L : ℕ)
    (i : ι) : (rwMachine u a0 a L i).Executes (rwProfile u a0 a L i) := fun _ => rfl

theorem play_rwProfile [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (L : ℕ) (h : RHist A) :
    play (rwProfile u a0 a L) h = rwOutP u a0 a (rwState u a0 a L h) := rfl

theorem rwState_append_singleton [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A)
    (L : ℕ) (h : RHist A) (b : Profile A) :
    rwState u a0 a L (h ++ [b]) = rwTrans u a0 a L (rwState u a0 a L h) b := by
  simp [rwState, List.foldl_append]

/-- The reference profile of `P(j, t)` with the punished player's prescribed action is
`punProf u j`. -/
theorem update_punish_punProf [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (j : ι) :
    Function.update (punish u j) j (punProf u j j) = punProf u j := by
  simp [punProf]

/-- If every player follows the machines, the next state is `rwDec` of the current one. -/
theorem rwTrans_conform [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (L : ℕ) (q : RWState ι) :
    rwTrans u a0 a L q (rwOutP u a0 a q) = rwDec q := by
  rcases q with c | ⟨j, n⟩
  · change (aloneDeviant (rwTarget a0 a c) (rwTarget a0 a c)).elim _ _ = _
    rw [aloneDeviant_self]
    rfl
  · change (aloneDeviant (Function.update (punish u j) j (punProf u j j)) (punProf u j)).elim
      _ _ = _
    rw [update_punish_punProf, aloneDeviant_self]
    rfl

/-- In `P(i, t)` the punished player `i` cannot change the next state. -/
theorem rwTrans_self_punish [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A)
    (L : ℕ) (i : ι) (n : ℕ) (b : A i) :
    rwTrans u a0 a L (.inr (i, n)) (Function.update (rwOutP u a0 a (.inr (i, n))) i b) =
      rwDec (.inr (i, n)) := by
  have hx : Function.update (rwOutP u a0 a (.inr (i, n))) i b =
      Function.update (punish u i) i b := by
    change Function.update (punProf u i) i b = _
    simp [punProf]
  change (aloneDeviant (Function.update (punish u i) i
    (Function.update (rwOutP u a0 a (.inr (i, n))) i b i))
      (Function.update (rwOutP u a0 a (.inr (i, n))) i b)).elim _ _ = _
  rw [hx, Function.update_self, aloneDeviant_self]
  rfl

/-- A lone deviation by a player `i` who is not being punished leads to `P(i, L)`, whatever the
current state (the basis of claim 8.9 (a)). -/
theorem rwTrans_dev [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (L : ℕ) {q : RWState ι}
    {i : ι} (hq : ∀ n, q ≠ .inr (i, n)) {b : A i} (hb : b ≠ rwOut u a0 a i q) :
    rwTrans u a0 a L q (Function.update (rwOutP u a0 a q) i b) = .inr (i, L - 1) := by
  rcases q with c | ⟨j, n⟩
  · have hd : aloneDeviant (rwTarget a0 a c) (Function.update (rwOutP u a0 a (.inl c)) i b) =
        some i :=
      aloneDeviant_eq_some (by rw [Function.update_self]; exact hb) fun k hk => by
        rw [Function.update_of_ne hk]
        rfl
    change (aloneDeviant (rwTarget a0 a c) (Function.update (rwOutP u a0 a (.inl c)) i b)).elim
      _ _ = _
    rw [hd]
    rfl
  · have hij : j ≠ i := fun h => hq n (by rw [h])
    have href : Function.update (punish u j) j
        (Function.update (rwOutP u a0 a (.inr (j, n))) i b j) = punProf u j := by
      rw [Function.update_of_ne hij]
      exact update_punish_punProf u j
    have hd : aloneDeviant (punProf u j) (Function.update (rwOutP u a0 a (.inr (j, n))) i b) =
        some i :=
      aloneDeviant_eq_some (by rw [Function.update_self]; exact hb) fun k hk => by
        rw [Function.update_of_ne hk]
        rfl
    change (aloneDeviant (Function.update (punish u j) j
      (Function.update (rwOutP u a0 a (.inr (j, n))) i b j))
        (Function.update (rwOutP u a0 a (.inr (j, n))) i b)).elim _ _ = _
    rw [href, hd]
    rfl

/-- The path of play after any history: the machines' outputs along the conforming run from the
current state. -/
theorem pathFrom_rwProfile [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (L : ℕ) (h : RHist A)
    (t : ℕ) :
    pathFrom (rwProfile u a0 a L) h t = rwOutP u a0 a (rwDec^[t] (rwState u a0 a L h)) := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih =>
    rw [pathFrom_succ, ih, rwState_append_singleton, play_rwProfile, rwTrans_conform,
      Function.iterate_succ_apply]

theorem rwDec_iterate_inl (c : Option ι) (t : ℕ) : rwDec^[t] (.inl c : RWState ι) = .inl c := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih]; rfl

theorem rwDec_iterate_inr (j : ι) (n t : ℕ) :
    rwDec^[t] (.inr (j, n) : RWState ι) = if t ≤ n then .inr (j, n - t) else .inl (some j) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases ht : t ≤ n
    · by_cases ht' : t + 1 ≤ n
      · simp only [ht, ht', ↓reduceIte, rwDec, show n - t ≠ 0 by omega]
        rw [show n - t - 1 = n - (t + 1) by omega]
      · simp only [ht, ht', ↓reduceIte, rwDec, show n - t = 0 by omega]
    · simp only [ht, show ¬ t + 1 ≤ n by omega, ↓reduceIte]
      rfl

/-- The machines generate the path `aᵗ = a*` for all `t`. -/
theorem outcome_rwProfile [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A)
    (L : ℕ) : outcome (rwProfile u a0 a L) = fun _ => a0 := by
  funext t
  rw [outcome, pathFrom_rwProfile]
  change rwOutP u a0 a (rwDec^[t] (.inl none)) = a0
  rw [rwDec_iterate_inl]
  rfl

/-- Only the punishment counters `n < L` (`P(j, t)` with `t ≤ L`) are reachable. -/
theorem rwState_good [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) {L : ℕ} (hL : 1 ≤ L)
    (h : RHist A) : ∀ j n, rwState u a0 a L h = .inr (j, n) → n < L := by
  have step : ∀ (q : RWState ι) b, (∀ j n, q = .inr (j, n) → n < L) →
      ∀ j n, rwTrans u a0 a L q b = .inr (j, n) → n < L := by
    intro q b hq j n he
    rcases q with c | ⟨k, m⟩
    · cases hd : aloneDeviant (rwTarget a0 a c) b with
      | none => simp [rwTrans, hd] at he
      | some l =>
        simp only [rwTrans, hd, Option.elim, Sum.inr.injEq, Prod.mk.injEq] at he
        omega
    · have hm := hq k m rfl
      cases hd : aloneDeviant (Function.update (punish u k) k (b k)) b with
      | none =>
        simp only [rwTrans, hd, Option.elim] at he
        split_ifs at he with hm0
        simp only [Sum.inr.injEq, Prod.mk.injEq] at he
        omega
      | some l =>
        simp only [rwTrans, hd, Option.elim, Sum.inr.injEq, Prod.mk.injEq] at he
        omega
  have key : ∀ (g : RHist A) (q : RWState ι), (∀ j n, q = .inr (j, n) → n < L) →
      ∀ j n, g.foldl (rwTrans u a0 a L) q = .inr (j, n) → n < L := by
    intro g
    induction g with
    | nil => exact fun q hq => hq
    | cons b g ih => exact fun q hq => ih _ (step q b hq)
  exact key h _ (by simp)

/-! ## Values of the states and the one-deviation check -/

/-- Player `i`'s discounted payoff (normalised by `1 − δ`) from state `q` on when every player
follows the machines. -/
noncomputable def rwValue [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A)
    (δ : ℝ) (i : ι) (q : RWState ι) : ℝ :=
  discPayoff δ (fun t => u i (rwOutP u a0 a (rwDec^[t] q)))

theorem rwValue_head [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) {δ : ℝ} (h0 : 0 ≤ δ)
    (h1 : δ < 1) (i : ι) (q : RWState ι) :
    rwValue u a0 a δ i q = (1 - δ) * u i (rwOutP u a0 a q) + δ * rwValue u a0 a δ i (rwDec q) := by
  obtain ⟨B, hB⟩ := def_8_3_a_finite u
  unfold rwValue
  rw [discPayoff_head h0 h1 ⟨B, fun t => hB i _⟩]
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]

theorem rwValue_inl [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) {δ : ℝ} (h0 : 0 ≤ δ)
    (h1 : δ < 1) (i : ι) (c : Option ι) :
    rwValue u a0 a δ i (.inl c) = u i (rwTarget a0 a c) := by
  unfold rwValue
  simp only [rwDec_iterate_inl]
  exact discPayoff_const h0 h1 _

/-- The value of `P(j, n + 1)`: `n + 1` periods of `(p₋ⱼ, bⱼ(p₋ⱼ))`, then `a(j)` forever. -/
theorem rwValue_inr [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) {δ : ℝ} (h0 : 0 ≤ δ)
    (h1 : δ < 1) (i j : ι) (n : ℕ) :
    rwValue u a0 a δ i (.inr (j, n)) =
      (1 - δ ^ (n + 1)) * u i (punProf u j) + δ ^ (n + 1) * u i (a j) := by
  induction n with
  | zero =>
    rw [rwValue_head u a0 a h0 h1, show rwDec (.inr (j, 0) : RWState ι) = .inl (some j) from rfl,
      rwValue_inl u a0 a h0 h1]
    change (1 - δ) * u i (punProf u j) + δ * u i (a j) = _
    ring
  | succ n ih =>
    rw [rwValue_head u a0 a h0 h1, show rwDec (.inr (j, n + 1) : RWState ι) = .inr (j, n) from
      rfl, ih]
    change (1 - δ) * u i (punProf u j) + _ = _
    ring

/-- The one-deviation check of the proof of Proposition 151.1, in every reachable state, under
the (normalised) conditions on `L` and `δ` of p. 152. -/
theorem rw_oneShot [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {u : ι → Profile A → ℝ} {a0 : Profile A} {a : ι → Profile A} {L : ℕ} {δ M : ℝ}
    (hL : 1 ≤ L) (h0 : 0 ≤ δ) (h1 : δ < 1) (hM : ∀ i b, u i b ≤ M)
    (hv : ∀ i, minimaxValue u i < u i (a i)) (h0i : ∀ i, u i (a i) ≤ u i a0)
    (hji : ∀ i j, j ≠ i → u i (a i) ≤ u i (a j))
    (H1 : ∀ i c, (1 - δ) * (M - u i (rwTarget a0 a c)) ≤
      δ * (1 - δ ^ L) * (u i (rwTarget a0 a c) - minimaxValue u i))
    (H2 : ∀ i j, i ≠ j →
      (1 - δ ^ L) * (M - u i (punProf u j)) ≤ δ ^ L * (u i (a j) - u i (a i)))
    {q : RWState ι} (hq : ∀ j n, q = .inr (j, n) → n < L) (i : ι) (b : A i) :
    (1 - δ) * u i (Function.update (rwOutP u a0 a q) i b) +
        δ * rwValue u a0 a δ i (rwTrans u a0 a L q (Function.update (rwOutP u a0 a q) i b)) ≤
      rwValue u a0 a δ i q := by
  have hδ1 : 0 ≤ 1 - δ := by linarith
  have hvM : minimaxValue u i ≤ M := by
    rw [← u_punProf_self u i]
    exact hM i _
  have hux := hM i (Function.update (rwOutP u a0 a q) i b)
  have hD0 : 0 ≤ δ ^ L := pow_nonneg h0 L
  have hDδ : δ ^ L ≤ δ := by
    simpa using pow_le_pow_of_le_one h0 h1.le hL
  by_cases hb : b = rwOut u a0 a i q
  · have hx : Function.update (rwOutP u a0 a q) i b = rwOutP u a0 a q := by
      rw [hb]
      exact Function.update_eq_self i _
    rw [hx, rwTrans_conform, ← rwValue_head u a0 a h0 h1]
  rcases q with c | ⟨j, n⟩
  · rw [rwTrans_dev u a0 a L (fun n => Sum.inl_ne_inr) hb, rwValue_inr u a0 a h0 h1,
      Nat.sub_add_cancel hL, rwValue_inl u a0 a h0 h1]
    have hwc : u i (a i) ≤ u i (rwTarget a0 a c) := by
      rcases c with _ | j
      · exact h0i i
      · by_cases hj : j = i
        · rw [hj]
          exact le_rfl
        · exact hji i j hj
    have hH := H1 i c
    rw [u_punProf_self u i]
    nlinarith [mul_le_mul_of_nonneg_left hux hδ1,
      mul_nonneg (mul_nonneg h0 hD0) (sub_nonneg.2 hwc)]
  · by_cases hj : j = i
    · subst hj
      rw [rwTrans_self_punish, rwValue_head u a0 a h0 h1 _ (.inr (j, n))]
      have hx : Function.update (rwOutP u a0 a (.inr (j, n))) j b =
          Function.update (punish u j) j b := by
        change Function.update (punProf u j) j b = _
        simp [punProf]
      have hle : u j (Function.update (rwOutP u a0 a (.inr (j, n))) j b) ≤
          u j (rwOutP u a0 a (.inr (j, n))) := by
        rw [hx]
        change _ ≤ u j (punProf u j)
        rw [u_punProf_self u j]
        exact u_update_punish_le u j b
      nlinarith [mul_le_mul_of_nonneg_left hle hδ1]
    · have hq' : ∀ m, (.inr (j, n) : RWState ι) ≠ .inr (i, m) := fun m hm => by
        simp only [Sum.inr.injEq, Prod.mk.injEq] at hm
        exact hj hm.1
      rw [rwTrans_dev u a0 a L hq' hb,
        rwValue_inr u a0 a h0 h1, Nat.sub_add_cancel hL, rwValue_inr u a0 a h0 h1,
        u_punProf_self u i]
      have hn := hq j n rfl
      have hdδ : δ ^ (n + 1) ≤ δ := by
        simpa using pow_le_pow_of_le_one h0 h1.le (show 1 ≤ n + 1 by omega)
      have hDd : δ ^ L ≤ δ ^ (n + 1) := pow_le_pow_of_le_one h0 h1.le (by omega)
      have hp := hM i (punProf u j)
      have hvi := hv i
      have hwij := hji i j hj
      have hH := H2 i j (Ne.symm hj)
      nlinarith [mul_le_mul_of_nonneg_left hux hδ1,
        mul_le_mul_of_nonneg_left hvM (sub_nonneg.2 hdδ),
        mul_nonneg (sub_nonneg.2 hDd) (by linarith : 0 ≤ u i (a j) - minimaxValue u i),
        mul_nonneg (sub_nonneg.2 hDd) (by linarith : 0 ≤ M - u i (punProf u j)),
        mul_nonneg (mul_nonneg hδ1 hD0) (by linarith : 0 ≤ u i (a i) - minimaxValue u i),
        mul_nonneg (mul_nonneg h0 hD0) (by linarith : 0 ≤ u i (a j) - u i (a i))]

/-- **The machine profile of Proposition 151.1 is a subgame perfect equilibrium** of the
δ-discounted repeated game whenever `L ≥ 1` and `δ` satisfy the (normalised) inequalities of
p. 152 (`M` an upper bound on the payoffs; the reconciliation outcomes need only weak versions
of the book's preference hypotheses). The proof checks one-period deviations state by state and
concludes by Lemma 153.1. -/
theorem rwProfile_isSPE [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {u : ι → Profile A → ℝ} {a0 : Profile A} {a : ι → Profile A} {L : ℕ} {δ M : ℝ}
    (hL : 1 ≤ L) (h0 : 0 ≤ δ) (h1 : δ < 1) (hM : ∀ i b, u i b ≤ M)
    (hv : ∀ i, minimaxValue u i < u i (a i)) (h0i : ∀ i, u i (a i) ≤ u i a0)
    (hji : ∀ i j, j ≠ i → u i (a i) ≤ u i (a j))
    (H1 : ∀ i c, (1 - δ) * (M - u i (rwTarget a0 a c)) ≤
      δ * (1 - δ ^ L) * (u i (rwTarget a0 a c) - minimaxValue u i))
    (H2 : ∀ i j, i ≠ j →
      (1 - δ ^ L) * (M - u i (punProf u j)) ≤ δ ^ L * (u i (a j) - u i (a i))) :
    IsSPE (discPrefers δ) u (rwProfile u a0 a L) := by
  obtain ⟨B, hB⟩ := def_8_3_a_finite u
  rw [lemma_153_1_value hB h0 h1]
  intro h i b
  set s := rwProfile u a0 a L
  set q := rwState u a0 a L h
  have hval : ∀ g : RHist A,
      rwValue u a0 a δ i (rwState u a0 a L g) = (1 - δ) * ∑' n, δ ^ n * stream u s g i n := by
    intro g
    unfold rwValue discPayoff
    congr 1
    refine tsum_congr fun n => ?_
    rw [stream, pathFrom_rwProfile]
  have key := rw_oneShot hL h0 h1 hM hv h0i hji H1 H2 (rwState_good u a0 a hL h) i b
  have hs : rwTrans u a0 a L q (Function.update (rwOutP u a0 a q) i b) =
      rwState u a0 a L (h ++ [Function.update (play s h) i b]) := by
    rw [rwState_append_singleton]
    rfl
  rw [hs, hval, hval] at key
  have hpos : 0 < 1 - δ := by linarith
  change (1 - δ) * u i (Function.update (play s h) i b) + _ ≤ _ at key
  nlinarith

/-! ## The conditions on `L` and `δ` (claim 8.8 (c)) -/

/-- The first condition of p. 152, `M − uᵢ(a(j)) < ∑_{k=2}^{L+1} δ^{k−1}(uᵢ(a(j)) − vᵢ)` (book
index `k = t + 1`), in normalised form. -/
theorem rw_cond1_iff {δ : ℝ} (h1 : δ < 1) (L : ℕ) (M w v : ℝ) :
    M - w < ∑ t ∈ Finset.range L, δ ^ (t + 1) * (w - v) ↔
      (1 - δ) * (M - w) < δ * (1 - δ ^ L) * (w - v) := by
  have hpos : 0 < 1 - δ := by linarith
  have e : (1 - δ) * ∑ t ∈ Finset.range L, δ ^ (t + 1) * (w - v) = δ * (1 - δ ^ L) * (w - v) := by
    have e1 : ∑ t ∈ Finset.range L, δ ^ (t + 1) * (w - v) =
        (∑ t ∈ Finset.range L, δ ^ t) * (δ * (w - v)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [e1, ← mul_assoc, mul_neg_geom_sum]
    ring
  constructor
  · intro h
    rw [← e]
    exact mul_lt_mul_of_pos_left h hpos
  · intro h
    rw [← e] at h
    exact lt_of_mul_lt_mul_left h hpos.le

/-- `∑_{k ≥ L+1} δ^{k−1} c = δ^L c / (1 − δ)`. -/
theorem tsum_pow_add_mul {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (L : ℕ) (c : ℝ) :
    (1 - δ) * ∑' t, δ ^ (L + t) * c = δ ^ L * c := by
  have : ∑' t, δ ^ (L + t) * c = δ ^ L * c * ∑' t, δ ^ t := by
    rw [← tsum_mul_left]
    exact tsum_congr fun t => by rw [pow_add]; ring
  rw [this, tsum_geometric_of_lt_one h0 h1]
  field_simp [(sub_pos.2 h1).ne']

/-- The second condition of p. 152, `∑_{k=1}^{L} δ^{k−1}(M − uᵢ(p₋ⱼ, bⱼ(p₋ⱼ))) <
∑_{k ≥ L+1} δ^{k−1}(uᵢ(a(j)) − uᵢ(a(i)))`, in normalised form. -/
theorem rw_cond2_iff {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (L : ℕ) (M p wj wi : ℝ) :
    ∑ t ∈ Finset.range L, δ ^ t * (M - p) < ∑' t, δ ^ (L + t) * (wj - wi) ↔
      (1 - δ ^ L) * (M - p) < δ ^ L * (wj - wi) := by
  have hpos : 0 < 1 - δ := by linarith
  have e : (1 - δ) * ∑ t ∈ Finset.range L, δ ^ t * (M - p) = (1 - δ ^ L) * (M - p) := by
    rw [← Finset.sum_mul, ← mul_assoc, mul_neg_geom_sum]
  rw [← e, ← tsum_pow_add_mul h0 h1 L (wj - wi)]
  exact ⟨fun h => mul_lt_mul_of_pos_left h hpos, fun h => lt_of_mul_lt_mul_left h hpos.le⟩

/-- From "for all `δ` close enough to `1`" to a threshold `δ̲ < 1` (with `0 ≤ δ̲`). -/
theorem exists_lt_one_of_eventually {P : ℝ → Prop} (h : ∀ᶠ δ in nhds 1, P δ) :
    ∃ δ₀ : ℝ, δ₀ < 1 ∧ 0 ≤ δ₀ ∧ ∀ δ, δ₀ < δ → δ < 1 → P δ := by
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨max 0 (1 - ε), max_lt (by norm_num) (by linarith), le_max_left _ _,
    fun δ hδ hδ1 => hP ?_⟩
  have := le_max_right 0 (1 - ε)
  rw [Real.dist_eq, abs_of_neg (by linarith)]
  linarith

/-- **Claim** (O&R, §8.8, p. 152; the numbers `L`, `δ*`, `δ̲` exist). For a strictly enforceable
`a* = a(0)`, strictly enforceable `a(j)` with `uᵢ(a(j)) > uᵢ(a(i))` for `j ≠ i`, and an upper bound
`M` on the payoffs: there is `L ≥ 1` with `M − uᵢ(a(j)) < L(uᵢ(a(j)) − vᵢ)` for all `i` and all
`j ∈ {0} ∪ N`, and for every such `L` there is `δ̲ < 1` such that for all `δ ∈ (δ̲, 1)` both
displayed inequalities of p. 152 hold (book index `k` is `t + 1`). -/
theorem claim_8_8_c [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A)
    (ha0 : IsStrictlyEnforceableOutcome u a0) (ha : ∀ i, IsStrictlyEnforceableOutcome u (a i))
    (hji : ∀ i j, j ≠ i → u i (a i) < u i (a j)) (M : ℝ) :
    (∃ L : ℕ, 1 ≤ L ∧
      ∀ i c, M - u i (rwTarget a0 a c) < L * (u i (rwTarget a0 a c) - minimaxValue u i)) ∧
    ∀ L : ℕ, (∀ i c, M - u i (rwTarget a0 a c) < L * (u i (rwTarget a0 a c) - minimaxValue u i)) →
      ∃ δ₀ : ℝ, δ₀ < 1 ∧ 0 ≤ δ₀ ∧ ∀ δ, δ₀ < δ → δ < 1 →
        (∀ i c, M - u i (rwTarget a0 a c) <
          ∑ t ∈ Finset.range L, δ ^ (t + 1) * (u i (rwTarget a0 a c) - minimaxValue u i)) ∧
        ∀ i j, i ≠ j → ∑ t ∈ Finset.range L, δ ^ t * (M - u i (punProf u j)) <
          ∑' t, δ ^ (L + t) * (u i (a j) - u i (a i)) := by
  have hst : ∀ i c, minimaxValue u i < u i (rwTarget a0 a c) := by
    intro i c
    rcases c with _ | j
    · exact ha0 i
    · exact ha j i
  refine ⟨?_, fun L hL => ?_⟩
  · obtain ⟨L, hL1, hL⟩ := exists_nat_forall_lt (ι := ι × Option ι)
      (fun p => M - u p.1 (rwTarget a0 a p.2))
      (fun p => u p.1 (rwTarget a0 a p.2) - minimaxValue u p.1) fun p => sub_pos.2 (hst p.1 p.2)
    exact ⟨L, hL1, fun i c => hL (i, c)⟩
  have e1 : ∀ᶠ δ in nhds (1 : ℝ), ∀ i c, M - u i (rwTarget a0 a c) <
      ∑ t ∈ Finset.range L, δ ^ (t + 1) * (u i (rwTarget a0 a c) - minimaxValue u i) := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun c => ?_
    have hc : ContinuousAt (fun δ : ℝ => ∑ t ∈ Finset.range L,
        δ ^ (t + 1) * (u i (rwTarget a0 a c) - minimaxValue u i)) 1 := by fun_prop
    refine ContinuousAt.eventually_lt continuousAt_const hc ?_
    simp only [one_pow, one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact hL i c
  have e2 : ∀ᶠ δ in nhds (1 : ℝ), ∀ i j, i ≠ j →
      (1 - δ ^ L) * (M - u i (punProf u j)) < δ ^ L * (u i (a j) - u i (a i)) := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h => absurd hij h
    · have hc1 : ContinuousAt (fun δ : ℝ => (1 - δ ^ L) * (M - u i (punProf u j))) 1 := by
        fun_prop
      have hc2 : ContinuousAt (fun δ : ℝ => δ ^ L * (u i (a j) - u i (a i))) 1 := by fun_prop
      refine (ContinuousAt.eventually_lt hc1 hc2 ?_).mono fun _ h _ => h
      have := hji i j (Ne.symm hij)
      simp only [one_pow, sub_self, zero_mul, one_mul]
      linarith
  obtain ⟨δ₀, hδ₀1, hδ₀0, hP⟩ := exists_lt_one_of_eventually (e1.and e2)
  refine ⟨δ₀, hδ₀1, hδ₀0, fun δ hδ hδ1 => ⟨(hP δ hδ hδ1).1, fun i j hij => ?_⟩⟩
  exact (rw_cond2_iff (by linarith) hδ1 L _ _ _ _).2 ((hP δ hδ hδ1).2 i j hij)

/-! ## Proposition 151.1 -/

/-- **Proposition 151.1** (O&R, p. 151; machine form, the proof of pp. 151-152). Let `a*` be a
strictly enforceable outcome of a finite game and `(a(i))` strictly enforceable outcomes with
`a* ≻ᵢ a(i)` and `a(j) ≻ᵢ a(i)` for all `j ≠ i` (`uᵢ(a*) > uᵢ(a(i))`, `uᵢ(a(j)) > uᵢ(a(i))`), and
let `M` be an upper bound on the payoffs. Then for some `L ≥ 1` there is `δ̲ < 1` such that for
every `δ ∈ (δ̲, 1)` the profile in which every player uses the machine `rwMachine` (states
`C(j)`, `P(j, t)`) is a subgame perfect equilibrium of the δ-discounted repeated game that
generates the path `aᵗ = a*` for all `t`; `L` and `δ̲` satisfy the conditions of p. 152. -/
theorem proposition_151_1_machine [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A)
    (ha0 : IsStrictlyEnforceableOutcome u a0) (ha : ∀ i, IsStrictlyEnforceableOutcome u (a i))
    (h0i : ∀ i, u i (a i) < u i a0) (hji : ∀ i j, j ≠ i → u i (a i) < u i (a j)) {M : ℝ}
    (hM : ∀ i b, u i b ≤ M) :
    ∃ L : ℕ, 1 ≤ L ∧ ∃ δ₀ : ℝ, δ₀ < 1 ∧ ∀ δ, δ₀ < δ → δ < 1 →
      (∀ i, (rwMachine u a0 a L i).Executes (rwProfile u a0 a L i)) ∧
      IsSPE (discPrefers δ) u (rwProfile u a0 a L) ∧
      outcome (rwProfile u a0 a L) = fun _ => a0 := by
  obtain ⟨⟨L, hL1, hL⟩, hδ⟩ := claim_8_8_c u a0 a ha0 ha hji M
  obtain ⟨δ₀, hδ₀1, hδ₀0, hP⟩ := hδ L hL
  refine ⟨L, hL1, δ₀, hδ₀1, fun δ hδ hδ1 => ⟨rwMachine_executes u a0 a L,
    rwProfile_isSPE hL1 (by linarith) hδ1 hM (fun i => ha i i) (fun i => (h0i i).le)
      (fun i j hj => (hji i j hj).le) (fun i c => ?_) (fun i j hij => ?_),
    outcome_rwProfile u a0 a L⟩⟩
  · exact ((rw_cond1_iff hδ1 L _ _ _).1 ((hP δ hδ hδ1).1 i c)).le
  · exact ((rw_cond2_iff (by linarith) hδ1 L _ _ _ _).1 ((hP δ hδ hδ1).2 i j hij)).le

/-- **Proposition 151.1** (O&R, p. 151; perfect folk theorem for the discounting criterion). Let
`a*` be a strictly enforceable outcome of a finite game `⟨N, (Aᵢ), (uᵢ)⟩` and suppose there is a
collection `(a(i))_{i ∈ N}` of strictly enforceable outcomes with `a* ≻ᵢ a(i)` and `a(j) ≻ᵢ a(i)`
for every `i` and every `j ≠ i`. Then there is `δ̲ < 1` such that for all `δ ∈ (δ̲, 1)` some
subgame perfect equilibrium of the δ-discounted infinitely repeated game generates the path
`(aᵗ)` with `aᵗ = a*` for all `t`. -/
theorem proposition_151_1 [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A)
    (ha0 : IsStrictlyEnforceableOutcome u a0) (ha : ∀ i, IsStrictlyEnforceableOutcome u (a i))
    (h0i : ∀ i, u i (a i) < u i a0) (hji : ∀ i j, j ≠ i → u i (a i) < u i (a j)) :
    ∃ δ₀ : ℝ, δ₀ < 1 ∧ ∀ δ, δ₀ < δ → δ < 1 →
      ∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧ outcome s = fun _ => a0 := by
  obtain ⟨M, hM⟩ := def_8_3_a_finite u
  obtain ⟨L, -, δ₀, hδ₀, h⟩ := proposition_151_1_machine u a0 a ha0 ha h0i hji (M := M)
    fun i b => (abs_le.1 (hM i b)).2
  exact ⟨δ₀, hδ₀, fun δ hδ hδ1 => ⟨_, (h δ hδ hδ1).2⟩⟩

/-! ## Claim 8.9 (a): after a deviation, play depends only on the deviant -/

/-- **Claim** (O&R, §8.9, p. 153). In the equilibrium of Proposition 151.1, when a player `k`
deviates alone after any history `h` (in any state other than a punishment of `k` himself), the
subsequent sequence of action profiles depends only on the identity of the deviant: it is the
path the machines generate from `P(k, L)`, whatever the history that preceded the deviation. -/
theorem claim_8_9_a [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (L : ℕ) (h : RHist A) {k : ι}
    (hk : ∀ n, rwState u a0 a L h ≠ .inr (k, n)) {x : Profile A}
    (hxk : x k ≠ play (rwProfile u a0 a L) h k)
    (hx : ∀ l, l ≠ k → x l = play (rwProfile u a0 a L) h l) :
    pathFrom (rwProfile u a0 a L) (h ++ [x]) =
      fun t => rwOutP u a0 a (rwDec^[t] (.inr (k, L - 1))) := by
  have hxe : x = Function.update (rwOutP u a0 a (rwState u a0 a L h)) k (x k) := by
    funext l
    by_cases hl : l = k
    · subst hl
      simp
    · rw [Function.update_of_ne hl, hx l hl]
      rfl
  funext t
  rw [pathFrom_rwProfile, rwState_append_singleton, hxe, rwTrans_dev u a0 a L hk hxk]

/-- In the equilibrium of Proposition 151.1 a deviation of the punished player `k` during his own
punishment `P(k, t)` is ignored by the transitions (bullet "From `P(j, t)`" of p. 152): the
subsequent play is the same as if he had not deviated. -/
theorem claim_8_9_a_self [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (L : ℕ) (h : RHist A) {k : ι}
    {n : ℕ} (hk : rwState u a0 a L h = .inr (k, n)) (b : A k) :
    pathFrom (rwProfile u a0 a L) (h ++ [Function.update (play (rwProfile u a0 a L) h) k b]) =
      pathFrom (rwProfile u a0 a L) (h ++ [play (rwProfile u a0 a L) h]) := by
  funext t
  rw [pathFrom_rwProfile, pathFrom_rwProfile, rwState_append_singleton,
    rwState_append_singleton, play_rwProfile, hk, rwTrans_self_punish, rwTrans_conform]

/-! ## The Prisoner's Dilemma: grim trigger and always-defect

Claims 8.1 (b), 8.2 (b) (discounting half) and notes (b). -/

/-- The grim profile of the repeated Prisoner's Dilemma: both players use `grimStrategy`
(Example 141.1). -/
def grimProfile : RProfile (fun _ : Fin 2 => Fin 2) := fun _ => grimStrategy

/-- The profile in which both players choose `D` after every history. -/
def allDProfile : RProfile (fun _ : Fin 2 => Fin 2) := fun _ _ => 1

/-- A history is cooperative if `(C, C)` was played in every period. -/
def PDCoop (h : RHist (fun _ : Fin 2 => Fin 2)) : Prop := ∀ a ∈ h, a = prof2 0 0

theorem pdCoop_append (h : RHist (fun _ : Fin 2 => Fin 2)) (x : PDOutcome) :
    PDCoop (h ++ [x]) ↔ PDCoop h ∧ x = prof2 0 0 := by
  unfold PDCoop
  rw [List.forall_mem_append]
  simp

theorem play_grimProfile_coop {h : RHist (fun _ : Fin 2 => Fin 2)} (hc : PDCoop h) :
    play grimProfile h = prof2 0 0 := by
  funext i
  simp only [play, grimProfile, grimStrategy]
  split_ifs with h'
  · fin_cases i <;> rfl
  · exact absurd hc h'

theorem play_grimProfile_not_coop {h : RHist (fun _ : Fin 2 => Fin 2)} (hc : ¬ PDCoop h) :
    play grimProfile h = prof2 1 1 := by
  funext i
  have hc' : ¬ ∀ a ∈ h, a = prof2 0 0 := hc
  fin_cases i <;> simp only [play, grimProfile, grimStrategy, hc', ↓reduceIte] <;> rfl

/-- Along a cooperative history the grim profile plays `(C, C)` forever. -/
theorem pathFrom_grimProfile_coop {h : RHist (fun _ : Fin 2 => Fin 2)} (hc : PDCoop h) (t : ℕ) :
    pathFrom grimProfile h t = prof2 0 0 := by
  induction t generalizing h with
  | zero => exact play_grimProfile_coop hc
  | succ t ih =>
    rw [pathFrom_succ]
    exact ih ((pdCoop_append _ _).2 ⟨hc, play_grimProfile_coop hc⟩)

/-- After any non-cooperative history the grim profile plays `(D, D)` forever. -/
theorem pathFrom_grimProfile_not_coop {h : RHist (fun _ : Fin 2 => Fin 2)} (hc : ¬ PDCoop h)
    (t : ℕ) : pathFrom grimProfile h t = prof2 1 1 := by
  induction t generalizing h with
  | zero => exact play_grimProfile_not_coop hc
  | succ t ih =>
    rw [pathFrom_succ]
    exact ih fun h' => hc ((pdCoop_append _ _).1 h').1

theorem pathFrom_allDProfile (h : RHist (fun _ : Fin 2 => Fin 2)) (t : ℕ) :
    pathFrom allDProfile h t = prof2 1 1 := by
  funext i
  fin_cases i <;> rfl

/-- The discounted sum of a constant stream. -/
theorem tsum_disc_const {δ c : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) {v : ℕ → ℝ} (hv : ∀ n, v n = c) :
    ∑' n, δ ^ n * v n = c * (1 - δ)⁻¹ := by
  simp only [hv]
  rw [tsum_mul_right, tsum_geometric_of_lt_one h0 h1, mul_comm]

theorem pdU_cc (i : Fin 2) : pdU i (prof2 0 0) = 3 := by
  fin_cases i <;> simp [pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁, prisonersDilemmaU₂]

theorem pdU_dd (i : Fin 2) : pdU i (prof2 1 1) = 1 := by
  fin_cases i <;> simp [pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁, prisonersDilemmaU₂]

/-- A lone defection from `(C, C)` yields `4`. -/
theorem pdU_update_cc (i a : Fin 2) (ha : a ≠ 0) :
    pdU i (Function.update (prof2 0 0 : PDOutcome) i a) = 4 := by
  obtain rfl : a = 1 := by fin_cases a <;> simp_all
  fin_cases i
  · change pdU 0 (Function.update (prof2 0 0 : PDOutcome) 0 1) = 4
    rw [show Function.update (prof2 0 0 : PDOutcome) 0 1 = prof2 1 0 by
      funext k; fin_cases k <;> rfl]
    simp [pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁, prisonersDilemmaU₂]
  · change pdU 1 (Function.update (prof2 0 0 : PDOutcome) 1 1) = 4
    rw [show Function.update (prof2 0 0 : PDOutcome) 1 1 = prof2 0 1 by
      funext k; fin_cases k <;> rfl]
    simp [pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁, prisonersDilemmaU₂]

/-- Against `D`, any action yields at most `1`. -/
theorem pdU_update_dd_le (i a : Fin 2) :
    pdU i (Function.update (prof2 1 1 : PDOutcome) i a) ≤ 1 := by
  fin_cases i <;> fin_cases a
  · change pdU 0 (Function.update (prof2 1 1 : PDOutcome) 0 0) ≤ 1
    rw [show Function.update (prof2 1 1 : PDOutcome) 0 0 = prof2 0 1 by
      funext k; fin_cases k <;> rfl]
    simp [pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁, prisonersDilemmaU₂]
  · change pdU 0 (Function.update (prof2 1 1 : PDOutcome) 0 1) ≤ 1
    have hx : Function.update (prof2 1 1 : PDOutcome) 0 1 = prof2 1 1 :=
      Function.update_eq_self_iff.2 rfl
    simp only [hx, pdU_dd, le_refl]
  · change pdU 1 (Function.update (prof2 1 1 : PDOutcome) 1 0) ≤ 1
    rw [show Function.update (prof2 1 1 : PDOutcome) 1 0 = prof2 1 0 by
      funext k; fin_cases k <;> rfl]
    simp [pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁, prisonersDilemmaU₂]
  · change pdU 1 (Function.update (prof2 1 1 : PDOutcome) 1 1) ≤ 1
    have hx : Function.update (prof2 1 1 : PDOutcome) 1 1 = prof2 1 1 :=
      Function.update_eq_self_iff.2 rfl
    simp only [hx, pdU_dd, le_refl]

theorem tsum_grimProfile_coop {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    {h : RHist (fun _ : Fin 2 => Fin 2)} (hc : PDCoop h) (i : Fin 2) :
    ∑' n, δ ^ n * stream pdU grimProfile h i n = 3 * (1 - δ)⁻¹ :=
  tsum_disc_const h0 h1 fun n => by rw [stream, pathFrom_grimProfile_coop hc, pdU_cc]

theorem tsum_grimProfile_not_coop {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    {h : RHist (fun _ : Fin 2 => Fin 2)} (hc : ¬ PDCoop h) (i : Fin 2) :
    ∑' n, δ ^ n * stream pdU grimProfile h i n = 1 * (1 - δ)⁻¹ :=
  tsum_disc_const h0 h1 fun n => by rw [stream, pathFrom_grimProfile_not_coop hc, pdU_dd]

theorem pdCoop_nil : PDCoop ([] : RHist (fun _ : Fin 2 => Fin 2)) := by
  simp [PDCoop]

/-- **Claim** (O&R, §8.1, p. 133; precise kernel). In the δ-discounted infinitely repeated
Prisoner's Dilemma of Figure 134.1, "`(C, C)` in every period is stable if each player believes
that a defection will terminate the cooperation": the grim profile (both players use the grim
strategy of Example 141.1) is a subgame perfect equilibrium iff `δ ≥ 1/3`
(`3/(1 − δ) ≥ 4 + δ/(1 − δ)`). -/
theorem claim_8_1_b {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) :
    IsSPE (discPrefers δ) pdU grimProfile ↔ 1 / 3 ≤ δ := by
  obtain ⟨B, hB⟩ := def_8_3_a_finite pdU
  rw [lemma_153_1_value hB h0 h1]
  have hK : (1 - δ) * (1 - δ)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have hKpos : 0 < (1 - δ)⁻¹ := inv_pos.2 (by linarith)
  constructor
  · intro H
    have := H [] 0 1
    have hnc : ¬ PDCoop ([] ++ [Function.update (prof2 0 0 : PDOutcome) 0 1]) := by
      rw [pdCoop_append]
      intro h
      have := congrFun h.2 0
      simp at this
    rw [play_grimProfile_coop pdCoop_nil, tsum_grimProfile_not_coop h0 h1 hnc,
      tsum_grimProfile_coop h0 h1 pdCoop_nil, pdU_update_cc 0 1 (by decide)] at this
    nlinarith
  · intro hδ h i a
    by_cases hc : PDCoop h
    · rw [play_grimProfile_coop hc, tsum_grimProfile_coop h0 h1 hc]
      by_cases ha : a = 0
      · subst ha
        have hx : Function.update (prof2 0 0 : PDOutcome) i 0 = prof2 0 0 :=
          Function.update_eq_self_iff.2 (by fin_cases i <;> rfl)
        rw [hx, tsum_grimProfile_coop h0 h1 ((pdCoop_append _ _).2 ⟨hc, rfl⟩), pdU_cc]
        nlinarith
      · have hnc : ¬ PDCoop (h ++ [Function.update (prof2 0 0 : PDOutcome) i a]) := by
          intro h'
          have := congrFun ((pdCoop_append _ _).1 h').2 i
          fin_cases i <;> simp_all
        rw [tsum_grimProfile_not_coop h0 h1 hnc, pdU_update_cc i a ha]
        nlinarith
    · have hnc : ¬ PDCoop (h ++ [Function.update (play grimProfile h) i a]) :=
        fun h' => hc ((pdCoop_append _ _).1 h').1
      rw [tsum_grimProfile_not_coop h0 h1 hnc, tsum_grimProfile_not_coop h0 h1 hc,
        play_grimProfile_not_coop hc]
      have := pdU_update_dd_le i a
      nlinarith

/-- **Claim** (O&R, §8.2, pp. 134-135; discounting half of the precise kernel, the limit of means
half is `claim_8_2_b`). In the δ-discounted infinitely repeated Prisoner's Dilemma with
`δ ≥ 1/3`, `(3, 3)` is a subgame perfect equilibrium payoff profile (of the grim profile). -/
theorem claim_8_2_b_disc {δ : ℝ} (hδ : 1 / 3 ≤ δ) (h1 : δ < 1) :
    IsSPE (discPrefers δ) pdU grimProfile ∧ ∀ i, discValue δ pdU grimProfile i = 3 := by
  have h0 : 0 ≤ δ := by linarith
  refine ⟨(claim_8_1_b h0 h1).2 hδ, fun i => ?_⟩
  rw [discValue, discPayoff, tsum_grimProfile_coop h0 h1 pdCoop_nil]
  field_simp [(sub_pos.2 h1).ne']

theorem play_allDProfile (h : RHist (fun _ : Fin 2 => Fin 2)) :
    play allDProfile h = prof2 1 1 := by
  funext i
  fin_cases i <;> rfl

/-- Always defecting is a subgame perfect equilibrium of the δ-discounted repeated Prisoner's
Dilemma, for every `δ ∈ [0, 1)`. -/
theorem allDProfile_isSPE {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) :
    IsSPE (discPrefers δ) pdU allDProfile := by
  obtain ⟨B, hB⟩ := def_8_3_a_finite pdU
  rw [lemma_153_1_value hB h0 h1]
  intro h i a
  have hs : ∀ g, ∑' n, δ ^ n * stream pdU allDProfile g i n = 1 * (1 - δ)⁻¹ := fun g =>
    tsum_disc_const h0 h1 fun n => by rw [stream, pathFrom_allDProfile, pdU_dd]
  have hK : (1 - δ) * (1 - δ)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have hKpos : 0 < (1 - δ)⁻¹ := inv_pos.2 (by linarith)
  rw [hs, hs, play_allDProfile]
  have := pdU_update_dd_le i a
  nlinarith

/-- In the Prisoner's Dilemma `(C, C)` is efficient: no outcome gives both players at least
`3` except `(C, C)` itself. -/
theorem pd_cc_efficient (b : PDOutcome) (hb : ∀ i, pdU i (prof2 0 0) ≤ pdU i b) :
    b = prof2 0 0 := by
  obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, b = prof2 x y := ⟨b 0, b 1, eq_prof2 b⟩
  have h0 := hb 0
  have h1 := hb 1
  revert h0 h1
  fin_cases x <;> fin_cases y <;>
    norm_num [pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁, prisonersDilemmaU₂]

/-- **Claim** (O&R, Notes, p. 161; precise kernel). "Equilibria of repeated games are not all
efficient; further, the outcome generated by an equilibrium after a deviation may not be
efficient even if the outcome in the absence of any deviation is efficient." In the δ-discounted
repeated Prisoner's Dilemma: (a) for every `δ ∈ [0, 1)` always defecting is a subgame perfect
equilibrium whose path `(D, D), (D, D), …` is inefficient (both players prefer `(C, C)`); (b) for
`δ ∈ [1/3, 1)` the grim profile is a subgame perfect equilibrium whose path is the efficient
`(C, C), (C, C), …` but after any deviation the path is the inefficient `(D, D), (D, D), …`. -/
theorem claim_8_notes_b :
    (∀ δ : ℝ, 0 ≤ δ → δ < 1 → IsSPE (discPrefers δ) pdU allDProfile ∧
      outcome allDProfile = fun _ => prof2 1 1) ∧
    (∀ i, pdU i (prof2 1 1) < pdU i (prof2 0 0)) ∧
    (∀ b : PDOutcome, (∀ i, pdU i (prof2 0 0) ≤ pdU i b) → b = prof2 0 0) ∧
    ∀ δ : ℝ, 1 / 3 ≤ δ → δ < 1 → IsSPE (discPrefers δ) pdU grimProfile ∧
      outcome grimProfile = (fun _ => prof2 0 0) ∧
      ∀ h, ¬ PDCoop h → ∀ t, pathFrom grimProfile h t = prof2 1 1 := by
  refine ⟨fun δ h0 h1 => ⟨allDProfile_isSPE h0 h1, funext fun t => pathFrom_allDProfile [] t⟩,
    fun i => by rw [pdU_dd, pdU_cc]; norm_num, pd_cc_efficient, fun δ hδ h1 => ⟨?_, ?_, ?_⟩⟩
  · exact (claim_8_1_b (by linarith) h1).2 hδ
  · exact funext fun t => pathFrom_grimProfile_coop pdCoop_nil t
  · exact fun h hc t => pathFrom_grimProfile_not_coop hc t

/-! ## Exercise 152.1: a three-player game with infinite action sets -/

/-- The action sets of Exercise 152.1: `Aᵢ = [0, 1]` (infinite). -/
abbrev ExrA : Fin 3 → Type := fun _ => Set.Icc (0 : ℝ) 1

/-- The common payoff of Exercise 152.1: `a₁a₂a₃ + (1 − a₁)(1 − a₂)(1 − a₃)`. -/
def exrF (a : Profile ExrA) : ℝ :=
  (a 0 : ℝ) * a 1 * a 2 + (1 - (a 0 : ℝ)) * (1 - (a 1 : ℝ)) * (1 - (a 2 : ℝ))

/-- The payoff functions of Exercise 152.1 (the same for every player). -/
def exrU : Fin 3 → Profile ExrA → ℝ := fun _ => exrF

/-- The action `0 ∈ [0, 1]`. -/
def exrZero : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩

/-- The action `1 ∈ [0, 1]`. -/
def exrOne : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩

theorem exrF_nonneg (a : Profile ExrA) : 0 ≤ exrF a := by
  have h0 := (a 0).2
  have h1 := (a 1).2
  have h2 := (a 2).2
  unfold exrF
  refine add_nonneg (mul_nonneg (mul_nonneg h0.1 h1.1) h2.1)
    (mul_nonneg (mul_nonneg ?_ ?_) ?_) <;> linarith [h0.2, h1.2, h2.2]

theorem exrF_le_one (a : Profile ExrA) : exrF a ≤ 1 := by
  have h0 := (a 0).2
  have h1 := (a 1).2
  have h2 := (a 2).2
  unfold exrF
  have hyz : (a 1 : ℝ) * a 2 ≤ 1 := by nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hyz' : (1 - (a 1 : ℝ)) * (1 - (a 2 : ℝ)) ≤ 1 := by
    nlinarith [h1.1, h1.2, h2.1, h2.2]
  nlinarith [mul_le_mul_of_nonneg_left hyz h0.1,
    mul_le_mul_of_nonneg_left hyz' (by linarith [h0.2] : (0 : ℝ) ≤ 1 - a 0)]

theorem exrU_abs_le (i : Fin 3) (a : Profile ExrA) : |exrU i a| ≤ 1 :=
  abs_le.2 ⟨by have := exrF_nonneg a; change -1 ≤ exrF a; linarith, exrF_le_one a⟩

theorem exrF_update_zero (x : Profile ExrA) (b : Set.Icc (0 : ℝ) 1) :
    exrF (Function.update x 0 b) =
      (b : ℝ) * x 1 * x 2 + (1 - (b : ℝ)) * (1 - (x 1 : ℝ)) * (1 - (x 2 : ℝ)) := by
  rw [exrF, Function.update_self, Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide),
    Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide)]

theorem exrF_update_one (x : Profile ExrA) (b : Set.Icc (0 : ℝ) 1) :
    exrF (Function.update x 1 b) =
      (x 0 : ℝ) * b * x 2 + (1 - (x 0 : ℝ)) * (1 - (b : ℝ)) * (1 - (x 2 : ℝ)) := by
  rw [exrF, Function.update_self, Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide),
    Function.update_of_ne (show (2 : Fin 3) ≠ 1 by decide)]

theorem exrF_update_two (x : Profile ExrA) (b : Set.Icc (0 : ℝ) 1) :
    exrF (Function.update x 2 b) =
      (x 0 : ℝ) * x 1 * b + (1 - (x 0 : ℝ)) * (1 - (x 1 : ℝ)) * (1 - (b : ℝ)) := by
  rw [exrF, Function.update_self, Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide),
    Function.update_of_ne (show (1 : Fin 3) ≠ 2 by decide)]

/-- The punishment of player `i` in Exercise 152.1: the next player (mod 3) chooses `0`, the
other `1`; then `i`'s payoff is `0` whatever he does. -/
def exrPun (i : Fin 3) : Profile ExrA := fun k => if k = i + 1 then exrZero else exrOne

theorem exrF_update_exrPun (i : Fin 3) (b : Set.Icc (0 : ℝ) 1) :
    exrF (Function.update (exrPun i) i b) = 0 := by
  fin_cases i
  · change exrF (Function.update (exrPun 0) 0 b) = 0
    rw [exrF_update_zero]
    simp [exrPun, exrZero, exrOne]
  · change exrF (Function.update (exrPun 1) 1 b) = 0
    rw [exrF_update_one]
    simp [exrPun, exrZero, exrOne]
  · change exrF (Function.update (exrPun 2) 2 b) = 0
    rw [exrF_update_two]
    simp [exrPun, exrZero, exrOne]

/-- In Exercise 152.1 every player's minmax payoff is `vᵢ = 0`. -/
theorem exr_minimaxValue (i : Fin 3) : minimaxValue exrU i = 0 := by
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨exrZero⟩
  have hne : Nonempty (Profile ExrA) := ⟨fun _ => exrZero⟩
  refine le_antisymm ?_ (le_ciInf fun x => ?_)
  · refine (minimaxValue_le_bestReplyValue exrU_abs_le i (exrPun i)).trans (le_of_eq ?_)
    change (⨆ b, exrF (Function.update (exrPun i) i b)) = 0
    simp only [exrF_update_exrPun, ciSup_const]
  · have := le_bestReplyValue exrU_abs_le i x (x i)
    rw [Function.update_eq_self] at this
    exact (exrF_nonneg x).trans this

/-- The profile `(x, 1, 1)`, whose common payoff is `x`. -/
def exrProf (x : Set.Icc (0 : ℝ) 1) : Profile ExrA := fun k => if k = 0 then x else exrOne

theorem exrF_exrProf (x : Set.Icc (0 : ℝ) 1) : exrF (exrProf x) = x := by
  simp [exrF, exrProf, exrOne]

/-- **Exercise 152.1 (a)** (O&R, pp. 152-153). In the game of Exercise 152.1 every minmax payoff
is `vᵢ = 0`, so the enforceable payoff profiles are `{(x, x, x) : x ∈ [0, 1]}` (all payoff profiles
of the game) and the strictly enforceable ones are those with `x ∈ (0, 1]`. -/
theorem exercise_152_1_a :
    (∀ i, minimaxValue exrU i = 0) ∧
    {w | IsPayoffProfile exrU w ∧ IsEnforceable exrU w} =
      {w | ∃ x ∈ Set.Icc (0 : ℝ) 1, w = fun _ => x} ∧
    {w | IsPayoffProfile exrU w ∧ IsStrictlyEnforceable exrU w} =
      {w | ∃ x ∈ Set.Ioc (0 : ℝ) 1, w = fun _ => x} := by
  refine ⟨exr_minimaxValue, ?_, ?_⟩
  · ext w
    constructor
    · rintro ⟨⟨a, rfl⟩, -⟩
      exact ⟨exrF a, ⟨exrF_nonneg a, exrF_le_one a⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨exrProf ⟨x, hx⟩, funext fun _ => (exrF_exrProf ⟨x, hx⟩).symm⟩, fun i => ?_⟩
      rw [exr_minimaxValue]
      exact hx.1
  · ext w
    constructor
    · rintro ⟨⟨a, rfl⟩, he⟩
      have := he 0
      rw [exr_minimaxValue] at this
      exact ⟨exrF a, ⟨this, exrF_le_one a⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨exrProf ⟨x, Set.Ioc_subset_Icc_self hx⟩,
        funext fun _ => (exrF_exrProf ⟨x, Set.Ioc_subset_Icc_self hx⟩).symm⟩, fun i => ?_⟩
      rw [exr_minimaxValue]
      exact hx.1

/-- In every action profile of Exercise 152.1 some player can secure at least `1/4` by a change
of his action: two of the three actions lie on the same side of `1/2`. -/
theorem exr_dev (x : Profile ExrA) : ∃ d : Fin 3, ∃ b, 1 / 4 ≤ exrF (Function.update x d b) := by
  have h0 := (x 0).2
  have h1 := (x 1).2
  have h2 := (x 2).2
  rcases le_total (x 1 : ℝ) (1 / 2) with hy | hy <;>
    rcases le_total (x 2 : ℝ) (1 / 2) with hz | hz
  · refine ⟨0, exrZero, ?_⟩
    rw [exrF_update_zero]
    simp only [exrZero]
    nlinarith
  · rcases le_total (x 0 : ℝ) (1 / 2) with hx | hx
    · refine ⟨2, exrZero, ?_⟩
      rw [exrF_update_two]
      simp only [exrZero]
      nlinarith
    · refine ⟨1, exrOne, ?_⟩
      rw [exrF_update_one]
      simp only [exrOne]
      nlinarith
  · rcases le_total (x 0 : ℝ) (1 / 2) with hx | hx
    · refine ⟨1, exrZero, ?_⟩
      rw [exrF_update_one]
      simp only [exrZero]
      nlinarith
    · refine ⟨2, exrOne, ?_⟩
      rw [exrF_update_two]
      simp only [exrOne]
      nlinarith
  · refine ⟨0, exrOne, ?_⟩
    rw [exrF_update_zero]
    simp only [exrOne]
    nlinarith

/-- **Exercise 152.1 (b)** (O&R, p. 153). For any discount factor `δ` (the book: `δ ∈ (0, 1)`;
the proof also covers `δ = 0`) the payoff of any player in any subgame perfect equilibrium of the
δ-discounted repeated game of Exercise 152.1 is at least `1/4` — after every history. The action
sets are infinite. -/
theorem exercise_152_1_b {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (s : RProfile ExrA)
    (hs : IsSPE (discPrefers δ) exrU s) (h : RHist ExrA) (i : Fin 3) :
    1 / 4 ≤ discPayoff δ (stream exrU s h i) := by
  have hos := (lemma_153_1_value exrU_abs_le h0 h1 s).1 hs
  set W : RHist ExrA → ℝ := fun g => discPayoff δ (stream exrU s g 0) with hW
  have hWi : ∀ g j, discPayoff δ (stream exrU s g j) = W g := fun _ _ => rfl
  have hbd : ∀ g, 0 ≤ W g := fun g =>
    le_discPayoff h0 h1 (boundedStream_stream exrU_abs_le s g 0) fun t => exrF_nonneg _
  have hB : BddBelow (Set.range W) := ⟨0, fun _ ⟨g, hg⟩ => hg ▸ hbd g⟩
  set m := ⨅ g, W g with hm
  have hpos : 0 < 1 - δ := by linarith
  have key : ∀ g, (1 - δ) / 4 + δ * m ≤ W g := by
    intro g
    obtain ⟨d, b, hb⟩ := exr_dev (play s g)
    have hd := hos g d b
    have e1 : (1 - δ) * ∑' n, δ ^ n * stream exrU s g d n = W g := (hWi g d).symm.trans rfl
    have e2 : (1 - δ) * ∑' n, δ ^ n * stream exrU s (g ++ [Function.update (play s g) d b]) d n =
        W (g ++ [Function.update (play s g) d b]) := rfl
    have hm' : m ≤ W (g ++ [Function.update (play s g) d b]) := ciInf_le hB _
    have hb' : 1 / 4 ≤ exrU d (Function.update (play s g) d b) := hb
    nlinarith [mul_le_mul_of_nonneg_left hd hpos.le]
  have hm4 : (1 - δ) / 4 + δ * m ≤ m := le_ciInf key
  have hm4' : 1 / 4 ≤ m := by nlinarith
  rw [hWi]
  exact hm4'.trans (ciInf_le hB h)

/-- The outcome `a* = (9/10, 1/10, 1/2)` of Exercise 152.1 (common payoff `9/100`). -/
noncomputable def exrStar : Profile ExrA :=
  fun k => if k = 0 then ⟨9 / 10, by norm_num⟩ else if k = 1 then ⟨1 / 10, by norm_num⟩
    else ⟨1 / 2, by norm_num⟩

theorem exrF_exrStar : exrF exrStar = 9 / 100 := by
  simp [exrF, exrStar]
  norm_num

/-- **Exercise 152.1 (c)** (O&R, p. 153). Reconciliation with Proposition 151.1: (i) no family
`(a(i))` satisfies the hypothesis `a(j) ≻ᵢ a(i)` for `j ≠ i` (the payoffs are common, so
`a(1) ≻₀ a(0)` and `a(0) ≻₁ a(1)` contradict each other); (ii) the outcome
`a* = (9/10, 1/10, 1/2)` is strictly enforceable (payoff `9/100 > 0 = vᵢ`) but, by (b), for no
`δ ∈ [0, 1)` is the path `(a*, a*, …)` generated by a subgame perfect equilibrium; so the
conclusion of Proposition 151.1 fails for `a*` and the proposition's extra hypothesis cannot be
dropped. -/
theorem exercise_152_1_c :
    (∀ a : Fin 3 → Profile ExrA, ¬ ∀ i j, j ≠ i → exrU i (a i) < exrU i (a j)) ∧
    IsStrictlyEnforceableOutcome exrU exrStar ∧
    (∀ δ : ℝ, 0 ≤ δ → δ < 1 →
      ¬ ∃ s : RProfile ExrA, IsSPE (discPrefers δ) exrU s ∧ outcome s = fun _ => exrStar) ∧
    ¬ ∃ δ₀ : ℝ, δ₀ < 1 ∧ ∀ δ, δ₀ < δ → δ < 1 →
      ∃ s : RProfile ExrA, IsSPE (discPrefers δ) exrU s ∧ outcome s = fun _ => exrStar := by
  have hno : ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
      ¬ ∃ s : RProfile ExrA, IsSPE (discPrefers δ) exrU s ∧ outcome s = fun _ => exrStar := by
    rintro δ h0 h1 ⟨s, hs, ho⟩
    have hb := exercise_152_1_b h0 h1 s hs [] 0
    have : stream exrU s [] 0 = fun _ => exrF exrStar := by
      funext t
      change exrU 0 (outcome s t) = _
      rw [ho]
      rfl
    rw [this, discPayoff_const h0 h1, exrF_exrStar] at hb
    norm_num at hb
  refine ⟨fun a h => ?_, fun i => ?_, hno, ?_⟩
  · have h01 := h 0 1 (by decide)
    have h10 := h 1 0 (by decide)
    exact absurd (h01.trans h10) (lt_irrefl _)
  · rw [exr_minimaxValue]
    change 0 < exrF exrStar
    rw [exrF_exrStar]
    norm_num
  · rintro ⟨δ₀, hδ₀, H⟩
    have hδ : max δ₀ 0 < (max δ₀ 0 + 1) / 2 := by
      have := max_lt hδ₀ (show (0 : ℝ) < 1 by norm_num)
      linarith
    exact hno ((max δ₀ 0 + 1) / 2) (by positivity)
      (by have := max_lt hδ₀ (show (0 : ℝ) < 1 by norm_num); linarith)
      (H _ (lt_of_le_of_lt (le_max_left _ _) hδ)
        (by have := max_lt hδ₀ (show (0 : ℝ) < 1 by norm_num); linarith))

end OR.RepeatedGames
