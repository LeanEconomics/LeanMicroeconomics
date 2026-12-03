/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORMachineGames.Structure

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
