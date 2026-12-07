/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORMachineGames.Lexicographic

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
