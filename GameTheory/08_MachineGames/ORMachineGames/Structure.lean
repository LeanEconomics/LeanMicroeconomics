/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORMachineGames.BestResponse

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
