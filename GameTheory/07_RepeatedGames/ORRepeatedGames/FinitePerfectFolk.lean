/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORRepeatedGames.FinitelyRepeated

/-!
# A perfect folk theorem for finitely repeated games (O&R §8.10.3, pp. 159-160)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 8, §8.10.3 (pp. 159-160):
claim 8.10 (l) and Proposition 160.1 (Benoît and Krishna's perfect folk theorem for finitely
repeated games, stated without proof in the book), with the three-stage construction sketched
on pp. 159-160 (claim 8.10 (m)). Finite action sets throughout. Book period `t = 1, 2, …` is
Lean index `t = 0, 1, …`.

## Proposition 160.1 (proved in full)
* The three-stage machine `fpMachine` (`fpProfile`, `fpState`): state = (period, state of the
  machine of Proposition 151.1, stage-2 label). Stage 1 (`t < T1`) plays `a*` with the minmax
  punishments `P(j, ·)` and reconciliation states `C(j)` of Proposition 151.1 (`rwTrans`, no
  discounting); these run on through stage 2. A lone deviant `k` in stage 2 (`T1 ≤ t < T2`) is
  labelled and his worst stage Nash equilibrium `wst k` is played in every remaining period.
  Stage 3 (`t ≥ T2`) plays a sequence `e` of stage Nash equilibria (the players' better
  equilibria in turn).
* Finite-horizon sums of the 151.1 machine `rwSum` (`rwSum_inl`, `rwSum_inr`) and its one-shot
  check `rwFin_oneShot`; values `fpVal_some`, `fpVal_late`, `fpVal_early`, `fpVal_start`;
  `fp_oneShot`, `fpProfile_isFinSPE` (by the one deviation property `isFinSPE_iff_oneShot`),
  `fpProfile_finPayoff` (payoff within `2RM/T` of `uᵢ(a*)`).
* `claim_8_10_m`: the stage lengths `L`, `Q`, `R` do not depend on `T`; `proposition_160_1`;
  `proposition_160_1_example` (a game satisfying all hypotheses, `fp160U`).

## Claim 8.10 (l)
Nash reversion machine `nrMachine` (cycle with average `w`, then `â`; `ǎ` for ever after a
deviation before the last `R` periods): `nrProfile_isFinSPE`, `claim_8_10_l_of_le` (needs only
`wᵢ ≥ uᵢ(ǎ)`), `claim_8_10_l` (book form, with "feasible" and "approximately" added),
`claim_8_10_l_fig158`.

## Departures
The book's sketch is not an SPE as literally stated: a stage-2 deviation "ignored until the
beginning of the third stage" leaves the deviant free to deviate again in every remaining
stage-2 period at no extra cost (profitable when `a*ᵢ` is not a best response to `a*₋ᵢ`). We
punish a stage-2 deviant at once with his worst Nash equilibrium. Reconciliation states last
until the end of stage 2. Only `uᵢ(a(i)) ≤ uᵢ(a*)` (weak) is used. See the corrections file.
-/

namespace OR.RepeatedGames

open OR.StrategicGames OR.PerfectInformation MWG.MarketPower

variable {ι : Type*} {A : ι → Type*}

/-! ## Finite sums along the conforming run of the machine of Proposition 151.1 -/

/-- Player `i`'s total payoff in `m` periods of the conforming run of the machine of
Proposition 151.1 from the state `σ`. -/
noncomputable def rwSum [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (i : ι) (σ : RWState ι)
    (m : ℕ) : ℝ :=
  ∑ n ∈ Finset.range m, u i (rwOutP u a0 a (rwDec^[n] σ))

theorem rwSum_zero [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (i : ι) (σ : RWState ι) :
    rwSum u a0 a i σ 0 = 0 := by
  simp [rwSum]

theorem rwSum_succ [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (i : ι) (σ : RWState ι)
    (m : ℕ) :
    rwSum u a0 a i σ (m + 1) = u i (rwOutP u a0 a σ) + rwSum u a0 a i (rwDec σ) m := by
  unfold rwSum
  rw [Finset.sum_range_succ']
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  ring

theorem rwOutP_inl [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (c : Option ι) :
    rwOutP u a0 a (.inl c) = rwTarget a0 a c := rfl

theorem rwOutP_inr [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (j : ι) (n : ℕ) :
    rwOutP u a0 a (.inr (j, n)) = punProf u j := rfl

/-- In `C(c)` the conforming run stays in `C(c)`. -/
theorem rwSum_inl [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (i : ι) (c : Option ι)
    (m : ℕ) : rwSum u a0 a i (.inl c) m = m * u i (rwTarget a0 a c) := by
  unfold rwSum
  simp only [rwDec_iterate_inl, rwOutP_inl, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- From `P(j, n + 1)`: `n + 1` periods of punishment of `j`, then `a(j)`. -/
theorem rwSum_inr [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (i j : ι) (n r : ℕ) :
    rwSum u a0 a i (.inr (j, n)) (n + 1 + r) = (n + 1) * u i (punProf u j) + r * u i (a j) := by
  induction n with
  | zero =>
    rw [show 0 + 1 + r = r + 1 by omega, rwSum_succ, rwOutP_inr,
      show rwDec (.inr (j, 0) : RWState ι) = .inl (some j) from rfl, rwSum_inl]
    change _ + _ * u i (a j) = _
    push_cast
    ring
  | succ n ih =>
    rw [show n + 1 + 1 + r = (n + 1 + r) + 1 by omega, rwSum_succ, rwOutP_inr,
      show rwDec (.inr (j, n + 1) : RWState ι) = .inr (j, n) from rfl, ih]
    push_cast
    ring

theorem rwSum_ge [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {u : ι → Profile A → ℝ} {M : ℝ} (hM : ∀ i b, |u i b| ≤ M) (a0 : Profile A)
    (a : ι → Profile A) (i : ι) (σ : RWState ι) (m : ℕ) : -(m * M) ≤ rwSum u a0 a i σ m := by
  unfold rwSum
  have : ∑ _n ∈ Finset.range m, (-M) ≤ ∑ n ∈ Finset.range m, u i (rwOutP u a0 a (rwDec^[n] σ)) :=
    Finset.sum_le_sum fun n _ => (abs_le.1 (hM i _)).1
  simpa using this

/-- **The one-deviation check of the machine of Proposition 151.1 over a finite horizon** of
`m` periods (total payoffs, no discounting): if at least `D + L + 1` periods remain, where the
punishment length `L` satisfies the first condition (`H1`) and `D` the reward condition
(`H2`), no player gains by a one-period deviation in any reachable state. -/
theorem rwFin_oneShot [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {u : ι → Profile A → ℝ} {a0 : Profile A} {a : ι → Profile A} {L D m : ℕ} {M : ℝ}
    (hM : ∀ i b, |u i b| ≤ M) (hL : 1 ≤ L) (hm : D + L + 1 ≤ m)
    (hv : ∀ i, minimaxValue u i ≤ u i (a i)) (h0i : ∀ i, u i (a i) ≤ u i a0)
    (hji : ∀ i j, j ≠ i → u i (a i) ≤ u i (a j))
    (H1 : ∀ i c, M - u i (rwTarget a0 a c) ≤ L * (u i (rwTarget a0 a c) - minimaxValue u i))
    (H2 : ∀ i j, j ≠ i → 2 * L * M ≤ D * (u i (a j) - u i (a i)))
    {σ : RWState ι} (hσ : ∀ j n, σ = .inr (j, n) → n < L) (i : ι) (b : A i) :
    u i (Function.update (rwOutP u a0 a σ) i b) +
        rwSum u a0 a i (rwTrans u a0 a L σ (Function.update (rwOutP u a0 a σ) i b)) (m - 1) ≤
      rwSum u a0 a i σ m := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM i (rwOutP u a0 a σ))
  have hux := (abs_le.1 (hM i (Function.update (rwOutP u a0 a σ) i b))).2
  have hvM : |minimaxValue u i| ≤ M := by
    rw [← u_punProf_self u i]
    exact hM i _
  by_cases hb : b = rwOut u a0 a i σ
  · have hx : Function.update (rwOutP u a0 a σ) i b = rwOutP u a0 a σ := by
      rw [hb]
      exact Function.update_eq_self i _
    rw [hx, rwTrans_conform, rwSum_succ]
  obtain ⟨r, rfl⟩ : ∃ r, m' = L + r := ⟨m' - L, by omega⟩
  have hdevsum : ∀ q : RWState ι, (∀ n, q ≠ .inr (i, n)) → b ≠ rwOut u a0 a i q →
      rwSum u a0 a i (rwTrans u a0 a L q (Function.update (rwOutP u a0 a q) i b)) (L + r) =
        L * minimaxValue u i + r * u i (a i) := by
    intro q hq hbq
    rw [rwTrans_dev u a0 a L hq hbq]
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    rw [Nat.add_sub_cancel, rwSum_inr, u_punProf_self u i]
    push_cast
    ring
  have hLr : (L : ℝ) ≥ 1 := by exact_mod_cast hL
  have hDr : (D : ℝ) ≤ r := by exact_mod_cast (show D ≤ r by omega)
  rcases σ with c | ⟨j, n⟩
  · rw [hdevsum _ (fun n => Sum.inl_ne_inr) hb, rwSum_inl]
    have hwc : u i (a i) ≤ u i (rwTarget a0 a c) := by
      rcases c with _ | j
      · exact h0i i
      · by_cases hj : j = i
        · rw [hj]
          exact le_rfl
        · exact hji i j hj
    have hH := H1 i c
    rw [rwOutP_inl] at hux ⊢
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hwc (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  · by_cases hj : j = i
    · subst hj
      rw [rwTrans_self_punish, rwSum_succ]
      have hx : Function.update (rwOutP u a0 a (.inr (j, n))) j b =
          Function.update (punish u j) j b := by
        change Function.update (punProf u j) j b = _
        simp [punProf]
      have hle : u j (Function.update (rwOutP u a0 a (.inr (j, n))) j b) ≤
          u j (rwOutP u a0 a (.inr (j, n))) := by
        rw [hx, rwOutP_inr, u_punProf_self u j]
        exact u_update_punish_le u j b
      linarith
    · have hq' : ∀ k, (.inr (j, n) : RWState ι) ≠ .inr (i, k) := fun k hk => by
        simp only [Sum.inr.injEq, Prod.mk.injEq] at hk
        exact hj hk.1
      have hn := hσ j n rfl
      obtain ⟨s, hs⟩ : ∃ s, L + r + 1 = n + 1 + s := ⟨L + r - n, by omega⟩
      rw [hdevsum _ hq' hb, hs, rwSum_inr]
      have hsr : (s : ℝ) = L + r - n := by
        have : (s : ℝ) + n + 1 = L + r + 1 := by exact_mod_cast (by omega : s + n + 1 = L + r + 1)
        linarith
      have hnL : (n : ℝ) + 1 ≤ L := by exact_mod_cast hn
      have hp := abs_le.1 (hM i (punProf u j))
      have hvi := hv i
      have hwij := hji i j hj
      have hH := H2 i j hj
      have hv' := abs_le.1 hvM
      rw [hsr]
      nlinarith [mul_le_mul_of_nonneg_right hDr (sub_nonneg.2 hwij),
        mul_nonneg (sub_nonneg.2 hnL) hM0, mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
          (by linarith : 0 ≤ M - minimaxValue u i),
        mul_nonneg (by linarith : (0 : ℝ) ≤ L - n) (by linarith : 0 ≤ u i (a i) - minimaxValue u i),
        mul_nonneg (by linarith : (0 : ℝ) ≤ L - n) (sub_nonneg.2 hwij),
        mul_nonneg (by linarith : (0 : ℝ) ≤ n + 1) (by linarith : 0 ≤ M + u i (punProf u j))]

/-! ## The three-stage machine of Proposition 160.1 -/

/-- The states of the machine of Proposition 160.1: the period `t`, the state `σ` of the
machine of Proposition 151.1 (stages 1 and 2), and the stage-2 label `λ` (`some k` once player
`k` alone has deviated in stage 2). -/
abbrev FPState (ι : Type*) := ℕ × RWState ι × Option ι

/-- The transition function of Proposition 160.1 (common to all players), with stage 1 the
periods `t < T1`, stage 2 the periods `T1 ≤ t < T2`, stage 3 the periods `t ≥ T2`. The
component `σ` follows the transitions of Proposition 151.1 throughout; the label records the
first lone deviant (from the prescribed profile) of stage 2 and is never changed afterwards. -/
noncomputable def fpTrans [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (L T1 T2 : ℕ)
    (q : FPState ι) (x : Profile A) : FPState ι :=
  (q.1 + 1, rwTrans u a0 a L q.2.1 x,
    q.2.2.elim (if T1 ≤ q.1 ∧ q.1 < T2 then aloneDeviant (rwOutP u a0 a q.2.1) x else none) some)

/-- The action profile prescribed in a state of the machine of Proposition 160.1: the worst Nash
equilibrium `wst k` of `k` once `k` is labelled; otherwise the output of the machine of
Proposition 151.1 in stages 1 and 2 and the Nash equilibrium `e (t − T2)` in stage 3. -/
noncomputable def fpOutP [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (wst : ι → Profile A)
    (e : ℕ → Profile A) (T2 : ℕ) (q : FPState ι) : Profile A :=
  q.2.2.elim (if q.1 < T2 then rwOutP u a0 a q.2.1 else e (q.1 - T2)) wst

/-- **The machine of Proposition 160.1** (O&R, pp. 159-160) for player `i`. -/
noncomputable def fpMachine [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A)
    (wst : ι → Profile A) (e : ℕ → Profile A) (L T1 T2 : ℕ) (i : ι) :
    RMachine A i (FPState ι) where
  init := (0, .inl none, none)
  out q := fpOutP u a0 a wst e T2 q i
  trans := fpTrans u a0 a L T1 T2

/-- The strategy profile executed by the machines of Proposition 160.1. -/
noncomputable def fpProfile [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A)
    (wst : ι → Profile A) (e : ℕ → Profile A) (L T1 T2 : ℕ) : RProfile A :=
  execProfile (fpMachine u a0 a wst e L T1 T2)

/-- The (common) state of the machines of Proposition 160.1 after the history `h`. -/
noncomputable def fpState [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A)
    (L T1 T2 : ℕ) (h : RHist A) : FPState ι :=
  h.foldl (fpTrans u a0 a L T1 T2) (0, .inl none, none)

/-- The next state when every player follows the machines. -/
noncomputable def fpStep [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A)
    (wst : ι → Profile A) (e : ℕ → Profile A) (L T1 T2 : ℕ) (q : FPState ι) : FPState ι :=
  fpTrans u a0 a L T1 T2 q (fpOutP u a0 a wst e T2 q)

/-- Player `i`'s total payoff in `k` conforming periods of the machines from the state `q`. -/
noncomputable def fpVal [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A)
    (wst : ι → Profile A) (e : ℕ → Profile A) (L T1 T2 : ℕ) (i : ι) (q : FPState ι) (k : ℕ) :
    ℝ :=
  ∑ n ∈ Finset.range k, u i (fpOutP u a0 a wst e T2 ((fpStep u a0 a wst e L T1 T2)^[n] q))

theorem fpMachine_executes [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A)
    (wst : ι → Profile A) (e : ℕ → Profile A) (L T1 T2 : ℕ) (i : ι) :
    (fpMachine u a0 a wst e L T1 T2 i).Executes (fpProfile u a0 a wst e L T1 T2 i) :=
  fun _ => rfl

theorem play_fpProfile [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (wst : ι → Profile A)
    (e : ℕ → Profile A) (L T1 T2 : ℕ) (h : RHist A) :
    play (fpProfile u a0 a wst e L T1 T2) h =
      fpOutP u a0 a wst e T2 (fpState u a0 a L T1 T2 h) := rfl

theorem fpState_append_singleton [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A)
    (L T1 T2 : ℕ) (h : RHist A) (x : Profile A) :
    fpState u a0 a L T1 T2 (h ++ [x]) = fpTrans u a0 a L T1 T2 (fpState u a0 a L T1 T2 h) x := by
  simp [fpState, List.foldl_append]

/-- The period component of the state is the length of the history. -/
theorem fpState_fst [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (L T1 T2 : ℕ) (h : RHist A) :
    (fpState u a0 a L T1 T2 h).1 = h.length := by
  have key : ∀ (g : RHist A) (q : FPState ι),
      (g.foldl (fpTrans u a0 a L T1 T2) q).1 = q.1 + g.length := by
    intro g
    induction g with
    | nil => simp
    | cons b g ih =>
      intro q
      rw [List.foldl_cons, ih]
      simp [fpTrans]
      omega
  rw [fpState, key]
  simp

/-- The second component of the state is the state of the machine of Proposition 151.1. -/
theorem fpState_snd [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (L T1 T2 : ℕ) (h : RHist A) :
    (fpState u a0 a L T1 T2 h).2.1 = rwState u a0 a L h := by
  have key : ∀ (g : RHist A) (q : FPState ι),
      (g.foldl (fpTrans u a0 a L T1 T2) q).2.1 = g.foldl (rwTrans u a0 a L) q.2.1 := by
    intro g
    induction g with
    | nil => simp
    | cons b g ih =>
      intro q
      rw [List.foldl_cons, ih]
      rfl
  rw [fpState, key]
  rfl

/-- The path of play after any history: the outputs along the conforming run from the current
state. -/
theorem pathFrom_fpProfile [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (wst : ι → Profile A)
    (e : ℕ → Profile A) (L T1 T2 : ℕ) (h : RHist A) (t : ℕ) :
    pathFrom (fpProfile u a0 a wst e L T1 T2) h t =
      fpOutP u a0 a wst e T2 ((fpStep u a0 a wst e L T1 T2)^[t] (fpState u a0 a L T1 T2 h)) := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih =>
    rw [pathFrom_succ, ih, fpState_append_singleton, play_fpProfile]
    rfl

theorem finVal_fpProfile [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (wst : ι → Profile A)
    (e : ℕ → Profile A) (L T1 T2 : ℕ) (h : RHist A) (i : ι) (k : ℕ) :
    finVal u (fpProfile u a0 a wst e L T1 T2) h i k =
      fpVal u a0 a wst e L T1 T2 i (fpState u a0 a L T1 T2 h) k := by
  unfold finVal fpVal
  exact Finset.sum_congr rfl fun t _ => by rw [pathFrom_fpProfile]

theorem fpVal_succ [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (wst : ι → Profile A)
    (e : ℕ → Profile A) (L T1 T2 : ℕ) (i : ι) (q : FPState ι) (k : ℕ) :
    fpVal u a0 a wst e L T1 T2 i q (k + 1) =
      u i (fpOutP u a0 a wst e T2 q) +
        fpVal u a0 a wst e L T1 T2 i (fpStep u a0 a wst e L T1 T2 q) k := by
  unfold fpVal
  rw [Finset.sum_range_succ']
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  ring

/-- Once a player `κ` is labelled, `wst κ` is played in every remaining period. -/
theorem fpVal_some [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (wst : ι → Profile A)
    (e : ℕ → Profile A) (L T1 T2 : ℕ) (i κ : ι) (k t : ℕ) (σ : RWState ι) :
    fpVal u a0 a wst e L T1 T2 i (t, σ, some κ) k = k * u i (wst κ) := by
  induction k generalizing t σ with
  | zero => simp [fpVal]
  | succ k ih =>
    rw [fpVal_succ]
    change u i (wst κ) + fpVal u a0 a wst e L T1 T2 i (t + 1, _, some κ) k = _
    rw [ih]
    push_cast
    ring

/-- In stage 3 without a label the Nash equilibria `e` are played. -/
theorem fpVal_late [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (wst : ι → Profile A)
    (e : ℕ → Profile A) (L T1 T2 : ℕ) (i : ι) (k : ℕ) :
    ∀ t (σ : RWState ι), T2 ≤ t →
      fpVal u a0 a wst e L T1 T2 i (t, σ, none) k =
        ∑ m ∈ Finset.range k, u i (e (t - T2 + m)) := by
  induction k with
  | zero => simp [fpVal]
  | succ k ih =>
    intro t σ ht
    have hnt : ¬ t < T2 := by omega
    rw [fpVal_succ, Finset.sum_range_succ']
    have hout : fpOutP u a0 a wst e T2 (t, σ, none) = e (t - T2) := by
      simp [fpOutP, hnt]
    have hstep : fpStep u a0 a wst e L T1 T2 (t, σ, none) =
        (t + 1, rwTrans u a0 a L σ (e (t - T2)), none) := by
      simp [fpStep, fpTrans, hout, hnt]
    rw [hout, hstep, ih (t + 1) _ (by omega)]
    have hs : ∀ m, t + 1 - T2 + m = t - T2 + (m + 1) := fun m => by omega
    simp only [hs, add_zero]
    ring

/-- In stages 1 and 2 without a label the conforming run is that of Proposition 151.1. -/
theorem fpStep_early [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (wst : ι → Profile A)
    (e : ℕ → Profile A) (L T1 T2 : ℕ) {t : ℕ} (ht : t < T2) (σ : RWState ι) :
    fpStep u a0 a wst e L T1 T2 (t, σ, none) = (t + 1, rwDec σ, none) := by
  have hout : fpOutP u a0 a wst e T2 (t, σ, none) = rwOutP u a0 a σ := by
    simp [fpOutP, ht]
  simp only [fpStep, fpTrans, hout, rwTrans_conform, aloneDeviant_self, ite_self, Option.elim]

theorem fpVal_early [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (wst : ι → Profile A)
    (e : ℕ → Profile A) (L T1 T2 : ℕ) (i : ι) (m k : ℕ) :
    ∀ t (σ : RWState ι), t + m = T2 →
      fpVal u a0 a wst e L T1 T2 i (t, σ, none) (m + k) =
        rwSum u a0 a i σ m + fpVal u a0 a wst e L T1 T2 i (T2, rwDec^[m] σ, none) k := by
  induction m with
  | zero =>
    intro t σ ht
    simp only [add_zero] at ht
    subst ht
    simp [rwSum_zero]
  | succ m ih =>
    intro t σ ht
    have ht2 : t < T2 := by omega
    have hout : fpOutP u a0 a wst e T2 (t, σ, none) = rwOutP u a0 a σ := by
      simp [fpOutP, ht2]
    rw [show m + 1 + k = (m + k) + 1 by omega, fpVal_succ, fpStep_early u a0 a wst e L T1 T2 ht2,
      ih (t + 1) _ (by omega), rwSum_succ, hout, Function.iterate_succ_apply]
    ring

/-- Player `i`'s total payoff from the start of the `T`-period game:
`T2·uᵢ(a*) + ∑ₘ uᵢ(e m)`. -/
theorem fpVal_start [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (a0 : Profile A) (a : ι → Profile A) (wst : ι → Profile A)
    (e : ℕ → Profile A) (L T1 T2 T : ℕ) (hT : T2 ≤ T) (i : ι) :
    finVal u (fpProfile u a0 a wst e L T1 T2) [] i T =
      T2 * u i a0 + ∑ m ∈ Finset.range (T - T2), u i (e m) := by
  rw [finVal_fpProfile, show T = T2 + (T - T2) by omega,
    show fpState u a0 a L T1 T2 [] = (0, .inl none, none) from rfl,
    fpVal_early u a0 a wst e L T1 T2 i T2 (T - T2) 0 _ (by omega), rwSum_inl,
    rwDec_iterate_inl, fpVal_late u a0 a wst e L T1 T2 i _ _ _ le_rfl,
    show T2 + (T - T2) - T2 = T - T2 by omega]
  simp [rwTarget]

/-- **The one-deviation check of the machine of Proposition 160.1** in every reachable state:
stage 3 and labelled states play stage Nash equilibria and the continuation does not depend on
the current actions; a stage-2 deviant is held to his worst Nash equilibrium payoff for the rest
of the game (condition `H3`); a stage-1 deviation is checked by `rwFin_oneShot` (at least
`T2 − T1 + 1` periods remain before stage 3). -/
theorem fp_oneShot [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {u : ι → Profile A → ℝ} {a0 : Profile A} {a : ι → Profile A} {wst : ι → Profile A}
    {e : ℕ → Profile A} {L T1 T2 T : ℕ} {M : ℝ}
    (hM : ∀ i b, |u i b| ≤ M) (hL : 1 ≤ L) (hT12 : T1 + L ≤ T2) (hT2 : T2 ≤ T)
    (hv : ∀ i, minimaxValue u i ≤ u i (a i)) (h0i : ∀ i, u i (a i) ≤ u i a0)
    (hji : ∀ i j, j ≠ i → u i (a i) ≤ u i (a j))
    (hwst : ∀ k, IsStageNash u (wst k)) (he : ∀ m, IsStageNash u (e m))
    (H1 : ∀ i c, M - u i (rwTarget a0 a c) ≤ L * (u i (rwTarget a0 a c) - minimaxValue u i))
    (H2 : ∀ i j, j ≠ i → 2 * L * M ≤ ((T2 - T1 - L : ℕ) : ℝ) * (u i (a j) - u i (a i)))
    (H3 : ∀ i, 2 * ((T2 - T1 : ℕ) : ℝ) * M ≤
      ∑ m ∈ Finset.range (T - T2), u i (e m) - ((T - T2 : ℕ) : ℝ) * u i (wst i))
    {t : ℕ} (ht : t < T) {σ : RWState ι} (hσ : ∀ j n, σ = .inr (j, n) → n < L)
    (l : Option ι) (i : ι) (b : A i) :
    u i (Function.update (fpOutP u a0 a wst e T2 (t, σ, l)) i b) +
        fpVal u a0 a wst e L T1 T2 i (fpTrans u a0 a L T1 T2 (t, σ, l)
          (Function.update (fpOutP u a0 a wst e T2 (t, σ, l)) i b)) (T - t - 1) ≤
      fpVal u a0 a wst e L T1 T2 i (t, σ, l) (T - t) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM i a0)
  obtain ⟨k, hk⟩ : ∃ k, T - t = k + 1 := ⟨T - t - 1, by omega⟩
  rw [hk, Nat.add_sub_cancel]
  by_cases hb : b = fpOutP u a0 a wst e T2 (t, σ, l) i
  · have hxe : Function.update (fpOutP u a0 a wst e T2 (t, σ, l)) i b =
        fpOutP u a0 a wst e T2 (t, σ, l) := by
      rw [hb]
      exact Function.update_eq_self i _
    rw [hxe, fpVal_succ]
    exact le_rfl
  rcases l with _ | κ
  swap
  · have hstep : fpTrans u a0 a L T1 T2 (t, σ, some κ)
        (Function.update (fpOutP u a0 a wst e T2 (t, σ, some κ)) i b) =
        (t + 1, rwTrans u a0 a L σ (Function.update (wst κ) i b), some κ) := rfl
    rw [hstep, fpVal_some, fpVal_succ]
    change _ ≤ u i (wst κ) + fpVal u a0 a wst e L T1 T2 i (t + 1, _, some κ) k
    rw [fpVal_some]
    have hNE : u i (Function.update (wst κ) i b) ≤ u i (wst κ) := hwst κ i b
    change u i (Function.update (wst κ) i b) + _ ≤ _
    linarith
  by_cases ht2 : t < T2
  swap
  · have hout : fpOutP u a0 a wst e T2 (t, σ, none) = e (t - T2) := by
      simp [fpOutP, ht2]
    have hstep : fpTrans u a0 a L T1 T2 (t, σ, none)
        (Function.update (fpOutP u a0 a wst e T2 (t, σ, none)) i b) =
        (t + 1, rwTrans u a0 a L σ (Function.update (e (t - T2)) i b), none) := by
      simp [fpTrans, ht2, hout]
    rw [hstep, fpVal_late u a0 a wst e L T1 T2 i k (t + 1) _ (by omega),
      fpVal_late u a0 a wst e L T1 T2 i (k + 1) t σ (by omega), Finset.sum_range_succ', hout]
    have hNE : u i (Function.update (e (t - T2)) i b) ≤ u i (e (t - T2)) := he _ i b
    have hs : ∀ m, t + 1 - T2 + m = t - T2 + (m + 1) := fun m => by omega
    simp only [hs, add_zero]
    linarith
  have hout : fpOutP u a0 a wst e T2 (t, σ, none) = rwOutP u a0 a σ := by
    simp [fpOutP, ht2]
  rw [hout] at hb ⊢
  have hval : ∀ σ' : RWState ι, fpVal u a0 a wst e L T1 T2 i (t, σ', none)
      ((T2 - t) + (T - T2)) = rwSum u a0 a i σ' (T2 - t) +
        ∑ m ∈ Finset.range (T - T2), u i (e m) := by
    intro σ'
    rw [fpVal_early u a0 a wst e L T1 T2 i (T2 - t) (T - T2) t σ' (by omega),
      fpVal_late u a0 a wst e L T1 T2 i _ T2 _ le_rfl]
    simp only [Nat.sub_self, zero_add]
  rw [show k + 1 = (T2 - t) + (T - T2) by omega, hval]
  by_cases ht1 : T1 ≤ t
  · have hdev : aloneDeviant (rwOutP u a0 a σ) (Function.update (rwOutP u a0 a σ) i b) =
        some i := by
      refine aloneDeviant_eq_some ?_ fun j hj => Function.update_of_ne hj _ _
      rw [Function.update_self]
      exact hb
    have hstep : fpTrans u a0 a L T1 T2 (t, σ, none) (Function.update (rwOutP u a0 a σ) i b) =
        (t + 1, rwTrans u a0 a L σ (Function.update (rwOutP u a0 a σ) i b), some i) := by
      simp [fpTrans, ht1, ht2, hdev]
    rw [hstep, fpVal_some]
    have hW := rwSum_ge hM a0 a i σ (T2 - t)
    have hux := (abs_le.1 (hM i (Function.update (rwOutP u a0 a σ) i b))).2
    have hw := (abs_le.1 (hM i (wst i))).2
    have hH := H3 i
    have hkc : (k : ℝ) = ((T2 - t : ℕ) : ℝ) - 1 + ((T - T2 : ℕ) : ℝ) := by
      have h1 : (k : ℝ) + 1 = ((T2 - t : ℕ) : ℝ) + ((T - T2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k + 1 = (T2 - t) + (T - T2))
      linarith
    have hQ : ((T2 - t : ℕ) : ℝ) ≤ ((T2 - T1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : T2 - t ≤ T2 - T1)
    have hm1 : (1 : ℝ) ≤ ((T2 - t : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ T2 - t)
    rw [hkc]
    nlinarith [mul_le_mul_of_nonneg_right hQ hM0,
      mul_le_mul_of_nonneg_left hw (by linarith : (0 : ℝ) ≤ ((T2 - t : ℕ) : ℝ) - 1)]
  · have hstep : fpTrans u a0 a L T1 T2 (t, σ, none) (Function.update (rwOutP u a0 a σ) i b) =
        (t + 1, rwTrans u a0 a L σ (Function.update (rwOutP u a0 a σ) i b), none) := by
      simp [fpTrans, ht1]
    rw [hstep, show k = (T2 - (t + 1)) + (T - T2) by omega,
      fpVal_early u a0 a wst e L T1 T2 i (T2 - (t + 1)) (T - T2) (t + 1) _ (by omega),
      fpVal_late u a0 a wst e L T1 T2 i _ T2 _ le_rfl]
    simp only [Nat.sub_self, zero_add]
    have key := rwFin_oneShot (D := T2 - T1 - L) (m := T2 - t) hM hL (by omega) hv h0i hji H1
      H2 hσ i b
    rw [show T2 - t - 1 = T2 - (t + 1) by omega] at key
    linarith

/-- **The machine profile of Proposition 160.1 is a subgame perfect equilibrium** of the
`T`-period repeated game whenever `L ≥ 1`, `T1 + L ≤ T2 ≤ T`, `wst` and `e` are stage Nash
equilibria, and the conditions `H1` (length of punishment), `H2` (length of stage 2) and `H3`
(stage 3 rewards outweigh a stage-2 deviation) hold. -/
theorem fpProfile_isFinSPE [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {u : ι → Profile A → ℝ} {a0 : Profile A} {a : ι → Profile A} {wst : ι → Profile A}
    {e : ℕ → Profile A} {L T1 T2 T : ℕ} {M : ℝ}
    (hM : ∀ i b, |u i b| ≤ M) (hL : 1 ≤ L) (hT12 : T1 + L ≤ T2) (hT2 : T2 ≤ T)
    (hv : ∀ i, minimaxValue u i ≤ u i (a i)) (h0i : ∀ i, u i (a i) ≤ u i a0)
    (hji : ∀ i j, j ≠ i → u i (a i) ≤ u i (a j))
    (hwst : ∀ k, IsStageNash u (wst k)) (he : ∀ m, IsStageNash u (e m))
    (H1 : ∀ i c, M - u i (rwTarget a0 a c) ≤ L * (u i (rwTarget a0 a c) - minimaxValue u i))
    (H2 : ∀ i j, j ≠ i → 2 * L * M ≤ ((T2 - T1 - L : ℕ) : ℝ) * (u i (a j) - u i (a i)))
    (H3 : ∀ i, 2 * ((T2 - T1 : ℕ) : ℝ) * M ≤
      ∑ m ∈ Finset.range (T - T2), u i (e m) - ((T - T2 : ℕ) : ℝ) * u i (wst i)) :
    IsFinSPE T u (fpProfile u a0 a wst e L T1 T2) := by
  rw [isFinSPE_iff_oneShot]
  intro h hh i b
  rw [finVal_fpProfile, finVal_fpProfile, fpState_append_singleton, play_fpProfile]
  have h1 := fpState_fst u a0 a L T1 T2 h
  have h2 := fpState_snd u a0 a L T1 T2 h
  have hgood := rwState_good u a0 a hL h
  generalize fpState u a0 a L T1 T2 h = q at h1 h2 ⊢
  obtain ⟨t, σ, l⟩ := q
  simp only at h1 h2
  subst h1 h2
  exact fp_oneShot hM hL hT12 hT2 hv h0i hji hwst he H1 H2 H3 hh hgood l i b

/-- The payoff of the machine profile of Proposition 160.1 is within `2RM/T` of `uᵢ(a*)`, where
`R = T − T2` is the length of stage 3 and `M` bounds the payoffs. -/
theorem fpProfile_finPayoff [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] {u : ι → Profile A → ℝ} {M : ℝ} (hM : ∀ i b, |u i b| ≤ M)
    (a0 : Profile A) (a : ι → Profile A) (wst : ι → Profile A) (e : ℕ → Profile A)
    {L T1 T2 T : ℕ} (hT2 : T2 ≤ T) (hT : 0 < T) (i : ι) :
    |finPayoff T u (fpProfile u a0 a wst e L T1 T2) i - u i a0| ≤
      2 * ((T - T2 : ℕ) : ℝ) * M / T := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  unfold finPayoff
  rw [fpVal_start u a0 a wst e L T1 T2 T hT2 i, le_div_iff₀ hTpos]
  have hTe : (T : ℝ) = T2 + ((T - T2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hT2]
    ring
  have hE : |∑ m ∈ Finset.range (T - T2), u i (e m)| ≤ ((T - T2 : ℕ) : ℝ) * M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ m ∈ Finset.range (T - T2), |u i (e m)| ≤ ∑ _m ∈ Finset.range (T - T2), M :=
          Finset.sum_le_sum fun m _ => hM i _
      _ = ((T - T2 : ℕ) : ℝ) * M := by simp
  have hx := abs_le.1 (hM i a0)
  have hR : (0 : ℝ) ≤ ((T - T2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have heq : (T2 * u i a0 + ∑ m ∈ Finset.range (T - T2), u i (e m)) / T - u i a0 =
      (∑ m ∈ Finset.range (T - T2), u i (e m) - ((T - T2 : ℕ) : ℝ) * u i a0) / T := by
    field_simp
    rw [hTe]
    ring
  rw [heq, abs_div, abs_of_pos hTpos, div_mul_cancel₀ _ hTpos.ne']
  have h1 := abs_le.1 hE
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hx.1 hR, mul_le_mul_of_nonneg_left hx.2 hR]

/-- **Claim** (O&R, §8.10.3, pp. 159-160; claim 8.10 (m), the precise kernel of the sketch of
the three-stage construction). Under the hypotheses of Proposition 160.1, with the collection
`(a(i))` given, there are stage Nash equilibria `wst k` (the worst one for `k`), a sequence `e`
of stage Nash equilibria (the better equilibria of the players in turn), a punishment length `L`,
a stage-2 length `Q ≥ L` and a stage-3 length `R`, all independent of `T`, and a payoff bound
`M`, such that for every `T ≥ Q + R` the machine profile `fpProfile` with stages
`[0, T − R − Q)`, `[T − R − Q, T − R)`, `[T − R, T)` is a subgame perfect equilibrium of the
`T`-period repeated game in which each player's payoff is within `2RM/T` of `uᵢ(a*)`. Stage 1
plays `a*` with the punishments and reconciliation states of Proposition 151.1 (without
discounting), which run on through stage 2; a lone deviant of stage 2 gets his worst Nash
equilibrium in every remaining period; stage 3 plays `e`. -/
theorem claim_8_10_m [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) {astar : Profile A} (hstar : IsStrictlyEnforceableOutcome u astar)
    (hNE : ∀ i, ∃ x y, IsStageNash u x ∧ IsStageNash u y ∧ u i x ≠ u i y)
    (a : ι → Profile A) (ha : ∀ i, IsStrictlyEnforceableOutcome u (a i))
    (hai : ∀ i, u i (a i) < u i astar ∧ ∀ j, j ≠ i → u i (a i) < u i (a j)) :
    ∃ (wst : ι → Profile A) (e : ℕ → Profile A) (L Q R : ℕ) (M : ℝ),
      (∀ k, IsStageNash u (wst k)) ∧ (∀ m, IsStageNash u (e m)) ∧ 1 ≤ L ∧ L ≤ Q ∧
      ∀ T, Q + R ≤ T → IsFinSPE T u (fpProfile u astar a wst e L (T - R - Q) (T - R)) ∧
        ∀ i, |finPayoff T u (fpProfile u astar a wst e L (T - R - Q) (T - R)) i - u i astar| ≤
          2 * R * M / T := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨fun i => isEmptyElim i, fun _ i => isEmptyElim i, 1, 1, 0, 0,
      fun i => isEmptyElim i, fun _ i => isEmptyElim i, le_rfl, le_rfl,
      fun _ _ => ⟨fun _ _ i => isEmptyElim i, fun i => isEmptyElim i⟩⟩
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨M, hM⟩ := def_8_3_a_finite u
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (Classical.arbitrary ι) astar)
  -- worst and better Nash equilibria of each player
  have hworst : ∀ k, ∃ w, IsStageNash u w ∧ ∀ y, IsStageNash u y → u k w ≤ u k y := by
    intro k
    obtain ⟨x, -, hx, -, -⟩ := hNE k
    obtain ⟨w, hw, hmin⟩ :=
      Set.exists_min_image {z | IsStageNash u z} (u k) (Set.toFinite _) ⟨x, hx⟩
    exact ⟨w, hw, hmin⟩
  choose wst hwst hwmin using hworst
  have hbetter : ∀ k, ∃ y, IsStageNash u y ∧ u k (wst k) < u k y := by
    intro k
    obtain ⟨x, y, hx, hy, hxy⟩ := hNE k
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨y, hy, lt_of_le_of_lt (hwmin k x hx) h⟩
    · exact ⟨x, hx, lt_of_le_of_lt (hwmin k y hy) h⟩
  choose bst hbst hbstv using hbetter
  -- the stage 3 sequence: the better equilibria of the players in turn
  set n := Fintype.card ι with hndef
  have hn : 0 < n := Fintype.card_pos
  set φ := Fintype.equivFin ι
  set d : Fin n → Profile A := fun m => bst (φ.symm m)
  have he : ∀ m, IsStageNash u (cyclePath hn d m) := fun m => hbst _
  set S : ι → ℝ := fun i => ∑ j, u i (bst j) with hS
  have hsum : ∀ i R0, ∑ m ∈ Finset.range (R0 * n), u i (cyclePath hn d m) = R0 * S i := by
    intro i R0
    rw [sum_range_mul_periodic (e := fun t => u i (cyclePath hn d t)) (fun t => by
      simp only [cyclePath_add]) R0, sum_range_cyclePath]
    congr 1
    exact Equiv.sum_comp φ.symm (fun j => u i (bst j))
  have hSpos : ∀ i, 0 < S i - n * u i (wst i) := by
    intro i
    have hsplit : S i - n * u i (wst i) = ∑ j, (u i (bst j) - u i (wst i)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hsplit]
    exact Finset.sum_pos' (fun j _ => sub_nonneg.2 (hwmin i _ (hbst j)))
      ⟨i, Finset.mem_univ _, sub_pos.2 (hbstv i)⟩
  -- the length L of the punishments
  have hpos1 : ∀ p : ι × Option ι,
      0 < u p.1 (rwTarget astar a p.2) - minimaxValue u p.1 := by
    rintro ⟨i, c⟩
    rcases c with _ | j
    · exact sub_pos.2 (hstar i)
    · by_cases hj : j = i
      · subst hj
        exact sub_pos.2 (ha j j)
      · exact sub_pos.2 (lt_trans (ha i i) ((hai i).2 j hj))
  obtain ⟨L, hL, hL1⟩ := exists_nat_forall_lt
    (fun p : ι × Option ι => M - u p.1 (rwTarget astar a p.2)) _ hpos1
  -- the length Q' + L of stage 2
  have hpos2 : ∀ p : ι × ι,
      0 < if p.2 = p.1 then (1 : ℝ) else u p.1 (a p.2) - u p.1 (a p.1) := by
    rintro ⟨i, j⟩
    by_cases hj : j = i
    · simp [hj]
    · simp only [hj, ↓reduceIte]
      exact sub_pos.2 ((hai i).2 j hj)
  obtain ⟨Q', -, hQ'⟩ := exists_nat_forall_lt (fun _ : ι × ι => 2 * L * M) _ hpos2
  -- the length R = R0·n of stage 3
  obtain ⟨R0, -, hR0⟩ := exists_nat_forall_lt (fun _ : ι => 2 * ((Q' + L : ℕ) : ℝ) * M)
    (fun i => S i - n * u i (wst i)) hSpos
  refine ⟨wst, cyclePath hn d, L, Q' + L, R0 * n, M, hwst, he, hL, by omega, fun T hT => ⟨?_, ?_⟩⟩
  · refine fpProfile_isFinSPE hM hL (by omega) (by omega) (fun i => (ha i i).le)
      (fun i => (hai i).1.le) (fun i j hj => ((hai i).2 j hj).le) hwst he
      (fun i c => (hL1 (i, c)).le) (fun i j hj => ?_) (fun i => ?_)
    · rw [show T - R0 * n - (T - R0 * n - (Q' + L)) - L = Q' by omega]
      have := hQ' (i, j)
      simp only [hj, ↓reduceIte] at this
      exact this.le
    · rw [show T - R0 * n - (T - R0 * n - (Q' + L)) = Q' + L by omega,
        show T - (T - R0 * n) = R0 * n by omega, hsum]
      have := hR0 i
      push_cast at this ⊢
      nlinarith
  · intro i
    have h := fpProfile_finPayoff hM astar a wst (cyclePath hn d) (L := L)
      (T1 := T - R0 * n - (Q' + L)) (by omega : T - R0 * n ≤ T) (by omega : 0 < T) i
    rwa [show T - (T - R0 * n) = R0 * n by omega] at h

/-- **Proposition 160.1** (O&R, p. 160; perfect folk theorem for finitely repeated games,
Benoît and Krishna). Let `a*` be a strictly enforceable outcome of a finite game `G`. Assume
(i) for each player `i` there are two Nash equilibria of `G` that differ in the payoff of `i`
and (ii) there is a collection `(a(i))` of strictly enforceable outcomes with
`uᵢ(a*) > uᵢ(a(i))` and `uᵢ(a(j)) > uᵢ(a(i))` for all `j ≠ i`. Then for any `ε > 0` there is
`T*` such that for every `T > T*` the `T`-period repeated game of `G` has a subgame perfect
equilibrium in which the payoff of each player `i` is within `ε` of `uᵢ(a*)`. The book omits the
proof; ours is the three-stage machine of `claim_8_10_m` (`fpMachine`). -/
theorem proposition_160_1 [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) {astar : Profile A} (hstar : IsStrictlyEnforceableOutcome u astar)
    (hNE : ∀ i, ∃ x y, IsStageNash u x ∧ IsStageNash u y ∧ u i x ≠ u i y)
    (hii : ∃ a : ι → Profile A, (∀ i, IsStrictlyEnforceableOutcome u (a i)) ∧
      ∀ i, u i (a i) < u i astar ∧ ∀ j, j ≠ i → u i (a i) < u i (a j))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Tstar : ℕ, ∀ T, Tstar < T → ∃ s : RProfile A, IsFinSPE T u s ∧
      ∀ i, |finPayoff T u s i - u i astar| < ε := by
  obtain ⟨a, ha, hai⟩ := hii
  obtain ⟨wst, e, L, Q, R, M, -, -, hL, hLQ, hspe⟩ := claim_8_10_m u hstar hNE a ha hai
  obtain ⟨T0, hT0⟩ := exists_nat_gt (2 * R * M / ε)
  refine ⟨max T0 (Q + R), fun T hT => ?_⟩
  have hQR : Q + R < T := lt_of_le_of_lt (le_max_right _ _) hT
  have hT0T : T0 < T := lt_of_le_of_lt (le_max_left _ _) hT
  obtain ⟨h1, h2⟩ := hspe T hQR.le
  refine ⟨_, h1, fun i => lt_of_le_of_lt (h2 i) ?_⟩
  have hTr : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hT0r : (T0 : ℝ) < T := by exact_mod_cast hT0T
  rw [div_lt_iff₀ hTr]
  rw [div_lt_iff₀ hε] at hT0
  nlinarith

/-! ## Claim 8.10 (l): two Pareto-ranked Nash equilibria -/

open Classical in
/-- The transition of the Nash-reversion machine of claim 8.10 (l): the state is the period and
a flag "some player deviated from the path `p` before period `N`". -/
noncomputable def nrTrans (p : ℕ → Profile A) (N : ℕ) (q : ℕ × Bool) (x : Profile A) :
    ℕ × Bool :=
  (q.1 + 1, if q.1 < N ∧ x ≠ p q.1 then true else q.2)

/-- The prescribed profile of the Nash-reversion machine: the inferior Nash equilibrium `ǎ` once
the flag is set; otherwise `p t` before period `N` and the superior Nash equilibrium `â` from `N`
on. -/
def nrOut (p : ℕ → Profile A) (ahat acheck : Profile A) (N : ℕ) (q : ℕ × Bool) : Profile A :=
  if q.2 then acheck else if q.1 < N then p q.1 else ahat

/-- The Nash-reversion machine of claim 8.10 (l) for player `i`. -/
noncomputable def nrMachine (p : ℕ → Profile A) (ahat acheck : Profile A) (N : ℕ) (i : ι) :
    RMachine A i (ℕ × Bool) where
  init := (0, false)
  out q := nrOut p ahat acheck N q i
  trans := nrTrans p N

/-- The strategy profile executed by the Nash-reversion machines. -/
noncomputable def nrProfile (p : ℕ → Profile A) (ahat acheck : Profile A) (N : ℕ) :
    RProfile A :=
  execProfile (nrMachine p ahat acheck N)

/-- The (common) state of the Nash-reversion machines after `h`. -/
noncomputable def nrState (p : ℕ → Profile A) (N : ℕ) (h : RHist A) : ℕ × Bool :=
  h.foldl (nrTrans p N) (0, false)

/-- The conforming successor state. -/
noncomputable def nrStep (p : ℕ → Profile A) (ahat acheck : Profile A) (N : ℕ) (q : ℕ × Bool) :
    ℕ × Bool :=
  nrTrans p N q (nrOut p ahat acheck N q)

/-- Player `i`'s total payoff in `k` conforming periods from the state `q`. -/
noncomputable def nrVal (u : ι → Profile A → ℝ) (p : ℕ → Profile A) (ahat acheck : Profile A)
    (N : ℕ) (i : ι) (q : ℕ × Bool) (k : ℕ) : ℝ :=
  ∑ n ∈ Finset.range k, u i (nrOut p ahat acheck N ((nrStep p ahat acheck N)^[n] q))

theorem play_nrProfile (p : ℕ → Profile A) (ahat acheck : Profile A) (N : ℕ) (h : RHist A) :
    play (nrProfile p ahat acheck N) h = nrOut p ahat acheck N (nrState p N h) := rfl

theorem nrState_append_singleton (p : ℕ → Profile A) (N : ℕ) (h : RHist A) (x : Profile A) :
    nrState p N (h ++ [x]) = nrTrans p N (nrState p N h) x := by
  simp [nrState, List.foldl_append]

theorem nrState_fst (p : ℕ → Profile A) (N : ℕ) (h : RHist A) :
    (nrState p N h).1 = h.length := by
  have key : ∀ (g : RHist A) (q : ℕ × Bool), (g.foldl (nrTrans p N) q).1 = q.1 + g.length := by
    intro g
    induction g with
    | nil => simp
    | cons b g ih =>
      intro q
      rw [List.foldl_cons, ih]
      simp [nrTrans]
      omega
  rw [nrState, key]
  simp

theorem finVal_nrProfile (u : ι → Profile A → ℝ) (p : ℕ → Profile A) (ahat acheck : Profile A)
    (N : ℕ) (h : RHist A) (i : ι) (k : ℕ) :
    finVal u (nrProfile p ahat acheck N) h i k = nrVal u p ahat acheck N i (nrState p N h) k := by
  have hpath : ∀ t (g : RHist A), pathFrom (nrProfile p ahat acheck N) g t =
      nrOut p ahat acheck N ((nrStep p ahat acheck N)^[t] (nrState p N g)) := by
    intro t
    induction t with
    | zero => intro g; rfl
    | succ t ih =>
      intro g
      rw [pathFrom_succ, ih, nrState_append_singleton, play_nrProfile]
      rfl
  unfold finVal nrVal
  exact Finset.sum_congr rfl fun t _ => by rw [hpath]

theorem nrVal_succ (u : ι → Profile A → ℝ) (p : ℕ → Profile A) (ahat acheck : Profile A)
    (N : ℕ) (i : ι) (q : ℕ × Bool) (k : ℕ) :
    nrVal u p ahat acheck N i q (k + 1) =
      u i (nrOut p ahat acheck N q) + nrVal u p ahat acheck N i (nrStep p ahat acheck N q) k := by
  unfold nrVal
  rw [Finset.sum_range_succ']
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  ring

/-- After a deviation the inferior equilibrium `ǎ` is played forever. -/
theorem nrVal_true (u : ι → Profile A → ℝ) (p : ℕ → Profile A) (ahat acheck : Profile A)
    (N : ℕ) (i : ι) (k : ℕ) :
    ∀ t, nrVal u p ahat acheck N i (t, true) k = k * u i acheck := by
  induction k with
  | zero => intro t; simp [nrVal]
  | succ k ih =>
    intro t
    rw [nrVal_succ, show nrStep p ahat acheck N (t, true) = (t + 1, true) by
      simp [nrStep, nrTrans], ih]
    simp only [nrOut, ↓reduceIte]
    push_cast
    ring

/-- From period `N` on (no deviation before `N`) the superior equilibrium `â` is played. -/
theorem nrVal_late (u : ι → Profile A → ℝ) (p : ℕ → Profile A) (ahat acheck : Profile A)
    (N : ℕ) (i : ι) (k : ℕ) :
    ∀ t, N ≤ t → nrVal u p ahat acheck N i (t, false) k = k * u i ahat := by
  induction k with
  | zero => intro t _; simp [nrVal]
  | succ k ih =>
    intro t ht
    have hnt : ¬ t < N := by omega
    rw [nrVal_succ, show nrStep p ahat acheck N (t, false) = (t + 1, false) by
      simp [nrStep, nrTrans, hnt], ih (t + 1) (by omega)]
    simp only [nrOut, hnt, Bool.false_eq_true, ↓reduceIte]
    push_cast
    ring

/-- Before period `N` (no deviation so far) the path `p` is followed until `N`, then `â`. -/
theorem nrVal_early (u : ι → Profile A → ℝ) (p : ℕ → Profile A) (ahat acheck : Profile A)
    (N : ℕ) (i : ι) (m k : ℕ) :
    ∀ t, t + m = N → nrVal u p ahat acheck N i (t, false) (m + k) =
      ∑ s ∈ Finset.range m, u i (p (t + s)) + k * u i ahat := by
  induction m with
  | zero =>
    intro t ht
    simp only [add_zero] at ht
    rw [zero_add, nrVal_late u p ahat acheck N i k t ht.ge]
    simp
  | succ m ih =>
    intro t ht
    have ht' : t < N := by omega
    have hout : nrOut p ahat acheck N (t, false) = p t := by simp [nrOut, ht']
    rw [show m + 1 + k = (m + k) + 1 by omega, nrVal_succ,
      show nrStep p ahat acheck N (t, false) = (t + 1, false) by simp [nrStep, nrTrans, hout],
      ih (t + 1) (by omega), Finset.sum_range_succ', hout]
    have hs : ∀ s, t + 1 + s = t + (s + 1) := fun s => by omega
    simp only [hs, add_zero]
    ring

/-- **The Nash-reversion profile of claim 8.10 (l) is a subgame perfect equilibrium** of the
`T`-period game: `â`, `ǎ` stage Nash equilibria; the partial sums of the path `p` from any
period `t < N` to `N` are at least `(N − t)·wᵢ − C` with `wᵢ ≥ uᵢ(ǎ)`; and the reward
`(T − N)(uᵢ(â) − uᵢ(ǎ))` of the last `T − N` periods exceeds `M − wᵢ + C`. -/
theorem nrProfile_isFinSPE [DecidableEq ι] {u : ι → Profile A → ℝ} {p : ℕ → Profile A}
    {ahat acheck : Profile A} {N T : ℕ} {M C : ℝ} {w : ι → ℝ} (hM : ∀ i b, |u i b| ≤ M)
    (hNT : N ≤ T) (hhat : IsStageNash u ahat) (hcheck : IsStageNash u acheck)
    (hwc : ∀ i, u i acheck ≤ w i)
    (hp : ∀ i t, t < N → ((N - t : ℕ) : ℝ) * w i - C ≤ ∑ s ∈ Finset.range (N - t), u i (p (t + s)))
    (H : ∀ i, M - w i + C ≤ ((T - N : ℕ) : ℝ) * (u i ahat - u i acheck)) :
    IsFinSPE T u (nrProfile p ahat acheck N) := by
  rw [isFinSPE_iff_oneShot]
  intro h hh i b
  rw [finVal_nrProfile, finVal_nrProfile, nrState_append_singleton, play_nrProfile]
  have h1 := nrState_fst p N h
  generalize nrState p N h = q at h1 ⊢
  obtain ⟨t, f⟩ := q
  simp only at h1
  subst h1
  obtain ⟨k, hk⟩ : ∃ k, T - h.length = k + 1 := ⟨T - h.length - 1, by omega⟩
  rw [hk, Nat.add_sub_cancel]
  set t := h.length
  by_cases hb : b = nrOut p ahat acheck N (t, f) i
  · have hxe : Function.update (nrOut p ahat acheck N (t, f)) i b =
        nrOut p ahat acheck N (t, f) := by
      rw [hb]
      exact Function.update_eq_self i _
    rw [hxe, nrVal_succ]
    exact le_rfl
  cases f with
  | true =>
    have hout : nrOut p ahat acheck N (t, true) = acheck := by simp [nrOut]
    rw [hout, show nrTrans p N (t, true) (Function.update acheck i b) = (t + 1, true) by
      simp [nrTrans], nrVal_true, nrVal_succ, hout,
      show nrStep p ahat acheck N (t, true) = (t + 1, true) by simp [nrStep, nrTrans], nrVal_true]
    have := hcheck i b
    linarith
  | false =>
    by_cases ht : t < N
    · have hout : nrOut p ahat acheck N (t, false) = p t := by simp [nrOut, ht]
      rw [hout] at hb ⊢
      have hne : Function.update (p t) i b ≠ p t := by
        intro he
        apply hb
        rw [← he, Function.update_self]
      rw [show nrTrans p N (t, false) (Function.update (p t) i b) = (t + 1, true) by
        simp [nrTrans, ht, hne], nrVal_true,
        show k + 1 = (N - t) + (T - N) by omega,
        nrVal_early u p ahat acheck N i (N - t) (T - N) t (by omega)]
      have hpt := hp i t ht
      have hH := H i
      have hux := (abs_le.1 (hM i (Function.update (p t) i b))).2
      have hkc : (k : ℝ) = ((N - t : ℕ) : ℝ) - 1 + ((T - N : ℕ) : ℝ) := by
        have h1 : (k : ℝ) + 1 = ((N - t : ℕ) : ℝ) + ((T - N : ℕ) : ℝ) := by
          exact_mod_cast (by omega : k + 1 = (N - t) + (T - N))
        linarith
      have hm1 : (1 : ℝ) ≤ ((N - t : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N - t)
      rw [hkc]
      nlinarith [mul_le_mul_of_nonneg_left (hwc i) (by linarith : (0 : ℝ) ≤ ((N - t : ℕ) : ℝ) - 1)]
    · have hout : nrOut p ahat acheck N (t, false) = ahat := by simp [nrOut, ht]
      rw [hout, show nrTrans p N (t, false) (Function.update ahat i b) = (t + 1, false) by
        simp [nrTrans, ht], nrVal_late u p ahat acheck N i k (t + 1) (by omega), nrVal_succ, hout,
        show nrStep p ahat acheck N (t, false) = (t + 1, false) by simp [nrStep, nrTrans, hout, ht],
        nrVal_late u p ahat acheck N i k (t + 1) (by omega)]
      have := hhat i b
      linarith

/-- **Claim** (O&R, §8.10.3, p. 159), with the weak inequality `wᵢ ≥ uᵢ(ǎ)`. If `G` (finite) has
two Nash equilibria `â`, `ǎ` with `uᵢ(â) > uᵢ(ǎ)` for every `i`, then every feasible payoff
profile `w` with `wᵢ ≥ uᵢ(ǎ)` for all `i` is, for every `ε > 0` and every `T` large enough,
within `ε` of the payoff profile of a subgame perfect equilibrium of the `T`-period repeated
game: follow the cycle with average `w` until `R` periods before the end, then play `â`; after
any deviation before the last `R` periods play `ǎ` for ever. -/
theorem claim_8_10_l_of_le [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) {ahat acheck : Profile A}
    (hhat : IsStageNash u ahat) (hcheck : IsStageNash u acheck)
    (hdom : ∀ i, u i acheck < u i ahat) {w : ι → ℝ} (hw : IsFeasible u w)
    (hwc : ∀ i, u i acheck ≤ w i) {ε : ℝ} (hε : 0 < ε) :
    ∃ Tstar : ℕ, ∀ T, Tstar < T → ∃ s : RProfile A, IsFinSPE T u s ∧
      ∀ i, |finPayoff T u s i - w i| < ε := by
  obtain ⟨M, hM⟩ := def_8_3_a_finite u
  obtain ⟨γ, hβ0, c, hcw⟩ : ∃ γ, ∃ hγ : 0 < γ, ∃ c : Fin γ → Profile A,
      ∀ i, ∑ k, u i (c k) = γ * w i := by
    obtain ⟨β, hβ0, hβw⟩ := (isFeasible_iff_nat u w).1 hw
    obtain ⟨c, hc⟩ := exists_cycle β
    have hγR : (0 : ℝ) < ((∑ a, β a : ℕ) : ℝ) := by exact_mod_cast hβ0
    refine ⟨_, hβ0, c, fun i => ?_⟩
    rw [hc, hβw i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    field_simp
  have hγR : (0 : ℝ) < γ := by exact_mod_cast hβ0
  set pth := cyclePath hβ0 c with hpth
  have hcyc : ∀ i, ∑ t ∈ Finset.range γ, u i (pth t) = γ * w i := by
    intro i
    rw [hpth, sum_range_cyclePath, hcw]
  have hpper : ∀ i t, u i (pth (t + γ)) = u i (pth t) := fun i t => by
    rw [hpth, cyclePath_add]
  have hwM : ∀ i, |w i| ≤ M := by
    intro i
    have h1 : |∑ t ∈ Finset.range γ, u i (pth t)| ≤ γ * M := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ t ∈ Finset.range γ, |u i (pth t)| ≤ ∑ _t ∈ Finset.range γ, M :=
            Finset.sum_le_sum fun t _ => hM i _
        _ = γ * M := by simp
    rw [hcyc, abs_mul, Nat.abs_cast] at h1
    exact le_of_mul_le_mul_left h1 hγR
  have hper := fun i => fr_periodic_sum hβ0 (hpper i) (hcyc i) (fun t => hM i (pth t)) (hwM i)
  obtain ⟨R, -, hR⟩ := exists_nat_forall_lt (fun i => M - w i + 2 * γ * M)
    (fun i => u i ahat - u i acheck) (fun i => sub_pos.2 (hdom i))
  obtain ⟨T0, hT0⟩ := exists_nat_gt ((2 * γ * M + 2 * R * M) / ε)
  refine ⟨max T0 R, fun T hT => ?_⟩
  have hRT : R < T := lt_of_le_of_lt (le_max_right _ _) hT
  have hT0T : T0 < T := lt_of_le_of_lt (le_max_left _ _) hT
  refine ⟨nrProfile pth ahat acheck (T - R), nrProfile_isFinSPE (C := 2 * γ * M) hM
    (by omega) hhat hcheck hwc (fun i t _ => ?_) (fun i => ?_), fun i => ?_⟩
  · have := (abs_le.1 (hper i (T - R - t) t)).1
    linarith
  · rw [show T - (T - R) = R by omega]
    exact (hR i).le
  · have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
    have hval : finVal u (nrProfile pth ahat acheck (T - R)) [] i T =
        ∑ s ∈ Finset.range (T - R), u i (pth s) + R * u i ahat := by
      rw [finVal_nrProfile, show nrState pth (T - R) [] = (0, false) from rfl,
        show T = (T - R) + R by omega, nrVal_early u pth ahat acheck _ i (T - R) R 0 (by omega)]
      simp only [zero_add]
      rw [show T - R + R - R = T - R by omega]
    unfold finPayoff
    rw [hval]
    have h1 := hper i (T - R) 0
    simp only [zero_add] at h1
    have hTe : (T : ℝ) = ((T - R : ℕ) : ℝ) + R := by
      rw [Nat.cast_sub hRT.le]
      ring
    have he : (∑ s ∈ Finset.range (T - R), u i (pth s) + R * u i ahat) / T - w i =
        ((∑ s ∈ Finset.range (T - R), u i (pth s) - ((T - R : ℕ) : ℝ) * w i) +
          R * (u i ahat - w i)) / T := by
      rw [eq_div_iff hTpos.ne', sub_mul, div_mul_cancel₀ _ hTpos.ne', hTe]
      ring
    rw [he, abs_div, abs_of_pos hTpos, div_lt_iff₀ hTpos]
    have h2 : |(R : ℝ) * (u i ahat - w i)| ≤ 2 * R * M := by
      rw [abs_mul, Nat.abs_cast]
      have := abs_sub (u i ahat) (w i)
      have := hM i ahat
      have := hwM i
      nlinarith [Nat.cast_nonneg R (α := ℝ)]
    have h3 := (abs_add_le _ _).trans (add_le_add h1 h2)
    rw [div_lt_iff₀ hε] at hT0
    have hT0' : (T0 : ℝ) < T := by exact_mod_cast hT0T
    nlinarith

/-- **Claim** (O&R, §8.10.3, p. 159; claim 8.10 (l), precise form). If `G` (finite) has two Nash
equilibria, one of which (`â`) Pareto dominates the other (`ǎ`: `uᵢ(â) > uᵢ(ǎ)` for all `i`),
then any feasible payoff profile in which every player obtains more than his payoff in `ǎ` is,
approximately (within any `ε > 0`), the average payoff profile of a subgame perfect equilibrium
of the `T`-period repeated game for all `T` large enough. (The book omits "feasible" and
"approximately"; `claim_8_10_l_of_le` needs only `wᵢ ≥ uᵢ(ǎ)`.) -/
theorem claim_8_10_l [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) {ahat acheck : Profile A} (hhat : IsStageNash u ahat)
    (hcheck : IsStageNash u acheck) (hdom : ∀ i, u i acheck < u i ahat) {w : ι → ℝ}
    (hw : IsFeasible u w) (hwc : ∀ i, u i acheck < w i) {ε : ℝ} (hε : 0 < ε) :
    ∃ Tstar : ℕ, ∀ T, Tstar < T → ∃ s : RProfile A, IsFinSPE T u s ∧
      ∀ i, |finPayoff T u s i - w i| < ε :=
  claim_8_10_l_of_le u hhat hcheck hdom hw (fun i => (hwc i).le) hε

/-! ## Examples: the hypotheses have instances -/

/-- A game satisfying the hypotheses of Proposition 160.1: the Prisoner's Dilemma of
Figure 158.1 (actions `0` = `C`, `1` = `D`, `2` = `E`, `(E, E) ↦ (½, ½)`) except that a player
who cooperates against `D` gets `1` instead of `0`. -/
noncomputable def fp160U : Fin 2 → Profile Fig158A → ℝ :=
  (payoffTable ![![3, 1, 0], ![4, 1, 0], ![0, 0, 1 / 2]]
    ![![3, 4, 0], ![1, 1, 0], ![0, 0, 1 / 2]]).payoff

theorem fp160U_minimax_le (i : Fin 2) : minimaxValue fp160U i ≤ 1 / 2 := by
  obtain ⟨M, hM⟩ := def_8_3_a_finite fp160U
  refine (minimaxValue_le_bestReplyValue hM i (prof2 2 2)).trans (ciSup_le fun b => ?_)
  fin_cases i <;> fin_cases b <;> simp [fp160U, payoffTable]

theorem fp160U_isStageNash_dd : IsStageNash fp160U (prof2 1 1) := by
  intro i b
  fin_cases i <;> fin_cases b <;> simp [fp160U, payoffTable]

theorem fp160U_isStageNash_ee : IsStageNash fp160U (prof2 2 2) := by
  intro i b
  fin_cases i <;> fin_cases b <;> simp [fp160U, payoffTable]

/-- **Proposition 160.1, an instance** (O&R, p. 160). In `fp160U` the outcome `a* = (C, C)` is
strictly enforceable but not a Nash equilibrium, `(D, D)` and `(E, E)` are Nash equilibria that
differ in each player's payoff, and `a(1) = (C, D)`, `a(2) = (D, C)` satisfy condition (ii); so
for every `ε > 0` and all `T` large enough the `T`-period game has a subgame perfect equilibrium
with payoffs within `ε` of `(3, 3)`. -/
theorem proposition_160_1_example :
    IsStrictlyEnforceableOutcome fp160U (prof2 0 0) ∧ ¬ IsStageNash fp160U (prof2 0 0) ∧
    (∀ i, ∃ x y, IsStageNash fp160U x ∧ IsStageNash fp160U y ∧ fp160U i x ≠ fp160U i y) ∧
    (∃ a : Fin 2 → Profile Fig158A, (∀ i, IsStrictlyEnforceableOutcome fp160U (a i)) ∧
      ∀ i, fp160U i (a i) < fp160U i (prof2 0 0) ∧
        ∀ j, j ≠ i → fp160U i (a i) < fp160U i (a j)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ Tstar : ℕ, ∀ T, Tstar < T → ∃ s : RProfile Fig158A,
      IsFinSPE T fp160U s ∧ ∀ i, |finPayoff T fp160U s i - 3| < ε := by
  have hstar : IsStrictlyEnforceableOutcome fp160U (prof2 0 0) := by
    intro i
    refine lt_of_le_of_lt (fp160U_minimax_le i) ?_
    fin_cases i <;> simp [payoffVec, fp160U, payoffTable] <;> norm_num
  have hNE : ∀ i, ∃ x y, IsStageNash fp160U x ∧ IsStageNash fp160U y ∧
      fp160U i x ≠ fp160U i y := fun i =>
    ⟨prof2 1 1, prof2 2 2, fp160U_isStageNash_dd, fp160U_isStageNash_ee, by
      fin_cases i <;> simp [fp160U, payoffTable]⟩
  have hii : ∃ a : Fin 2 → Profile Fig158A, (∀ i, IsStrictlyEnforceableOutcome fp160U (a i)) ∧
      ∀ i, fp160U i (a i) < fp160U i (prof2 0 0) ∧
        ∀ j, j ≠ i → fp160U i (a i) < fp160U i (a j) := by
    refine ⟨![prof2 0 1, prof2 1 0], fun i k => lt_of_le_of_lt (fp160U_minimax_le k) ?_,
      fun i => ⟨?_, fun j hj => ?_⟩⟩
    · fin_cases i <;> fin_cases k <;> simp [payoffVec, fp160U, payoffTable] <;> norm_num
    · fin_cases i <;> simp [fp160U, payoffTable]
    · fin_cases i <;> fin_cases j <;> simp_all [fp160U, payoffTable]
  refine ⟨hstar, fun h => ?_, hNE, hii, fun ε hε => ?_⟩
  · have := h 0 1
    simp [fp160U, payoffTable] at this
    norm_num at this
  · obtain ⟨Tstar, hT⟩ := proposition_160_1 fp160U hstar hNE hii hε
    refine ⟨Tstar, fun T hT' => ?_⟩
    obtain ⟨s, hs, hp⟩ := hT T hT'
    refine ⟨s, hs, fun i => ?_⟩
    have := hp i
    fin_cases i <;> simp_all [fp160U, payoffTable]

/-- **Claim 8.10 (l), an instance** (O&R, p. 159). In the game of Figure 158.1 the Nash
equilibrium `(D, D)` Pareto dominates `(E, E)`, so the payoff profile `(3, 3)` of `(C, C)` is
approximately a subgame perfect equilibrium payoff profile of every long enough finitely
repeated game. -/
theorem claim_8_10_l_fig158 {ε : ℝ} (hε : 0 < ε) :
    ∃ Tstar : ℕ, ∀ T, Tstar < T → ∃ s : RProfile Fig158A,
      IsFinSPE T (fig158U (1 / 2)) s ∧ ∀ i, |finPayoff T (fig158U (1 / 2)) s i - 3| < ε := by
  have hNE := (figure_158_1.2.2.2)
  obtain ⟨Tstar, hT⟩ := claim_8_10_l (fig158U (1 / 2)) ((hNE _).2 (Or.inl rfl))
    ((hNE _).2 (Or.inr rfl)) (fun i => by fin_cases i <;> simp [fig158U, payoffTable] <;> norm_num)
    (def_8_3_v (fig158U (1 / 2)) ⟨prof2 0 0, rfl⟩)
    (fun i => by fin_cases i <;> simp [payoffVec, fig158U, payoffTable] <;> norm_num) hε
  refine ⟨Tstar, fun T hT' => ?_⟩
  obtain ⟨s, hs, hp⟩ := hT T hT'
  refine ⟨s, hs, fun i => ?_⟩
  have := hp i
  fin_cases i <;> simp_all [payoffVec, fig158U, payoffTable]

end OR.RepeatedGames
