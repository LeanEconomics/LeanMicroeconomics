/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORRepeatedGames.PenalCodes
import MWGDynamicGames.Repeated

/-!
# Finitely repeated games (O&R §8.10, pp. 155-160, and Notes pp. 160-161)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 8, §8.10 "Finitely Repeated Games"
(pp. 155-160) except Proposition 160.1 (module `FinitePerfectFolk`), and the Notes (pp. 160-161).

## The T-period repeated game (API for later modules)

* Strategies are the `RStrategy`s of the infinitely repeated game (functions of all finite
  histories); only their values after histories of length `< T` matter.
* `finVal u s h i k`: player `i`'s total payoff in the `k` periods after `h`;
  `finPayoff T u s i := finVal u s [] i T / T` is the book's payoff `∑ₜ uᵢ(aᵗ)/T` of `s`.
* `IsFinNE T u s`: no player has a strategy that gives him a higher `finPayoff`
  (`isFinNE_iff_finVal`: equivalently a higher sum).
* `IsFinSPE T u s`: after every history `h` of length `< T` no player gains, in the remaining
  `T − |h|` periods, by switching to another strategy (the first `|h|` periods are common to all
  terminal histories of the subgame, so this is the book's comparison of `∑ₜ uᵢ(aᵗ)/T`).
* One-deviation property: `isFinSPE_iff_oneShot` (`FinOneShot`). Building blocks: `finVal_succ`,
  `finVal_add`, `finVal_oneDev`, `finVal_update_succ`, `finVal_congr`.
* Project 05 bridge (`def_8_10_a`): `finForm T` is the T-period game as an extensive game with
  simultaneous moves (`H = {h | |h| ≤ T}`, finite horizon), `finGame T u` with payoffs
  `∑ₜ uᵢ(aᵗ)/T`; `isFinNE_iff_isNashEquilibrium`, `isFinSPE_iff_isSubgamePerfect`, and
  project 05's one-deviation property `SimultaneousGame.exercise_103_3_1` applies.

## Results

* Nash equilibrium: `claim_8_10_b` (last period), `proposition_155_1`, the end-phase machine
  `frMachine` (cooperation path `p` before period `N`, stage Nash equilibria `q` from `N` on,
  minmax punishment of a lone deviant before `N`), `frProfile_isFinNE`,
  `proposition_156_1` (+ `_machine`), `exercise_157_1`, `claim_8_10_e`.
* Subgame perfect equilibrium: `claim_8_10_f`, `proposition_157_2`, `proposition_157_2_unique`
  (unique stage NE: the unique SPE plays it after every history), the Prisoner's Dilemma
  (`claim_8_2_a`, `claim_8_2_c`, MWG cross-check `claim_8_2_c_mwg`), Figure 158.1
  (`fig158U`, `claim_8_10_i`, `claim_8_10_j`, `claim_8_10_k`).

## Departures

Prop 156.1's machine is ambiguous at `Norm_{T−L}` when a player deviates; we give deviations
precedence (as the prose and the proof need). Only `vᵢ ≤ uᵢ(a*)` is used. The strategy of
Figure 158.1 is unspecified after histories in which some player chose `E` but nobody chose `D`;
we complete it (D in the last three periods unless someone chose D before, then E). See the
corrections file.
-/

namespace OR.RepeatedGames

open OR.StrategicGames OR.PerfectInformation MWG.MarketPower

variable {ι : Type*} {A : ι → Type*}

/-! ## The T-period repeated game -/

/-- Player `i`'s total payoff in the `k` periods following the history `h` when the players
follow `s` (O&R, §8.10.1, p. 155: the numerator of `∑ₜ uᵢ(aᵗ)/T`). -/
def finVal (u : ι → Profile A → ℝ) (s : RProfile A) (h : RHist A) (i : ι) (k : ℕ) : ℝ :=
  ∑ t ∈ Finset.range k, u i (pathFrom s h t)

/-- **Definition** (O&R, §8.10.1, p. 155). Player `i`'s payoff `∑_{t=1}^T uᵢ(aᵗ)/T` in the
`T`-period repeated game of `⟨N, (Aᵢ), (uᵢ)⟩` when the players follow `s`. -/
noncomputable def finPayoff (T : ℕ) (u : ι → Profile A → ℝ) (s : RProfile A) (i : ι) : ℝ :=
  finVal u s [] i T / T

/-- **Definition** (O&R, §8.10.2, p. 155). A Nash equilibrium of the `T`-period repeated game:
no player has a strategy giving him a higher payoff `∑ₜ uᵢ(aᵗ)/T`. -/
def IsFinNE [DecidableEq ι] (T : ℕ) (u : ι → Profile A → ℝ) (s : RProfile A) : Prop :=
  ∀ i (τ : RStrategy A i), finPayoff T u (Function.update s i τ) i ≤ finPayoff T u s i

/-- **Definition** (O&R, §8.10.3, p. 157). A subgame perfect equilibrium of the `T`-period
repeated game: after every nonterminal history `h` (`|h| < T`) no player gains by switching to
another strategy. Payoffs of the subgame after `h` are `∑ₜ uᵢ(aᵗ)/T` on terminal histories
extending `h`; the first `|h|` terms are common, so the comparison is of the sums over the
remaining `T − |h|` periods (`isFinSPE_iff_isSubgamePerfect`). -/
def IsFinSPE [DecidableEq ι] (T : ℕ) (u : ι → Profile A → ℝ) (s : RProfile A) : Prop :=
  ∀ h : RHist A, h.length < T → ∀ i (τ : RStrategy A i),
    finVal u (Function.update s i τ) h i (T - h.length) ≤ finVal u s h i (T - h.length)

/-- Nash equilibrium of the `T`-period game in terms of total payoffs. -/
theorem isFinNE_iff_finVal [DecidableEq ι] (T : ℕ) (u : ι → Profile A → ℝ) (s : RProfile A) :
    IsFinNE T u s ↔ ∀ i (τ : RStrategy A i),
      finVal u (Function.update s i τ) [] i T ≤ finVal u s [] i T := by
  unfold IsFinNE finPayoff
  rcases Nat.eq_zero_or_pos T with hT | hT
  · subst hT
    simp [finVal]
  · have hT' : (0 : ℝ) < T := by exact_mod_cast hT
    exact forall_congr' fun i => forall_congr' fun τ => div_le_div_iff_of_pos_right hT'

/-- A subgame perfect equilibrium of the `T`-period game is a Nash equilibrium. -/
theorem IsFinSPE.isFinNE [DecidableEq ι] {T : ℕ} {u : ι → Profile A → ℝ} {s : RProfile A}
    (hs : IsFinSPE T u s) : IsFinNE T u s := by
  rw [isFinNE_iff_finVal]
  intro i τ
  rcases Nat.eq_zero_or_pos T with hT | hT
  · subst hT
    simp [finVal]
  · have := hs [] hT i τ
    simpa using this

theorem finVal_zero (u : ι → Profile A → ℝ) (s : RProfile A) (h : RHist A) (i : ι) :
    finVal u s h i 0 = 0 := by
  simp [finVal]

/-- The first of `k + 1` periods, then the remaining `k` periods. -/
theorem finVal_succ (u : ι → Profile A → ℝ) (s : RProfile A) (h : RHist A) (i : ι) (k : ℕ) :
    finVal u s h i (k + 1) = u i (play s h) + finVal u s (h ++ [play s h]) i k := by
  unfold finVal
  rw [Finset.sum_range_succ']
  simp only [pathFrom_succ, pathFrom_zero]
  ring

/-- The first `n` periods, then the `k` periods after them. -/
theorem finVal_add (u : ι → Profile A → ℝ) (s : RProfile A) (h : RHist A) (i : ι) (n k : ℕ) :
    finVal u s h i (n + k) = finVal u s h i n + finVal u s (histFrom s h n) i k := by
  unfold finVal
  rw [Finset.sum_range_add]
  simp only [pathFrom_histFrom]

/-- The total payoff after `h` depends only on the strategies after histories extending `h`. -/
theorem finVal_congr {u : ι → Profile A → ℝ} {s r : RProfile A} {h : RHist A}
    (hsr : ∀ g, play s (h ++ g) = play r (h ++ g)) (i : ι) (k : ℕ) :
    finVal u s h i k = finVal u r h i k := by
  unfold finVal
  rw [pathFrom_congr hsr]

/-- The payoff of a one-period deviation: the deviation period, then `s` from the history it
produces. -/
theorem finVal_oneDev [DecidableEq ι] (u : ι → Profile A → ℝ) (s : RProfile A) (i : ι)
    (h : RHist A) (a : A i) (k : ℕ) :
    finVal u (oneDev s i h a) h i (k + 1) =
      u i (Function.update (play s h) i a) +
        finVal u s (h ++ [Function.update (play s h) i a]) i k := by
  rw [finVal_succ, play_oneDev]
  unfold finVal
  rw [pathFrom_oneDev]

/-- One period of a deviation to `τ`. -/
theorem finVal_update_succ [DecidableEq ι] (u : ι → Profile A → ℝ) (s : RProfile A) (i : ι)
    (τ : RStrategy A i) (h : RHist A) (k : ℕ) :
    finVal u (Function.update s i τ) h i (k + 1) =
      u i (Function.update (play s h) i (τ h)) +
        finVal u (Function.update s i τ) (h ++ [Function.update (play s h) i (τ h)]) i k := by
  rw [finVal_succ, play_update]

/-- The one-period deviation condition of the `T`-period game (O&R, Lemma 98.2 / Exercise 103.3
for the finite horizon): after no history of length `< T` can a player gain by changing only his
action in that period. -/
def FinOneShot [DecidableEq ι] (T : ℕ) (u : ι → Profile A → ℝ) (s : RProfile A) : Prop :=
  ∀ h : RHist A, h.length < T → ∀ i (a : A i),
    u i (Function.update (play s h) i a) +
        finVal u s (h ++ [Function.update (play s h) i a]) i (T - h.length - 1) ≤
      finVal u s h i (T - h.length)

/-- **The one deviation property for the T-period game** (O&R, Lemma 98.2 and Exercise 103.3,
used in §8.10.3): `s` is a subgame perfect equilibrium of the `T`-period repeated game iff no
player can gain by deviating in a single period after a single history. -/
theorem isFinSPE_iff_oneShot [DecidableEq ι] (T : ℕ) (u : ι → Profile A → ℝ) (s : RProfile A) :
    IsFinSPE T u s ↔ FinOneShot T u s := by
  constructor
  · intro hs h hh i a
    have := hs h hh i (oneDev s i h a i)
    have e : Function.update s i (oneDev s i h a i) = oneDev s i h a := by
      rw [oneDev, Function.update_self]
    have hk : T - h.length = T - h.length - 1 + 1 := by omega
    rw [e, hk, finVal_oneDev] at this
    rw [hk]
    exact this
  · intro hs
    have key : ∀ (i : ι) (τ : RStrategy A i) (k : ℕ) (h : RHist A), h.length + k = T →
        finVal u (Function.update s i τ) h i k ≤ finVal u s h i k := by
      intro i τ k
      induction k with
      | zero => intro h _; simp [finVal_zero]
      | succ k ih =>
        intro h hk
        rw [finVal_update_succ]
        set x := Function.update (play s h) i (τ h)
        have h1 := ih (h ++ [x]) (by simp; omega)
        have h2 := hs h (by omega) i (τ h)
        rw [show T - h.length - 1 = k by omega, show T - h.length = k + 1 by omega] at h2
        linarith
    intro h hh i τ
    exact key i τ (T - h.length) h (by omega)

/-! ## The outcome of a deviation before the deviation period -/

/-- A deviation that agrees with `s i` after every history shorter than `m` leaves the first `m`
periods of the outcome path unchanged. -/
theorem histFrom_update_of_lt [DecidableEq ι] (s : RProfile A) (i : ι) (τ : RStrategy A i)
    {m : ℕ} (hτ : ∀ g : RHist A, g.length < m → τ g = s i g) :
    ∀ r, r ≤ m → histFrom (Function.update s i τ) [] r = histFrom s [] r := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro hr
    rw [histFrom_succ', histFrom_succ', pathFrom, pathFrom, ih (by omega), play_update,
      hτ _ (by rw [length_histFrom]; simp; omega),
      show s i (histFrom s [] r) = play s (histFrom s [] r) i from rfl, Function.update_eq_self]

/-- Along the outcome path of a Nash equilibrium of the `T`-period game no player gains by a
one-period deviation in period `n < T`. -/
theorem IsFinNE.oneShot [DecidableEq ι] {T : ℕ} {u : ι → Profile A → ℝ} {s : RProfile A}
    (hs : IsFinNE T u s) {n : ℕ} (hn : n < T) (i : ι) (a : A i) :
    u i (Function.update (outcome s n) i a) +
        finVal u s (histFrom s [] n ++ [Function.update (outcome s n) i a]) i (T - n - 1) ≤
      finVal u s (histFrom s [] n) i (T - n) := by
  classical
  rw [isFinNE_iff_finVal] at hs
  obtain ⟨k, rfl⟩ : ∃ k, T = n + (k + 1) := ⟨T - n - 1, by omega⟩
  set g := histFrom s [] n with hg
  have hd := hs i (oneDev s i g a i)
  have e : Function.update s i (oneDev s i g a i) = oneDev s i g a := by
    rw [oneDev, Function.update_self]
  have hτ : ∀ g' : RHist A, g'.length < n → oneDev s i g a i g' = s i g' := by
    intro g' hg'
    rw [oneDev, Function.update_self]
    refine Function.update_of_ne ?_ _ _
    rintro rfl
    rw [hg, length_histFrom] at hg'
    simp at hg'
  have hH := histFrom_update_of_lt s i _ hτ n le_rfl
  rw [e] at hH hd
  rw [finVal_add u _ [] i n (k + 1), finVal_add u s [] i n (k + 1), hH, finVal_oneDev] at hd
  have he : finVal u (oneDev s i g a) [] i n = finVal u s [] i n := by
    unfold finVal
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' : t < n := Finset.mem_range.1 ht
    have := histFrom_update_of_lt s i _ hτ t ht'.le
    rw [e] at this
    simp only [pathFrom]
    rw [this, ← e, play_update, hτ _ (by rw [length_histFrom]; simp; omega),
      show s i (histFrom s [] t) = play s (histFrom s [] t) i from rfl, Function.update_eq_self]
  rw [he] at hd
  rw [show n + (k + 1) - n - 1 = k by omega, show n + (k + 1) - n = k + 1 by omega]
  have hp : play s g = outcome s n := rfl
  rw [hp] at hd
  linarith

/-! ## The last period (claims 8_10_b, 8_10_f) -/

/-- **Claim** (O&R, §8.10.2, p. 155). "The outcome in the last period of any Nash equilibrium of
any finitely repeated game must be a Nash equilibrium of the constituent game." -/
theorem claim_8_10_b [DecidableEq ι] {T : ℕ} {u : ι → Profile A → ℝ} {s : RProfile A}
    (hs : IsFinNE T u s) (hT : 0 < T) : IsStageNash u (outcome s (T - 1)) := by
  intro i a
  have := hs.oneShot (n := T - 1) (by omega) i a
  rw [show T - (T - 1) - 1 = 0 by omega, show T - (T - 1) = 0 + 1 by omega, finVal_zero,
    finVal_succ, finVal_zero] at this
  have hp : play s (histFrom s [] (T - 1)) = outcome s (T - 1) := rfl
  rw [hp] at this
  simpa using this

/-- **Claim** (O&R, §8.10.3, p. 157). "In any subgame perfect equilibrium of a finitely repeated
game the outcome in the last period after any history (not just after the history that occurs
if every player adheres to his strategy) is a Nash equilibrium of the constituent game." -/
theorem claim_8_10_f [DecidableEq ι] {T : ℕ} {u : ι → Profile A → ℝ} {s : RProfile A}
    (hs : IsFinSPE T u s) (h : RHist A) (hh : h.length + 1 = T) : IsStageNash u (play s h) := by
  intro i a
  have := (isFinSPE_iff_oneShot T u s).1 hs h (by omega) i a
  rw [show T - h.length - 1 = 0 by omega, show T - h.length = 0 + 1 by omega, finVal_zero,
    finVal_succ, finVal_zero] at this
  simpa using this

/-! ## Proposition 155.1 -/

/-- Under a deviation that agrees with `s i` after histories shorter than `m`, the outcome of
every period before `m` is unchanged. -/
theorem outcome_update_of_lt [DecidableEq ι] (s : RProfile A) (i : ι) (τ : RStrategy A i)
    {m : ℕ} (hτ : ∀ g : RHist A, g.length < m → τ g = s i g) {r : ℕ} (hr : r < m) :
    outcome (Function.update s i τ) r = outcome s r := by
  change play _ (histFrom _ [] r) = play s (histFrom s [] r)
  rw [histFrom_update_of_lt s i τ hτ r hr.le, play_update,
    hτ _ (by rw [length_histFrom]; simp; omega),
    show s i (histFrom s [] r) = play s (histFrom s [] r) i from rfl, Function.update_eq_self]

/-- **Proposition 155.1** (O&R, pp. 155-156). If the payoff profile in every Nash equilibrium
of the (finite) strategic game `G` is the profile `(vᵢ)` of minmax payoffs, then for any `T` the
outcome `(a¹, …, a^T)` of every Nash equilibrium of the `T`-period repeated game of `G` has `aᵗ`
a Nash equilibrium of `G` for all `t`. (Finite action sets give the myopic best responses of
the book's proof.) -/
theorem proposition_155_1 [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (hG : ∀ a, IsStageNash u a → ∀ i, u i a = minimaxValue u i)
    {T : ℕ} {s : RProfile A} (hs : IsFinNE T u s) : ∀ t < T, IsStageNash u (outcome s t) := by
  classical
  obtain ⟨M, hM⟩ := def_8_3_a_finite u
  rw [isFinNE_iff_finVal] at hs
  have key : ∀ k t, t < T → T ≤ t + k → IsStageNash u (outcome s t) := by
    intro k
    induction k with
    | zero => intro t ht hk; omega
    | succ k ih =>
      intro t ht htk
      by_cases htk' : T ≤ t + k
      · exact ih t ht htk'
      by_contra hne
      have hlater : ∀ r, t < r → r < T → IsStageNash u (outcome s r) :=
        fun r hr hrT => ih r hrT (by omega)
      obtain ⟨i, b, hb⟩ : ∃ i b, u i (outcome s t) < u i (Function.update (outcome s t) i b) := by
        by_contra hc
        exact hne fun i b => not_lt.1 fun h => hc ⟨i, b, h⟩
      set τ : RStrategy A i := fun g => if g = histFrom s [] t then b
        else if t < g.length then bestResp u i (play s g) else s i g with hτdef
      have hτ : ∀ g : RHist A, g.length < t → τ g = s i g := by
        intro g hg
        have hne : g ≠ histFrom s [] t := by
          rintro rfl
          rw [length_histFrom] at hg
          simp at hg
        simp [hτdef, hne, not_lt.2 hg.le]
      set X := Function.update s i τ
      have hper : ∀ r ∈ Finset.range T, u i (outcome s r) ≤ u i (outcome X r) := by
        intro r _
        rcases lt_trichotomy r t with hr | rfl | hr
        · rw [outcome_update_of_lt s i τ hτ hr]
        · change _ ≤ u i (play X (histFrom X [] r))
          rw [histFrom_update_of_lt s i τ hτ r le_rfl, play_update]
          simp only [hτdef, ↓reduceIte]
          exact hb.le
        · change _ ≤ u i (play X (histFrom X [] r))
          set g := histFrom X [] r with hg
          have hgl : g.length = r := by rw [hg, length_histFrom]; simp
          have hgne : g ≠ histFrom s [] t := by
            intro he
            have := congrArg List.length he
            rw [hgl, length_histFrom] at this
            simp at this
            omega
          rw [play_update]
          have hτg : τ g = bestResp u i (play s g) := by
            simp [hτdef, hgne, hgl, hr]
          rw [hτg, u_update_bestResp u i (play s g),
            hG _ (hlater r hr (Finset.mem_range.1 ‹_›)) i]
          exact minimaxValue_le_bestReplyValue hM i _
      have hstrict : u i (outcome s t) < u i (outcome X t) := by
        change _ < u i (play X (histFrom X [] t))
        rw [histFrom_update_of_lt s i τ hτ t le_rfl, play_update]
        simp only [hτdef, ↓reduceIte]
        exact hb
      have hsum := Finset.sum_lt_sum hper ⟨t, Finset.mem_range.2 ht, hstrict⟩
      have := hs i τ
      unfold finVal at this
      change ∑ r ∈ Finset.range T, u i (outcome X r) ≤ ∑ r ∈ Finset.range T, u i (outcome s r)
        at this
      linarith
  exact fun t ht => key T t ht (by omega)

/-! ## The end-phase machine (Proposition 156.1, Exercise 157.1, claim 8_10_e) -/

/-- The target outcome of period `t` (Lean index): `p t` before period `N`, `q t` from `N` on. -/
def frTarget (p q : ℕ → Profile A) (N t : ℕ) : Profile A := if t < N then p t else q t

/-- States of the end-phase machine: `inl t` is "period `t`, nobody punished" (the book's
`Norm_{t+1}` for `t < N`; for `t ≥ N` the end phase, the book's state `Nash` in Prop 156.1) and
`inr j` is `P(j)`, punish player `j`. -/
abbrev FRState (ι : Type*) := ℕ ⊕ ι

/-- The (common) transition of the end-phase machine. In period `t < N` a deviation by a single
player `j` from `p t` leads to `P(j)` (this has precedence also in the last period `N − 1` of
the first phase, resolving the ambiguity of the book's bullet list, p. 157); otherwise the
period counter advances. Deviations in the end phase are ignored and `P(j)` is absorbing. -/
noncomputable def frTrans (p : ℕ → Profile A) (N : ℕ) : FRState ι → Profile A → FRState ι
  | Sum.inl t, x =>
    if t < N then (aloneDeviant (p t) x).elim (Sum.inl (t + 1)) Sum.inr else Sum.inl (t + 1)
  | Sum.inr j, _ => Sum.inr j

theorem frTrans_inl_lt (p : ℕ → Profile A) {N t : ℕ} (ht : t < N) (x : Profile A) :
    frTrans (ι := ι) p N (Sum.inl t) x = (aloneDeviant (p t) x).elim (Sum.inl (t + 1)) Sum.inr := by
  simp only [frTrans, ht, ↓reduceIte]

theorem frTrans_inl_ge (p : ℕ → Profile A) {N t : ℕ} (ht : ¬ t < N) (x : Profile A) :
    frTrans (ι := ι) p N (Sum.inl t) x = Sum.inl (t + 1) := by
  simp only [frTrans, ht, ↓reduceIte]

theorem frTrans_inr (p : ℕ → Profile A) (N : ℕ) (j : ι) (x : Profile A) :
    frTrans p N (Sum.inr j) x = Sum.inr j := rfl

/-- The output of player `i`'s end-phase machine: the target outcome, or `(p₋ⱼ)ᵢ` in `P(j)`. -/
noncomputable def frOut [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (p q : ℕ → Profile A) (N : ℕ) (i : ι) : FRState ι → A i
  | Sum.inl t => frTarget p q N t i
  | Sum.inr j => punish u j i

/-- Player `i`'s end-phase machine (O&R, proof of Prop 156.1, p. 157, with a general first-phase
path `p` and end-phase path `q`). -/
noncomputable def frMachine [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (p q : ℕ → Profile A) (N : ℕ) (i : ι) : RMachine A i (FRState ι) where
  init := Sum.inl 0
  out := frOut u p q N i
  trans := frTrans p N

/-- The strategy profile executed by the end-phase machines. -/
noncomputable def frProfile [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (p q : ℕ → Profile A) (N : ℕ) : RProfile A :=
  execProfile (frMachine u p q N)

/-- The common state of the end-phase machines after `h`. -/
noncomputable def frState (p : ℕ → Profile A) (N : ℕ) (h : RHist A) : FRState ι :=
  h.foldl (frTrans p N) (Sum.inl 0)

theorem frProfile_apply [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (p q : ℕ → Profile A) (N : ℕ) (i : ι) (h : RHist A) :
    frProfile u p q N i h = frOut u p q N i (frState p N h) := rfl

theorem frState_append_singleton (p : ℕ → Profile A) (N : ℕ) (h : RHist A) (x : Profile A) :
    frState (ι := ι) p N (h ++ [x]) = frTrans p N (frState p N h) x := by
  simp [frState, List.foldl_append]

/-- The machine executes `frProfile` and the transitions do not depend on the player. -/
theorem frMachine_executes [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (p q : ℕ → Profile A) (N : ℕ) (i : ι) :
    (frMachine u p q N i).Executes (frProfile u p q N i) := fun _ => rfl

theorem play_frProfile_inl [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (p q : ℕ → Profile A) (N : ℕ) {h : RHist A} {t : ℕ}
    (hh : frState p N h = Sum.inl t) : play (frProfile u p q N) h = frTarget p q N t := by
  funext j
  simp only [play, frProfile_apply, hh, frOut]

theorem play_frProfile_inr [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (p q : ℕ → Profile A) (N : ℕ) {h : RHist A} {j : ι}
    (hh : frState p N h = Sum.inr j) : play (frProfile u p q N) h = punish u j := by
  funext k
  simp only [play, frProfile_apply, hh, frOut]

/-- Without deviations the machines are in state `inl t` in period `t` and play the target. -/
theorem frState_histFrom [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (p q : ℕ → Profile A) (N t : ℕ) :
    frState p N (histFrom (frProfile u p q N) [] t) = Sum.inl t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [histFrom_succ', frState_append_singleton, ih, pathFrom, play_frProfile_inl u p q N ih]
    unfold frTarget
    split_ifs with ht
    · rw [frTrans_inl_lt p ht, aloneDeviant_self]
      rfl
    · rw [frTrans_inl_ge p ht]

/-- The outcome of the end-phase profile is the target path (O&R, p. 157: "`a*` is chosen in
the first `T − L` periods and `â` is chosen in the last `L` periods"). -/
theorem outcome_frProfile [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (p q : ℕ → Profile A) (N : ℕ) :
    outcome (frProfile u p q N) = frTarget p q N := by
  funext t
  exact play_frProfile_inl u p q N (frState_histFrom u p q N t)

/-- **The end-phase machine gives a Nash equilibrium** (O&R, proof of Prop 156.1, p. 157). If
the end-phase outcomes `q t` (`N ≤ t < T`) are Nash equilibria of `G` and, for every player `i`
and every period `r < N`, deviating in period `r` (gaining at most `maxₐ uᵢ(p r₋ᵢ, aᵢ)`) and
then being held to `vᵢ` in each of the remaining `T − r − 1` periods is no better than the
target path from `r` on, then the profile executed by the end-phase machines is a Nash
equilibrium of the `T`-period repeated game. -/
theorem frProfile_isFinNE [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (p q : ℕ → Profile A) (N T : ℕ)
    (hq : ∀ t, N ≤ t → t < T → IsStageNash u (q t))
    (hdev : ∀ i r, r < N → r < T →
      bestReplyValue u i (p r) + ((T - r - 1 : ℕ) : ℝ) * minimaxValue u i ≤
        ∑ t ∈ Finset.Ico r T, u i (frTarget p q N t)) :
    IsFinNE T u (frProfile u p q N) := by
  classical
  obtain ⟨M, hM⟩ := def_8_3_a_finite u
  rw [isFinNE_iff_finVal]
  intro i τ
  set s := frProfile u p q N
  set X := Function.update s i τ
  have key : ∀ k (h : RHist A), h.length + k = T →
      (frState p N h = Sum.inl h.length →
        finVal u X h i k ≤ ∑ t ∈ Finset.range k, u i (frTarget p q N (h.length + t))) ∧
      (frState p N h = Sum.inr i → finVal u X h i k ≤ k * minimaxValue u i) := by
    intro k
    induction k with
    | zero => intro h _; simp [finVal_zero]
    | succ k ih =>
      intro h hk
      rw [finVal_update_succ]
      set x := Function.update (play s h) i (τ h) with hx
      have ih' := ih (h ++ [x]) (by simp; omega)
      have hlen : (h ++ [x]).length = h.length + 1 := by simp
      rw [hlen] at ih'
      constructor
      · intro hst
        have hps : play s h = frTarget p q N h.length := play_frProfile_inl u p q N hst
        rw [Finset.sum_range_succ', add_zero]
        have hshift : ∑ t ∈ Finset.range k, u i (frTarget p q N (h.length + (t + 1))) =
            ∑ t ∈ Finset.range k, u i (frTarget p q N (h.length + 1 + t)) :=
          Finset.sum_congr rfl fun t _ => by rw [show h.length + (t + 1) = h.length + 1 + t by
            omega]
        rw [hshift]
        have hnext : frState p N (h ++ [x]) = frTrans p N (Sum.inl h.length) x := by
          rw [frState_append_singleton, hst]
        by_cases hN : h.length < N
        · have hpt : frTarget p q N h.length = p h.length := by simp [frTarget, hN]
          rw [hps, hpt] at hx
          by_cases hb : τ h = p h.length i
          · have hxe : x = p h.length := by rw [hx, hb, Function.update_eq_self]
            have hs1 : frState p N (h ++ [x]) = Sum.inl (h.length + 1) := by
              rw [hnext, frTrans_inl_lt p hN, hxe, aloneDeviant_self]
              rfl
            have := ih'.1 hs1
            have hux : u i x = u i (frTarget p q N h.length) := by rw [hxe, hpt]
            linarith
          · have had : aloneDeviant (p h.length) x = some i := by
              refine aloneDeviant_eq_some ?_ fun j hj => ?_
              · rw [hx, Function.update_self]; exact hb
              · rw [hx, Function.update_of_ne hj]
            have hs1 : frState p N (h ++ [x]) = Sum.inr i := by
              rw [hnext, frTrans_inl_lt p hN, had]
              rfl
            have h1 := ih'.2 hs1
            have h2 : u i x ≤ bestReplyValue u i (p h.length) := by
              rw [hx]; exact le_bestReplyValue hM i _ _
            have h3 := hdev i h.length hN (by omega)
            rw [Finset.sum_Ico_eq_sum_range, show T - h.length - 1 = k by omega,
              show T - h.length = k + 1 by omega, Finset.sum_range_succ', add_zero] at h3
            have hshift' : ∑ t ∈ Finset.range k, u i (frTarget p q N (h.length + (t + 1))) =
                ∑ t ∈ Finset.range k, u i (frTarget p q N (h.length + 1 + t)) :=
              Finset.sum_congr rfl fun t _ => by rw [show h.length + (t + 1) = h.length + 1 + t by
                omega]
            rw [hshift'] at h3
            linarith
        · have hpt : frTarget p q N h.length = q h.length := by simp [frTarget, hN]
          have hs1 : frState p N (h ++ [x]) = Sum.inl (h.length + 1) := by
            rw [hnext, frTrans_inl_ge p hN]
          have h1 := ih'.1 hs1
          have h2 : u i x ≤ u i (q h.length) := by
            rw [hx, hps, hpt]
            exact hq h.length (by omega) (by omega) i _
          rw [hpt]
          linarith
      · intro hst
        have hps : play s h = punish u i := play_frProfile_inr u p q N hst
        have hs1 : frState p N (h ++ [x]) = Sum.inr i := by
          rw [frState_append_singleton, hst]
          rfl
        have h1 := ih'.2 hs1
        have h2 : u i x ≤ minimaxValue u i := by
          rw [hx, hps]
          exact u_update_punish_le u i _
        push_cast
        linarith
  have := (key T [] (by simp)).1 rfl
  simp only [List.length_nil, zero_add] at this
  have hs : finVal u s [] i T = ∑ t ∈ Finset.range T, u i (frTarget p q N t) := by
    unfold finVal
    rw [← outcome_frProfile u p q N]
    rfl
  rw [hs]
  exact this

/-! ## Proposition 156.1 -/

/-- Sums of a function of a two-phase constant target over `[r, T)`. -/
theorem sum_Ico_frTarget_const {B : Type*} (f : Profile A → B) [AddCommMonoid B]
    (a b : Profile A) {r N T : ℕ} (hrN : r ≤ N) (hNT : N ≤ T) :
    ∑ t ∈ Finset.Ico r T, f (frTarget (fun _ => a) (fun _ => b) N t) =
      (N - r) • f a + (T - N) • f b := by
  rw [← Finset.sum_Ico_consecutive _ hrN hNT]
  have h1 : ∑ t ∈ Finset.Ico r N, f (frTarget (fun _ => a) (fun _ => b) N t) =
      ∑ _t ∈ Finset.Ico r N, f a :=
    Finset.sum_congr rfl fun t ht => by
      simp [frTarget, (Finset.mem_Ico.1 ht).2]
  have h2 : ∑ t ∈ Finset.Ico N T, f (frTarget (fun _ => a) (fun _ => b) N t) =
      ∑ _t ∈ Finset.Ico N T, f b :=
    Finset.sum_congr rfl fun t ht => by
      simp [frTarget, not_lt.2 (Finset.mem_Ico.1 ht).1]
  rw [h1, h2, Finset.sum_const, Finset.sum_const, Nat.card_Ico, Nat.card_Ico]

/-- **Proposition 156.1, the machine** (O&R, p. 157). Let `â` be a Nash equilibrium of `G` with
`uᵢ(â) > vᵢ` for all `i` (here only `≥` with the `L`-condition is used), `a*` an outcome with
`uᵢ(a*) ≥ vᵢ` for all `i`, and `L ≤ T` with `maxₐᵢ uᵢ(a*₋ᵢ, aᵢ) − uᵢ(a*) ≤ L (uᵢ(â) − vᵢ)` for
all `i`. Then the machine with states `Norm_t` (`t ≤ T − L`), `Nash` and `P(j)` (deviations in
`Norm_{T−L}` lead to `P(j)`) gives a Nash equilibrium of the `T`-period repeated game with
outcome `a*` in the first `T − L` periods and `â` in the last `L`, so player `i`'s total payoff is
`(T − L) uᵢ(a*) + L uᵢ(â)`. -/
theorem proposition_156_1_machine [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) {ahat astar : Profile A}
    (hhat : IsStageNash u ahat) (hstar : ∀ i, minimaxValue u i ≤ u i astar) {L T : ℕ}
    (hLT : L ≤ T)
    (hL : ∀ i, bestReplyValue u i astar - u i astar ≤ L * (u i ahat - minimaxValue u i)) :
    IsFinNE T u (frProfile u (fun _ => astar) (fun _ => ahat) (T - L)) ∧
    outcome (frProfile u (fun _ => astar) (fun _ => ahat) (T - L)) =
      (fun t => if t < T - L then astar else ahat) ∧
    ∀ i, finVal u (frProfile u (fun _ => astar) (fun _ => ahat) (T - L)) [] i T =
      ((T - L : ℕ) : ℝ) * u i astar + L * u i ahat := by
  refine ⟨frProfile_isFinNE u _ _ (T - L) T (fun _ _ _ => hhat) fun i r hr _ => ?_,
    outcome_frProfile u _ _ _, fun i => ?_⟩
  · rw [sum_Ico_frTarget_const (u i) astar ahat hr.le (Nat.sub_le T L), nsmul_eq_mul,
      nsmul_eq_mul, show T - (T - L) = L by omega]
    obtain ⟨m, hm⟩ : ∃ m, T - L - r = m + 1 := ⟨T - L - r - 1, by omega⟩
    rw [hm, show T - r - 1 = m + L by omega]
    have h1 := hL i
    have h2 : (m : ℝ) * minimaxValue u i ≤ m * u i astar :=
      mul_le_mul_of_nonneg_left (hstar i) (Nat.cast_nonneg m)
    push_cast
    nlinarith
  · unfold finVal
    change ∑ t ∈ Finset.range T,
      u i (outcome (frProfile u (fun _ => astar) (fun _ => ahat) (T - L)) t) = _
    rw [outcome_frProfile]
    rw [Finset.range_eq_Ico, sum_Ico_frTarget_const (u i) astar ahat (Nat.zero_le _)
      (Nat.sub_le T L), nsmul_eq_mul, nsmul_eq_mul, show T - (T - L) = L by omega,
      Nat.sub_zero]

/-- **Proposition 156.1** (Nash folk theorem for finitely repeated games; O&R, p. 156). If
`G = ⟨N, (Aᵢ), (uᵢ)⟩` (finite) has a Nash equilibrium `â` in which the payoff of every player
`i` exceeds his minmax payoff `vᵢ`, then for any strictly enforceable outcome `a*` of `G` and any
`ε > 0` there is an integer `T*` such that if `T > T*` the `T`-period repeated game of `G` has a
Nash equilibrium in which the payoff of each player `i` is within `ε` of `uᵢ(a*)`. -/
theorem proposition_156_1 [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) {ahat : Profile A} (hhat : IsStageNash u ahat)
    (hhatv : ∀ i, minimaxValue u i < u i ahat) {astar : Profile A}
    (hstar : IsStrictlyEnforceableOutcome u astar) {ε : ℝ} (hε : 0 < ε) :
    ∃ Tstar : ℕ, ∀ T, Tstar < T → ∃ s : RProfile A, IsFinNE T u s ∧
      ∀ i, |finPayoff T u s i - u i astar| < ε := by
  obtain ⟨L, -, hL⟩ := exists_nat_forall_lt (fun i => bestReplyValue u i astar - u i astar)
    (fun i => u i ahat - minimaxValue u i) fun i => sub_pos.2 (hhatv i)
  obtain ⟨T0, -, hT0⟩ := exists_nat_forall_lt (fun i => L * |u i ahat - u i astar|)
    (fun _ => ε) fun _ => hε
  refine ⟨max T0 L, fun T hT => ⟨_, (proposition_156_1_machine u hhat
    (fun i => (hstar i).le) (L := L) (T := T) (by omega) fun i => (hL i).le).1, fun i => ?_⟩⟩
  have hv := (proposition_156_1_machine u hhat (fun i => (hstar i).le) (L := L) (T := T)
    (by omega) fun i => (hL i).le).2.2 i
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hT0T : (T0 : ℝ) < T := by exact_mod_cast (show T0 < T by omega)
  unfold finPayoff
  rw [hv, Nat.cast_sub (show L ≤ T by omega)]
  have he : (((T : ℝ) - L) * u i astar + L * u i ahat) / T - u i astar =
      L * (u i ahat - u i astar) / T := by
    field_simp
    ring
  rw [he, abs_div, abs_mul, Nat.abs_cast, abs_of_pos hTpos, div_lt_iff₀ hTpos]
  have := hT0 i
  nlinarith

/-! ## Claim 8_10_e and Exercise 157.1: several Nash equilibria and cycles -/

/-- Partial sums of a periodic bounded sequence stay within `2γM` of `m·w` (`w` its average over
a period), uniformly in the starting period. -/
theorem fr_periodic_sum {e : ℕ → ℝ} {γ : ℕ} (hγ : 0 < γ) (he : ∀ t, e (t + γ) = e t) {w M : ℝ}
    (hw : ∑ t ∈ Finset.range γ, e t = γ * w) (hB : ∀ t, |e t| ≤ M) (hwM : |w| ≤ M) :
    ∀ m r, |∑ t ∈ Finset.range m, e (r + t) - m * w| ≤ 2 * γ * M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hB 0)
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro r
    by_cases hm : m < γ
    · have h1 : |∑ t ∈ Finset.range m, e (r + t)| ≤ m * M := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ t ∈ Finset.range m, |e (r + t)| ≤ ∑ _t ∈ Finset.range m, M :=
              Finset.sum_le_sum fun t _ => hB _
          _ = m * M := by simp
      have h2 : |(m : ℝ) * w| ≤ m * M := by
        rw [abs_mul, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_left hwM (Nat.cast_nonneg _)
      have h3 : (m : ℝ) ≤ γ := by exact_mod_cast hm.le
      calc |∑ t ∈ Finset.range m, e (r + t) - m * w|
          ≤ |∑ t ∈ Finset.range m, e (r + t)| + |(m : ℝ) * w| := abs_sub _ _
        _ ≤ m * M + m * M := add_le_add h1 h2
        _ ≤ 2 * γ * M := by nlinarith
    · obtain ⟨m', rfl⟩ : ∃ m', m = γ + m' := ⟨m - γ, by omega⟩
      rw [Finset.sum_range_add, sum_range_periodic_window he r]
      have := ih m' (by omega) (r + γ)
      have he' : ∑ t ∈ Finset.range m', e (r + (γ + t)) = ∑ t ∈ Finset.range m', e (r + γ + t) :=
        Finset.sum_congr rfl fun t _ => by rw [add_assoc]
      rw [he', hw]
      push_cast
      have hh : γ * w + ∑ t ∈ Finset.range m', e (r + γ + t) - (γ + m') * w =
          ∑ t ∈ Finset.range m', e (r + γ + t) - m' * w := by ring
      rw [hh]
      exact this

/-- **Claim** (O&R, §8.10.2, p. 156; the general Nash folk theorem for finitely repeated games
stated in the text). If for each player `i` the (finite) constituent game has a Nash
equilibrium `â(i)` in which `i`'s payoff exceeds his minmax payoff, then for any feasible
strictly enforceable payoff profile `w` and `ε > 0` there is `T*` such that for every `T > T*`
the `T`-period repeated game has a Nash equilibrium whose payoff profile is within `ε` of `w`
(coordinatewise). The equilibrium: the cycle with average `w` until period `T − Ln`, then the
equilibria `â(1), …, â(n)` in turn, `L` times each; a lone deviant before the end phase is held
to his minmax payoff (`frProfile`). -/
theorem claim_8_10_e [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (hNE : ∀ i, ∃ a, IsStageNash u a ∧ minimaxValue u i < u i a)
    {w : ι → ℝ} (hw : IsFeasible u w) (hwe : IsStrictlyEnforceable u w) {ε : ℝ} (hε : 0 < ε) :
    ∃ Tstar : ℕ, ∀ T, Tstar < T → ∃ s : RProfile A, IsFinNE T u s ∧
      ∀ i, |finPayoff T u s i - w i| < ε := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, fun T _ => ⟨fun i => isEmptyElim i, fun i => isEmptyElim i,
      fun i => isEmptyElim i⟩⟩
  obtain ⟨M, hM⟩ := def_8_3_a_finite u
  choose ahat hahat hahatv using hNE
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
  set n := Fintype.card ι with hndef
  have hn : 0 < n := Fintype.card_pos
  set eq := Fintype.equivFin ι
  set d : Fin n → Profile A := fun m => ahat (eq.symm m)
  set q := cyclePath hn d with hq
  set S : ι → ℝ := fun i => ∑ j, u i (ahat j) with hS
  have hcyc : ∀ i, ∑ t ∈ Finset.range γ, u i (pth t) = γ * w i := by
    intro i
    rw [hpth, sum_range_cyclePath, hcw]
  have hpper : ∀ i t, u i (pth (t + γ)) = u i (pth t) := fun i t => by
    rw [hpth, cyclePath_add]
  have hqper : ∀ i t, u i (q (t + n)) = u i (q t) := fun i t => by
    rw [hq, cyclePath_add]
  have hwM : ∀ i, |w i| ≤ M := by
    intro i
    have h1 : |∑ t ∈ Finset.range γ, u i (pth t)| ≤ γ * M := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ t ∈ Finset.range γ, |u i (pth t)| ≤ ∑ _t ∈ Finset.range γ, M :=
            Finset.sum_le_sum fun t _ => hM i _
        _ = γ * M := by simp
    rw [hcyc, abs_mul, Nat.abs_cast] at h1
    exact le_of_mul_le_mul_left h1 hγR
  have hqsum : ∀ i N L, ∑ t ∈ Finset.range (L * n), u i (q (N + t)) = L * S i := by
    intro i N L
    rw [sum_range_mul_periodic (e := fun t => u i (q (N + t))) (fun t => by
      show u i (q (N + (t + n))) = u i (q (N + t)); rw [← add_assoc, hqper]),
      sum_range_periodic_window (e := fun t => u i (q t)) (hqper i) N, hq,
      sum_range_cyclePath]
    congr 1
    exact Equiv.sum_comp eq.symm (fun j => u i (ahat j))
  have hSpos : ∀ i, 0 < S i - n * minimaxValue u i := by
    intro i
    have hsplit : S i - n * minimaxValue u i = ∑ j, (u i (ahat j) - minimaxValue u i) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hsplit]
    exact Finset.sum_pos' (fun j _ => sub_nonneg.2 (minimax_le_nash hM (hahat j) i))
      ⟨i, Finset.mem_univ _, sub_pos.2 (hahatv i)⟩
  obtain ⟨L, -, hL⟩ := exists_nat_forall_lt (fun i => M - w i + 2 * γ * M)
    (fun i => S i - n * minimaxValue u i) hSpos
  obtain ⟨T0, -, hT0⟩ := exists_nat_forall_lt
    (fun i => 2 * γ * M + L * |S i| + L * n * |w i|) (fun _ => ε) fun _ => hε
  refine ⟨max T0 (L * n), fun T hT => ?_⟩
  set N := T - L * n with hN
  have hTN : T = N + L * n := by omega
  have hsumT : ∀ i, ∑ t ∈ Finset.Ico N T, u i (frTarget pth q N t) = L * S i := by
    intro i
    rw [Finset.sum_Ico_eq_sum_range, show T - N = L * n by omega, ← hqsum i N L]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [frTarget]
  have hsumN : ∀ i r, r ≤ N → ∑ t ∈ Finset.Ico r N, u i (frTarget pth q N t) =
      ∑ t ∈ Finset.range (N - r), u i (pth (r + t)) := by
    intro i r _
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun t ht => ?_
    have : r + t < N := by have := Finset.mem_range.1 ht; omega
    simp [frTarget, this]
  have hper := fun i => fr_periodic_sum hβ0 (hpper i) (hcyc i) (fun t => hM i (pth t)) (hwM i)
  refine ⟨frProfile u pth q N, frProfile_isFinNE u pth q N T (fun t _ _ => ?_)
    (fun i r hr _ => ?_), fun i => ?_⟩
  · rw [hq]
    exact hahat _
  · rw [← Finset.sum_Ico_consecutive _ hr.le (by omega : N ≤ T), hsumN i r hr.le, hsumT i]
    have h1 := hper i (N - r) r
    have h2 : bestReplyValue u i (pth r) ≤ M := by
      rw [← u_update_bestResp u i (pth r)]
      exact (le_abs_self _).trans (hM i _)
    have h3 := hL i
    obtain ⟨m, hm⟩ : ∃ m, N - r = m + 1 := ⟨N - r - 1, by omega⟩
    rw [hm] at h1 ⊢
    rw [show T - r - 1 = m + L * n by omega]
    have h4 : (m : ℝ) * minimaxValue u i ≤ m * w i :=
      mul_le_mul_of_nonneg_left (hwe i).le (Nat.cast_nonneg m)
    have h5 := (abs_le.1 h1).1
    push_cast at h1 h5 ⊢
    nlinarith
  · have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
    have hT0T : (T0 : ℝ) < T := by exact_mod_cast (show T0 < T by omega)
    have hval : finVal u (frProfile u pth q N) [] i T =
        ∑ t ∈ Finset.range N, u i (pth t) + L * S i := by
      unfold finVal
      change ∑ t ∈ Finset.range T, u i (outcome (frProfile u pth q N) t) = _
      rw [outcome_frProfile, Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le N)
        (by omega : N ≤ T), hsumN i 0 (Nat.zero_le N), hsumT i, Nat.sub_zero, Finset.range_eq_Ico]
      simp
    unfold finPayoff
    rw [hval]
    have h1 := hper i N 0
    simp only [zero_add] at h1
    have he : (∑ t ∈ Finset.range N, u i (pth t) + L * S i) / T - w i =
        ((∑ t ∈ Finset.range N, u i (pth t) - N * w i) + L * S i - (L * n : ℕ) * w i) / T := by
      rw [eq_div_iff hTpos.ne', sub_mul, div_mul_cancel₀ _ hTpos.ne']
      rw [hTN]
      push_cast
      ring
    rw [he, abs_div, abs_of_pos hTpos, div_lt_iff₀ hTpos]
    have h6 : |∑ t ∈ Finset.range N, u i (pth t) - N * w i + L * S i - (L * n : ℕ) * w i| ≤
        2 * γ * M + L * |S i| + L * n * |w i| := by
      refine (abs_sub _ _).trans ?_
      refine add_le_add ((abs_add_le _ _).trans (add_le_add h1 ?_)) ?_
      · rw [abs_mul, Nat.abs_cast]
      · rw [abs_mul, Nat.abs_cast]
        push_cast
        exact le_rfl
    have := hT0 i
    nlinarith

/-- **Exercise 157.1** (O&R, p. 157). Extension of Proposition 156.1 to the case in which the
Nash equilibrium of `G` in which player `i`'s payoff exceeds `vᵢ` may depend on `i`: for every
strictly enforceable outcome `a*` and `ε > 0` there is `T*` such that for `T > T*` the
`T`-period repeated game has a Nash equilibrium in which each player's payoff is within `ε` of
`uᵢ(a*)`. (A special case of `claim_8_10_e`: the end phase plays `â(1), …, â(n)` in turn.) -/
theorem exercise_157_1 [Finite ι] [DecidableEq ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) (hNE : ∀ i, ∃ a, IsStageNash u a ∧ minimaxValue u i < u i a)
    {astar : Profile A} (hstar : IsStrictlyEnforceableOutcome u astar) {ε : ℝ} (hε : 0 < ε) :
    ∃ Tstar : ℕ, ∀ T, Tstar < T → ∃ s : RProfile A, IsFinNE T u s ∧
      ∀ i, |finPayoff T u s i - u i astar| < ε := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : ∀ i, Fintype (A i) := fun i => Fintype.ofFinite (A i)
  exact claim_8_10_e u hNE (def_8_3_v u ⟨astar, rfl⟩) hstar hε

/-! ## Subgame perfect equilibrium: Proposition 157.2 -/

/-- MWG12's stage Nash equilibrium (used throughout this module) is project 01's Nash
equilibrium of the strategic game `⟨N, (Aᵢ), (uᵢ)⟩`. -/
theorem isStageNash_iff [DecidableEq ι] (u : ι → Profile A → ℝ) (a : Profile A) :
    IsStageNash u a ↔ (StrategicGame.ofPayoff ⟨u⟩).IsNashEquilibrium a := by
  rw [StrategicGame.isNashEquilibrium_iff_update]
  rfl

/-- If the players play `a` after every history of length `< T`, the total payoff of player
`i` in the `k` periods after a history `h` with `|h| + k ≤ T` is `k uᵢ(a)`. -/
theorem finVal_of_play_eq {T : ℕ} {u : ι → Profile A → ℝ} {s : RProfile A} {a : Profile A}
    (hs : ∀ h : RHist A, h.length < T → play s h = a) (i : ι) :
    ∀ k (h : RHist A), h.length + k ≤ T → finVal u s h i k = k * u i a := by
  intro k
  induction k with
  | zero => intro h _; simp [finVal_zero]
  | succ k ih =>
    intro h hk
    rw [finVal_succ, hs h (by omega), ih _ (by simp; omega)]
    push_cast
    ring

/-- Playing a Nash equilibrium `a` of `G` after every history of length `< T` is a subgame
perfect equilibrium of the `T`-period repeated game. -/
theorem isFinSPE_of_play_eq [DecidableEq ι] {T : ℕ} {u : ι → Profile A → ℝ} {s : RProfile A}
    {a : Profile A} (ha : IsStageNash u a) (hs : ∀ h : RHist A, h.length < T → play s h = a) :
    IsFinSPE T u s := by
  rw [isFinSPE_iff_oneShot]
  intro h hh i b
  rw [hs h hh, finVal_of_play_eq hs i _ _ (by simp; omega),
    finVal_of_play_eq hs i _ _ (by omega), show T - h.length = T - h.length - 1 + 1 by omega]
  push_cast
  have := ha i b
  linarith

/-- The history-independent profile "play `a` after every history". -/
def constProfile (a : Profile A) : RProfile A := fun i _ => a i

/-- If `a` is a Nash equilibrium of `G`, playing `a` after every history is a subgame perfect
equilibrium of every `T`-period repeated game. -/
theorem isFinSPE_constProfile [DecidableEq ι] {u : ι → Profile A → ℝ} {a : Profile A}
    (ha : IsStageNash u a) (T : ℕ) : IsFinSPE T u (constProfile a) :=
  isFinSPE_of_play_eq ha fun _ _ => rfl

/-- **Proposition 157.2** (O&R, pp. 157-158). If the strategic game `G` has a unique Nash
equilibrium payoff profile (here: any two Nash equilibria of `G` give the same payoff profile;
no finiteness is needed), then for any `T` the action profile chosen after any (nonterminal)
history in any subgame perfect equilibrium of the `T`-period repeated game of `G` is a Nash
equilibrium of `G`. (Backward induction: the continuation payoffs after histories of each
length are history-independent, `proposition_157_2_value`.) -/
theorem proposition_157_2 [DecidableEq ι] {u : ι → Profile A → ℝ}
    (hG : ∀ a b, IsStageNash u a → IsStageNash u b → payoffVec u a = payoffVec u b)
    {T : ℕ} {s : RProfile A} (hs : IsFinSPE T u s) :
    ∀ h : RHist A, h.length < T → IsStageNash u (play s h) := by
  rw [isFinSPE_iff_oneShot] at hs
  have key : ∀ k (h h' : RHist A), h.length + k = T → h'.length + k = T →
      (∀ i, finVal u s h i k = finVal u s h' i k) ∧ (0 < k → IsStageNash u (play s h)) := by
    intro k
    induction k with
    | zero =>
      intro h h' _ _
      exact ⟨fun i => by simp [finVal_zero], fun h => absurd h (lt_irrefl 0)⟩
    | succ k ih =>
      have hNE : ∀ h : RHist A, h.length + (k + 1) = T → IsStageNash u (play s h) := by
        intro h hk i b
        have h1 := hs h (by omega) i b
        rw [show T - h.length - 1 = k by omega, show T - h.length = k + 1 by omega,
          finVal_succ, (ih (h ++ [Function.update (play s h) i b]) (h ++ [play s h])
            (by simp; omega) (by simp; omega)).1 i] at h1
        linarith
      intro h h' hk hk'
      refine ⟨fun i => ?_, fun _ => hNE h hk⟩
      rw [finVal_succ, finVal_succ, (ih (h ++ [play s h]) (h' ++ [play s h']) (by simp; omega)
        (by simp; omega)).1 i]
      have := congrFun (hG _ _ (hNE h hk) (hNE h' hk')) i
      simp only [payoffVec] at this
      rw [this]
  intro h hh
  exact (key (T - h.length) h h (by omega) (by omega)).2 (by omega)

/-- **Proposition 157.2, payoffs.** Under the hypothesis of Proposition 157.2, if `w` is the
Nash equilibrium payoff profile of `G`, every subgame perfect equilibrium gives each player `i`
the total `(T − |h|) wᵢ` after every history `h` with `|h| ≤ T`. -/
theorem proposition_157_2_value [DecidableEq ι] {u : ι → Profile A → ℝ} {w : ι → ℝ}
    (hG : ∀ a, IsStageNash u a → payoffVec u a = w) {T : ℕ} {s : RProfile A}
    (hs : IsFinSPE T u s) (i : ι) :
    ∀ k (h : RHist A), h.length + k = T → finVal u s h i k = k * w i := by
  have hNE := proposition_157_2 (fun a b ha hb => (hG a ha).trans (hG b hb).symm) hs
  intro k
  induction k with
  | zero => intro h _; simp [finVal_zero]
  | succ k ih =>
    intro h hk
    rw [finVal_succ, ih _ (by simp; omega)]
    have := congrFun (hG _ (hNE h (by omega))) i
    simp only [payoffVec] at this
    rw [this]
    push_cast
    ring

/-- **Proposition 157.2, unique Nash equilibrium** (O&R, p. 157; the case of MWG Proposition
9.B.4 with a unique pure equilibrium, cf. `MWG.DynamicGames.proposition_9_B_4`). If `a` is the
unique Nash equilibrium of `G`, then playing `a` after every history is a subgame perfect
equilibrium of the `T`-period repeated game, and every subgame perfect equilibrium plays `a`
after every nonterminal history; in particular its outcome is `a` in every period. -/
theorem proposition_157_2_unique [DecidableEq ι] {u : ι → Profile A → ℝ} {a : Profile A}
    (ha : IsStageNash u a) (huniq : ∀ b, IsStageNash u b → b = a) (T : ℕ) :
    IsFinSPE T u (constProfile a) ∧ ∀ s, IsFinSPE T u s →
      (∀ h : RHist A, h.length < T → play s h = a) ∧ ∀ t < T, outcome s t = a := by
  refine ⟨isFinSPE_constProfile ha T, fun s hs => ?_⟩
  have hNE := proposition_157_2 (fun b c hb hc => by rw [huniq b hb, huniq c hc]) hs
  have hplay : ∀ h : RHist A, h.length < T → play s h = a := fun h hh => huniq _ (hNE h hh)
  refine ⟨hplay, fun t ht => hplay _ ?_⟩
  rw [length_histFrom]
  simpa using ht

/-! ## The finitely repeated Prisoner's Dilemma (claims 8_2_a, 8_2_c) -/

/-- The Prisoner's Dilemma has the unique (pure) Nash equilibrium `(D, D)` (in MWG12's form). -/
theorem pd_isStageNash_iff (a : Profile (fun _ : Fin 2 => Fin 2)) :
    IsStageNash pdU a ↔ a = prof2 1 1 := by
  constructor
  · intro ha
    obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, a = prof2 x y := ⟨a 0, a 1, eq_prof2 a⟩
    have h0 := ha 0 1
    have h1 := ha 1 1
    simp only [update_prof2_zero, update_prof2_one] at h0 h1
    revert h0 h1
    fin_cases x <;> fin_cases y <;>
      norm_num [pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁, prisonersDilemmaU₂]
  · rintro rfl i b
    fin_cases i <;> fin_cases b <;>
      simp [pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁, prisonersDilemmaU₂]

/-- **Claim** (O&R, §8.2, p. 134). "If the game is repeated a finite number of times then the
only Nash equilibrium outcome is that in which each player chooses `D` in every period" (via
Proposition 155.1: the unique Nash equilibrium payoff profile `(1, 1)` of the Prisoner's
Dilemma is its minmax profile, `claim_8_5_i`). -/
theorem claim_8_2_a (T : ℕ) (s : RProfile (fun _ : Fin 2 => Fin 2)) (hs : IsFinNE T pdU s) :
    ∀ t < T, outcome s t = prof2 1 1 := by
  have hG : ∀ a, IsStageNash pdU a → ∀ i, pdU i a = minimaxValue pdU i := by
    intro a ha i
    rw [(pd_isStageNash_iff a).1 ha, (claim_8_5_i i).1.1]
    fin_cases i <;> simp [pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁, prisonersDilemmaU₂]
  exact fun t ht => (pd_isStageNash_iff _).1 (proposition_155_1 pdU hG hs t ht)

/-- **Claim** (O&R, §8.2, p. 135). "The finitely repeated Prisoner's Dilemma has a unique
subgame perfect equilibrium": a profile is a subgame perfect equilibrium of the `T`-period
repeated Prisoner's Dilemma iff it chooses `(D, D)` after every nonterminal history
(Proposition 157.2). -/
theorem claim_8_2_c (T : ℕ) (s : RProfile (fun _ : Fin 2 => Fin 2)) :
    IsFinSPE T pdU s ↔
      ∀ h : RHist (fun _ : Fin 2 => Fin 2), h.length < T → play s h = prof2 1 1 := by
  have hNE : IsStageNash pdU (prof2 1 1) := (pd_isStageNash_iff _).2 rfl
  refine ⟨fun hs => ?_, isFinSPE_of_play_eq hNE⟩
  exact (((proposition_157_2_unique hNE fun b hb => (pd_isStageNash_iff b).1 hb) T).2 s hs).1

/-- **Claim** (O&R, §8.2, p. 135), MWG cross-check: MWG's `proposition_9_B_4_instance` (MWG's
Prisoner's Dilemma, behaviour strategies, Fin-indexed histories): in the `T`-fold repetition,
confessing after every history is the unique subgame perfect Nash equilibrium even among mixed
behaviour strategy profiles. -/
theorem claim_8_2_c_mwg (T : ℕ) :
    MWG.DynamicGames.IsRSPNE (S := fun _ => MWG.SimultaneousMoveGames.S2 2 2)
      (fun _ => MWG.SimultaneousMoveGames.bimatrix MWG.SimultaneousMoveGames.pdU₁
        MWG.SimultaneousMoveGames.pdU₂) T
      (fun i _ _ => MWG.SimultaneousMoveGames.pureProfile
        (MWG.SimultaneousMoveGames.pp (1 : Fin 2) (1 : Fin 2)) i) ∧
    ∀ F, MWG.DynamicGames.IsRSPNE (S := fun _ => MWG.SimultaneousMoveGames.S2 2 2)
      (fun _ => MWG.SimultaneousMoveGames.bimatrix MWG.SimultaneousMoveGames.pdU₁
        MWG.SimultaneousMoveGames.pdU₂) T F →
      ∀ n < T, ∀ h, MWG.DynamicGames.rstage F n h = MWG.SimultaneousMoveGames.pureProfile
        (MWG.SimultaneousMoveGames.pp (1 : Fin 2) (1 : Fin 2)) :=
  MWG.DynamicGames.proposition_9_B_4_instance T

/-! ## Figure 158.1: a modified Prisoner's Dilemma (claims 8_10_i, j, k) -/

/-- The actions of Figure 158.1: `0` = `C`, `1` = `D`, `2` = `E`. -/
abbrev Fig158A := fun _ : Fin 2 => Fin 3

/-- The payoffs of the game of Figure 158.1 with `(E, E) ↦ (e, e)` (the book's `e = ½`, and
`e = 0` in the remark of p. 159). -/
def fig158U (e : ℝ) : Fin 2 → Profile Fig158A → ℝ :=
  (payoffTable ![![3, 0, 0], ![4, 1, 0], ![0, 0, e]] ![![3, 4, 0], ![0, 1, 0], ![0, 0, e]]).payoff

/-- **Figure 158.1** (O&R, p. 158). The modified Prisoner's Dilemma: `C` and `D` as in the
Prisoner's Dilemma, every outcome with exactly one `E` gives `(0, 0)` and `(E, E)` gives `(½, ½)`.
Its Nash equilibria are `(D, D)` and `(E, E)` (for `e > 0`). -/
theorem figure_158_1 :
    (∀ x y : Fin 2, fig158U (1 / 2) 0 (prof2 (x.castSucc) (y.castSucc)) =
      pdU 0 (prof2 x y) ∧ fig158U (1 / 2) 1 (prof2 (x.castSucc) (y.castSucc)) =
        pdU 1 (prof2 x y)) ∧
    (∀ i (x : Fin 3), x ≠ 2 → fig158U (1 / 2) i (prof2 x 2) = 0 ∧
      fig158U (1 / 2) i (prof2 2 x) = 0) ∧
    (∀ i, fig158U (1 / 2) i (prof2 2 2) = 1 / 2) ∧
    ∀ a, IsStageNash (fig158U (1 / 2)) a ↔ a = prof2 1 1 ∨ a = prof2 2 2 := by
  refine ⟨fun x y => ?_, fun i x hx => ?_, fun i => ?_, fun a => ⟨fun ha => ?_, ?_⟩⟩
  · fin_cases x <;> fin_cases y <;>
      simp [fig158U, pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁, prisonersDilemmaU₂,
        payoffTable]
  · fin_cases i <;> fin_cases x <;> simp_all [fig158U, payoffTable]
  · fin_cases i <;> simp [fig158U, payoffTable]
  · obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 3, a = prof2 x y := ⟨a 0, a 1, eq_prof2 a⟩
    have h01 := ha 0 1
    have h02 := ha 0 2
    have h11 := ha 1 1
    have h12 := ha 1 2
    simp only [update_prof2_zero, update_prof2_one] at h01 h02 h11 h12
    revert h01 h02 h11 h12
    fin_cases x <;> fin_cases y <;> norm_num [fig158U, payoffTable, prof2_inj]
  · rintro (rfl | rfl) i b <;> fin_cases i <;> fin_cases b <;>
      simp [fig158U, payoffTable]

/-- The transition of the (completed) strategy of p. 158, as a machine whose state is the pair
(period, "some player chose `D` in one of the first `T − 3` periods"). -/
def fig158Trans (T : ℕ) (q : ℕ × Bool) (x : Profile Fig158A) : ℕ × Bool :=
  (q.1 + 1, q.2 || decide (q.1 < T - 3 ∧ (x 0 = 1 ∨ x 1 = 1)))

/-- The output: `E` once some player chose `D` in one of the first `T − 3` periods, otherwise
`C` through period `T − 3` and `D` in the last three periods. -/
def fig158Out (T : ℕ) (q : ℕ × Bool) : Fin 3 := if q.2 then 2 else if q.1 < T - 3 then 0 else 1

/-- The machine of either player for the strategy of p. 158 (completed as in the corrections:
after a history with `E` but no `D` in the first `T − 3` periods the players continue as if
nothing happened). -/
def fig158Machine (T : ℕ) (i : Fin 2) : RMachine Fig158A i (ℕ × Bool) where
  init := (0, false)
  out := fig158Out T
  trans := fig158Trans T

/-- The strategy profile of p. 158 (both players use `fig158Machine`). -/
def fig158Profile (T : ℕ) : RProfile Fig158A := execProfile (fig158Machine T)

theorem fig158_foldl_fst (T : ℕ) (h : RHist Fig158A) (q : ℕ × Bool) :
    (h.foldl (fig158Trans T) q).1 = q.1 + h.length := by
  induction h generalizing q with
  | nil => simp
  | cons a h ih => rw [List.foldl_cons, ih]; simp [fig158Trans]; omega

theorem fig158_state_fst (T : ℕ) (i : Fin 2) (h : RHist Fig158A) :
    ((fig158Machine T i).state h).1 = h.length := by
  have := fig158_foldl_fst T h (0, false)
  change (h.foldl (fig158Trans T) (0, false)).1 = h.length
  simpa using this

theorem fig158_state_snd (T : ℕ) (i j : Fin 2) (h : RHist Fig158A) :
    ((fig158Machine T i).state h).2 = ((fig158Machine T j).state h).2 := rfl

theorem play_fig158Profile (T : ℕ) (h : RHist Fig158A) :
    play (fig158Profile T) h = prof2 (fig158Out T ((fig158Machine T 0).state h))
      (fig158Out T ((fig158Machine T 0).state h)) := by
  funext j
  fin_cases j <;> rfl

/-- The total payoff in the remaining `k` periods without punishment: `3` per period through
`T − 3` and `1` in each of the last three. -/
noncomputable def fig158V (k : ℕ) : ℝ := if 3 < k then 3 * k - 6 else k

/-- The value of the strategy profile of p. 158 from any history: `k e` once punishment has
started, `fig158V k` otherwise. -/
theorem fig158_value (e : ℝ) (T : ℕ) (i : Fin 2) :
    ∀ k (h : RHist Fig158A), h.length + k = T →
      finVal (fig158U e) (fig158Profile T) h i k =
        if ((fig158Machine T 0).state h).2 then k * e else fig158V k := by
  intro k
  induction k with
  | zero => intro h _; simp [finVal_zero, fig158V]
  | succ k ih =>
    intro h hk
    have hst := fig158_state_fst T 0 h
    rw [finVal_succ, ih _ (by simp; omega), Machine.state_append_singleton,
      play_fig158Profile]
    set q := (fig158Machine T 0).state h with hq
    obtain ⟨t, b⟩ := q
    simp only at hst
    subst hst
    cases b with
    | true =>
      simp only [fig158Machine, fig158Trans, fig158Out, Bool.true_or, ↓reduceIte]
      fin_cases i <;> simp [fig158U, payoffTable] <;> ring
    | false =>
      by_cases ht : h.length < T - 3
      · simp only [fig158Machine, fig158Trans, fig158Out, Bool.false_or, Bool.false_eq_true,
          ↓reduceIte, ht]
        have hk3 : 3 < k + 1 := by omega
        rcases (show 3 < k ∨ k = 3 by omega) with h3 | rfl
        · fin_cases i <;> simp [fig158U, payoffTable, fig158V, hk3, h3] <;> ring
        · fin_cases i <;> simp [fig158U, payoffTable, fig158V] <;> norm_num
      · simp only [fig158Machine, fig158Trans, fig158Out, Bool.false_or, Bool.false_eq_true,
          ↓reduceIte, ht]
        have hk3 : ¬ 3 < k + 1 := by omega
        have hk3' : ¬ 3 < k := by omega
        fin_cases i <;> simp [fig158U, payoffTable, fig158V, hk3, hk3'] <;> ring

/-- The (completed) strategy profile of p. 158 is a subgame perfect equilibrium of every
`T`-period repeated game of the game of Figure 158.1 with `(E, E) ↦ (e, e)`, `0 ≤ e ≤ ½`. -/
theorem fig158Profile_isFinSPE {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1 / 2) (T : ℕ) :
    IsFinSPE T (fig158U e) (fig158Profile T) := by
  rw [isFinSPE_iff_oneShot]
  intro h hh i a
  obtain ⟨k, hk⟩ : ∃ k, T - h.length = k + 1 := ⟨T - h.length - 1, by omega⟩
  rw [hk, show k + 1 - 1 = k by omega, fig158_value e T i (k + 1) h (by omega),
    fig158_value e T i k _ (by simp; omega), Machine.state_append_singleton,
    play_fig158Profile]
  have hst := fig158_state_fst T 0 h
  generalize (fig158Machine T 0).state h = q at hst ⊢
  obtain ⟨t, b⟩ := q
  simp only at hst
  subst hst
  have hke : (k : ℝ) * e ≤ k * (1 / 2) := mul_le_mul_of_nonneg_left he1 (Nat.cast_nonneg k)
  have hke0 : 0 ≤ (k : ℝ) * e := mul_nonneg (Nat.cast_nonneg k) he0
  cases b with
  | true =>
    simp only [fig158Machine, fig158Trans, fig158Out, Bool.true_or, ↓reduceIte]
    fin_cases i <;> fin_cases a <;> simp [fig158U, payoffTable] <;> nlinarith
  | false =>
    by_cases ht : h.length < T - 3
    · have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
      have hk3' : 3 < k + 1 := by omega
      simp only [fig158Machine, fig158Trans, fig158Out, Bool.false_or, Bool.false_eq_true,
        ↓reduceIte, ht]
      rcases (show 3 < k ∨ k = 3 by omega) with h3 | rfl
      · fin_cases i <;> fin_cases a <;> simp [fig158U, payoffTable, fig158V, hk3', h3] <;>
          nlinarith
      · fin_cases i <;> fin_cases a <;> simp [fig158U, payoffTable, fig158V] <;> nlinarith
    · have hk3 : ¬ 3 < k + 1 := by omega
      have hk3' : ¬ 3 < k := by omega
      simp only [fig158Machine, fig158Trans, fig158Out, Bool.false_or, Bool.false_eq_true,
        ↓reduceIte, ht]
      fin_cases i <;> fin_cases a <;> simp [fig158U, payoffTable, fig158V, hk3, hk3'] <;>
        nlinarith

/-- On the equilibrium path of the strategy profile of p. 158 nobody is ever punished. -/
theorem fig158_state_histFrom (T t : ℕ) :
    (fig158Machine T 0).state (histFrom (fig158Profile T) [] t) = (t, false) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [histFrom_succ', Machine.state_append_singleton, pathFrom, play_fig158Profile, ih]
    by_cases ht : t < T - 3 <;>
      simp [fig158Machine, fig158Trans, fig158Out, ht]

/-- The outcome of the strategy profile of p. 158: `(C, C)` through period `T − 3`, then
`(D, D)`. -/
theorem outcome_fig158Profile (T t : ℕ) :
    outcome (fig158Profile T) t = if t < T - 3 then prof2 0 0 else prof2 1 1 := by
  change play _ (histFrom _ [] t) = _
  rw [play_fig158Profile, fig158_state_histFrom]
  by_cases ht : t < T - 3 <;> simp [fig158Out, ht]

/-- **Claim** (O&R, §8.10.3, p. 158). In the `T`-period repeated game of the game of Figure
158.1 the strategy profile of p. 158 (completed as in the corrections) is a subgame perfect
equilibrium whose outcome is `(C, C)` in every period but the last three, in which it is
`(D, D)`; for `T ≥ 3` each player's average payoff is `(3(T − 3) + 3)/T`, which tends to `3`. -/
theorem claim_8_10_i :
    (∀ T, IsFinSPE T (fig158U (1 / 2)) (fig158Profile T)) ∧
    (∀ T t, outcome (fig158Profile T) t = if t < T - 3 then prof2 0 0 else prof2 1 1) ∧
    (∀ T i, 3 ≤ T → finPayoff T (fig158U (1 / 2)) (fig158Profile T) i =
      (3 * ((T : ℝ) - 3) + 3) / T) ∧
    ∀ i, Filter.Tendsto (fun T => finPayoff T (fig158U (1 / 2)) (fig158Profile T) i)
      Filter.atTop (nhds 3) := by
  have hpay : ∀ T i, 3 ≤ T → finPayoff T (fig158U (1 / 2)) (fig158Profile T) i =
      (3 * ((T : ℝ) - 3) + 3) / T := by
    intro T i hT
    unfold finPayoff
    rw [fig158_value _ T i T [] (by simp)]
    change (if (false = true) then _ else fig158V T) / T = _
    simp only [Bool.false_eq_true, ↓reduceIte, fig158V]
    rcases (show 3 < T ∨ T = 3 by omega) with h3 | rfl
    · simp only [h3, ↓reduceIte]
      ring
    · norm_num
  refine ⟨fun T => fig158Profile_isFinSPE (by norm_num) le_rfl T, outcome_fig158Profile,
    hpay, fun i => ?_⟩
  have hlim : Filter.Tendsto (fun T : ℕ => (3 : ℝ) - 6 / T) Filter.atTop (nhds (3 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat 6)
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with T hT
  rw [hpay T i hT]
  have : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  field_simp
  ring

/-- **Claim** (O&R, §8.10.3, p. 158). A player who deviates to `D` in a period up to `T − 3`
after a history in which the outcome was `(C, C)` in every previous period gains one unit of
payoff in that period, but then loses at least `1.5` units: with `k ≥ 3` periods left after the
deviation, the equilibrium gives `fig158V k` and the punishment `(E, E)` gives `k/2`
(`fig158_value`); the threat is credible since `(E, E)` is a Nash equilibrium of `G`. -/
theorem claim_8_10_j :
    (∀ i, fig158U (1 / 2) i (Function.update (prof2 0 0) i 1) - fig158U (1 / 2) i (prof2 0 0) =
      1) ∧
    (∀ k : ℕ, 3 ≤ k → 3 / 2 ≤ fig158V k - k * (1 / 2)) ∧
    IsStageNash (fig158U (1 / 2)) (prof2 2 2) := by
  refine ⟨fun i => ?_, fun k hk => ?_, ((figure_158_1.2.2.2 _).2 (Or.inr rfl))⟩
  · fin_cases i <;> simp [fig158U, payoffTable] <;> norm_num
  · have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
    unfold fig158V
    split_ifs <;> linarith

/-- **Claim** (O&R, §8.10.3, pp. 158-159). The same strategy profile is a subgame perfect
equilibrium also if the payoff profile `(½, ½)` is replaced by `(0, 0)`, in which case the
constituent game differs from the Prisoner's Dilemma only in that each player has an
additional weakly dominated action `E` (weakly dominated by `C`). -/
theorem claim_8_10_k :
    (∀ T, IsFinSPE T (fig158U 0) (fig158Profile T)) ∧
    (∀ x y : Fin 2, fig158U 0 0 (prof2 (x.castSucc) (y.castSucc)) = pdU 0 (prof2 x y) ∧
      fig158U 0 1 (prof2 (x.castSucc) (y.castSucc)) = pdU 1 (prof2 x y)) ∧
    (∀ y, fig158U 0 0 (prof2 2 y) ≤ fig158U 0 0 (prof2 0 y)) ∧
      fig158U 0 0 (prof2 2 0) < fig158U 0 0 (prof2 0 0) ∧
    (∀ x, fig158U 0 1 (prof2 x 2) ≤ fig158U 0 1 (prof2 x 0)) ∧
      fig158U 0 1 (prof2 0 2) < fig158U 0 1 (prof2 0 0) := by
  refine ⟨fun T => fig158Profile_isFinSPE le_rfl (by norm_num) T, fun x y => ?_, fun y => ?_,
    ?_, fun x => ?_, ?_⟩
  · fin_cases x <;> fin_cases y <;>
      simp [fig158U, pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁, prisonersDilemmaU₂,
        payoffTable]
  · fin_cases y <;> simp [fig158U, payoffTable]
  · simp [fig158U, payoffTable]
  · fin_cases x <;> simp [fig158U, payoffTable]
  · simp [fig158U, payoffTable]

/-! ## Definition (§8.10.1): the T-period game as project 05's extensive game -/

/-- The game form of the `T`-period repeated game (O&R, §8.10.1, p. 155): Def 137.1 with `∞`
replaced by `T`; the histories are the sequences of at most `T` outcomes, all players move after
every nonterminal history, and player `i`'s component of an outcome `a` is `aᵢ`. -/
abbrev finForm (ι : Type*) (A : ι → Type*) (T : ℕ) : SimultaneousGameForm ι (Profile A) A where
  form :=
    { H := {h | h.length ≤ T}
      nil_mem := by simp
      mem_of_append_mem := fun h k hk => by
        simp only [Set.mem_ofPred_eq, List.length_append] at hk ⊢
        omega
      player := fun _ => () }
  players _ := Set.univ
  comp i a := a i
  comp_inj _ _ _ _ _ hc := funext fun i => hc i (Set.mem_univ i)
  comp_prod h hh x _ := ⟨fun i => x i (Set.mem_univ i), by
    obtain ⟨-, a, ha⟩ := hh
    simpa using ha, fun _ _ => rfl⟩

theorem finForm_isNonterminal_iff [∀ i, Nonempty (A i)] (T : ℕ) (h : RHist A) :
    (finForm ι A T).form.IsNonterminal h ↔ h.length < T := by
  constructor
  · rintro ⟨-, a, ha⟩
    simp only [Set.mem_ofPred_eq, List.length_append, List.length_singleton] at ha
    omega
  · intro hh
    refine ⟨Set.mem_ofPred.2 hh.le, Classical.arbitrary _, ?_⟩
    simp only [Set.mem_ofPred_eq, List.length_append, List.length_singleton]
    omega

/-- The `T`-period game has a finite horizon (project 05's `HasFiniteHorizon`). -/
theorem finForm_hasFiniteHorizon (T : ℕ) : (finForm ι A T).form.HasFiniteHorizon :=
  ⟨T, fun _ hh => hh⟩

theorem finForm_isFiniteTerminal (T : ℕ) {h : RHist A} (hh : h.length = T) :
    (finForm ι A T).form.IsFiniteTerminal h :=
  ⟨Set.mem_ofPred.2 hh.le, fun a ha => by
    simp only [Set.mem_ofPred_eq, List.length_append, List.length_singleton] at ha
    omega⟩

theorem finForm_mem_actionSetOf [∀ i, Nonempty (A i)] (T : ℕ) (i : ι) {h : RHist A}
    (hh : h.length < T) (x : A i) : x ∈ (finForm ι A T).actionSetOf i h := by
  classical
  refine ⟨Function.update (Classical.arbitrary (Profile A)) i x, ?_, by simp⟩
  simp only [Set.mem_ofPred_eq, List.length_append, List.length_singleton]
  omega

/-- A profile of `RStrategy`s as a profile of strategies of `finForm T` (only histories of length
`< T` are used). -/
def ofF [∀ i, Nonempty (A i)] (T : ℕ) (s : RProfile A) : Profile (finForm ι A T).Strategy :=
  fun i g => ⟨s i g.1, finForm_mem_actionSetOf T i ((finForm_isNonterminal_iff T g.1).1 g.2.1) _⟩

/-- A profile of strategies of `finForm T` as a profile of `RStrategy`s (arbitrary after
histories of length `≥ T`). -/
noncomputable def toF [∀ i, Nonempty (A i)] (T : ℕ) (σ : Profile (finForm ι A T).Strategy) :
    RProfile A :=
  fun i h => if hh : h.length < T then
    (σ i ⟨h, (finForm_isNonterminal_iff T h).2 hh, Set.mem_univ i⟩).1 else Classical.arbitrary _

theorem ofF_toF [∀ i, Nonempty (A i)] (T : ℕ) (σ : Profile (finForm ι A T).Strategy) :
    ofF T (toF T σ) = σ := by
  funext i g
  apply Subtype.ext
  have hg := (finForm_isNonterminal_iff T g.1).1 g.2.1
  simp [ofF, toF, hg]

/-- The action vector played after a nonterminal history is `play s h`. -/
theorem jointAct_ofF [∀ i, Nonempty (A i)] (T : ℕ) (s : RProfile A) (h : RHist A)
    (hh : (finForm ι A T).form.IsNonterminal h) :
    (finForm ι A T).jointAct (ofF T s) h hh = play s h :=
  ((finForm ι A T).eq_jointAct (ofF T s) hh (b := play s h)
    (by simpa using (finForm_isNonterminal_iff T h).1 hh) (fun _ _ => rfl)).symm

/-- The terminal history reached from `h` (`|h| ≤ T`) is `h` followed by the next `T − |h|`
outcomes of the path of `s` from `h`. -/
theorem outcomeFrom_ofF [∀ i, Nonempty (A i)] (T : ℕ) (s : RProfile A) (h : RHist A)
    (hh : h.length ≤ T) :
    ((finForm ι A T).outcomeFrom (ofF T s) h hh).1 = Sum.inl (histFrom s h (T - h.length)) := by
  obtain ⟨k, hk⟩ : ∃ k, k = T - h.length := ⟨_, rfl⟩
  induction k generalizing h with
  | zero =>
    have hT : h.length = T := by omega
    rw [← hk, (finForm ι A T).outcomeFrom_of_isFiniteTerminal (ofF T s)
      (finForm_isFiniteTerminal T hT)]
    rfl
  | succ k ih =>
    have hn : (finForm ι A T).form.IsNonterminal h := (finForm_isNonterminal_iff T h).2 (by omega)
    have hmem : h ++ [play s h] ∈ (finForm ι A T).form.H := by
      simp only [Set.mem_ofPred_eq, List.length_append, List.length_singleton]
      omega
    rw [(finForm ι A T).outcomeFrom_eq_append' (ofF T s) hn hmem (jointAct_ofF T s h hn),
      ih (h ++ [play s h]) hmem (by simp; omega), ← hk, histFrom_succ]
    congr 2
    simp
    omega

/-- The sum of payoffs along `histFrom s h k`: the sum along `h` plus the payoff of the next `k`
periods. -/
theorem sum_map_histFrom (u : ι → Profile A → ℝ) (s : RProfile A) (h : RHist A) (i : ι) (k : ℕ) :
    ((histFrom s h k).map (u i)).sum = (h.map (u i)).sum + finVal u s h i k := by
  induction k with
  | zero => simp [finVal_zero, histFrom_zero]
  | succ k ih =>
    rw [histFrom_succ', List.map_append, List.sum_append, ih, finVal, finVal,
      Finset.sum_range_succ]
    simp
    ring

/-- The payoff `∑ₜ uᵢ(aᵗ)/T` of a terminal history of the `T`-period game. -/
noncomputable def finTermPayoff (T : ℕ) (u : ι → Profile A → ℝ) (i : ι)
    (z : (finForm ι A T).form.Terminal) : ℝ :=
  Sum.elim (fun l => (l.map (u i)).sum / T) (fun _ => 0) z.1

/-- The `T`-period repeated game of `⟨N, (Aᵢ), (uᵢ)⟩` as project 05's extensive game with
perfect information and simultaneous moves, preferences represented by `∑ₜ uᵢ(aᵗ)/T`. -/
noncomputable abbrev finGame (T : ℕ) (u : ι → Profile A → ℝ) :
    SimultaneousGame ι (Profile A) A where
  form := finForm ι A T
  pref i := Kreps.ChoicePreferenceUtility.UtilityPref (finTermPayoff T u i)
  isPreference i := isPreference_of_represents (u := finTermPayoff T u i) fun _ _ => Iff.rfl

theorem finTermPayoff_outcomeFrom [∀ i, Nonempty (A i)] (T : ℕ) (u : ι → Profile A → ℝ)
    (s : RProfile A) (h : RHist A) (hh : h.length ≤ T) (i : ι) :
    finTermPayoff T u i ((finGame T u).form.outcomeFrom (ofF T s) h hh) =
      ((h.map (u i)).sum + finVal u s h i (T - h.length)) / T := by
  unfold finTermPayoff
  rw [show ((finGame T u).form.outcomeFrom (ofF T s) h hh).1 = _ from outcomeFrom_ofF T s h hh]
  simp only [Sum.elim_inl]
  rw [sum_map_histFrom]

theorem eq_ofF_update [DecidableEq ι] [∀ i, Nonempty (A i)] (T : ℕ) (s : RProfile A) (i : ι)
    (t : Profile (finForm ι A T).Strategy) (ht : others t i = others (ofF T s) i) :
    t = ofF T (Function.update s i (toF T t i)) := by
  funext j g
  apply Subtype.ext
  by_cases hj : j = i
  · subst hj
    have hg := (finForm_isNonterminal_iff T g.1).1 g.2.1
    simp [ofF, toF, hg]
  · rw [show (ofF T (Function.update s i (toF T t i)) j g).1 = s j g.1 by
      simp [ofF, Function.update_of_ne hj]]
    exact congrArg Subtype.val (congrFun (congrFun ht ⟨j, hj⟩) g)

theorem others_ofF_update [DecidableEq ι] [∀ i, Nonempty (A i)] (T : ℕ) (s : RProfile A)
    (i : ι) (τ : RStrategy A i) :
    others (ofF T (Function.update s i τ)) i = others (ofF T s) i := by
  funext j g
  simp [others, ofF, Function.update_of_ne j.2]

/-- Our Nash equilibrium of the `T`-period game is project 05's Nash equilibrium of `finGame`. -/
theorem isFinNE_iff_isNashEquilibrium [DecidableEq ι] [∀ i, Nonempty (A i)] (T : ℕ)
    (u : ι → Profile A → ℝ) (s : RProfile A) :
    IsFinNE T u s ↔ (finGame T u).IsNashEquilibrium (ofF T s) := by
  have key : ∀ (X : RProfile A) i, finTermPayoff T u i ((finGame T u).form.outcome (ofF T X)) =
      finPayoff T u X i := by
    intro X i
    have := finTermPayoff_outcomeFrom T u X [] (Nat.zero_le T) i
    simp only [List.map_nil, List.sum_nil, zero_add, List.length_nil, Nat.sub_zero] at this
    exact this
  constructor
  · intro hs i t ht
    rw [eq_ofF_update T s i t ht]
    change finTermPayoff T u i _ ≤ finTermPayoff T u i _
    rw [key, key]
    exact hs i _
  · intro hs i τ
    have := hs i (ofF T (Function.update s i τ)) (others_ofF_update T s i τ)
    change finTermPayoff T u i _ ≤ finTermPayoff T u i _ at this
    rwa [key, key] at this

/-- Our subgame perfect equilibrium of the `T`-period game is project 05's subgame perfect
equilibrium (Def 97.2 with simultaneous moves) of `finGame`. -/
theorem isFinSPE_iff_isSubgamePerfect [DecidableEq ι] [∀ i, Nonempty (A i)] (T : ℕ)
    (u : ι → Profile A → ℝ) (s : RProfile A) :
    IsFinSPE T u s ↔ (finGame T u).IsSubgamePerfect (ofF T s) := by
  have hdiv : ∀ (c a b : ℝ) (h : RHist A), h.length < T →
      ((c + a) / T ≤ (c + b) / T ↔ a ≤ b) := by
    intro c a b h hh
    have : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
    rw [div_le_div_iff_of_pos_right this]
    constructor <;> intro h <;> linarith
  constructor
  · intro hs h hh i _ t ht
    have hlt := (finForm_isNonterminal_iff T h).1 hh
    rw [eq_ofF_update T s i t ht]
    change finTermPayoff T u i _ ≤ finTermPayoff T u i _
    rw [finTermPayoff_outcomeFrom, finTermPayoff_outcomeFrom, hdiv _ _ _ h hlt]
    exact hs h hlt i _
  · intro hs h hh i τ
    have hn := (finForm_isNonterminal_iff T h).2 hh
    have := hs h hn i (Set.mem_univ i) (ofF T (Function.update s i τ)) (others_ofF_update T s i τ)
    change finTermPayoff T u i _ ≤ finTermPayoff T u i _ at this
    rwa [finTermPayoff_outcomeFrom, finTermPayoff_outcomeFrom, hdiv _ _ _ h hh] at this

/-- **Definition** (O&R, §8.10.1, p. 155). The `T`-period repeated game of `⟨N, (Aᵢ), (uᵢ)⟩`:
the extensive game with perfect information and simultaneous moves `finGame T u` whose
histories are the sequences of at most `T` outcomes (Def 137.1 with `∞` replaced by `T`), in
which all players move after every nonterminal history (those of length `< T`), the terminal
histories are those of length `T`, and preferences are represented by `∑_{t=1}^T uᵢ(aᵗ)/T`. It
has a finite horizon, so project 05's one deviation property (`exercise_103_3_1`) applies; our
`IsFinNE`/`IsFinSPE` are its Nash and subgame perfect equilibria. -/
theorem def_8_10_a [DecidableEq ι] [∀ i, Nonempty (A i)] (T : ℕ) (u : ι → Profile A → ℝ) :
    (finGame T u).form.form.H = {h | h.length ≤ T} ∧
    (∀ h, (finGame T u).form.form.IsNonterminal h ↔ h.length < T) ∧
    (∀ h, h.length = T → (finGame T u).form.form.IsFiniteTerminal h) ∧
    (∀ h, (finGame T u).form.players h = Set.univ) ∧
    (∀ i (l : RHist A) (hl : (finGame T u).form.form.IsTerminal (Sum.inl l)),
      finTermPayoff T u i ⟨Sum.inl l, hl⟩ = (l.map (u i)).sum / T) ∧
    (finGame T u).form.form.HasFiniteHorizon ∧
    (∀ σ, (finGame T u).IsSubgamePerfect σ ↔ (finGame T u).NoProfitableOneDeviation σ) ∧
    (∀ s, IsFinNE T u s ↔ (finGame T u).IsNashEquilibrium (ofF T s)) ∧
    ∀ s, IsFinSPE T u s ↔ (finGame T u).IsSubgamePerfect (ofF T s) :=
  ⟨rfl, finForm_isNonterminal_iff T, fun _ => finForm_isFiniteTerminal T, fun _ => rfl,
    fun _ _ _ => rfl, finForm_hasFiniteHorizon T,
    (finGame T u).exercise_103_3_1 (finForm_hasFiniteHorizon T),
    isFinNE_iff_isNashEquilibrium T u, isFinSPE_iff_isSubgamePerfect T u⟩

end OR.RepeatedGames
