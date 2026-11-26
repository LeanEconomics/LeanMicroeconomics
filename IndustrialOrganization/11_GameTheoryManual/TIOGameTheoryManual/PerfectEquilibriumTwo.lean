/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOGameTheoryManual.PerfectEquilibrium
import MWGDynamicGames.Repeated
import MWGMarketPower.FolkTheorem

/-!
# Games of "almost perfect" information: repeated games

Tirole, §11.3.2 (pp. 431-432) and footnotes 10-13. A game of "almost perfect" information is
MWG's multi-stage game with observed actions (`OSHist`, `OSProfile`, `osValue`), and a perfect
equilibrium of the infinitely repeated game is MWG's `IsRepeatedSPNE` (every history starts a
subgame, footnote 11); finite repetition uses MWG's history model of Proposition 9.B.4
(`RHist`, `IsRSPNE`), with period-`t` payoffs discounted by `δ^t` (`scaleNF`).

* **Finite horizon**: a unique one-period equilibrium is repeated `T` times in the unique
  perfect equilibrium (`claim_11_3_p`, MWG Proposition 9.B.4); in the prisoner's dilemma both
  players fink at every date after every history (`claim_11_3_o`, `tpd_unique_mixed_nash`);
  any date-indexed sequence of one-period equilibria is perfect (`footnote_11_12`), but with
  several one-period equilibria there are others: in the twice-repeated prisoner's dilemma
  extended by a "punish" action (`tbkStage`, two pure equilibria, `footnote_11_12_stage`),
  cooperating at date 0, rewarded by the good equilibrium at date 1, is perfect for
  `δ ≥ 1/2` (`footnote_11_12_many`).
* **Infinite horizon** (Figure 11.5 payoffs, `tpdG`): always fink is perfect for every `δ`
  (`claim_11_3_q_a`); grim trigger is perfect iff `δ ≥ 1/5` (`tGrim_spe_iff`, via MWG's
  one-shot deviation principle), with Tirole's computations (`claim_11_3_q_b`); both coexist
  (`claim_11_3_r`), so infinite-horizon equilibria need not be limits of finite-horizon ones
  (`footnote_11_10`).
* **Folk theorem** (footnote 13): MWG's `folk_theorem` (`footnote_11_13`); in the prisoner's
  dilemma the individually rational payoff is `−2` (`footnote_11_13_minimax`), every strictly
  individually rational feasible payoff is sustained for `δ` near 1 (`footnote_11_13_pd`), and
  every perfect-equilibrium payoff is individually rational (`footnote_11_13_pd_ir`).

Departures: the folk-theorem sentence of footnote 13 cites Figure 11.4 (meant: 11.5) and omits
the individual-rationality restriction (`footnote_11_13_counterexample`); the `δ = 1` folk
theorem (Aumann-Shapley, Rubinstein) is a citation, not formalised; footnote 12's "only some of
many equilibria" (Benoit-Krishna) is shown by one instance, not in general.
-/

namespace TIO.GameTheoryManual

open MWG.SimultaneousMoveGames MWG.NoncooperativeGames MWG.DynamicGames MWG.MarketPower
  Function

/-! ### Discounted finite repetition (pp. 431-432) -/

/-- The normal form `N` with all payoffs multiplied by `c` (period-`t` payoffs discounted by
`c = δ^t`). -/
def scaleNF {I : Type*} {S : I → Type*} (c : ℝ) (N : NormalForm I S) : NormalForm I S :=
  ⟨fun i s => c * N.payoff i s⟩

/-- Scaling multiplies expected payoffs. -/
theorem mixedPayoff_scaleNF {I : Type*} [Fintype I] [DecidableEq I] {S : I → Type*}
    [∀ i, Fintype (S i)]
    (c : ℝ) (N : NormalForm I S) (σ : (i : I) → S i → ℝ) (i : I) :
    (scaleNF c N).mixedPayoff σ i = c * N.mixedPayoff σ i := by
  unfold NormalForm.mixedPayoff scaleNF
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-- Multiplying payoffs by `c > 0` does not change the mixed Nash equilibria. -/
theorem isMixedNash_scaleNF {I : Type*} [Fintype I] [DecidableEq I] {S : I → Type*}
    [∀ i, Fintype (S i)] {c : ℝ} (hc : 0 < c) (N : NormalForm I S) (σ : (i : I) → S i → ℝ) :
    IsMixedNash (scaleNF c N) σ ↔ IsMixedNash N σ := by
  simp only [IsMixedNash, mixedPayoff_scaleNF, mul_le_mul_iff_right₀ hc]

/-- **Claim** (Tirole, §11.3.2, p. 432), the general result (MWG, Proposition 9.B.4). If the
one-period game `N` has a unique (mixed) equilibrium `σ`, then in the `T`-period repeated game
with discount factor `δ > 0` (period-`t` payoffs `δ^t Π`) the perfect equilibrium is unique and
is the `T`-fold repetition of `σ`: playing `σ` after every history is perfect, every perfect
equilibrium plays `σ` after every history, and its payoff from date `n` on is
`∑_{n ≤ t < T} δ^t Π^i(σ)`. -/
theorem claim_11_3_p {I : Type*} [Fintype I] [DecidableEq I] {S : I → Type*}
    [∀ i, Fintype (S i)] (N : NormalForm I S) (σ : (i : I) → S i → ℝ)
    (hσ : IsMixedNash N σ ∧ ∀ τ, IsMixedNash N τ → τ = σ) {δ : ℝ} (hδ : 0 < δ) (T : ℕ) :
    IsRSPNE (S := fun _ => S) (fun t => scaleNF (δ ^ t) N) T (fun i _ _ => σ i) ∧
    ∀ F, IsRSPNE (S := fun _ => S) (fun t => scaleNF (δ ^ t) N) T F →
      (∀ n < T, ∀ h : RHist (fun _ => S) n, rstage F n h = σ) ∧
      ∀ n ≤ T, ∀ (h : RHist (fun _ => S) n) i,
        rval (fun t => scaleNF (δ ^ t) N) F i (T - n) n h =
          ∑ t ∈ Finset.Ico n T, δ ^ t * N.mixedPayoff σ i := by
  obtain ⟨hE, hU⟩ := proposition_9_B_4 (S := fun _ => S) (fun t => scaleNF (δ ^ t) N) T
    (fun _ => σ) fun t _ => ⟨(isMixedNash_scaleNF (pow_pos hδ t) N σ).2 hσ.1,
      fun τ hτ => hσ.2 τ ((isMixedNash_scaleNF (pow_pos hδ t) N τ).1 hτ)⟩
  refine ⟨hE, fun F hF => ⟨(hU F hF).1, fun n hn h i => ?_⟩⟩
  rw [(hU F hF).2 n hn h i]
  exact Finset.sum_congr rfl fun t _ => mixedPayoff_scaleNF _ N σ i

/-- The prisoner's dilemma of Figure 11.5 has a unique Nash equilibrium, pure or mixed: both
fink (`F` is strictly dominant, `claim_11_2_d`). -/
theorem tpd_unique_mixed_nash :
    IsMixedNash (bimatrix tpdU₁ tpdU₂) (pureProfile (pp (0 : Fin 2) (0 : Fin 2))) ∧
    ∀ τ, IsMixedNash (bimatrix tpdU₁ tpdU₂) τ → τ = pureProfile (pp (0 : Fin 2) (0 : Fin 2)) := by
  refine ⟨(corollary_8_D_1 _ _).1 ((claim_11_2_d.2.2.1 0 0).2 ⟨rfl, rfl⟩), fun τ hτ => ?_⟩
  set x : Fin 2 → ℝ := τ 0 with hxdef
  set y : Fin 2 → ℝ := τ 1 with hydef
  have hx : IsMixedStrategy x := hτ.1 0
  have hy : IsMixedStrategy y := hτ.1 1
  have hτ' : IsMixedNash (bimatrix tpdU₁ tpdU₂) (mp x y) := (eq_mp τ) ▸ hτ
  obtain ⟨h1, h2⟩ := (bimatrix_isMixedNash_support _ _ hx hy).1 hτ'
  have hx2 : x 0 + x 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2
  have hy2 : y 0 + y 1 = 1 := by simpa [Fin.sum_univ_two] using hy.2
  have hx1 : x 1 = 0 := by
    by_contra hne
    have := h1 1 (lt_of_le_of_ne (hx.1 1) (Ne.symm hne)) 0
    simp only [Fin.sum_univ_two, tpdU₁] at this
    norm_num at this
    linarith [hy.1 0, hy.1 1]
  have hy1 : y 1 = 0 := by
    by_contra hne
    have := h2 1 (lt_of_le_of_ne (hy.1 1) (Ne.symm hne)) 0
    simp only [Fin.sum_univ_two, tpdU₂] at this
    norm_num at this
    linarith [hx.1 0, hx.1 1]
  have hx0 : x 0 = 1 := by linarith
  have hy0 : y 0 = 1 := by linarith
  have ex : x = pureMixed (0 : Fin 2) := by
    funext a; fin_cases a <;> simp [pureMixed, hx0, hx1]
  have ey : y = pureMixed (0 : Fin 2) := by
    funext a; fin_cases a <;> simp [pureMixed, hy0, hy1]
  rw [eq_mp τ, eq_mp (pureProfile (pp (0 : Fin 2) (0 : Fin 2)))]
  change mp x y = mp (pureMixed (0 : Fin 2)) (pureMixed (0 : Fin 2))
  rw [ex, ey]

/-- **Claim** (Tirole, §11.3.2, p. 432). In the prisoner's dilemma repeated `T` times (finite),
with payoffs discounted by `δ > 0`, the unique perfect equilibrium has both players fink at
every date, whatever the history: at date `T` the strategies must form a Nash equilibrium of
the one-period game for any history, and backward induction does the rest. -/
theorem claim_11_3_o {δ : ℝ} (hδ : 0 < δ) (T : ℕ) :
    IsRSPNE (S := fun _ => S2 2 2) (fun t => scaleNF (δ ^ t) (bimatrix tpdU₁ tpdU₂)) T
      (fun i _ _ => pureProfile (pp (0 : Fin 2) (0 : Fin 2)) i) ∧
    ∀ F, IsRSPNE (S := fun _ => S2 2 2) (fun t => scaleNF (δ ^ t) (bimatrix tpdU₁ tpdU₂)) T F →
      ∀ n < T, ∀ h, rstage F n h = pureProfile (pp (0 : Fin 2) (0 : Fin 2)) := by
  obtain ⟨hE, hU⟩ := claim_11_3_p (bimatrix tpdU₁ tpdU₂) _ tpd_unique_mixed_nash hδ T
  exact ⟨hE, fun F hF => (hU F hF).1⟩

/-! ### Sequences of one-period equilibria (footnote 12) -/

/-- Per-period payoffs that depend on the date (the length of the history): `w t` is the
one-period game of date `t` (e.g. `0` after a finite horizon `T`). -/
def seqU {I : Type*} {A : I → Type*} (w : ℕ → I → ((i : I) → A i) → ℝ) :
    I → OSHist A → ((i : I) → A i) → ℝ :=
  fun i h x => w h.length i x

/-- The history-independent profile playing the one-period profile `q t` at date `t`. -/
def seqProfile {I : Type*} {A : I → Type*} (q : ℕ → (i : I) → A i) : OSProfile A :=
  fun i h => q h.length i

/-- The continuation payoff of `seqProfile q` from a history of length `m` is
`∑ₙ δⁿ w_{m+n}(q_{m+n})`; it depends on the history only through its length. -/
theorem osValue_seqProfile {I : Type*} {A : I → Type*} (w : ℕ → I → ((i : I) → A i) → ℝ)
    (δ : ℝ) (q : ℕ → (i : I) → A i) (h : OSHist A) (i : I) :
    osValue (seqU w) δ (seqProfile q) h i =
      ∑' n : ℕ, δ ^ n * w (h.length + n) i (q (h.length + n)) := by
  unfold osValue
  refine tsum_congr fun n => ?_
  have hp : osPlay (seqProfile q) (osPath (seqProfile q) h n) = q (h.length + n) := by
    funext j
    simp [osPlay, seqProfile, osPath_length]
  rw [hp]
  simp [seqU, osPath_length]

/-- **Footnote 12** (Tirole, p. 432), the precise part. In a repeated game with discount factor
`δ ∈ [0, 1)` and bounded one-period payoffs that may vary with the date (a finite horizon `T`
is the case `w t = 0` for `t ≥ T`), playing at each date `t` a Nash equilibrium `q t` of the
date-`t` game, whatever the history, is a perfect equilibrium. (That such combinations are only
some of many equilibria when the one-period game has several equilibria — Benoit and Krishna
1985 — is shown by the instance `footnote_11_12_many`.) -/
theorem footnote_11_12 {I : Type*} [DecidableEq I] {A : I → Type*}
    {w : ℕ → I → ((i : I) → A i) → ℝ} {δ M : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hw : ∀ t i x, |w t i x| ≤ M) (q : ℕ → (i : I) → A i)
    (hq : ∀ t i a, w t i (update (q t) i a) ≤ w t i (q t)) :
    ∀ i (τ : OSHist A → A i) h,
      osValue (seqU w) δ (update (seqProfile q) i τ) h i ≤
        osValue (seqU w) δ (seqProfile q) h i := by
  have hu : ∀ i h x, |seqU w i h x| ≤ M := fun i h x => hw _ _ _
  rw [oneShot_deviation_principle_discounted_iff hδ0 hδ1 hu]
  intro i h a
  have hp : osPlay (seqProfile q) h = q h.length := by
    funext j; rfl
  rw [osValue_succ hδ0 hδ1 hu (seqProfile q) h i, hp]
  have e : osValue (seqU w) δ (seqProfile q) (update (q h.length) i a :: h) i =
      osValue (seqU w) δ (seqProfile q) (q h.length :: h) i := by
    rw [osValue_seqProfile, osValue_seqProfile]
    rfl
  rw [e]
  have := hq h.length i a
  simp only [seqU]
  linarith

/-! ### Footnote 12: perfect equilibria that are not combinations of one-period equilibria -/

/-- Footnote 12 instance: the prisoner's dilemma of Figure 11.5 (`0` = fink, `1` = cooperate)
extended by a third action `2` ("punish", Benoit-Krishna style); row player's payoff
`tbkU a b` when he plays `a` and the rival plays `b`. -/
def tbkU : Fin 3 → Fin 3 → ℝ := ![![-2, 3, -3], ![-3, 2, -3], ![-3, -3, 0]]

/-- The symmetric one-period game with payoffs `tbkU`. -/
def tbkStage : NormalForm (Fin 2) (fun _ => Fin 3) :=
  ⟨fun i x => if i = 0 then tbkU (x 0) (x 1) else tbkU (x 1) (x 0)⟩

/-- The two-period game (dates `0` and `1`; payoffs `0` from date `2` on), with date-dependent
one-period payoffs as in `seqU`. -/
def tbkW (t : ℕ) (i : Fin 2) (x : Fin 2 → Fin 3) : ℝ := if t < 2 then tbkStage.payoff i x else 0

/-- The profile: cooperate at date 0; at date 1 both play `2` if both cooperated at date 0,
both fink otherwise. -/
def tbkPlay : OSHist (fun _ : Fin 2 => Fin 3) → Fin 3
  | [] => 1
  | [x] => if x = (fun _ => 1) then 2 else 0
  | _ :: _ :: _ => 0

/-- The profile `tbkPlay` for both players. -/
def tbkProfile : OSProfile (fun _ : Fin 2 => Fin 3) := fun _ h => tbkPlay h

theorem tbkW_bound (t : ℕ) (i : Fin 2) (x : Fin 2 → Fin 3) : |tbkW t i x| ≤ 3 := by
  unfold tbkW tbkStage
  split_ifs <;> simp only [abs_zero] <;> try norm_num
  all_goals
    generalize x 0 = a
    generalize x 1 = b
    fin_cases a <;> fin_cases b <;> norm_num [tbkU] <;> split_ifs <;> norm_num

/-- **Footnote 12** (Tirole, p. 432), the stage game: the extended prisoner's dilemma has
(at least) two pure Nash equilibria, both fink and both punish, and mutual cooperation is not
an equilibrium. -/
theorem footnote_11_12_stage :
    IsNashEquilibrium tbkStage (fun _ => 0) ∧ IsNashEquilibrium tbkStage (fun _ => 2) ∧
    ¬ IsNashEquilibrium tbkStage (fun _ => 1) := by
  refine ⟨fun i a => ?_, fun i a => ?_, fun h => ?_⟩
  · fin_cases i <;> fin_cases a <;> norm_num [tbkStage, tbkU, update]
  · fin_cases i <;> fin_cases a <;> norm_num [tbkStage, tbkU, update]
  · have := h 0 0
    norm_num [tbkStage, tbkU, update] at this

theorem tbk_hu : ∀ (i : Fin 2) (h : OSHist (fun _ : Fin 2 => Fin 3)) x, |seqU tbkW i h x| ≤ 3 :=
  fun i h x => tbkW_bound h.length i x

/-- From date 2 on all payoffs are zero. -/
theorem tbk_value_long (δ : ℝ) (σ : OSProfile (fun _ : Fin 2 => Fin 3))
    (h : OSHist (fun _ : Fin 2 => Fin 3)) (hh : 2 ≤ h.length) (i : Fin 2) :
    osValue (seqU tbkW) δ σ h i = 0 := by
  unfold osValue
  have : ∀ n, ¬ (osPath σ h n).length < 2 := fun n => by rw [osPath_length]; omega
  simp [seqU, tbkW, this]

/-- The continuation payoff of `tbkProfile` after a date-0 profile `y`. -/
theorem tbk_value_one {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (y : Fin 2 → Fin 3) (i : Fin 2) :
    osValue (seqU tbkW) δ tbkProfile [y] i =
      tbkStage.payoff i (fun _ => if y = (fun _ => 1) then 2 else 0) := by
  rw [osValue_succ hδ0 hδ1 tbk_hu, tbk_value_long δ _ _ (by simp)]
  simp only [mul_zero, add_zero, seqU, tbkW, List.length_singleton]
  rfl

/-- **Footnote 12** (Tirole, p. 432). "The combinations of one-period equilibria are only some
of many equilibria if the one-period game has multiple equilibria": in the twice-repeated
extended prisoner's dilemma (`tbkStage`, which has the two equilibria of
`footnote_11_12_stage`) with `δ ∈ [1/2, 1)`, the profile "cooperate at date 0; at date 1 punish
(the good equilibrium) after mutual cooperation and fink (the bad one) otherwise" is perfect
(no player gains by any change of strategy at any history), although its date-0 profile is not
a one-period equilibrium; so it is not a combination of one-period equilibria. -/
theorem footnote_11_12_many {δ : ℝ} (hδ : 1 / 2 ≤ δ) (hδ1 : δ < 1) :
    (∀ i (τ : OSHist (fun _ : Fin 2 => Fin 3) → Fin 3) h,
      osValue (seqU tbkW) δ (update tbkProfile i τ) h i ≤
        osValue (seqU tbkW) δ tbkProfile h i) ∧
    ¬ IsNashEquilibrium tbkStage (osPlay tbkProfile []) := by
  have hδ0 : 0 ≤ δ := by linarith
  refine ⟨(oneShot_deviation_principle_discounted_iff hδ0 hδ1 tbk_hu tbkProfile).2 ?_,
    footnote_11_12_stage.2.2⟩
  intro i h a
  rcases h with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · rw [osValue_succ hδ0 hδ1 tbk_hu tbkProfile [] i, tbk_value_one hδ0 hδ1,
      tbk_value_one hδ0 hδ1]
    have hp : osPlay tbkProfile [] = fun _ => 1 := rfl
    rw [hp]
    simp only [seqU, tbkW, List.length_nil]
    fin_cases i <;> fin_cases a <;> norm_num [tbkStage, tbkU, update, funext_iff] <;> linarith
  · rw [osValue_succ hδ0 hδ1 tbk_hu tbkProfile [x] i, tbk_value_long δ _ _ (by simp),
      tbk_value_long δ _ _ (by simp)]
    simp only [mul_zero, add_zero, seqU, tbkW, List.length_singleton, Nat.one_lt_two,
      ↓reduceIte]
    have hp : osPlay tbkProfile [x] = fun _ => if x = (fun _ => 1) then 2 else 0 := rfl
    rw [hp]
    split_ifs
    · exact footnote_11_12_stage.2.1 i a
    · exact footnote_11_12_stage.1 i a
  · rw [osValue_succ hδ0 hδ1 tbk_hu tbkProfile (x :: y :: rest) i,
      tbk_value_long δ _ _ (by simp), tbk_value_long δ _ _ (by simp)]
    simp [seqU, tbkW]

/-! ### The infinitely repeated prisoner's dilemma (p. 432) -/

/-- The prisoner's dilemma of Figure 11.5 as a stage game on action profiles (`0 = F`,
`1 = C`). -/
def tpdG (i : Fin 2) (x : Fin 2 → Fin 2) : ℝ :=
  if i = 0 then tpdU₁ (x 0) (x 1) else tpdU₂ (x 0) (x 1)

theorem tpdU_bound (a b : Fin 2) : |tpdU₁ a b| ≤ 3 ∧ |tpdU₂ a b| ≤ 3 := by
  fin_cases a <;> fin_cases b <;> norm_num [tpdU₁, tpdU₂, abs_le]

theorem tpdG_bound (i : Fin 2) (x : Fin 2 → Fin 2) : |tpdG i x| ≤ 3 := by
  unfold tpdG
  split_ifs
  · exact (tpdU_bound _ _).1
  · exact (tpdU_bound _ _).2

/-- Both players fink. -/
def tFink : Fin 2 → Fin 2 := fun _ => 0

/-- Fink at every date whatever the history (MWG's Nash reversion profile with the constant
path `(F, F)`). -/
noncomputable def tFinkForever : OSProfile fun _ : Fin 2 => Fin 2 :=
  nashReversion (fun _ => tFink) tFink

/-- **Claim** (Tirole, §11.3.2, p. 432). In the infinitely repeated prisoner's dilemma, both
players finking at each period whatever the history is still a perfect equilibrium, for every
`δ ∈ [0, 1)`: future outcomes do not depend on current play, so each player maximises his
instantaneous payoff by finking. -/
theorem claim_11_3_q_a {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsRepeatedSPNE tpdG δ tFinkForever ∧ ∀ h, osPlay tFinkForever h = tFink := by
  refine ⟨stage_nash_spne hδ0 hδ1 tpdG_bound fun i a => ?_, fun h => ?_⟩
  · fin_cases i <;> fin_cases a <;> simp [tpdG, tFink, tpdU₁, tpdU₂] <;> norm_num
  · funext j
    simp only [osPlay, tFinkForever, nashReversion]
    split_ifs <;> rfl

/-- Both players have cooperated at every date so far. -/
def tClean (h : OSHist fun _ : Fin 2 => Fin 2) : Bool := h.all fun x => decide (x = fun _ => 1)

/-- **Grim trigger** (Tirole, §11.3.2, p. 432): cooperate at date `t` iff both players have
always cooperated between dates `1` and `t − 1` (in particular, cooperate at date 1). -/
def tGrim : OSProfile fun _ : Fin 2 => Fin 2 := fun _ h => if tClean h then 1 else 0

theorem tGrim_play_clean {h : OSHist fun _ : Fin 2 => Fin 2} (hc : tClean h = true) :
    osPlay tGrim h = fun _ => 1 := by
  funext j; simp [osPlay, tGrim, hc]

theorem tGrim_play_dirty {h : OSHist fun _ : Fin 2 => Fin 2} (hc : tClean h = false) :
    osPlay tGrim h = fun _ => 0 := by
  funext j; simp [osPlay, tGrim, hc]

theorem tClean_cons (x : Fin 2 → Fin 2) (h : OSHist fun _ : Fin 2 => Fin 2) :
    tClean (x :: h) = (decide (x = fun _ => 1) && tClean h) := by
  simp [tClean]

/-- On the cooperative path the grim-trigger value is `2(1 + δ + δ² + ⋯) = 2/(1 − δ)`. -/
theorem tGrim_value_clean {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {h : OSHist fun _ : Fin 2 => Fin 2} (hc : tClean h = true) (i : Fin 2) :
    osValue (stageU tpdG) δ tGrim h i = 2 / (1 - δ) := by
  have hpath : ∀ n (h : OSHist fun _ : Fin 2 => Fin 2), tClean h = true →
      tClean (osPath tGrim h n) = true := by
    intro n
    induction n with
    | zero => intro h hc; exact hc
    | succ n ih =>
      intro h hc
      refine ih _ ?_
      rw [tClean_cons, tGrim_play_clean hc, hc]
      simp
  have hterm : ∀ n, δ ^ n * stageU tpdG i (osPath tGrim h n)
      (osPlay tGrim (osPath tGrim h n)) = 2 * δ ^ n := by
    intro n
    rw [tGrim_play_clean (hpath n h hc)]
    fin_cases i <;> simp [stageU, tpdG, tpdU₁, tpdU₂] <;> ring
  unfold osValue
  simp only [hterm]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hδ0 hδ1, div_eq_mul_inv]

/-- After any deviation the grim-trigger value is `−2/(1 − δ)` (fink forever). -/
theorem tGrim_value_dirty {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {h : OSHist fun _ : Fin 2 => Fin 2} (hc : tClean h = false) (i : Fin 2) :
    osValue (stageU tpdG) δ tGrim h i = -2 / (1 - δ) := by
  have hpath : ∀ n (h : OSHist fun _ : Fin 2 => Fin 2), tClean h = false →
      tClean (osPath tGrim h n) = false := by
    intro n
    induction n with
    | zero => intro h hc; exact hc
    | succ n ih =>
      intro h hc
      refine ih _ ?_
      rw [tClean_cons, hc]
      simp
  have hterm : ∀ n, δ ^ n * stageU tpdG i (osPath tGrim h n)
      (osPlay tGrim (osPath tGrim h n)) = -2 * δ ^ n := by
    intro n
    rw [tGrim_play_dirty (hpath n h hc)]
    fin_cases i <;> simp [stageU, tpdG, tpdU₁, tpdU₂] <;> ring
  unfold osValue
  simp only [hterm]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hδ0 hδ1, div_eq_mul_inv]

/-- **Claim** (Tirole, §11.3.2, p. 432), exact form. In the infinitely repeated prisoner's
dilemma with `δ ∈ [0, 1)`, grim trigger is a perfect equilibrium iff `δ ≥ 1/5`: by the one-shot
deviation principle (MWG) only a one-period deviation matters, and the only one that can gain is
finking on the cooperative path, which yields `3 − 2δ/(1 − δ)` against `2/(1 − δ)`. -/
theorem tGrim_spe_iff {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsRepeatedSPNE tpdG δ tGrim ↔ 1 / 5 ≤ δ := by
  have h1 : 0 < 1 - δ := by linarith
  have hb : ∀ i h x, |stageU tpdG i h x| ≤ 3 := fun i _ x => tpdG_bound i x
  unfold IsRepeatedSPNE
  rw [oneShot_deviation_principle_discounted_iff hδ0 hδ1 hb]
  have hinv : (1 - δ)⁻¹ * (1 - δ) = 1 := inv_mul_cancel₀ h1.ne'
  constructor
  · intro hos
    have := hos 0 [] 0
    have hc : tClean ([] : OSHist fun _ : Fin 2 => Fin 2) = true := rfl
    rw [tGrim_value_clean hδ0 hδ1 hc, tGrim_play_clean hc] at this
    have hd : tClean (update (fun _ : Fin 2 => (1 : Fin 2)) 0 0 :: []) = false := by
      rw [tClean_cons]
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      left
      intro he
      have := congrFun he 0
      simp at this
    rw [tGrim_value_dirty hδ0 hδ1 hd] at this
    have hs : stageU tpdG 0 [] (update (fun _ : Fin 2 => (1 : Fin 2)) 0 0) = 3 := by
      simp [stageU, tpdG, tpdU₁]
    rw [hs, div_eq_mul_inv, div_eq_mul_inv] at this
    nlinarith [inv_pos.2 h1]
  · intro hδ i h a
    cases hc : tClean h with
    | false =>
      have hd : tClean (update (osPlay tGrim h) i a :: h) = false := by
        rw [tClean_cons, hc]; simp
      rw [tGrim_value_dirty hδ0 hδ1 hc, tGrim_value_dirty hδ0 hδ1 hd]
      have hs : stageU tpdG i h (update (osPlay tGrim h) i a) ≤ -2 := by
        rw [tGrim_play_dirty hc]
        fin_cases i <;> fin_cases a <;> simp [stageU, tpdG, tpdU₁, tpdU₂] <;> norm_num
      have e1 : -2 / (1 - δ) * (1 - δ) = -2 := div_mul_cancel₀ _ h1.ne'
      nlinarith
    | true =>
      rw [tGrim_play_clean hc]
      rcases Fin.exists_fin_two.1 ⟨a, rfl⟩ with ha | ha <;> subst ha
      · have hd : tClean (update (fun _ : Fin 2 => (1 : Fin 2)) i 0 :: h) = false := by
          rw [tClean_cons]
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
          left
          intro he
          have := congrFun he i
          simp at this
        rw [tGrim_value_clean hδ0 hδ1 hc, tGrim_value_dirty hδ0 hδ1 hd]
        have hs : stageU tpdG i h (update (fun _ : Fin 2 => (1 : Fin 2)) i 0) = 3 := by
          fin_cases i <;> simp [stageU, tpdG, tpdU₁, tpdU₂]
        rw [hs, div_eq_mul_inv, div_eq_mul_inv]
        nlinarith [inv_pos.2 h1]
      · have hu : update (fun _ : Fin 2 => (1 : Fin 2)) i 1 = fun _ => 1 := by
          funext j; by_cases hj : j = i
          · subst hj; simp
          · simp [update_of_ne hj]
        have hd : tClean ((fun _ : Fin 2 => (1 : Fin 2)) :: h) = true := by
          rw [tClean_cons, hc]; simp
        rw [hu, tGrim_value_clean hδ0 hδ1 hc, tGrim_value_clean hδ0 hδ1 hd]
        have hs : stageU tpdG i h (fun _ => 1) = 2 := by
          fin_cases i <;> simp [stageU, tpdG, tpdU₁, tpdU₂]
        rw [hs]
        have e2 : 2 / (1 - δ) * (1 - δ) = 2 := div_mul_cancel₀ 2 h1.ne'
        nlinarith

/-- **Claim** (Tirole, §11.3.2, p. 432). The grim-trigger strategies form a perfect equilibrium
if `δ > 1/5`: on the cooperative path a player gets `2(1 + δ + δ² + ⋯) = 2/(1 − δ)`; finking
at date `t` gives `3 − 2(δ + δ² + ⋯) = 3 − 2δ/(1 − δ) = (3 − 5δ)/(1 − δ)`, and
`2/(1 − δ) > (3 − 5δ)/(1 − δ)` amounts to `δ > 1/5`. Both players cooperate at every date.
(At `δ = 1/5` the strategies are still perfect, by indifference: `tGrim_spe_iff`.) -/
theorem claim_11_3_q_b {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (1 / 5 < δ → IsRepeatedSPNE tpdG δ tGrim) ∧
    (∀ i, osValue (stageU tpdG) δ tGrim [] i = 2 / (1 - δ)) ∧
    (∀ i, osValue (stageU tpdG) δ tGrim [] i = ∑' n : ℕ, 2 * δ ^ n) ∧
    3 - 2 * δ / (1 - δ) = (3 - 5 * δ) / (1 - δ) ∧
    ((3 - 5 * δ) / (1 - δ) < 2 / (1 - δ) ↔ 1 / 5 < δ) ∧
    ∀ t : ℕ, osPlay tGrim (List.replicate t fun _ => 1) = fun _ => 1 := by
  have h1 : 0 < 1 - δ := by linarith
  have hc : tClean ([] : OSHist fun _ : Fin 2 => Fin 2) = true := rfl
  refine ⟨fun h => (tGrim_spe_iff hδ0 hδ1).2 h.le, fun i => tGrim_value_clean hδ0 hδ1 hc i,
    fun i => ?_, ?_, ?_, fun t => tGrim_play_clean ?_⟩
  · rw [tGrim_value_clean hδ0 hδ1 hc, tsum_mul_left, tsum_geometric_of_lt_one hδ0 hδ1,
      div_eq_mul_inv]
  · field_simp
    ring
  · rw [div_lt_div_iff_of_pos_right h1]
    constructor <;> intro h <;> linarith
  · induction t with
    | zero => rfl
    | succ t ih => rw [List.replicate_succ, tClean_cons, ih]; simp

/-- **Footnote 10** (Tirole, p. 431), an instance from §11.3.2. Infinite-horizon games may have
equilibria other than the limits of finite-horizon equilibria: in the prisoner's dilemma every
finite repetition has the unique perfect equilibrium "always fink" (`claim_11_3_o`), whereas for
`δ ≥ 1/5` the infinitely repeated game also has the grim-trigger perfect equilibrium, in which
both players cooperate at every date. -/
theorem footnote_11_10 {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδ : 1 / 5 ≤ δ) :
    (∀ T : ℕ, ∀ F, IsRSPNE (S := fun _ => S2 2 2)
      (fun t => scaleNF (δ ^ t) (bimatrix tpdU₁ tpdU₂)) T F →
      ∀ n < T, ∀ h, rstage F n h = pureProfile (pp (0 : Fin 2) (0 : Fin 2))) ∧
    IsRepeatedSPNE tpdG δ tGrim ∧ osPlay tGrim [] = fun _ => 1 :=
  ⟨fun T => (claim_11_3_o hδ0 T).2, (tGrim_spe_iff hδ0.le hδ1).2 hδ,
    (claim_11_3_q_b hδ0.le hδ1).2.2.2.2.2 0⟩

/-- **Claim** (Tirole, §11.3.2, p. 432). There are many other equilibria for the infinite
horizon: for every `δ ∈ [1/5, 1)` both "always fink" and grim trigger are perfect equilibria of
the infinitely repeated prisoner's dilemma, with different outcomes (`(F, F)` and `(C, C)` at
date 1). The exact characterisation for `δ` near `1` is the folk theorem (`footnote_11_13`). -/
theorem claim_11_3_r {δ : ℝ} (hδ1 : δ < 1) (hδ : 1 / 5 ≤ δ) :
    IsRepeatedSPNE tpdG δ tFinkForever ∧ IsRepeatedSPNE tpdG δ tGrim ∧
      osPlay tFinkForever [] ≠ osPlay tGrim [] := by
  have hδ0 : 0 ≤ δ := by linarith
  refine ⟨(claim_11_3_q_a hδ0 hδ1).1, (tGrim_spe_iff hδ0 hδ1).2 hδ, ?_⟩
  rw [(claim_11_3_q_a hδ0 hδ1).2, tGrim_play_clean rfl]
  intro h
  have := congrFun h 0
  simp [tFink] at this

/-! ### The folk theorem (footnote 13) -/

/-- **Footnote 13** (Tirole, p. 432). In the prisoner's dilemma the individually rational payoff
`min_{a_{−i}} max_{a_i} Π^i(a_i, a_{−i})` of each player is `−2`, the payoff of the one-period
equilibrium `(F, F)`. -/
theorem footnote_11_13_minimax (i : Fin 2) :
    minimaxValue tpdG i = -2 ∧ tpdG i tFink = -2 ∧ bestReplyValue tpdG i tFink = -2 := by
  have hlow : ∀ x, -2 ≤ bestReplyValue tpdG i x := by
    intro x
    refine le_trans ?_ (le_bestReplyValue tpdG_bound i x 0)
    fin_cases i
    · have e : tpdG 0 (update x 0 0) = tpdU₁ 0 (x 1) := by simp [tpdG]
      change -2 ≤ tpdG 0 (update x 0 0)
      rw [e]
      generalize x 1 = b
      fin_cases b <;> norm_num [tpdU₁]
    · have e : tpdG 1 (update x 1 0) = tpdU₂ (x 0) 0 := by simp [tpdG]
      change -2 ≤ tpdG 1 (update x 1 0)
      rw [e]
      generalize x 0 = b
      fin_cases b <;> norm_num [tpdU₂]
  have hF : bestReplyValue tpdG i tFink = -2 := by
    refine le_antisymm ?_ (hlow _)
    refine ciSup_le fun a => ?_
    fin_cases i <;> fin_cases a <;> simp [tpdG, tFink, tpdU₁, tpdU₂] <;> norm_num
  refine ⟨le_antisymm ?_ (le_ciInf hlow), by fin_cases i <;> simp [tpdG, tFink, tpdU₁, tpdU₂], hF⟩
  rw [← hF]
  exact ciInf_le ⟨-2, fun _ ⟨x, hx⟩ => hx ▸ hlow x⟩ tFink

/-- **Footnote 13** (Tirole, p. 432; Fudenberg and Maskin 1986), in MWG's form (Proposition
12.AA.5, two players, pure strategies): if the individually rational payoffs are attained, every
feasible payoff (a convex combination, with positive weights, of payoffs of pure profiles)
strictly above them is the average payoff of a perfect equilibrium of the infinitely repeated
game for all `δ` close enough to `1`. -/
theorem footnote_11_13 {A : Fin 2 → Type*} {g : Fin 2 → ((i : Fin 2) → A i) → ℝ} {M : ℝ}
    (hg : ∀ i x, |g i x| ≤ M) (xs : Fin 2 → (i : Fin 2) → A i)
    (hxs : ∀ i, bestReplyValue g i (xs i) = minimaxValue g i) {n : ℕ}
    (a : Fin (n + 1) → (i : Fin 2) → A i) (wt : Fin (n + 1) → ℝ) (hwt : ∀ l, 0 < wt l)
    (hsum : ∑ l, wt l = 1) (v : Fin 2 → ℝ) (hv : ∀ i, v i = ∑ l, wt l * g i (a l))
    (hIR : ∀ i, minimaxValue g i < v i) :
    ∃ δ₀ < 1, ∀ δ, δ₀ < δ → δ < 1 → ∃ σ : OSProfile A,
      IsRepeatedSPNE g δ σ ∧ ∀ i, (1 - δ) * osValue (stageU g) δ σ [] i = v i :=
  folk_theorem hg xs hxs a wt hwt hsum v hv hIR

/-- **Footnote 13** (Tirole, p. 432), the prisoner's dilemma, corrected. Every convex combination
(with positive weights) of payoff couples of Figure 11.5 in which each player gets more than his
individually rational payoff `−2` is the average payoff of a perfect equilibrium for all `δ`
close enough to `1`. -/
theorem footnote_11_13_pd {n : ℕ} (a : Fin (n + 1) → Fin 2 → Fin 2) (wt : Fin (n + 1) → ℝ)
    (hwt : ∀ l, 0 < wt l) (hsum : ∑ l, wt l = 1) (v : Fin 2 → ℝ)
    (hv : ∀ i, v i = ∑ l, wt l * tpdG i (a l)) (hIR : ∀ i, -2 < v i) :
    ∃ δ₀ < 1, ∀ δ, δ₀ < δ → δ < 1 → ∃ σ : OSProfile fun _ : Fin 2 => Fin 2,
      IsRepeatedSPNE tpdG δ σ ∧ ∀ i, (1 - δ) * osValue (stageU tpdG) δ σ [] i = v i :=
  footnote_11_13 tpdG_bound (fun _ => tFink)
    (fun i => by rw [(footnote_11_13_minimax i).1, (footnote_11_13_minimax i).2.2]) a wt hwt hsum
    v hv (fun i => by rw [(footnote_11_13_minimax i).1]; exact hIR i)

/-- **Footnote 13** (Tirole, p. 432), the converse in the prisoner's dilemma (MWG, p. 421): every
perfect-equilibrium average payoff is individually rational, at least `−2` for each player
(after every history). -/
theorem footnote_11_13_pd_ir {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : OSProfile fun _ : Fin 2 => Fin 2} (hσ : IsRepeatedSPNE tpdG δ σ) (h : OSHist _)
    (i : Fin 2) : -2 ≤ (1 - δ) * osValue (stageU tpdG) δ σ h i := by
  rw [← (footnote_11_13_minimax i).1]
  exact minimax_le_spne_value hδ0 hδ1 tpdG_bound hσ i h

/-- **Correction** (Tirole, footnote 13, p. 432). "The set of equilibrium payoffs in the
infinitely repeated game is thus the set of convex combinations of the four payoff couples of
figure 11.4" is wrong as printed (the prisoner's dilemma is Figure 11.5, and the set must be
restricted to individually rational payoffs): `(3, −3)`, the payoff couple of `(F, C)`, is such a
convex combination, but it is not a perfect-equilibrium average payoff for any `δ ∈ [0, 1)`,
since player 2 would get less than `−2`. -/
theorem footnote_11_13_counterexample :
    (tpdG 0 ![0, 1] = 3 ∧ tpdG 1 ![0, 1] = -3) ∧
    ∀ δ, 0 ≤ δ → δ < 1 → ¬ ∃ σ : OSProfile fun _ : Fin 2 => Fin 2,
      IsRepeatedSPNE tpdG δ σ ∧ (1 - δ) * osValue (stageU tpdG) δ σ [] 1 = -3 := by
  refine ⟨⟨by simp [tpdG, tpdU₁], by simp [tpdG, tpdU₂]⟩, fun δ hδ0 hδ1 ⟨σ, hσ, hv⟩ => ?_⟩
  have := footnote_11_13_pd_ir hδ0 hδ1 hσ [] 1
  linarith

end TIO.GameTheoryManual
