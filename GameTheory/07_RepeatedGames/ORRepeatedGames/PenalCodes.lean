/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORRepeatedGames.PerfectFolkDiscounting
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# The structure of subgame perfect equilibria under discounting (penal codes)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 8, §8.9 "The Structure of Subgame
Perfect Equilibria Under the Discounting Criterion" (pp. 153-154): Lemma 153.3, the minimal
subgame perfect equilibrium payoffs `m(i)` (claim 8.9 (c)) and Proposition 154.1 (Abreu's simple
strategies). Book period `t = 1, 2, …` is Lean index `t = 0, 1, …`. (Lemma 153.1 and Exercise
153.2 are in `ORRepeatedGames.PerfectFolkDiscounting`, claim 8.9 (d) in
`ORRepeatedGames.RepeatedGame`.)

## Lemma 153.3 (finite action sets)
With finitely many players and finite (discrete) action sets, strategy profiles form the compact
product space `∏ᵢ ∏ₕ Aᵢ`. Every period's payoff after a fixed history is locally constant in the
profile (`pc_eventually_histFrom_eq`, `pc_continuous_stream`), so discounted sums are continuous
(`pc_continuous_disc`, uniform convergence), the set of subgame perfect equilibria is closed
(`pc_isClosed_isSPE`) hence compact (`pc_isCompact_isSPE`), and its image under the continuous
payoff map is compact: `lemma_153_3_isCompact`, `lemma_153_3_isClosed`, `lemma_153_3` (the
sequential form of the book). `IsSPEPayoff δ u w` says `w` is a subgame perfect equilibrium
payoff profile. This replaces the book's diagonal construction, whose step "the limiting payoff
profile of the subsequence is the same" fails for infinite action sets.

## Lemma 153.3 (compact action sets, continuous payoffs)
The strategy-space argument fails for infinite action sets, so we work with outcome PATHS in the
compact space `ℕ → ∏ᵢ Aᵢ` (Abreu's penal codes). `PCSupported u δ v p`: no one-period deviation
from `p` pays against punishment values `v`. SPE outcomes are supported by any `v` below all
equilibrium values (`pcSupported_of_isSPE`); supported paths with supported punishment paths
give a simple-strategy SPE (`pcProfile_isSPE_of_supported`); the supported set is closed
(`pcc_continuous_tail`, `pcc_isClosed_supported`). Minimising over the closure of the set of
SPE outcome paths gives the penal code (`pcc_exists_penalCode`), whence
`lemma_153_3_isCompact_compact`, `lemma_153_3_isClosed_compact`, `lemma_153_3_compact`,
`claim_8_9_c_compact` and `proposition_154_1_compact`.

## The minimal payoffs `m(i)` (claim 8.9 (c))
`claim_8_9_c` (a payoff-minimising subgame perfect equilibrium for each player), with
`claim_8_9_c_isCompact` and `claim_8_9_c_isLeast`, all assuming that a subgame perfect
equilibrium exists, which the book leaves implicit: `claim_8_9_c_no_spe` (repeated Matching
Pennies with `δ < 1/2` has no subgame perfect equilibrium in pure strategies).

## Proposition 154.1 (simple strategies)
States `PCState ι = ℕ ⊕ (ι × ℕ)` (`inl t` is `Norm_{t+1}`, `inr (j, t)` is `P(j, t + 1)`),
prescribed outcomes `pcTarget`, transitions `pcTrans`, machines `pcMachine`, profile
`pcProfile`; the path after any history (`pathFrom_pcProfile`), the outcome
(`outcome_pcProfile`), and the dependence of the post-deviation path on the deviant only
(`pathFrom_pcProfile_of_aloneDeviant`). `pcProfile_isSPE` checks one-period deviations with
Lemma 153.1 (`pc_support`: the deviation is unprofitable in the supporting equilibrium;
`pc_lower`: the punishment path gives at most every equilibrium continuation). Forms:
`proposition_154_1_given` (paths `(a(j)ᵗ)` as hypotheses; any action sets, bounded payoffs),
`proposition_154_1_iff` (Abreu's characterisation), `proposition_154_1` (finite action sets;
the paths from claim 8.9 (c)), `claim_8_9_b` (one penal code supports every equilibrium outcome)
and the instance `proposition_154_1_pd` (Prisoner's Dilemma, `1/3 ≤ δ < 1`).

Departures: `0 ≤ δ` (the book has `0 < δ`); the existence of a subgame perfect equilibrium is an
explicit hypothesis of claim 8.9 (c).
-/

namespace OR.RepeatedGames

open OR.StrategicGames OR.PerfectInformation MWG.MarketPower

variable {ι : Type*} {A : ι → Type*}

/-! ## The product topology on strategy profiles (finite action sets) -/

/-- With discrete action sets, the outcome chosen after a fixed history is locally constant in
the strategy profile (product topology over histories and players; finitely many players). -/
theorem pc_eventually_play_eq [Finite ι] [∀ i, TopologicalSpace (A i)]
    [∀ i, DiscreteTopology (A i)] (s₀ : RProfile A) (g : RHist A) :
    ∀ᶠ s in nhds s₀, play s g = play s₀ g := by
  have hev : ∀ᶠ s in nhds s₀, ∀ i, s i g = s₀ i g := by
    refine Filter.eventually_all.2 fun i => ?_
    have hc : Continuous fun s : RProfile A => s i g :=
      (continuous_apply g).comp (continuous_apply i)
    exact hc.continuousAt.preimage_mem_nhds (t := {s₀ i g})
      (mem_nhds_discrete.2 (Set.mem_singleton _))
  filter_upwards [hev] with s hs
  exact funext hs

/-- The history after `n` periods is locally constant in the strategy profile. -/
theorem pc_eventually_histFrom_eq [Finite ι] [∀ i, TopologicalSpace (A i)]
    [∀ i, DiscreteTopology (A i)] (s₀ : RProfile A) (h : RHist A) (n : ℕ) :
    ∀ᶠ s in nhds s₀, histFrom s h n = histFrom s₀ h n := by
  induction n with
  | zero => exact Filter.Eventually.of_forall fun _ => rfl
  | succ n ih =>
    filter_upwards [ih, pc_eventually_play_eq s₀ (histFrom s₀ h n)] with s hs hp
    rw [histFrom_succ', histFrom_succ']
    unfold pathFrom
    rw [hs, hp]

/-- Each period's payoff after a fixed history is a continuous (locally constant) function of
the strategy profile. -/
theorem pc_continuous_stream [Finite ι] [∀ i, TopologicalSpace (A i)]
    [∀ i, DiscreteTopology (A i)] (u : ι → Profile A → ℝ) (h : RHist A) (i : ι) (n : ℕ) :
    Continuous fun s : RProfile A => stream u s h i n := by
  refine continuous_iff_continuousAt.2 fun s₀ =>
    ContinuousAt.congr (f := fun _ => stream u s₀ h i n) continuousAt_const ?_
  filter_upwards [pc_eventually_histFrom_eq s₀ h n,
    pc_eventually_play_eq s₀ (histFrom s₀ h n)] with s hs hp
  unfold stream pathFrom
  rw [hs, hp]

/-- The discounted sum of a player's payoffs after a fixed history is continuous in the strategy
profile (bounded payoffs, `0 ≤ δ < 1`; uniform convergence of the series). -/
theorem pc_continuous_disc [Finite ι] [∀ i, TopologicalSpace (A i)]
    [∀ i, DiscreteTopology (A i)] {u : ι → Profile A → ℝ} {M δ : ℝ} (hu : ∀ i a, |u i a| ≤ M)
    (h0 : 0 ≤ δ) (h1 : δ < 1) {F : RProfile A → RProfile A} (hF : Continuous F) (h : RHist A)
    (i : ι) : Continuous fun s => ∑' n, δ ^ n * stream u (F s) h i n := by
  refine continuous_tsum (u := fun n => δ ^ n * M) (fun n => continuous_const.mul
    ((pc_continuous_stream u h i n).comp hF)) ((summable_geometric_of_lt_one h0 h1).mul_right M)
    fun n s => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_left (hu i _) (pow_nonneg h0 n)

/-- The discounted sum of the payoff differences between a deviation and the profile, after a
fixed history, is continuous in the strategy profile. -/
theorem pc_continuous_disc_sub [Finite ι] [∀ i, TopologicalSpace (A i)]
    [∀ i, DiscreteTopology (A i)] {u : ι → Profile A → ℝ} {M δ : ℝ} (hu : ∀ i a, |u i a| ≤ M)
    (h0 : 0 ≤ δ) (h1 : δ < 1) {F G : RProfile A → RProfile A} (hF : Continuous F)
    (hG : Continuous G) (h : RHist A) (i : ι) :
    Continuous fun s => ∑' n, δ ^ n * (stream u (F s) h i n - stream u (G s) h i n) := by
  refine continuous_tsum (u := fun n => δ ^ n * (M + M)) (fun n => continuous_const.mul
    (((pc_continuous_stream u h i n).comp hF).sub ((pc_continuous_stream u h i n).comp hG)))
    ((summable_geometric_of_lt_one h0 h1).mul_right (M + M)) fun n s => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hu i _) (hu i _)))
    (pow_nonneg h0 n)

/-- The set of subgame perfect equilibria of the δ-discounted repeated game is closed in the
product topology (discrete action sets). -/
theorem pc_isClosed_isSPE [Finite ι] [DecidableEq ι] [∀ i, TopologicalSpace (A i)]
    [∀ i, DiscreteTopology (A i)] {u : ι → Profile A → ℝ} {M δ : ℝ} (hu : ∀ i a, |u i a| ≤ M)
    (h0 : 0 ≤ δ) (h1 : δ < 1) : IsClosed {s : RProfile A | IsSPE (discPrefers δ) u s} := by
  have e : {s : RProfile A | IsSPE (discPrefers δ) u s} = ⋂ (h : RHist A) (i : ι)
      (τ : RStrategy A i), {s | ∑' n, δ ^ n *
        (stream u (Function.update s i τ) h i n - stream u s h i n) ≤ 0} := by
    ext s
    simp [IsSPE, discPrefers]
  rw [e]
  exact isClosed_iInter fun h => isClosed_iInter fun i => isClosed_iInter fun τ =>
    isClosed_le (pc_continuous_disc_sub hu h0 h1 (continuous_id.update i continuous_const)
      continuous_id h i) continuous_const

/-! ## Lemma 153.3 -/

/-- `w` is a subgame perfect equilibrium payoff profile of the δ-discounted infinitely repeated
game (O&R, p. 153): the payoff profile `((1 − δ) ∑ₜ δᵗ⁻¹ uᵢ(aᵗ))ᵢ` of some subgame perfect
equilibrium. -/
def IsSPEPayoff [DecidableEq ι] (δ : ℝ) (u : ι → Profile A → ℝ) (w : ι → ℝ) : Prop :=
  ∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧ ∀ i, discValue δ u s i = w i

/-- With finitely many players and finite action sets the set of subgame perfect equilibria of
the δ-discounted repeated game is compact (product topology on `∏ₕ ∏ᵢ Aᵢ`, Tychonoff). -/
theorem pc_isCompact_isSPE [Finite ι] [DecidableEq ι] [∀ i, Finite (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, DiscreteTopology (A i)] (u : ι → Profile A → ℝ)
    {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) :
    IsCompact {s : RProfile A | IsSPE (discPrefers δ) u s} := by
  obtain ⟨M, hu⟩ := def_8_3_a_finite u
  exact (pc_isClosed_isSPE hu h0 h1).isCompact

/-- Each player's payoff in the δ-discounted game is continuous in the strategy profile. -/
theorem pc_continuous_discValue [Finite ι] [∀ i, TopologicalSpace (A i)]
    [∀ i, DiscreteTopology (A i)] {u : ι → Profile A → ℝ} {M δ : ℝ} (hu : ∀ i a, |u i a| ≤ M)
    (h0 : 0 ≤ δ) (h1 : δ < 1) (i : ι) : Continuous fun s : RProfile A => discValue δ u s i :=
  continuous_const.mul (pc_continuous_disc hu h0 h1 continuous_id [] i)

/-- **Lemma 153.3** (O&R, p. 153; compactness form, finite action sets). The set of subgame
perfect equilibrium payoff profiles of the δ-discounted infinitely repeated game of a game with
finitely many players and finite action sets is compact (`0 ≤ δ < 1`). -/
theorem lemma_153_3_isCompact [Finite ι] [DecidableEq ι] [∀ i, Finite (A i)]
    (u : ι → Profile A → ℝ) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) :
    IsCompact {w : ι → ℝ | IsSPEPayoff δ u w} := by
  obtain ⟨M, hu⟩ := def_8_3_a_finite u
  let _ : ∀ i, TopologicalSpace (A i) := fun _ => ⊥
  have _ : ∀ i, DiscreteTopology (A i) := fun _ => ⟨rfl⟩
  have hK := (pc_isCompact_isSPE u h0 h1).image
    (continuous_pi fun i => pc_continuous_discValue hu h0 h1 i)
  convert hK using 1
  ext w
  simp only [IsSPEPayoff, Set.mem_image, funext_iff]
  rfl

/-- **Lemma 153.3** (O&R, p. 153; finite action sets). For a fixed `δ`, the limit `w*` of a
sequence `(wᵏ)` of subgame perfect equilibrium payoff profiles of the δ-discounted infinitely
repeated game is a subgame perfect equilibrium payoff profile. Proved for finitely many players
and finite action sets (the compact case with continuous payoffs is `lemma_153_3_compact`).
The proof replaces the book's diagonal construction by compactness of the set of equilibria and
continuity of the discounted payoff in the product topology. -/
theorem lemma_153_3 [Finite ι] [DecidableEq ι] [∀ i, Finite (A i)] (u : ι → Profile A → ℝ)
    {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (w : ℕ → ι → ℝ) (wstar : ι → ℝ)
    (hw : ∀ k, IsSPEPayoff δ u (w k)) (hlim : Filter.Tendsto w Filter.atTop (nhds wstar)) :
    IsSPEPayoff δ u wstar :=
  (lemma_153_3_isCompact u h0 h1).isClosed.mem_of_tendsto hlim (Filter.Eventually.of_forall hw)

/-- **Lemma 153.3** (O&R, p. 153; closedness form, finite action sets). The set of subgame
perfect equilibrium payoff profiles of the δ-discounted game is closed. -/
theorem lemma_153_3_isClosed [Finite ι] [DecidableEq ι] [∀ i, Finite (A i)]
    (u : ι → Profile A → ℝ) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) :
    IsClosed {w : ι → ℝ | IsSPEPayoff δ u w} :=
  (lemma_153_3_isCompact u h0 h1).isClosed

/-! ## The minimal subgame perfect equilibrium payoffs `m(i)` (claim 8.9 (c)) -/

/-- **Claim** (O&R, §8.9, p. 154; closed and bounded). Player `i`'s set of subgame perfect
equilibrium payoffs in the δ-discounted game is compact (finite action sets). -/
theorem claim_8_9_c_isCompact [Finite ι] [DecidableEq ι] [∀ i, Finite (A i)]
    (u : ι → Profile A → ℝ) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (i : ι) :
    IsCompact {x : ℝ | ∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧ discValue δ u s i = x} := by
  have hK := (lemma_153_3_isCompact u h0 h1).image (continuous_apply i)
  convert hK using 1
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨fun j => discValue δ u s j, ⟨s, hs, fun _ => rfl⟩, rfl⟩
  · rintro ⟨w, ⟨s, hs, hw⟩, rfl⟩
    exact ⟨s, hs, hw i⟩

/-- **Claim** (O&R, §8.9, p. 154). If the δ-discounted game has a subgame perfect equilibrium
(an assumption the book leaves implicit), then each player `i`'s set of subgame perfect
equilibrium payoffs has a minimum `m(i)`, attained by some subgame perfect equilibrium (whose
outcome is the book's `(a(i)ᵗ)`). Finite action sets. -/
theorem claim_8_9_c [Finite ι] [DecidableEq ι] [∀ i, Finite (A i)] (u : ι → Profile A → ℝ)
    {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (hne : ∃ s : RProfile A, IsSPE (discPrefers δ) u s)
    (i : ι) : ∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧
      ∀ s' : RProfile A, IsSPE (discPrefers δ) u s' → discValue δ u s i ≤ discValue δ u s' i := by
  obtain ⟨M, hu⟩ := def_8_3_a_finite u
  let _ : ∀ i, TopologicalSpace (A i) := fun _ => ⊥
  have _ : ∀ i, DiscreteTopology (A i) := fun _ => ⟨rfl⟩
  obtain ⟨s, hs, hmin⟩ := (pc_isCompact_isSPE u h0 h1).exists_isMinOn hne
    (pc_continuous_discValue hu h0 h1 i).continuousOn
  exact ⟨s, hs, fun s' hs' => hmin hs'⟩

/-- **Claim** (O&R, §8.9, p. 154; "it has a minimum, which we denote `m(i)`"). If a subgame
perfect equilibrium exists, player `i`'s set of subgame perfect equilibrium payoffs has a least
element `m(i)` (finite action sets). -/
theorem claim_8_9_c_isLeast [Finite ι] [DecidableEq ι] [∀ i, Finite (A i)]
    (u : ι → Profile A → ℝ) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    (hne : ∃ s : RProfile A, IsSPE (discPrefers δ) u s) (i : ι) :
    ∃ m, IsLeast {x : ℝ | ∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧ discValue δ u s i = x}
      m := by
  obtain ⟨s, hs, hmin⟩ := claim_8_9_c u h0 h1 hne i
  exact ⟨_, ⟨s, hs, rfl⟩, by rintro _ ⟨s', hs', rfl⟩; exact hmin s' hs'⟩

/-! ## The existence assumption behind `m(i)`: Matching Pennies -/

/-- Matching Pennies payoffs lie in `[-1, 1]`. -/
theorem mpU_abs_le (i : Fin 2) (a : Profile (fun _ : Fin 2 => Fin 2)) : |mpU i a| ≤ 1 := by
  obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, a = prof2 x y := ⟨a 0, a 1, eq_prof2 a⟩
  fin_cases i <;> fin_cases x <;> fin_cases y <;>
    norm_num [mpU, matchingPenniesPayoff, matchingPenniesU₁, matchingPenniesU₂]

/-- In every outcome of Matching Pennies some player gets `-1` and could get `1` by changing his
action alone. -/
theorem mpU_loser (a : Profile (fun _ : Fin 2 => Fin 2)) :
    ∃ (i : Fin 2) (b : Fin 2), mpU i a = -1 ∧ mpU i (Function.update a i b) = 1 := by
  obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, a = prof2 x y := ⟨a 0, a 1, eq_prof2 a⟩
  fin_cases x <;> fin_cases y
  · exact ⟨1, 1, by norm_num [mpU, matchingPenniesPayoff, matchingPenniesU₂],
      by norm_num [mpU, matchingPenniesPayoff, matchingPenniesU₂]⟩
  · exact ⟨0, 1, by norm_num [mpU, matchingPenniesPayoff, matchingPenniesU₁],
      by norm_num [mpU, matchingPenniesPayoff, matchingPenniesU₁]⟩
  · exact ⟨0, 0, by norm_num [mpU, matchingPenniesPayoff, matchingPenniesU₁],
      by norm_num [mpU, matchingPenniesPayoff, matchingPenniesU₁]⟩
  · exact ⟨1, 0, by norm_num [mpU, matchingPenniesPayoff, matchingPenniesU₂],
      by norm_num [mpU, matchingPenniesPayoff, matchingPenniesU₂]⟩

/-- **Claim** (O&R, §8.9, p. 154; the implicit existence assumption of `m(i)`). A subgame perfect
equilibrium in pure strategies need not exist: in the δ-discounted infinitely repeated Matching
Pennies with `0 ≤ δ < 1/2` no strategy profile is a subgame perfect equilibrium (the loser of
the first period gains `2` by a one-period deviation and loses at most `2δ/(1 − δ) < 2` later),
so the set of subgame perfect equilibrium payoffs is empty and has no minimum. -/
theorem claim_8_9_c_no_spe {δ : ℝ} (h0 : 0 ≤ δ) (hδ : δ < 1 / 2)
    (s : RProfile (fun _ : Fin 2 => Fin 2)) : ¬ IsSPE (discPrefers δ) mpU s := by
  intro hs
  have h1 : δ < 1 := by linarith
  rw [lemma_153_1_value mpU_abs_le h0 h1] at hs
  obtain ⟨i, b, hlose, hwin⟩ := mpU_loser (play s [])
  have key := hs [] i b
  rw [hwin] at key
  have hbd : ∀ g, BoundedStream (stream mpU s g i) := fun g => ⟨1, fun _ => mpU_abs_le i _⟩
  have hlo : ∀ g, -1 ≤ discPayoff δ (stream mpU s g i) := fun g =>
    le_discPayoff h0 h1 (hbd g) fun _ => (abs_le.1 (mpU_abs_le i _)).1
  have hhi : ∀ g, discPayoff δ (stream mpU s g i) ≤ 1 := fun g =>
    (discPayoff_mono h0 h1 (hbd g) (boundedStream_const 1)
      fun _ => (abs_le.1 (mpU_abs_le i _)).2).trans (discPayoff_const h0 h1 1).le
  have hdec := discPayoff_head h0 h1 (hbd [])
  have e0 : stream mpU s [] i 0 = -1 := hlose
  have e1 : (fun t => stream mpU s [] i (t + 1)) = stream mpU s [play s []] i := rfl
  rw [e0, e1] at hdec
  have hT : discPayoff δ (stream mpU s [] i) = (1 - δ) * ∑' n, δ ^ n * stream mpU s [] i n := rfl
  have hT' : discPayoff δ (stream mpU s ([] ++ [Function.update (play s []) i b]) i) =
      (1 - δ) * ∑' n, δ ^ n * stream mpU s ([] ++ [Function.update (play s []) i b]) i n := rfl
  have hpos : 0 < 1 - δ := by linarith
  have k2 := mul_le_mul_of_nonneg_left key hpos.le
  have l1 := mul_le_mul_of_nonneg_left (hhi [play s []]) h0
  have l2 := mul_le_mul_of_nonneg_left (hlo ([] ++ [Function.update (play s []) i b])) h0
  rw [hT'] at l2
  rw [hT] at hdec
  nlinarith

/-! ## Proposition 154.1: simple strategy profiles (penal codes) -/

/-- The states of the machine of Proposition 154.1: `inl t` is `Norm_{t+1}` and `inr (j, t)` is
`P(j, t + 1)`. -/
abbrev PCState (ι : Type*) := ℕ ⊕ (ι × ℕ)

/-- The outcome prescribed in a state: `aᵗ` in `Norm_t`, `a(j)ᵗ` in `P(j, t)`. -/
def pcTarget (p : ℕ → Profile A) (q : ι → ℕ → Profile A) : PCState ι → Profile A
  | .inl t => p t
  | .inr (j, t) => q j t

/-- The next state when nobody deviates alone: `Norm_t → Norm_{t+1}`, `P(j, t) → P(j, t + 1)`. -/
def pcNext : PCState ι → PCState ι
  | .inl t => .inl (t + 1)
  | .inr (j, t) => .inr (j, t + 1)

/-- The transition function of Proposition 154.1 (common to all players): move to `P(j, 1)` if
exactly one player `j` deviated from the prescribed outcome, otherwise to the next state. -/
noncomputable def pcTrans (p : ℕ → Profile A) (q : ι → ℕ → Profile A) (σ : PCState ι)
    (b : Profile A) : PCState ι :=
  (aloneDeviant (pcTarget p q σ) b).elim (pcNext σ) fun j => .inr (j, 0)

/-- **The machine of Proposition 154.1** (O&R, p. 154) for player `i`: states `Norm_t`, `P(j, t)`,
initial state `Norm_1`, output `aᵗᵢ` / `a(j)ᵗᵢ`, transitions `pcTrans`. Here `p` is the outcome
path `(aᵗ)` and `q j` the path `(a(j)ᵗ)`. -/
noncomputable def pcMachine (p : ℕ → Profile A) (q : ι → ℕ → Profile A) (i : ι) :
    RMachine A i (PCState ι) where
  init := .inl 0
  out σ := pcTarget p q σ i
  trans := pcTrans p q

/-- The simple strategy profile of Proposition 154.1 (each player uses `pcMachine`). -/
noncomputable def pcProfile (p : ℕ → Profile A) (q : ι → ℕ → Profile A) : RProfile A :=
  execProfile (pcMachine p q)

/-- The (common) state of the machines after the history `h`. -/
noncomputable def pcState (p : ℕ → Profile A) (q : ι → ℕ → Profile A) (h : RHist A) :
    PCState ι :=
  h.foldl (pcTrans p q) (.inl 0)

theorem pcMachine_state (p : ℕ → Profile A) (q : ι → ℕ → Profile A) (i : ι) (h : RHist A) :
    (pcMachine p q i).state h = pcState p q h := rfl

theorem pcProfile_apply (p : ℕ → Profile A) (q : ι → ℕ → Profile A) (i : ι) (h : RHist A) :
    pcProfile p q i h = pcTarget p q (pcState p q h) i := rfl

/-- Each machine executes its component of the simple strategy profile. -/
theorem pcMachine_executes (p : ℕ → Profile A) (q : ι → ℕ → Profile A) (i : ι) :
    (pcMachine p q i).Executes (pcProfile p q i) := fun _ => rfl

theorem play_pcProfile (p : ℕ → Profile A) (q : ι → ℕ → Profile A) (h : RHist A) :
    play (pcProfile p q) h = pcTarget p q (pcState p q h) := rfl

theorem pcState_append_singleton (p : ℕ → Profile A) (q : ι → ℕ → Profile A) (h : RHist A)
    (b : Profile A) : pcState p q (h ++ [b]) = pcTrans p q (pcState p q h) b := by
  simp [pcState, List.foldl_append]

/-- If nobody deviates the machines move to the next state. -/
theorem pcTrans_conform (p : ℕ → Profile A) (q : ι → ℕ → Profile A) (σ : PCState ι) :
    pcTrans p q σ (pcTarget p q σ) = pcNext σ := by
  unfold pcTrans
  rw [aloneDeviant_self]
  rfl

/-- After a lone deviation by `j` the machines move to `P(j, 1)`, whatever the current state. -/
theorem pcTrans_of_aloneDeviant (p : ℕ → Profile A) (q : ι → ℕ → Profile A) {σ : PCState ι}
    {b : Profile A} {j : ι} (hd : aloneDeviant (pcTarget p q σ) b = some j) :
    pcTrans p q σ b = .inr (j, 0) := by
  unfold pcTrans
  rw [hd]
  rfl

/-- A one-period deviation by `i` leads to `P(i, 1)`. -/
theorem pcTrans_dev [DecidableEq ι] (p : ℕ → Profile A) (q : ι → ℕ → Profile A)
    {σ : PCState ι} {i : ι} {b : A i} (hb : b ≠ pcTarget p q σ i) :
    pcTrans p q σ (Function.update (pcTarget p q σ) i b) = .inr (i, 0) :=
  pcTrans_of_aloneDeviant p q (aloneDeviant_eq_some (by rw [Function.update_self]; exact hb)
    fun _ hk => Function.update_of_ne hk _ _)

theorem pcNext_iterate_inl (t n : ℕ) : pcNext^[n] (.inl t : PCState ι) = .inl (t + n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

theorem pcNext_iterate_inr (j : ι) (t n : ℕ) :
    pcNext^[n] (.inr (j, t) : PCState ι) = .inr (j, t + n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

/-- The path after any history: the prescribed outcomes along the conforming run from the
current state. -/
theorem pathFrom_pcProfile (p : ℕ → Profile A) (q : ι → ℕ → Profile A) (h : RHist A) (t : ℕ) :
    pathFrom (pcProfile p q) h t = pcTarget p q (pcNext^[t] (pcState p q h)) := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih =>
    rw [pathFrom_succ, ih, pcState_append_singleton, play_pcProfile, pcTrans_conform,
      Function.iterate_succ_apply]

/-- The simple strategy profile generates the path `(aᵗ)`. -/
theorem outcome_pcProfile (p : ℕ → Profile A) (q : ι → ℕ → Profile A) :
    outcome (pcProfile p q) = p := by
  funext t
  rw [outcome, pathFrom_pcProfile]
  change pcTarget p q (pcNext^[t] (.inl 0)) = p t
  rw [pcNext_iterate_inl, zero_add]
  rfl

/-- The feature of the simple strategies stressed on p. 153: after a lone deviation by `j`, from
any state, the subsequent sequence of outcomes is `(a(j)ᵗ)`; it depends only on the identity of
the deviant, not on the history that preceded the deviation. -/
theorem pathFrom_pcProfile_of_aloneDeviant (p : ℕ → Profile A) (q : ι → ℕ → Profile A)
    (h : RHist A) {b : Profile A} {j : ι}
    (hd : aloneDeviant (pcTarget p q (pcState p q h)) b = some j) :
    pathFrom (pcProfile p q) (h ++ [b]) = q j := by
  funext t
  rw [pathFrom_pcProfile, pcState_append_singleton, pcTrans_of_aloneDeviant p q hd,
    pcNext_iterate_inr, zero_add]
  rfl

/-! ### The one-deviation check -/

/-- The path of `s` after its own first `t` periods is its outcome path from period `t` on. -/
theorem pathFrom_histFrom (s : RProfile A) (h : RHist A) (t n : ℕ) :
    pathFrom s (histFrom s h t) n = pathFrom s h (t + n) := by
  induction t generalizing h with
  | zero => rw [Nat.zero_add]; rfl
  | succ t ih => rw [histFrom_succ, ih, show t + 1 + n = (t + n) + 1 by omega, pathFrom_succ]

/-- In a subgame perfect equilibrium `s`, at period `t` of its outcome path no player gains by a
one-period deviation (Lemma 153.1 at the history of the first `t` outcomes). -/
theorem pc_support [DecidableEq ι] {u : ι → Profile A → ℝ} {M δ : ℝ} (hu : ∀ i a, |u i a| ≤ M)
    (h0 : 0 ≤ δ) (h1 : δ < 1) {s : RProfile A} (hs : IsSPE (discPrefers δ) u s) (t : ℕ) (i : ι)
    (b : A i) :
    u i (Function.update (outcome s t) i b) + δ * ∑' n, δ ^ n *
        stream u s (histFrom s [] t ++ [Function.update (outcome s t) i b]) i n ≤
      ∑' n, δ ^ n * u i (outcome s (t + n)) := by
  have key := (lemma_153_1_value hu h0 h1 s).1 hs (histFrom s [] t) i b
  have hp : play s (histFrom s [] t) = outcome s t := rfl
  rw [hp] at key
  refine key.trans (le_of_eq (tsum_congr fun n => ?_))
  unfold stream outcome
  rw [pathFrom_histFrom]

/-- If the path `r` gives player `j` a payoff no larger than any subgame perfect equilibrium,
then it gives him no more than the continuation of any subgame perfect equilibrium after any
history (claim 8.9 (d): continuations of equilibria are equilibria). -/
theorem pc_lower [DecidableEq ι] {u : ι → Profile A → ℝ} {δ : ℝ} (h1 : δ < 1) {j : ι}
    {r : ℕ → Profile A} (hmin : ∀ s' : RProfile A, IsSPE (discPrefers δ) u s' →
      discPayoff δ (fun n => u j (r n)) ≤ discValue δ u s' j)
    {s : RProfile A} (hs : IsSPE (discPrefers δ) u s) (g : RHist A) :
    ∑' n, δ ^ n * u j (r n) ≤ ∑' n, δ ^ n * stream u s g j n := by
  have key := hmin (cont s g) (claim_8_9_d hs g).1
  have e : discValue δ u (cont s g) j = discPayoff δ (stream u s g j) := by
    unfold discValue
    rw [stream_cont, List.append_nil]
  rw [e] at key
  unfold discPayoff at key
  exact le_of_mul_le_mul_left key (by linarith)

/-- The value of a state is the current payoff plus `δ` times the value of the next state. -/
theorem pc_tsum_head {u : ι → Profile A → ℝ} {M δ : ℝ} (hu : ∀ i a, |u i a| ≤ M) (h0 : 0 ≤ δ)
    (h1 : δ < 1) (p : ℕ → Profile A) (q : ι → ℕ → Profile A) (i : ι) (σ : PCState ι) :
    ∑' n, δ ^ n * u i (pcTarget p q (pcNext^[n] σ)) =
      u i (pcTarget p q σ) + δ * ∑' n, δ ^ n * u i (pcTarget p q (pcNext^[n] (pcNext σ))) := by
  have hs := summable_disc (v := fun n => u i (pcTarget p q (pcNext^[n] σ)))
    ⟨M, fun _ => hu i _⟩ h0 h1
  rw [hs.tsum_eq_zero_add, ← tsum_mul_left]
  simp only [pow_zero, one_mul, Function.iterate_zero_apply, Function.iterate_succ_apply]
  congr 1
  exact tsum_congr fun n => by rw [pow_succ]; ring

/-- **The simple strategy profile is a subgame perfect equilibrium** (Proposition 154.1, the
form with the paths `(a(j)ᵗ)` given). Bounded payoffs, `0 ≤ δ < 1`, any action sets. If `p` is
the outcome of a subgame perfect equilibrium, each `q j` is the outcome of a subgame perfect
equilibrium, and `q j` gives player `j` a payoff no larger than any subgame perfect equilibrium
does (so it is `m(j)`), then `pcProfile p q` is a subgame perfect equilibrium. -/
theorem pcProfile_isSPE [DecidableEq ι] {u : ι → Profile A → ℝ} {M δ : ℝ}
    (hu : ∀ i a, |u i a| ≤ M) (h0 : 0 ≤ δ) (h1 : δ < 1) {p : ℕ → Profile A}
    {q : ι → ℕ → Profile A} (hp : ∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧ outcome s = p)
    (hq : ∀ j, ∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧ outcome s = q j)
    (hmin : ∀ j (s : RProfile A), IsSPE (discPrefers δ) u s →
      discPayoff δ (fun n => u j (q j n)) ≤ discValue δ u s j) :
    IsSPE (discPrefers δ) u (pcProfile p q) := by
  rw [lemma_153_1_value hu h0 h1]
  intro h i b
  have hval : ∀ g : RHist A, ∑' n, δ ^ n * stream u (pcProfile p q) g i n =
      ∑' n, δ ^ n * u i (pcTarget p q (pcNext^[n] (pcState p q g))) :=
    fun g => tsum_congr fun n => by rw [stream, pathFrom_pcProfile]
  rw [hval, hval, play_pcProfile, pcState_append_singleton]
  have gen : ∀ σ : PCState ι, ∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧
      ∃ t, ∀ n, pcTarget p q (pcNext^[n] σ) = outcome s (t + n) := by
    intro σ
    rcases σ with t | ⟨j, t⟩
    · obtain ⟨s, hs, rfl⟩ := hp
      exact ⟨s, hs, t, fun n => by rw [pcNext_iterate_inl]; rfl⟩
    · obtain ⟨s, hs, hsq⟩ := hq j
      exact ⟨s, hs, t, fun n => by rw [pcNext_iterate_inr, hsq]; rfl⟩
  obtain ⟨s, hs, t, hst⟩ := gen (pcState p q h)
  by_cases hb : b = pcTarget p q (pcState p q h) i
  · subst hb
    rw [Function.update_eq_self, pcTrans_conform]
    exact (pc_tsum_head hu h0 h1 p q i _).ge
  · rw [pcTrans_dev p q hb]
    have hpen : ∑' n, δ ^ n * u i (pcTarget p q (pcNext^[n] (.inr (i, 0)))) =
        ∑' n, δ ^ n * u i (q i n) :=
      tsum_congr fun n => by rw [pcNext_iterate_inr, zero_add]; rfl
    have h00 : pcTarget p q (pcState p q h) = outcome s t := by
      simpa using hst 0
    have hrhs : ∑' n, δ ^ n * u i (pcTarget p q (pcNext^[n] (pcState p q h))) =
        ∑' n, δ ^ n * u i (outcome s (t + n)) :=
      tsum_congr fun n => by rw [hst]
    rw [hpen, hrhs, h00]
    have hsup := pc_support hu h0 h1 hs t i b
    have hlow := pc_lower h1 (hmin i) hs
      (histFrom s [] t ++ [Function.update (outcome s t) i b])
    nlinarith [mul_le_mul_of_nonneg_left hlow h0]

/-- **Proposition 154.1** (O&R, p. 154; the paths `(a(j)ᵗ)` given as hypotheses). Let `(aᵗ) = p`
be the outcome of a subgame perfect equilibrium of the δ-discounted infinitely repeated game and,
for each player `j`, let `(a(j)ᵗ) = q j` be the outcome of a subgame perfect equilibrium in which
`j`'s payoff is minimal among subgame perfect equilibria. Then the strategy profile in which each
player uses the machine `pcMachine p q` (states `Norm_t`, `P(j, t)`) is a subgame perfect
equilibrium with outcome `(aᵗ)`. Bounded payoffs and `0 ≤ δ < 1`; no finiteness is needed in
this form. -/
theorem proposition_154_1_given [DecidableEq ι] {u : ι → Profile A → ℝ} {M δ : ℝ}
    (hu : ∀ i a, |u i a| ≤ M) (h0 : 0 ≤ δ) (h1 : δ < 1) {p : ℕ → Profile A}
    {q : ι → ℕ → Profile A} (hp : ∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧ outcome s = p)
    (hq : ∀ j, ∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧ outcome s = q j)
    (hmin : ∀ j (s : RProfile A), IsSPE (discPrefers δ) u s →
      discPayoff δ (fun n => u j (q j n)) ≤ discValue δ u s j) :
    (∀ i, (pcMachine p q i).Executes (pcProfile p q i)) ∧
      IsSPE (discPrefers δ) u (pcProfile p q) ∧ outcome (pcProfile p q) = p :=
  ⟨pcMachine_executes p q, pcProfile_isSPE hu h0 h1 hp hq hmin, outcome_pcProfile p q⟩

/-- **Proposition 154.1** (O&R, p. 154; characterisation form, Abreu's penal codes). With the
paths `(a(j)ᵗ)` as in `proposition_154_1_given`, a path `(aᵗ)` is the outcome of some subgame
perfect equilibrium iff the simple strategy profile `pcProfile p q` is a subgame perfect
equilibrium (its outcome is always `(aᵗ)`). -/
theorem proposition_154_1_iff [DecidableEq ι] {u : ι → Profile A → ℝ} {M δ : ℝ}
    (hu : ∀ i a, |u i a| ≤ M) (h0 : 0 ≤ δ) (h1 : δ < 1) (p : ℕ → Profile A)
    {q : ι → ℕ → Profile A}
    (hq : ∀ j, ∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧ outcome s = q j)
    (hmin : ∀ j (s : RProfile A), IsSPE (discPrefers δ) u s →
      discPayoff δ (fun n => u j (q j n)) ≤ discValue δ u s j) :
    (∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧ outcome s = p) ↔
      IsSPE (discPrefers δ) u (pcProfile p q) := by
  refine ⟨fun hp => pcProfile_isSPE hu h0 h1 hp hq hmin, fun hs => ?_⟩
  exact ⟨pcProfile p q, hs, outcome_pcProfile p q⟩

/-- **Proposition 154.1** (O&R, p. 154; with Lemma 153.3, finite action sets). Let `(aᵗ)` be the
outcome of a subgame perfect equilibrium of the δ-discounted infinitely repeated game of a game
with finitely many players and finite action sets. Then there are paths `(a(j)ᵗ)`, each the
outcome of a subgame perfect equilibrium in which `j`'s payoff is the minimum `m(j)`
(claim 8.9 (c), from Lemma 153.3), such that the profile of machines `pcMachine` is a subgame
perfect equilibrium with outcome `(aᵗ)`. -/
theorem proposition_154_1 [Finite ι] [DecidableEq ι] [∀ i, Finite (A i)]
    (u : ι → Profile A → ℝ) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) {p : ℕ → Profile A}
    (hp : ∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧ outcome s = p) :
    ∃ q : ι → ℕ → Profile A, (∀ j, ∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧
        outcome s = q j ∧ ∀ s' : RProfile A, IsSPE (discPrefers δ) u s' →
          discValue δ u s j ≤ discValue δ u s' j) ∧
      (∀ i, (pcMachine p q i).Executes (pcProfile p q i)) ∧
      IsSPE (discPrefers δ) u (pcProfile p q) ∧ outcome (pcProfile p q) = p := by
  obtain ⟨M, hu⟩ := def_8_3_a_finite u
  choose r hr hrmin using claim_8_9_c u h0 h1 (hp.imp fun _ hs => hs.1)
  exact ⟨fun j => outcome (r j), fun j => ⟨r j, hr j, rfl, hrmin j⟩,
    proposition_154_1_given hu h0 h1 hp (fun j => ⟨r j, hr j, rfl⟩) fun j s hs => hrmin j s hs⟩

/-- **Claim** (O&R, §8.9, p. 153; the precise content of the section's roadmap). For any
discount factor, if the δ-discounted game (finitely many players, finite action sets) has a
subgame perfect equilibrium, then ONE family of punishment paths `(a(j)ᵗ)` supports every
subgame perfect equilibrium outcome: a path `(aᵗ)` is a subgame perfect equilibrium outcome iff
the simple strategy profile built from it and `(a(j)ᵗ)` is a subgame perfect equilibrium. After
any lone deviation the subsequent path depends only on the deviant
(`pathFrom_pcProfile_of_aloneDeviant`). -/
theorem claim_8_9_b [Finite ι] [DecidableEq ι] [∀ i, Finite (A i)] (u : ι → Profile A → ℝ)
    {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (hne : ∃ s : RProfile A, IsSPE (discPrefers δ) u s) :
    ∃ q : ι → ℕ → Profile A, ∀ p : ℕ → Profile A,
      (∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧ outcome s = p) ↔
        IsSPE (discPrefers δ) u (pcProfile p q) := by
  obtain ⟨M, hu⟩ := def_8_3_a_finite u
  choose r hr hrmin using claim_8_9_c u h0 h1 hne
  exact ⟨fun j => outcome (r j), fun p => proposition_154_1_iff hu h0 h1 p
    (fun j => ⟨r j, hr j, rfl⟩) fun j s hs => hrmin j s hs⟩

/-- **Proposition 154.1, an instance** (O&R, p. 154, in the Prisoner's Dilemma of Figure 134.1
with `1/3 ≤ δ < 1`). `(D, D)` forever is an equilibrium path giving each player his minimal
equilibrium payoff `1` (the minmax payoff), and `(C, C)` forever is an equilibrium path (grim
trigger, claim 8.1 (b)); so the simple strategy profile with target `(C, C)` forever and every
punishment path `(D, D)` forever is a subgame perfect equilibrium with outcome `(C, C)` forever. -/
theorem proposition_154_1_pd {δ : ℝ} (hδ : 1 / 3 ≤ δ) (h1 : δ < 1) :
    IsSPE (discPrefers δ) pdU (pcProfile (fun _ => (prof2 0 0 : PDOutcome))
        (fun (_ : Fin 2) _ => (prof2 1 1 : PDOutcome))) ∧
      outcome (pcProfile (fun _ => (prof2 0 0 : PDOutcome))
        (fun (_ : Fin 2) _ => (prof2 1 1 : PDOutcome))) = fun _ => prof2 0 0 := by
  have h0 : 0 ≤ δ := by linarith
  obtain ⟨M, hu⟩ := def_8_3_a_finite pdU
  refine (proposition_154_1_given hu h0 h1 ?_ ?_ ?_).2
  · exact ⟨grimProfile, (claim_8_1_b h0 h1).2 hδ,
      funext fun t => pathFrom_grimProfile_coop pdCoop_nil t⟩
  · exact fun _ => ⟨allDProfile, allDProfile_isSPE h0 h1, funext fun t => pathFrom_allDProfile [] t⟩
  · intro j s hs
    have hm := minimax_le_discPayoff hu h0 h1 hs [] j
    rw [(claim_8_5_i j).1.1] at hm
    simp only [pdU_dd, discPayoff_const h0 h1]
    exact hm

/-! ## Lemma 153.3 for compact action sets: outcome paths supported by punishments -/

/-- The outcome path `p` is supported by the punishment values `v` (unnormalised discounted
sums): at every period `t` no player `i` gains by a one-period deviation to `b` followed by a
continuation worth `v i` to him. -/
def PCSupported [DecidableEq ι] (u : ι → Profile A → ℝ) (δ : ℝ) (v : ι → ℝ)
    (p : ℕ → Profile A) : Prop :=
  ∀ (t : ℕ) (i : ι) (b : A i),
    u i (Function.update (p t) i b) + δ * v i ≤ ∑' n, δ ^ n * u i (p (t + n))

/-- The outcome of a subgame perfect equilibrium is supported by any punishment values `v` that
are no larger than every player's (unnormalised) value in every subgame perfect equilibrium. -/
theorem pcSupported_of_isSPE [DecidableEq ι] {u : ι → Profile A → ℝ} {M δ : ℝ}
    (hu : ∀ i a, |u i a| ≤ M) (h0 : 0 ≤ δ) (h1 : δ < 1) {v : ι → ℝ}
    (hv : ∀ i (s : RProfile A), IsSPE (discPrefers δ) u s →
      v i ≤ ∑' n, δ ^ n * u i (outcome s n))
    {s : RProfile A} (hs : IsSPE (discPrefers δ) u s) : PCSupported u δ v (outcome s) := by
  intro t i b
  have hsup := pc_support hu h0 h1 hs t i b
  have hlow := hv i _ (claim_8_9_d hs (histFrom s [] t ++
    [Function.update (outcome s t) i b])).1
  rw [(claim_8_9_d hs _).2] at hlow
  have hlow' : v i ≤ ∑' n, δ ^ n *
      stream u s (histFrom s [] t ++ [Function.update (outcome s t) i b]) i n := hlow
  nlinarith [mul_le_mul_of_nonneg_left hlow' h0]

/-- **Simple strategies from supported paths.** If the path `p` and every punishment path `q j`
are supported by the values `v`, and `q j` is worth at most `v j` to player `j`, the simple
strategy profile `pcProfile p q` of Proposition 154.1 is a subgame perfect equilibrium (bounded
payoffs, any action sets). -/
theorem pcProfile_isSPE_of_supported [DecidableEq ι] {u : ι → Profile A → ℝ} {M δ : ℝ}
    (hu : ∀ i a, |u i a| ≤ M) (h0 : 0 ≤ δ) (h1 : δ < 1) {v : ι → ℝ} {p : ℕ → Profile A}
    {q : ι → ℕ → Profile A} (hp : PCSupported u δ v p) (hq : ∀ j, PCSupported u δ v (q j))
    (hqv : ∀ j, ∑' n, δ ^ n * u j (q j n) ≤ v j) :
    IsSPE (discPrefers δ) u (pcProfile p q) := by
  rw [lemma_153_1_value hu h0 h1]
  intro h i b
  have hval : ∀ g : RHist A, ∑' n, δ ^ n * stream u (pcProfile p q) g i n =
      ∑' n, δ ^ n * u i (pcTarget p q (pcNext^[n] (pcState p q g))) :=
    fun g => tsum_congr fun n => by rw [stream, pathFrom_pcProfile]
  rw [hval, hval, play_pcProfile, pcState_append_singleton]
  have gen : ∀ σ : PCState ι, ∃ r : ℕ → Profile A, PCSupported u δ v r ∧
      ∃ t, ∀ n, pcTarget p q (pcNext^[n] σ) = r (t + n) := by
    intro σ
    rcases σ with t | ⟨j, t⟩
    · exact ⟨p, hp, t, fun n => by rw [pcNext_iterate_inl]; rfl⟩
    · exact ⟨q j, hq j, t, fun n => by rw [pcNext_iterate_inr]; rfl⟩
  obtain ⟨r, hr, t, hrt⟩ := gen (pcState p q h)
  by_cases hb : b = pcTarget p q (pcState p q h) i
  · subst hb
    rw [Function.update_eq_self, pcTrans_conform]
    exact (pc_tsum_head hu h0 h1 p q i _).ge
  · rw [pcTrans_dev p q hb]
    have hpen : ∑' n, δ ^ n * u i (pcTarget p q (pcNext^[n] (.inr (i, 0)))) =
        ∑' n, δ ^ n * u i (q i n) :=
      tsum_congr fun n => by rw [pcNext_iterate_inr, zero_add]; rfl
    have h00 : pcTarget p q (pcState p q h) = r t := by
      simpa using hrt 0
    have hrhs : ∑' n, δ ^ n * u i (pcTarget p q (pcNext^[n] (pcState p q h))) =
        ∑' n, δ ^ n * u i (r (t + n)) :=
      tsum_congr fun n => by rw [hrt]
    rw [hpen, hrhs, h00]
    have key := hr t i b
    nlinarith [mul_le_mul_of_nonneg_left (hqv i) h0]

/-- The discounted sum of a player's payoffs along a path from period `t` on is continuous in
the path (product topology on `ℕ → ∏ᵢ Aᵢ`; continuous bounded stage payoffs). -/
theorem pcc_continuous_tail [∀ i, TopologicalSpace (A i)] {u : ι → Profile A → ℝ} {M δ : ℝ}
    (hu : ∀ i a, |u i a| ≤ M) (hc : ∀ i, Continuous (u i)) (h0 : 0 ≤ δ) (h1 : δ < 1) (i : ι)
    (t : ℕ) : Continuous fun p : ℕ → Profile A => ∑' n, δ ^ n * u i (p (t + n)) := by
  refine continuous_tsum (u := fun n => δ ^ n * M)
    (fun n => continuous_const.mul ((hc i).comp (continuous_apply (t + n))))
    ((summable_geometric_of_lt_one h0 h1).mul_right M) fun n p => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_left (hu i _) (pow_nonneg h0 n)

/-- The set of paths supported by fixed punishment values is closed in the product topology. -/
theorem pcc_isClosed_supported [DecidableEq ι] [∀ i, TopologicalSpace (A i)]
    {u : ι → Profile A → ℝ} {M δ : ℝ} (hu : ∀ i a, |u i a| ≤ M) (hc : ∀ i, Continuous (u i))
    (h0 : 0 ≤ δ) (h1 : δ < 1) (v : ι → ℝ) : IsClosed {p | PCSupported u δ v p} := by
  have e : {p | PCSupported u δ v p} = ⋂ (t : ℕ) (i : ι) (b : A i),
      {p : ℕ → Profile A | u i (Function.update (p t) i b) + δ * v i ≤
        ∑' n, δ ^ n * u i (p (t + n))} := by
    ext p
    simp [PCSupported]
  rw [e]
  exact isClosed_iInter fun t => isClosed_iInter fun i => isClosed_iInter fun b =>
    isClosed_le (((hc i).comp ((continuous_apply t).update i continuous_const)).add
      continuous_const) (pcc_continuous_tail hu hc h0 h1 i t)

/-- **Penal codes for compact action sets** (Abreu 1988; O&R §8.9 with compact `Aᵢ` and
continuous `uᵢ`). If the δ-discounted game has a subgame perfect equilibrium, there are paths
`q j`, each the outcome of a subgame perfect equilibrium giving `j` his least subgame perfect
equilibrium payoff, such that a path is a subgame perfect equilibrium outcome iff it is supported
by the punishment values `∑ₙ δⁿ uⱼ(q j n)`. The proof minimises over the closure of the set of
equilibrium outcome paths, which is compact in `ℕ → ∏ᵢ Aᵢ`. -/
theorem pcc_exists_penalCode [Finite ι] [DecidableEq ι] [∀ i, TopologicalSpace (A i)]
    [∀ i, CompactSpace (A i)] {u : ι → Profile A → ℝ} (hc : ∀ i, Continuous (u i)) {δ : ℝ}
    (h0 : 0 ≤ δ) (h1 : δ < 1) (hne : ∃ s : RProfile A, IsSPE (discPrefers δ) u s) :
    ∃ q : ι → ℕ → Profile A, (∀ j, ∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧
        outcome s = q j) ∧
      (∀ j (s : RProfile A), IsSPE (discPrefers δ) u s →
        discPayoff δ (fun n => u j (q j n)) ≤ discValue δ u s j) ∧
      ∀ p : ℕ → Profile A, (∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧ outcome s = p) ↔
        PCSupported u δ (fun j => ∑' n, δ ^ n * u j (q j n)) p := by
  obtain ⟨M, hu⟩ := def_8_3_a u hc
  set P : Set (ℕ → Profile A) := {p | ∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧
    outcome s = p} with hP
  have hK : IsCompact (closure P) := isClosed_closure.isCompact
  obtain ⟨s₀, hs₀⟩ := hne
  have hKne : (closure P).Nonempty := ⟨outcome s₀, subset_closure ⟨s₀, hs₀, rfl⟩⟩
  have hW : ∀ i, Continuous fun p : ℕ → Profile A => ∑' n, δ ^ n * u i (p n) := fun i => by
    simpa using pcc_continuous_tail hu hc h0 h1 i 0
  have hmin := fun i => hK.exists_isMinOn hKne (hW i).continuousOn
  choose q hqK hqmin using hmin
  set v : ι → ℝ := fun j => ∑' n, δ ^ n * u j (q j n) with hvdef
  have hvP : ∀ i (s : RProfile A), IsSPE (discPrefers δ) u s →
      v i ≤ ∑' n, δ ^ n * u i (outcome s n) :=
    fun i s hs => hqmin i (subset_closure ⟨s, hs, rfl⟩)
  have hPS : P ⊆ {p | PCSupported u δ v p} := by
    rintro _ ⟨s, hs, rfl⟩
    exact pcSupported_of_isSPE hu h0 h1 hvP hs
  have hKS : closure P ⊆ {p | PCSupported u δ v p} :=
    closure_minimal hPS (pcc_isClosed_supported hu hc h0 h1 v)
  have hqS : ∀ j, PCSupported u δ v (q j) := fun j => hKS (hqK j)
  have hall : ∀ p, PCSupported u δ v p →
      ∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧ outcome s = p := fun p hp =>
    ⟨pcProfile p q, pcProfile_isSPE_of_supported hu h0 h1 hp hqS (fun _ => le_rfl),
      outcome_pcProfile p q⟩
  refine ⟨q, fun j => hall (q j) (hqS j), fun j s hs => ?_, fun p => ⟨?_, hall p⟩⟩
  · exact mul_le_mul_of_nonneg_left (hvP j s hs) (by linarith)
  · rintro ⟨s, hs, rfl⟩
    exact pcSupported_of_isSPE hu h0 h1 hvP hs

/-- **Lemma 153.3** (O&R, p. 153; compactness form, compact action sets). With finitely many
players, compact action sets and continuous stage payoffs, the set of subgame perfect equilibrium
payoff profiles of the δ-discounted infinitely repeated game is compact (`0 ≤ δ < 1`): it is the
image of the compact set of supported outcome paths (`pcc_exists_penalCode`). -/
theorem lemma_153_3_isCompact_compact [Finite ι] [DecidableEq ι] [∀ i, TopologicalSpace (A i)]
    [∀ i, CompactSpace (A i)] {u : ι → Profile A → ℝ} (hc : ∀ i, Continuous (u i)) {δ : ℝ}
    (h0 : 0 ≤ δ) (h1 : δ < 1) : IsCompact {w : ι → ℝ | IsSPEPayoff δ u w} := by
  by_cases hne : ∃ s : RProfile A, IsSPE (discPrefers δ) u s
  · obtain ⟨M, hu⟩ := def_8_3_a u hc
    obtain ⟨q, -, -, hiff⟩ := pcc_exists_penalCode hc h0 h1 hne
    have hS := (pcc_isClosed_supported hu hc h0 h1
      (fun j => ∑' n, δ ^ n * u j (q j n))).isCompact
    have hImg := hS.image (f := fun p i => (1 - δ) * ∑' n, δ ^ n * u i (p n))
      (continuous_pi fun i => continuous_const.mul (by
        simpa using pcc_continuous_tail hu hc h0 h1 i 0))
    convert hImg using 1
    ext w
    constructor
    · rintro ⟨s, hs, hw⟩
      exact ⟨outcome s, (hiff _).1 ⟨s, hs, rfl⟩, funext fun i => hw i⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨s, hs, rfl⟩ := (hiff p).2 hp
      exact ⟨s, hs, fun i => rfl⟩
  · convert isCompact_empty
    ext w
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨s, hs, -⟩
    exact hne ⟨s, hs⟩

/-- **Lemma 153.3** (O&R, p. 153; closedness form, compact action sets). -/
theorem lemma_153_3_isClosed_compact [Finite ι] [DecidableEq ι] [∀ i, TopologicalSpace (A i)]
    [∀ i, CompactSpace (A i)] {u : ι → Profile A → ℝ} (hc : ∀ i, Continuous (u i)) {δ : ℝ}
    (h0 : 0 ≤ δ) (h1 : δ < 1) : IsClosed {w : ι → ℝ | IsSPEPayoff δ u w} :=
  (lemma_153_3_isCompact_compact hc h0 h1).isClosed

/-- **Lemma 153.3** (O&R, p. 153; as stated in the book: compact action sets, continuous
payoffs, finitely many players). For a fixed `δ`, the limit `w*` of a sequence `(wᵏ)` of subgame
perfect equilibrium payoff profiles of the δ-discounted infinitely repeated game is a subgame
perfect equilibrium payoff profile. The proof works with outcome paths (Abreu's penal codes)
rather than the book's diagonal construction over strategies. -/
theorem lemma_153_3_compact [Finite ι] [DecidableEq ι] [∀ i, TopologicalSpace (A i)]
    [∀ i, CompactSpace (A i)] {u : ι → Profile A → ℝ} (hc : ∀ i, Continuous (u i)) {δ : ℝ}
    (h0 : 0 ≤ δ) (h1 : δ < 1) (w : ℕ → ι → ℝ) (wstar : ι → ℝ)
    (hw : ∀ k, IsSPEPayoff δ u (w k)) (hlim : Filter.Tendsto w Filter.atTop (nhds wstar)) :
    IsSPEPayoff δ u wstar :=
  (lemma_153_3_isClosed_compact hc h0 h1).mem_of_tendsto hlim (Filter.Eventually.of_forall hw)

/-- **Claim** (O&R, §8.9, p. 154; compact action sets). If the δ-discounted game has a subgame
perfect equilibrium, each player `i`'s set of subgame perfect equilibrium payoffs has a minimum
`m(i)`, attained by some subgame perfect equilibrium (compact `Aᵢ`, continuous `uᵢ`). -/
theorem claim_8_9_c_compact [Finite ι] [DecidableEq ι] [∀ i, TopologicalSpace (A i)]
    [∀ i, CompactSpace (A i)] {u : ι → Profile A → ℝ} (hc : ∀ i, Continuous (u i)) {δ : ℝ}
    (h0 : 0 ≤ δ) (h1 : δ < 1) (hne : ∃ s : RProfile A, IsSPE (discPrefers δ) u s) (i : ι) :
    ∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧
      ∀ s' : RProfile A, IsSPE (discPrefers δ) u s' → discValue δ u s i ≤ discValue δ u s' i := by
  obtain ⟨q, hq, hmin, -⟩ := pcc_exists_penalCode hc h0 h1 hne
  obtain ⟨s, hs, hsq⟩ := hq i
  refine ⟨s, hs, fun s' hs' => ?_⟩
  change discPayoff δ (fun n => u i (outcome s n)) ≤ _
  rw [hsq]
  exact hmin i s' hs'

/-- **Proposition 154.1** (O&R, p. 154; compact action sets, continuous payoffs). Let `(aᵗ)` be
the outcome of a subgame perfect equilibrium. Then there are paths `(a(j)ᵗ)`, each the outcome
of a subgame perfect equilibrium in which `j`'s payoff is the minimum `m(j)`, such that the
profile of machines `pcMachine` is a subgame perfect equilibrium with outcome `(aᵗ)`. -/
theorem proposition_154_1_compact [Finite ι] [DecidableEq ι] [∀ i, TopologicalSpace (A i)]
    [∀ i, CompactSpace (A i)] {u : ι → Profile A → ℝ} (hc : ∀ i, Continuous (u i)) {δ : ℝ}
    (h0 : 0 ≤ δ) (h1 : δ < 1) {p : ℕ → Profile A}
    (hp : ∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧ outcome s = p) :
    ∃ q : ι → ℕ → Profile A, (∀ j, ∃ s : RProfile A, IsSPE (discPrefers δ) u s ∧
        outcome s = q j ∧ ∀ s' : RProfile A, IsSPE (discPrefers δ) u s' →
          discValue δ u s j ≤ discValue δ u s' j) ∧
      (∀ i, (pcMachine p q i).Executes (pcProfile p q i)) ∧
      IsSPE (discPrefers δ) u (pcProfile p q) ∧ outcome (pcProfile p q) = p := by
  obtain ⟨M, hu⟩ := def_8_3_a u hc
  obtain ⟨q, hq, hmin, -⟩ := pcc_exists_penalCode hc h0 h1 (hp.imp fun _ hs => hs.1)
  refine ⟨q, fun j => ?_, proposition_154_1_given hu h0 h1 hp hq hmin⟩
  obtain ⟨s, hs, hsq⟩ := hq j
  refine ⟨s, hs, hsq, fun s' hs' => ?_⟩
  change discPayoff δ (fun n => u j (outcome s n)) ≤ _
  rw [hsq]
  exact hmin j s' hs'

end OR.RepeatedGames
