/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORRepeatedGames.NashFolk

/-!
# Punishing for a limited length of time: a perfect folk theorem for the limit of means

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 8, §8.6 "Punishing for a Limited
Length of Time: A Perfect Folk Theorem for the Limit of Means Criterion" (pp. 146-149), with
claim 8.2 (b) and claim 8.5 (h). Book period `t = 1, 2, …` is Lean index `t = 0, 1, …`.

## The averaging lemma
The limit of means criterion has no one-deviation principle, so the proof of Proposition 146.2
(left to the reader in the book) handles arbitrary deviations, in finitely or infinitely many
periods, by blocks: `sum_le_of_blocks` bounds the partial sums of a stream that splits into
blocks of bounded length with nonpositive block sums, and `not_lomPrefers_of_blocks` turns this
into "not preferred under the limit of means" (`hasLoMPayoff_of_blocks`: exact blocks give the
limit of means payoff).

## Proposition 146.2
* The machine (pp. 147-148): states `PFState` (`(Norm_k, d)` and `P(j, t)`), `pfTrans`
  (common to all players; `aloneDeviant` detects a lone deviant), `pfOut`, `pfMachine`,
  `pfProfile`; footnote 2 (`def_8_6_c`, `bookMod`); `g*` (`maxGain`) and `m*` (`claim_8_6_b`).
* Runs: `pf_punish_run`, `pf_norm_run`, `pf_reach` (back in `(Norm_1, 0)` within `γ + m*`
  periods whatever happens), `pf_conform_run` (the cycle repeats), `pf_dev_cycle` and
  `pf_dev_block` (a deviant's total over a cycle with his deviation and the `m*` punishment
  periods is at most `(γ + m*) wᵢ`, because `γ g* + m* vᵢ ≤ m* wᵢ`).
* `claim_8_6_d` (payoff profile `w` after every history), `pfProfile_isSPE`,
  `proposition_146_2_machine`, `proposition_146_2`, `claim_8_5_h` (the profile is also a Nash
  equilibrium proving Proposition 144.3), `claim_8_2_b` (the Prisoner's Dilemma).

## `G₂` (Figure 146.1)
`claim_8_6_f` (`v = (1, 1)`, `g* = 2`, `m* = 2` and not `1`; the profile `gTwoPF` plays `(A, A)`
and punishes for two periods), `claim_8_6_g` (an SPE under the limit of means, not under the
overtaking or discounting criteria) and `claim_8_6_g_streams` (the book's comparison of
`(1, 1, 2, 2, …)` with `(0, 0, 2, 2, …)`).

## Exercise 148.1 (long- and short-lived players)
`IsLongShortSPE` (the game: the long-lived player 1 uses the limit of means, the short-lived
player of each period his stage payoff), `isLongShortSPE_iff` (short-lived players best-respond
after every history); `exercise_148_1_a` (Prisoner's Dilemma: the SPE are the profiles in which
short-lived players always play `D` and player 1 plays `C` with lower density `0` after every
history), `exercise_148_1_a_payoff` (player 1's payoff is `1`; examples); `exercise_148_1_b`
(modified game: every rational `x ∈ [1, 3]` is player 1's payoff in some SPE).

Departures: the machine's state set contains the `|N|` unreachable states `(Norm_1, j)`; `m*`
need not be a multiple of `γ` (`pfProfile_isSPE` takes any `m* ≥ 1` with
`γ g + m* vᵢ ≤ m* wᵢ`); Exercise 148.1 (a) is answered precisely (corrections file).
-/

namespace OR.RepeatedGames

open OR.StrategicGames OR.PerfectInformation MWG.MarketPower

variable {ι : Type*} {A : ι → Type*}

/-! ## An averaging lemma for streams made of blocks -/

/-- **Block lemma.** Let `d` be a bounded stream (`|d t| ≤ D`) and `good` a set of periods such
that some good period comes within the first `L` periods and from every good period `t` a block
of length `1 ≤ ℓ ≤ L` with sum `≤ 0` leads to the next good period `t + ℓ`. Then all partial sums
of `d` are at most `2 L D`. -/
theorem sum_le_of_blocks {d : ℕ → ℝ} {D : ℝ} {L : ℕ} {good : ℕ → Prop}
    (hd : ∀ t, |d t| ≤ D) (h0 : ∃ t₀, t₀ ≤ L ∧ good t₀)
    (hstep : ∀ t, good t → ∃ ℓ, 1 ≤ ℓ ∧ ℓ ≤ L ∧ good (t + ℓ) ∧
      ∑ s ∈ Finset.Ico t (t + ℓ), d s ≤ 0) (T : ℕ) :
    ∑ s ∈ Finset.range T, d s ≤ 2 * L * D := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (hd 0)
  have hIco : ∀ a b, |∑ s ∈ Finset.Ico a b, d s| ≤ ((b - a : ℕ) : ℝ) * D := by
    intro a b
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun s _ => hd s).trans ?_
    simp
  have hrange : ∀ b, ∑ s ∈ Finset.range b, d s = ∑ s ∈ Finset.Ico 0 b, d s := by
    intro b
    rw [Finset.range_eq_Ico]
  have key : ∀ n, ∃ t, good t ∧ n ≤ t ∧ t ≤ n + L ∧ ∑ s ∈ Finset.range t, d s ≤ L * D := by
    intro n
    induction n with
    | zero =>
      obtain ⟨t₀, ht₀, hg⟩ := h0
      refine ⟨t₀, hg, Nat.zero_le _, by omega, ?_⟩
      rw [hrange]
      refine (le_abs_self _).trans ((hIco 0 t₀).trans ?_)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : t₀ - 0 ≤ L)) hD
    | succ n ih =>
      obtain ⟨t, hg, hnt, htn, hsum⟩ := ih
      by_cases hlt : n + 1 ≤ t
      · exact ⟨t, hg, hlt, by omega, hsum⟩
      · obtain ⟨ℓ, hℓ1, hℓL, hg', hblock⟩ := hstep t hg
        refine ⟨t + ℓ, hg', by omega, by omega, ?_⟩
        rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right t ℓ)]
        linarith
  obtain ⟨t, -, hTt, htT, hsum⟩ := key T
  have hsplit := Finset.sum_range_add_sum_Ico d hTt
  have hrest := neg_abs_le (∑ s ∈ Finset.Ico T t, d s)
  have hb := hIco T t
  have hlen : ((t - T : ℕ) : ℝ) * D ≤ L * D :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : t - T ≤ L)) hD
  nlinarith

/-- Partial sums of `d − x` bounded in absolute value give the limit of means payoff `x`. -/
theorem hasLoMPayoff_of_sum_bounded {d : ℕ → ℝ} {x C : ℝ}
    (h : ∀ T, |∑ s ∈ Finset.range T, (d s - x)| ≤ C) : HasLoMPayoff d x := by
  unfold HasLoMPayoff
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat C)
  filter_upwards [Filter.eventually_ge_atTop 1] with T hT
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have heq : (∑ t ∈ Finset.range T, d t) / T - x = (∑ s ∈ Finset.range T, (d s - x)) / T := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  rw [heq, Real.norm_eq_abs, abs_div, abs_of_pos hTR]
  exact div_le_div_of_nonneg_right (h T) hTR.le

/-- **Averaging lemma.** If the partial sums of `d − x` are bounded above and `e` has limit of
means payoff `x`, then `d` is not preferred to `e` under the limit of means. -/
theorem not_lomPrefers_of_sum_le {d e : ℕ → ℝ} {x C : ℝ}
    (h : ∀ T, ∑ s ∈ Finset.range T, (d s - x) ≤ C) (he : HasLoMPayoff e x) :
    ¬ lomPrefers d e := by
  rintro ⟨ε, hε, hev⟩
  have hK := (tendsto_order.1 (tendsto_const_div_atTop_nhds_zero_nat C)).2 (ε / 2) (by linarith)
  have he' := (tendsto_order.1 he).1 (x - ε / 2) (by linarith)
  obtain ⟨T, h1, h2, h3, hT⟩ :=
    (hev.and (hK.and (he'.and (Filter.eventually_ge_atTop 1)))).exists
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  rw [avg_sub] at h1
  have hsum := h T
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have h4 : (∑ t ∈ Finset.range T, d t) / T ≤ C / T + x := by
    rw [div_add' _ _ _ hTR.ne', div_le_div_iff_of_pos_right hTR]
    linarith
  linarith

/-- **The averaging lemma for blocks** (the heart of Proposition 146.2). A bounded stream that,
after at most `L` initial periods, splits into blocks of length at most `L` in each of which its
total is at most the block length times `x` (in the proof: an unpunished cycle, or a cycle with a
deviation followed by `m*` punishment periods) is not preferred under the limit of means to any
stream with limit of means payoff `x`. -/
theorem not_lomPrefers_of_blocks {d e : ℕ → ℝ} {x D : ℝ} {L : ℕ} {good : ℕ → Prop}
    (hd : ∀ t, |d t - x| ≤ D) (h0 : ∃ t₀, t₀ ≤ L ∧ good t₀)
    (hstep : ∀ t, good t → ∃ ℓ, 1 ≤ ℓ ∧ ℓ ≤ L ∧ good (t + ℓ) ∧
      ∑ s ∈ Finset.Ico t (t + ℓ), (d s - x) ≤ 0) (he : HasLoMPayoff e x) :
    ¬ lomPrefers d e :=
  not_lomPrefers_of_sum_le (sum_le_of_blocks (d := fun s => d s - x) hd h0 hstep) he

/-- A stream made of blocks in each of which its total is exactly the block length times `x`
has limit of means payoff `x`. -/
theorem hasLoMPayoff_of_blocks {d : ℕ → ℝ} {x D : ℝ} {L : ℕ} {good : ℕ → Prop}
    (hd : ∀ t, |d t - x| ≤ D) (h0 : ∃ t₀, t₀ ≤ L ∧ good t₀)
    (hstep : ∀ t, good t → ∃ ℓ, 1 ≤ ℓ ∧ ℓ ≤ L ∧ good (t + ℓ) ∧
      ∑ s ∈ Finset.Ico t (t + ℓ), (d s - x) = 0) : HasLoMPayoff d x := by
  have hup := sum_le_of_blocks (d := fun s => d s - x) hd h0
    (fun t ht => (hstep t ht).imp fun ℓ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.le⟩)
  have hlo := sum_le_of_blocks (d := fun s => -(d s - x)) (fun t => by rw [abs_neg]; exact hd t)
    h0 (fun t ht => (hstep t ht).imp fun ℓ h =>
      ⟨h.1, h.2.1, h.2.2.1, by rw [Finset.sum_neg_distrib, h.2.2.2, neg_zero]⟩)
  refine hasLoMPayoff_of_sum_bounded (C := 2 * L * D) fun T => abs_le.2 ⟨?_, hup T⟩
  have := hlo T
  rw [Finset.sum_neg_distrib] at this
  linarith

/-! ## Footnote 2: `m (mod γ)` -/

/-- O&R's `m (mod γ)` (p. 147, footnote 2): the integer `q ∈ {1, …, γ}` with `m = ℓγ + q`. -/
def bookMod (γ m : ℕ) : ℕ := (m - 1) % γ + 1

/-- **Definition** (O&R, §8.6, p. 147, footnote 2). For `m ≥ 1`, `m (mod γ)` is the unique
`q` with `1 ≤ q ≤ γ` and `m = ℓγ + q`; in particular `γ (mod γ) = γ`. With the Lean indexing of
cycle positions (`k : Fin γ` is the book's `k + 1`), the book's `(k + 1) + 1 (mod γ)` is the Lean
index `(k + 1) % γ`. -/
theorem def_8_6_c {γ : ℕ} (hγ : 0 < γ) (m : ℕ) (hm : 1 ≤ m) :
    (1 ≤ bookMod γ m ∧ bookMod γ m ≤ γ ∧ m = (m - 1) / γ * γ + bookMod γ m) ∧
    (∀ q ℓ, 1 ≤ q → q ≤ γ → m = ℓ * γ + q → q = bookMod γ m) ∧ bookMod γ γ = γ ∧
    ∀ k : ℕ, bookMod γ (k + 2) - 1 = (k + 1) % γ := by
  have h1 := Nat.mod_lt (m - 1) hγ
  have h2 := Nat.div_add_mod' (m - 1) γ
  refine ⟨⟨Nat.le_add_left _ _, by unfold bookMod; omega, by unfold bookMod; omega⟩,
    fun q ℓ hq1 hqγ hmq => ?_, ?_, fun k => by simp [bookMod]⟩
  · have e : m - 1 = (q - 1) + ℓ * γ := by omega
    unfold bookMod
    rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · unfold bookMod
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-! ## The machine of Proposition 146.2 -/

/-- The states of the machine of Proposition 146.2: `Sum.inl (k, d)` is `(Norm_{k+1}, d)` (the
`(k + 1)`th period of the cycle; `d = none` is the book's `d = 0`, `d = some j` means that `j`
deserves punishment) and `Sum.inr (j, r)` is `P(j, r + 1)` (`j` is punished, `r + 1` periods
left). The states `(Norm_1, some j)` are unreachable (the book omits them). -/
abbrev PFState (ι : Type*) (γ m : ℕ) := (Fin γ × Option ι) ⊕ (ι × Fin m)

/-- The initial state `(Norm_1, 0)`. -/
def pfStart {γ : ℕ} (hγ : 0 < γ) (m : ℕ) : PFState ι γ m := Sum.inl (⟨0, hγ⟩, none)

/-- The index `m* − 1` of the first punishment state `P(j, m*)`. -/
def pfLast {m : ℕ} (hm : 0 < m) : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩

/-- The state after `(Norm_{k+1}, d)` when the punishment flag becomes `d`: the next period of
the cycle, or (at the end of the cycle) `P(j, m*)` if `j` deserves punishment and `(Norm_1, 0)`
otherwise. -/
def pfNext {γ m : ℕ} (hγ : 0 < γ) (hm : 0 < m) (k : Fin γ) (d : Option ι) : PFState ι γ m :=
  if hk : k.1 + 1 < γ then Sum.inl (⟨k.1 + 1, hk⟩, d)
  else d.elim (pfStart hγ m) fun j => Sum.inr (j, pfLast hm)

open Classical in
/-- `aloneDeviant b a = some j` iff exactly one player, `j`, deviated from `b` in `a` ("player
`j` alone deviated", O&R, p. 148). -/
noncomputable def aloneDeviant (b a : Profile A) : Option ι :=
  if h : ∃ j, a j ≠ b j ∧ ∀ k, k ≠ j → a k = b k then some (Classical.choose h) else none

theorem aloneDeviant_self (b : Profile A) : aloneDeviant b b = (none : Option ι) := by
  unfold aloneDeviant
  split_ifs with h
  · obtain ⟨j, hj, -⟩ := h
    exact absurd rfl hj
  · rfl

theorem aloneDeviant_eq_some {j : ι} {b a : Profile A} (hj : a j ≠ b j)
    (hk : ∀ k, k ≠ j → a k = b k) : aloneDeviant b a = some j := by
  have hex : ∃ j, a j ≠ b j ∧ ∀ k, k ≠ j → a k = b k := ⟨j, hj, hk⟩
  unfold aloneDeviant
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨-, hk'⟩ := Classical.choose_spec hex
  congr 1
  by_contra hne
  exact hj (hk' j (Ne.symm hne))

/-- The transition function of Proposition 146.2 (common to all players). From `(Norm_k, 0)`
the flag becomes `j` if `j` alone deviated from `aᵏ`; a set flag is kept; at the end of the
cycle the machine moves to `P(j, m*)` or `(Norm_1, 0)`. From `P(j, t)` it moves to `P(j, t − 1)`,
and from `P(j, 1)` to `(Norm_1, 0)`, whatever happens (deviations during punishment are
ignored). -/
noncomputable def pfTrans {γ m : ℕ} (hγ : 0 < γ) (hm : 0 < m) (c : Fin γ → Profile A) :
    PFState ι γ m → Profile A → PFState ι γ m
  | Sum.inl (k, d), a => pfNext hγ hm k (d.elim (aloneDeviant (c k) a) some)
  | Sum.inr (j, r), _ =>
    if r.1 = 0 then pfStart hγ m
    else Sum.inr (j, ⟨r.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩)

/-- The output function of player `i` in Proposition 146.2: `aᵏᵢ` in `(Norm_k, d)`; in
`P(j, t)`, `(p₋ⱼ)ᵢ` if `i ≠ j` and `bᵢ(p₋ᵢ)` if `i = j`. -/
noncomputable def pfOut [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) {γ m : ℕ} (c : Fin γ → Profile A) (i : ι) : PFState ι γ m → A i
  | Sum.inl (k, _) => c k i
  | Sum.inr (j, _) => if i = j then bestResp u i (punish u i) else punish u j i

/-- **The machine of Proposition 146.2** (O&R, pp. 147-148) for player `i`, punishing every
deviant for `m* = m` periods after the end of the cycle `c` of length `γ`. -/
noncomputable def pfMachine [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) {γ m : ℕ} (hγ : 0 < γ) (hm : 0 < m)
    (c : Fin γ → Profile A) (i : ι) : RMachine A i (PFState ι γ m) where
  init := pfStart hγ m
  out := pfOut u c i
  trans := pfTrans hγ hm c

/-- The strategy profile executed by the machines of Proposition 146.2. -/
noncomputable def pfProfile [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) {γ m : ℕ} (hγ : 0 < γ) (hm : 0 < m)
    (c : Fin γ → Profile A) : RProfile A :=
  execProfile (pfMachine u hγ hm c)

/-- The (common) state of the machines after the history `h`. -/
noncomputable def pfState {γ m : ℕ} (hγ : 0 < γ) (hm : 0 < m) (c : Fin γ → Profile A)
    (h : RHist A) : PFState ι γ m :=
  h.foldl (pfTrans hγ hm c) (pfStart hγ m)

theorem pfMachine_state [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) {γ m : ℕ} (hγ : 0 < γ) (hm : 0 < m) (c : Fin γ → Profile A) (i : ι)
    (h : RHist A) : (pfMachine u hγ hm c i).state h = pfState hγ hm c h := rfl

theorem pfProfile_apply [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) {γ m : ℕ} (hγ : 0 < γ) (hm : 0 < m) (c : Fin γ → Profile A) (i : ι)
    (h : RHist A) : pfProfile u hγ hm c i h = pfOut u c i (pfState hγ hm c h) := rfl

theorem pfState_append_singleton {γ m : ℕ} (hγ : 0 < γ) (hm : 0 < m) (c : Fin γ → Profile A)
    (h : RHist A) (a : Profile A) :
    pfState (ι := ι) hγ hm c (h ++ [a]) = pfTrans hγ hm c (pfState hγ hm c h) a := by
  simp [pfState, List.foldl_append]

/-! ## Runs of the machine -/

/-- A punishment phase: from `P(j, r + 1)` the machine stays in `P(j, ·)` for `r + 1` periods and
then returns to `(Norm_1, 0)`, whatever is played. -/
theorem pf_punish_run {γ m : ℕ} {hγ : 0 < γ} {hm : 0 < m} {c : Fin γ → Profile A}
    {σ : ℕ → PFState ι γ m} {x : ℕ → Profile A}
    (hσ : ∀ t, σ (t + 1) = pfTrans hγ hm c (σ t) (x t)) {j : ι} :
    ∀ (r : ℕ) (hr : r < m) (s : ℕ), σ s = Sum.inr (j, ⟨r, hr⟩) →
      (∀ n ≤ r, ∃ r', σ (s + n) = Sum.inr (j, r')) ∧ σ (s + r + 1) = pfStart hγ m := by
  intro r
  induction r with
  | zero =>
    intro hr s hs
    refine ⟨fun n hn => ⟨⟨0, hr⟩, by rw [Nat.le_zero.1 hn, Nat.add_zero, hs]⟩, ?_⟩
    rw [Nat.add_zero, hσ, hs]
    simp [pfTrans]
  | succ r ih =>
    intro hr s hs
    have h1 : σ (s + 1) = Sum.inr (j, ⟨r, by omega⟩) := by
      rw [hσ, hs]
      simp [pfTrans]
    obtain ⟨ih1, ih2⟩ := ih (by omega) (s + 1) h1
    refine ⟨fun n hn => ?_, by rw [show s + (r + 1) + 1 = s + 1 + r + 1 by ring]; exact ih2⟩
    rcases n with _ | n
    · exact ⟨_, hs⟩
    · rw [show s + (n + 1) = s + 1 + n by ring]
      exact ih1 n (by omega)

/-- From a normal state, within at most `γ` periods the machine reaches `(Norm_1, 0)` or the
first punishment state `P(j, m*)` of some `j`, whatever is played. -/
theorem pf_norm_run {γ m : ℕ} {hγ : 0 < γ} {hm : 0 < m} {c : Fin γ → Profile A}
    {σ : ℕ → PFState ι γ m} {x : ℕ → Profile A}
    (hσ : ∀ t, σ (t + 1) = pfTrans hγ hm c (σ t) (x t)) :
    ∀ (N s : ℕ) (k : Fin γ) (d : Option ι), k.1 + N + 1 = γ → σ s = Sum.inl (k, d) →
      ∃ n, 1 ≤ n ∧ n ≤ N + 1 ∧
        (σ (s + n) = pfStart hγ m ∨ ∃ j, σ (s + n) = Sum.inr (j, pfLast hm)) := by
  intro N
  induction N with
  | zero =>
    intro s k d hk hs
    refine ⟨1, le_rfl, le_rfl, ?_⟩
    rw [hσ, hs]
    simp only [pfTrans, pfNext, show ¬ k.1 + 1 < γ by omega, dite_false]
    cases d.elim (aloneDeviant (c k) (x s)) some with
    | none => exact Or.inl rfl
    | some j => exact Or.inr ⟨j, rfl⟩
  | succ N ih =>
    intro s k d hk hs
    have h1 : σ (s + 1) = Sum.inl (⟨k.1 + 1, by omega⟩,
        d.elim (aloneDeviant (c k) (x s)) some) := by
      rw [hσ, hs]
      simp only [pfTrans, pfNext, show k.1 + 1 < γ by omega, dite_true]
    obtain ⟨n, hn1, hnN, hn⟩ := ih (s + 1) _ _ (by simp only; omega) h1
    refine ⟨n + 1, by omega, by omega, ?_⟩
    rwa [show s + (n + 1) = s + 1 + n by ring]

/-- From any state the machine reaches `(Norm_1, 0)` within at most `γ + m*` periods, whatever
is played. -/
theorem pf_reach {γ m : ℕ} {hγ : 0 < γ} {hm : 0 < m} {c : Fin γ → Profile A}
    {σ : ℕ → PFState ι γ m} {x : ℕ → Profile A}
    (hσ : ∀ t, σ (t + 1) = pfTrans hγ hm c (σ t) (x t)) (s : ℕ) :
    ∃ n, n ≤ γ + m ∧ σ (s + n) = pfStart hγ m := by
  rcases hs : σ s with ⟨k, d⟩ | ⟨j, r⟩
  · obtain ⟨n, -, hnN, hn⟩ := pf_norm_run hσ (γ - 1 - k.1) s k d (by omega) hs
    rcases hn with hn | ⟨j, hj⟩
    · exact ⟨n, by omega, hn⟩
    · obtain ⟨-, h2⟩ := pf_punish_run hσ (m - 1) (pfLast hm).2 (s + n) hj
      exact ⟨n + (m - 1) + 1, by omega, by rw [← h2]; ring_nf⟩
  · obtain ⟨-, h2⟩ := pf_punish_run hσ r.1 r.2 s hs
    exact ⟨r.1 + 1, by omega, by rw [← h2]; ring_nf⟩

theorem nat_succ_mod_of_lt {n γ : ℕ} (h : n % γ + 1 < γ) : (n + 1) % γ = n % γ + 1 := by
  have e : n + 1 = (n % γ + 1) + γ * (n / γ) := by have := Nat.mod_add_div n γ; omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

theorem nat_succ_mod_of_not_lt {n γ : ℕ} (hγ : 0 < γ) (h : ¬ n % γ + 1 < γ) :
    (n + 1) % γ = 0 := by
  have h2 := Nat.mod_lt n hγ
  have e : n + 1 = γ * (n / γ + 1) := by have := Nat.mod_add_div n γ; rw [Nat.mul_add]; omega
  rw [e, Nat.mul_mod_right]

theorem cyclePath_of_lt {γ : ℕ} (hγ : 0 < γ) (c : Fin γ → Profile A) (k : Fin γ) :
    cyclePath hγ c k.1 = c k := by
  simp [cyclePath, Nat.mod_eq_of_lt k.2]

/-- **Conforming play from `(Norm_1, 0)`.** If from period `t` on the outcome in every normal
state `(Norm_k, d)` is `aᵏ`, the machine cycles through `(Norm_1, 0), …, (Norm_γ, 0)` forever
and the outcome path repeats the cycle. -/
theorem pf_conform_run {γ m : ℕ} {hγ : 0 < γ} {hm : 0 < m} {c : Fin γ → Profile A}
    {σ : ℕ → PFState ι γ m} {x : ℕ → Profile A}
    (hσ : ∀ t, σ (t + 1) = pfTrans hγ hm c (σ t) (x t)) {t : ℕ} (ht : σ t = pfStart hγ m)
    (hnorm : ∀ s (k : Fin γ) d, t ≤ s → σ s = Sum.inl (k, d) → x s = c k) (n : ℕ) :
    σ (t + n) = Sum.inl (⟨n % γ, Nat.mod_lt _ hγ⟩, none) ∧ x (t + n) = cyclePath hγ c n := by
  have hst : ∀ n, σ (t + n) = Sum.inl (⟨n % γ, Nat.mod_lt _ hγ⟩, none) := by
    intro n
    induction n with
    | zero => simpa [pfStart] using ht
    | succ n ih =>
      have hx := hnorm _ _ _ (Nat.le_add_right t n) ih
      rw [← add_assoc, hσ, ih, hx]
      simp only [pfTrans, Option.elim, aloneDeviant_self, pfNext]
      split_ifs with h
      · simp [nat_succ_mod_of_lt h]
      · simp [pfStart, nat_succ_mod_of_not_lt hγ h]
  exact ⟨hst n, hnorm _ _ _ (Nat.le_add_right t n) (hst n)⟩

/-! ## Unilateral deviations from the machine profile -/

/-- In a normal state `(Norm_k, d)`, if every player other than `i` follows the machine, the
outcome differs from `aᵏ` at most in `i`'s action. -/
theorem pf_eq_update_of_norm [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] {u : ι → Profile A → ℝ} {γ m : ℕ} {c : Fin γ → Profile A} {i : ι}
    {q : PFState ι γ m} {a : Profile A} (hx : ∀ j, j ≠ i → a j = pfOut u c j q) {k : Fin γ}
    {d : Option ι} (hq : q = Sum.inl (k, d)) : a = Function.update (c k) i (a i) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp
  · rw [Function.update_of_ne hj, hx j hj, hq]
    rfl

/-- In a punishment state `P(i, t)` of the deviant `i`, if every other player follows the
machine, the outcome is `p₋ᵢ` with `i`'s own action. -/
theorem pf_eq_update_of_punish [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] {u : ι → Profile A → ℝ} {γ m : ℕ} {c : Fin γ → Profile A} {i : ι}
    {q : PFState ι γ m} {a : Profile A} (hx : ∀ j, j ≠ i → a j = pfOut u c j q) {r : Fin m}
    (hq : q = Sum.inr (i, r)) : a = Function.update (punish u i) i (a i) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp
  · rw [Function.update_of_ne hj, hx j hj, hq]
    simp [pfOut, hj]

/-- One period of a normal state when only `i` may deviate and the flag is `0` or `i`: either
nobody deviated (outcome `aᵏ`, flag stays `0`), or the flag is now `i`. -/
theorem pf_step_dev [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {u : ι → Profile A → ℝ} {γ m : ℕ} {hγ : 0 < γ} {hm : 0 < m} {c : Fin γ → Profile A}
    {i : ι} {q : PFState ι γ m} {a : Profile A} (hx : ∀ j, j ≠ i → a j = pfOut u c j q)
    {k : Fin γ} {d : Option ι} (hq : q = Sum.inl (k, d)) (hd : d = none ∨ d = some i) :
    (d = none ∧ a = c k ∧ pfTrans hγ hm c q a = pfNext hγ hm k none) ∨
      pfTrans hγ hm c q a = pfNext hγ hm k (some i) := by
  have ha := pf_eq_update_of_norm hx hq
  subst hq
  by_cases hai : a i = c k i
  · have hac : a = c k := by rw [ha, hai, Function.update_eq_self]
    rcases hd with rfl | rfl
    · left
      refine ⟨rfl, hac, ?_⟩
      simp [pfTrans, hac, aloneDeviant_self]
    · right
      rfl
  · right
    have hdev : aloneDeviant (c k) a = some i := by
      refine aloneDeviant_eq_some hai fun j hj => ?_
      rw [ha, Function.update_of_ne hj]
    rcases hd with rfl | rfl
    · simp [pfTrans, hdev]
    · rfl

/-- **A cycle with a possible deviation by `i`.** From `(Norm_1, 0)`, if every player other than
`i` follows the machine, the machine runs through the normal states of the cycle and then either
returns to `(Norm_1, 0)` (and then nobody deviated during the cycle) or enters `P(i, m*)`. -/
theorem pf_dev_cycle [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {u : ι → Profile A → ℝ} {γ m : ℕ} {hγ : 0 < γ} {hm : 0 < m} {c : Fin γ → Profile A}
    {i : ι} {σ : ℕ → PFState ι γ m} {x : ℕ → Profile A}
    (hσ : ∀ t, σ (t + 1) = pfTrans hγ hm c (σ t) (x t))
    (hx : ∀ t j, j ≠ i → x t j = pfOut u c j (σ t)) {t : ℕ} (ht : σ t = pfStart hγ m) :
    (∀ n, n < γ → ∃ k : Fin γ, k.1 = n ∧ ∃ d, σ (t + n) = Sum.inl (k, d)) ∧
      ((σ (t + γ) = pfStart hγ m ∧ ∀ n, n < γ → x (t + n) = cyclePath hγ c n) ∨
        σ (t + γ) = Sum.inr (i, pfLast hm)) := by
  have inv : ∀ n, n < γ → ∃ k : Fin γ, k.1 = n ∧
      ((σ (t + n) = Sum.inl (k, none) ∧ ∀ n', n' < n → x (t + n') = cyclePath hγ c n') ∨
        σ (t + n) = Sum.inl (k, some i)) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨⟨0, hγ⟩, rfl, Or.inl ⟨ht, fun n' h => absurd h (Nat.not_lt_zero _)⟩⟩
    | succ n ih =>
      intro hn
      obtain ⟨k, hk, hcase⟩ := ih (by omega)
      have hlt : k.1 + 1 < γ := by omega
      refine ⟨⟨k.1 + 1, hlt⟩, by simp [hk], ?_⟩
      rw [← add_assoc, hσ]
      rcases hcase with ⟨hs, hprev⟩ | hs
      · rcases pf_step_dev (hm := hm) (hx (t + n)) hs (Or.inl rfl) with ⟨-, hxc, hnext⟩ | hnext
        · left
          refine ⟨by rw [hnext]; simp [pfNext, hlt], fun n' hn' => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hn' with h | rfl
          · exact hprev n' h
          · rw [hxc, ← hk, cyclePath_of_lt]
        · right
          rw [hnext]
          simp [pfNext, hlt]
      · rcases pf_step_dev (hm := hm) (hx (t + n)) hs (Or.inr rfl) with ⟨h, -⟩ | hnext
        · exact absurd h (Option.some_ne_none i)
        · right
          rw [hnext]
          simp [pfNext, hlt]
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨k, hk, hcase⟩ := inv n hn
    rcases hcase with ⟨hs, -⟩ | hs
    · exact ⟨k, hk, _, hs⟩
    · exact ⟨k, hk, _, hs⟩
  · obtain ⟨k, hk, hcase⟩ := inv (γ - 1) (by omega)
    have hnlt : ¬ k.1 + 1 < γ := by omega
    have hγ1 : t + γ = t + (γ - 1) + 1 := by omega
    rw [hγ1, hσ]
    rcases hcase with ⟨hs, hprev⟩ | hs
    · rcases pf_step_dev (hm := hm) (hx (t + (γ - 1))) hs (Or.inl rfl) with
        ⟨-, hxc, hnext⟩ | hnext
      · left
        refine ⟨by rw [hnext]; simp [pfNext, hnlt], fun n' hn' => ?_⟩
        rcases Nat.lt_or_ge n' (γ - 1) with h | h
        · exact hprev n' h
        · obtain rfl : n' = γ - 1 := by omega
          rw [hxc, ← hk, cyclePath_of_lt]
      · right
        rw [hnext]
        simp [pfNext, hnlt]
    · rcases pf_step_dev (hm := hm) (hx (t + (γ - 1))) hs (Or.inr rfl) with ⟨h, -⟩ | hnext
      · exact absurd h (Option.some_ne_none i)
      · right
        rw [hnext]
        simp [pfNext, hnlt]

/-- Over an unperturbed cycle the excess of `i`'s payoff over `wᵢ` sums to zero. -/
theorem pf_sum_cycle {u : ι → Profile A → ℝ} {γ : ℕ} (hγ : 0 < γ) {c : Fin γ → Profile A}
    {i : ι} {w : ℝ} (hw : ∑ k, u i (c k) = γ * w) {x : ℕ → Profile A} {t : ℕ}
    (hx : ∀ n, n < γ → x (t + n) = cyclePath hγ c n) :
    ∑ s ∈ Finset.Ico t (t + γ), (u i (x s) - w) = 0 := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  rw [Finset.sum_congr rfl fun n hn => by rw [hx n (Finset.mem_range.1 hn)]]
  rw [Finset.sum_sub_distrib, sum_range_cyclePath hγ c (u i), hw]
  simp

/-- **A deviation block.** From `(Norm_1, 0)`, if only `i` may deviate, the next return to
`(Norm_1, 0)` comes after `γ` periods (no deviation) or `γ + m*` periods (a deviation and its
punishment), and over this block `i`'s total payoff is at most the block length times `wᵢ`:
`γ g* + m* vᵢ ≤ m* wᵢ`. -/
theorem pf_dev_block [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {u : ι → Profile A → ℝ} {γ m : ℕ} {hγ : 0 < γ} {hm : 0 < m} {c : Fin γ → Profile A}
    {i : ι} {w g : ℝ} (hw : ∑ k, u i (c k) = γ * w)
    (hg : ∀ k b, u i (Function.update (c k) i b) ≤ u i (c k) + g)
    (hmg : γ * g + m * minimaxValue u i ≤ m * w) {σ : ℕ → PFState ι γ m} {x : ℕ → Profile A}
    (hσ : ∀ t, σ (t + 1) = pfTrans hγ hm c (σ t) (x t))
    (hx : ∀ t j, j ≠ i → x t j = pfOut u c j (σ t)) {t : ℕ} (ht : σ t = pfStart hγ m) :
    ∃ ℓ, 1 ≤ ℓ ∧ ℓ ≤ γ + m ∧ σ (t + ℓ) = pfStart hγ m ∧
      ∑ s ∈ Finset.Ico t (t + ℓ), (u i (x s) - w) ≤ 0 := by
  obtain ⟨hshape, hend⟩ := pf_dev_cycle hσ hx ht
  rcases hend with ⟨hst, hcyc⟩ | hpun
  · exact ⟨γ, hγ, by omega, hst, (pf_sum_cycle hγ hw hcyc).le⟩
  · obtain ⟨hP, hback⟩ := pf_punish_run hσ (m - 1) (pfLast hm).2 (t + γ) hpun
    refine ⟨γ + m, by omega, le_rfl, by rw [← hback]; congr 1; omega, ?_⟩
    rw [← Finset.sum_Ico_consecutive _ (Nat.le_add_right t γ) (by omega : t + γ ≤ t + (γ + m))]
    have h1 : ∑ s ∈ Finset.Ico t (t + γ), (u i (x s) - w) ≤ γ * g := by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      have hle : ∀ n ∈ Finset.range γ,
          u i (x (t + n)) - w ≤ (u i (cyclePath hγ c n) - w) + g := by
        intro n hn
        obtain ⟨k, rfl, d, hs⟩ := hshape n (Finset.mem_range.1 hn)
        rw [pf_eq_update_of_norm (hx (t + k)) hs, cyclePath_of_lt]
        linarith [hg k (x (t + k) i)]
      refine (Finset.sum_le_sum hle).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_range_cyclePath hγ c (u i), hw]
      simp
    have h2 : ∑ s ∈ Finset.Ico (t + γ) (t + (γ + m)), (u i (x s) - w) ≤
        m * (minimaxValue u i - w) := by
      rw [Finset.sum_Ico_eq_sum_range, show t + (γ + m) - (t + γ) = m by omega]
      have hle : ∀ n ∈ Finset.range m, u i (x (t + γ + n)) - w ≤ minimaxValue u i - w := by
        intro n hn
        obtain ⟨r', hs⟩ := hP n (by have := Finset.mem_range.1 hn; omega)
        rw [pf_eq_update_of_punish (hx (t + γ + n)) hs]
        linarith [u_update_punish_le u i (x (t + γ + n) i)]
      refine (Finset.sum_le_sum hle).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    nlinarith

/-- The state sequence along the path of any profile from `h` follows the transition function. -/
theorem pf_run_trans {γ m : ℕ} (hγ : 0 < γ) (hm : 0 < m) (c : Fin γ → Profile A)
    (s : RProfile A) (h : RHist A) (t : ℕ) :
    pfState (ι := ι) hγ hm c (histFrom s h (t + 1)) =
      pfTrans hγ hm c (pfState hγ hm c (histFrom s h t)) (pathFrom s h t) := by
  rw [histFrom_succ', pfState_append_singleton]

/-- Along the path of `(s₋ᵢ, τ)` every player other than `i` follows his machine. -/
theorem pf_run_out [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) {γ m : ℕ} (hγ : 0 < γ) (hm : 0 < m) (c : Fin γ → Profile A)
    {i : ι} (τ : RStrategy A i) (h : RHist A) (t : ℕ) (j : ι) (hj : j ≠ i) :
    pathFrom (Function.update (pfProfile u hγ hm c) i τ) h t j =
      pfOut u c j (pfState hγ hm c (histFrom (Function.update (pfProfile u hγ hm c) i τ) h t)) := by
  simp only [pathFrom, play, Function.update_of_ne hj, pfProfile_apply]

/-- **Claim** (O&R, §8.6, p. 147: "the payoff profile is `w` after every possible history"). Under
the machine profile of Proposition 146.2, after every history `h` the continuation path has limit
of means payoff profile `w`: within `γ + m*` periods the machines are in `(Norm_1, 0)` and the
cycle is repeated forever. -/
theorem claim_8_6_d [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) {γ m : ℕ} (hγ : 0 < γ) (hm : 0 < m) (c : Fin γ → Profile A)
    {w : ι → ℝ} (hw : ∀ i, ∑ k, u i (c k) = γ * w i) (h : RHist A) :
    IsLoMPayoffProfile (fun t i => u i (pathFrom (pfProfile u hγ hm c) h t)) w := by
  intro i
  obtain ⟨M, hM⟩ := def_8_3_a_finite u
  set s := pfProfile u hγ hm c
  set σ : ℕ → PFState ι γ m := fun t => pfState hγ hm c (histFrom s h t)
  have hσ : ∀ t, σ (t + 1) = pfTrans hγ hm c (σ t) (pathFrom s h t) :=
    pf_run_trans hγ hm c s h
  have hall : ∀ t j, pathFrom s h t j = pfOut u c j (σ t) := fun t j => rfl
  have hD : ∀ t, |u i (pathFrom s h t) - w i| ≤ M + |w i| :=
    fun t => (abs_sub _ _).trans (by linarith [hM i (pathFrom s h t)])
  refine hasLoMPayoff_of_blocks (L := γ + m) (good := fun t => σ t = pfStart hγ m) hD ?_
    fun t ht => ?_
  · obtain ⟨n, hn, hst⟩ := pf_reach hσ 0
    exact ⟨n, hn, by simpa using hst⟩
  · have hnorm : ∀ s' (k : Fin γ) d, t ≤ s' → σ s' = Sum.inl (k, d) → pathFrom s h s' = c k :=
      fun s' k d _ hs => by funext j; rw [hall, hs]; rfl
    have hrun := pf_conform_run hσ ht hnorm
    refine ⟨γ, hγ, by omega, ?_, pf_sum_cycle hγ (hw i) fun n _ => (hrun n).2⟩
    rw [(hrun γ).1]
    simp [pfStart]

/-- **The machine profile of Proposition 146.2 is a subgame perfect equilibrium** of the limit
of means repeated game, for any cycle `c` with average payoff profile `w`, any bound `g` on the
one-period gains from deviating from the cycle and any punishment length `m* ≥ 1` with
`γ g + m* vᵢ ≤ m* wᵢ`; after every history its payoff profile is `w`. -/
theorem pfProfile_isSPE [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) {γ m : ℕ} (hγ : 0 < γ) (hm : 0 < m) (c : Fin γ → Profile A)
    {w : ι → ℝ} {g : ℝ} (hw : ∀ i, ∑ k, u i (c k) = γ * w i)
    (hg : ∀ i k b, u i (Function.update (c k) i b) ≤ u i (c k) + g)
    (hmg : ∀ i, γ * g + m * minimaxValue u i ≤ m * w i) :
    IsSPE lomPrefers u (pfProfile u hγ hm c) ∧
      ∀ h, IsLoMPayoffProfile (fun t i => u i (pathFrom (pfProfile u hγ hm c) h t)) w := by
  refine ⟨fun h i τ => ?_, claim_8_6_d u hγ hm c hw⟩
  obtain ⟨M, hM⟩ := def_8_3_a_finite u
  set s' := Function.update (pfProfile u hγ hm c) i τ
  set σ : ℕ → PFState ι γ m := fun t => pfState hγ hm c (histFrom s' h t)
  have hσ : ∀ t, σ (t + 1) = pfTrans hγ hm c (σ t) (pathFrom s' h t) :=
    pf_run_trans hγ hm c s' h
  have hx : ∀ t j, j ≠ i → pathFrom s' h t j = pfOut u c j (σ t) :=
    fun t j hj => pf_run_out u hγ hm c τ h t j hj
  have hD : ∀ t, |u i (pathFrom s' h t) - w i| ≤ M + |w i| :=
    fun t => (abs_sub _ _).trans (by linarith [hM i (pathFrom s' h t)])
  refine not_lomPrefers_of_blocks (L := γ + m) (good := fun t => σ t = pfStart hγ m) hD ?_
    (fun t ht => pf_dev_block (hw i) (hg i) (hmg i) hσ hx ht)
    (claim_8_6_d u hγ hm c hw h i)
  obtain ⟨n, hn, hst⟩ := pf_reach hσ 0
  exact ⟨n, hn, by simpa using hst⟩

/-! ## Proposition 146.2 -/

/-- `g*`: the maximum of `uᵢ(a₋ᵢ, a'ᵢ) − uᵢ(a)` over all players `i`, outcomes `a` and actions
`a'ᵢ` (O&R, p. 147): the largest one-period gain from a unilateral deviation (`0` if there are
no players). -/
noncomputable def maxGain [DecidableEq ι] (u : ι → Profile A → ℝ) : ℝ :=
  ⨆ p : ((i : ι) × (Profile A × A i)), u p.1 (Function.update p.2.1 p.1 p.2.2) - u p.1 p.2.1

theorem le_maxGain [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] (u : ι → Profile A → ℝ)
    (i : ι) (a : Profile A) (b : A i) : u i (Function.update a i b) - u i a ≤ maxGain u :=
  le_ciSup (f := fun p : ((i : ι) × (Profile A × A i)) =>
    u p.1 (Function.update p.2.1 p.1 p.2.2) - u p.1 p.2.1) (Set.finite_range _).bddAbove ⟨i, a, b⟩

/-- The punishment length: for any `g` and `vᵢ < wᵢ` for all (finitely many) `i`, some
`m* ≥ 1`, a multiple of `γ`, satisfies `γ g + m* vᵢ ≤ m* wᵢ` for all `i`. -/
theorem exists_punishLength [Finite ι] {γ : ℕ} (hγ : 0 < γ) (g : ℝ) {v w : ι → ℝ}
    (h : ∀ i, v i < w i) :
    ∃ m : ℕ, 1 ≤ m ∧ γ ∣ m ∧ ∀ i, γ * g + m * v i ≤ m * w i := by
  obtain ⟨ε, hε, hεle⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ w i - v i := by
    by_cases hne : Nonempty ι
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun i => w i - v i
      exact ⟨w i₀ - v i₀, by linarith [h i₀], hi₀⟩
    · exact ⟨1, one_pos, fun i => absurd ⟨i⟩ hne⟩
  set N : ℕ := ⌈γ * g / ε⌉₊ + 1
  have hγR : (1 : ℝ) ≤ γ := by exact_mod_cast hγ
  have hN : γ * g / ε ≤ N := (Nat.le_ceil _).trans (by simp [N])
  have hNε : γ * g ≤ N * ε := by rwa [div_le_iff₀ hε] at hN
  refine ⟨γ * N, Nat.one_le_iff_ne_zero.2 (by positivity), dvd_mul_right γ N, fun i => ?_⟩
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : (N : ℝ) * ε ≤ ((γ * N : ℕ) : ℝ) * ε := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hγR (mul_nonneg hN0 hε.le)]
  have h2 : ((γ * N : ℕ) : ℝ) * ε ≤ ((γ * N : ℕ) : ℝ) * (w i - v i) :=
    mul_le_mul_of_nonneg_left (hεle i) (Nat.cast_nonneg _)
  nlinarith

/-- **Claim** (O&R, §8.6, p. 147). For a finite game, `g*` exists (it is a maximum when there
are players, and `g* ≥ 0`); and since `wᵢ > vᵢ` there is an integer `m* ≥ 1`, an integral
multiple of `γ`, with `γ g* + m* vᵢ ≤ m* wᵢ` for all `i ∈ N`. -/
theorem claim_8_6_b [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) {γ : ℕ} (hγ : 0 < γ) {w : ι → ℝ}
    (he : IsStrictlyEnforceable u w) :
    (∀ i a b, u i (Function.update a i b) - u i a ≤ maxGain u) ∧
      (Nonempty ι → ∃ i a b, u i (Function.update a i b) - u i a = maxGain u) ∧
      0 ≤ maxGain u ∧
      ∃ m : ℕ, 1 ≤ m ∧ γ ∣ m ∧ ∀ i, γ * maxGain u + m * minimaxValue u i ≤ m * w i := by
  have hnn : 0 ≤ maxGain u := by
    by_cases hne : Nonempty ι
    · obtain ⟨i⟩ := hne
      obtain ⟨a⟩ : Nonempty (Profile A) := inferInstance
      have := le_maxGain u i a (a i)
      rwa [Function.update_eq_self, sub_self] at this
    · have : IsEmpty ((i : ι) × (Profile A × A i)) := ⟨fun p => hne ⟨p.1⟩⟩
      exact (Real.iSup_of_isEmpty _).ge
  refine ⟨le_maxGain u, fun hne => ?_, hnn, exists_punishLength hγ _ he⟩
  obtain ⟨i⟩ := hne
  obtain ⟨a⟩ : Nonempty (Profile A) := inferInstance
  have : Nonempty ((i : ι) × (Profile A × A i)) := ⟨⟨i, a, a i⟩⟩
  obtain ⟨⟨j, b, c⟩, hp⟩ := exists_eq_ciSup_of_finite (f := fun p : ((i : ι) × (Profile A × A i)) =>
    u p.1 (Function.update p.2.1 p.1 p.2.2) - u p.1 p.2.1)
  exact ⟨j, b, c, hp⟩

/-- The machines of Proposition 146.2 have `γ(|N| + 1) + |N| m*` states (the book's set omits the
`|N|` unreachable states `(Norm_1, j)`). -/
theorem pfMachine_numStates [Fintype ι] [DecidableEq ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) {γ m : ℕ} (hγ : 0 < γ) (hm : 0 < m)
    (c : Fin γ → Profile A) (i : ι) :
    (pfMachine u hγ hm c i).numStates = γ * (Fintype.card ι + 1) + Fintype.card ι * m := by
  simp [Machine.numStates, Nat.card_eq_fintype_card]

/-- **Proposition 146.2** (perfect folk theorem for the limit of means criterion; O&R,
pp. 146-148), with the book's machines. Let `w = ∑ₐ (βₐ/γ) u(a)` be feasible and strictly
enforceable and `c` the cycle with `βₐ` copies of each `a`. With `g*` (`maxGain`) and `m*` as in
`claim_8_6_b`, the profile executed by the machines `pfMachine` (punish a lone deviant by `p₋ⱼ`
for `m*` periods from the end of the cycle on, then return to the cycle) is a subgame perfect
equilibrium of the limit of means infinitely repeated game, with payoff profile `w` after every
history. -/
theorem proposition_146_2_machine [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) {w : ι → ℝ} (hf : IsFeasible u w)
    (he : IsStrictlyEnforceable u w) :
    ∃ (γ m : ℕ) (hγ : 0 < γ) (hm : 0 < m) (c : Fin γ → Profile A),
      (∀ i, ∑ k, u i (c k) = γ * w i) ∧ γ ∣ m ∧
      (∀ i, γ * maxGain u + m * minimaxValue u i ≤ m * w i) ∧
      IsSPE lomPrefers u (execProfile (pfMachine u hγ hm c)) ∧
      HasLoMValue u (execProfile (pfMachine u hγ hm c)) w ∧
      ∀ h, IsLoMPayoffProfile
        (fun t i => u i (pathFrom (execProfile (pfMachine u hγ hm c)) h t)) w := by
  obtain ⟨β, hγ, hw⟩ := (isFeasible_iff_nat u w).1 hf
  obtain ⟨c, hc⟩ := exists_cycle β
  have hcw : ∀ i, ∑ k, u i (c k) = ((∑ a, β a : ℕ) : ℝ) * w i := by
    intro i
    have hne : ((∑ a, β a : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hγ.ne'
    rw [hc (u i), hw i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    field_simp
  obtain ⟨-, -, hnn, m, hm1, hdvd, hmg⟩ := claim_8_6_b u hγ he
  have hm : 0 < m := hm1
  have hg : ∀ i k b, u i (Function.update (c k) i b) ≤ u i (c k) + maxGain u :=
    fun i k b => by linarith [le_maxGain u i (c k) b]
  obtain ⟨hspe, hpay⟩ := pfProfile_isSPE u hγ hm c hcw hg hmg
  exact ⟨_, m, hγ, hm, c, hcw, hdvd, hmg, hspe, hpay [], hpay⟩

/-- **Proposition 146.2** (perfect folk theorem for the limit of means criterion; O&R, p. 146).
Every feasible strictly enforceable payoff profile of a finite game `⟨N, (Aᵢ), (uᵢ)⟩` is a
subgame perfect equilibrium payoff profile of the limit of means infinitely repeated game. (The
proof, left to the reader in the book, is `proposition_146_2_machine`: a deviant's total over a
cycle with his deviation and the following `m*` punishment periods is at most `(γ + m*) wᵢ`
(`pf_dev_block`), and such blocks cannot give him more on average (`not_lomPrefers_of_blocks`),
whatever he does in finitely or infinitely many periods.) -/
theorem proposition_146_2 [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) {w : ι → ℝ} (hf : IsFeasible u w)
    (he : IsStrictlyEnforceable u w) :
    ∃ s : RProfile A, IsSPE lomPrefers u s ∧ HasLoMValue u s w := by
  obtain ⟨_, _, _, _, _, _, _, _, hspe, hval, _⟩ := proposition_146_2_machine u hf he
  exact ⟨_, hspe, hval⟩

/-- **Claim** (O&R, §8.5, p. 145). The trigger strategies are not the only ones that prove
Proposition 144.3: for a feasible strictly enforceable `w`, the machine profile of Proposition
146.2, which punishes a deviant only for `m*` periods and then returns to the cycle (payoff `w`
after every history, `claim_8_6_d`), is a Nash equilibrium of the limit of means repeated game
with payoff profile `w`. -/
theorem claim_8_5_h [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → Profile A → ℝ) {w : ι → ℝ} (hf : IsFeasible u w)
    (he : IsStrictlyEnforceable u w) :
    ∃ (γ m : ℕ) (hγ : 0 < γ) (hm : 0 < m) (c : Fin γ → Profile A),
      IsNE lomPrefers u (pfProfile u hγ hm c) ∧ HasLoMValue u (pfProfile u hγ hm c) w ∧
      ∀ h, IsLoMPayoffProfile (fun t i => u i (pathFrom (pfProfile u hγ hm c) h t)) w := by
  obtain ⟨γ, m, hγ, hm, c, -, -, -, hspe, hval, hpay⟩ := proposition_146_2_machine u hf he
  exact ⟨γ, m, hγ, hm, c, hspe.isNE, hval, hpay⟩

/-! ## The game `G₂`: limited punishment is not credible under overtaking or discounting -/

/-- The outcome `(D, A)` of `G₂`. -/
abbrev gDA : Profile (fun _ : Fin 2 => Fin 2) := prof2 1 0

/-- In `G₂` the punishment of player 1 has player 2 play `D`. -/
theorem punish_gTwoU_zero : punish gTwoU 0 1 = 1 := by
  have h := isMinmaxProfile_punish gTwoU 0 (prof2 1 1)
  obtain ⟨a, b, hab⟩ : ∃ a b : Fin 2, punish gTwoU 0 = prof2 a b := ⟨_, _, eq_prof2 _⟩
  rw [hab, bestReplyValue_fin2, bestReplyValue_fin2] at h
  rw [hab, prof2_one]
  fin_cases b
  · fin_cases a <;> norm_num [gTwoU] at h
  · rfl

/-- The cycle of length `γ = 1` consisting of `(A, A)`. -/
def gTwoCycle : Fin 1 → Profile (fun _ : Fin 2 => Fin 2) := fun _ => gAA

/-- The strategy profile of Proposition 146.2 in `G₂` supporting `(A, A)` in every period, with
`γ = 1` and `m* = 2` (O&R, p. 148). -/
noncomputable def gTwoPF : RProfile (fun _ : Fin 2 => Fin 2) :=
  pfProfile gTwoU Nat.one_pos Nat.zero_lt_two gTwoCycle

/-- `g* = 2` in `G₂`. -/
theorem maxGain_gTwoU : maxGain gTwoU = 2 := by
  refine le_antisymm (ciSup_le fun p => ?_) ?_
  · obtain ⟨i, a, b⟩ := p
    obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, a = prof2 x y := ⟨a 0, a 1, eq_prof2 a⟩
    change Fin 2 at b
    fin_cases i <;> fin_cases x <;> fin_cases y <;> fin_cases b <;> norm_num [gTwoU]
  · have h := le_maxGain gTwoU 1 gAA 1
    have e : gTwoU 1 (Function.update gAA 1 1) - gTwoU 1 gAA = 2 := by norm_num [gTwoU]
    linarith

theorem pfState_gTwo_dev (a : Profile (fun _ : Fin 2 => Fin 2)) (j : Fin 2) (hj : a j ≠ gAA j)
    (hk : ∀ k, k ≠ j → a k = gAA k) :
    pfState Nat.one_pos Nat.zero_lt_two gTwoCycle [a] = Sum.inr (j, ⟨1, by norm_num⟩) := by
  have hdev : aloneDeviant gAA a = some j := aloneDeviant_eq_some hj hk
  change pfTrans Nat.one_pos Nat.zero_lt_two gTwoCycle (pfStart Nat.one_pos 2) a = _
  simp [pfTrans, pfStart, pfNext, gTwoCycle, hdev, pfLast]

theorem pfState_gAD : pfState Nat.one_pos Nat.zero_lt_two gTwoCycle [gAD] =
    Sum.inr ((1 : Fin 2), ⟨1, by norm_num⟩) :=
  pfState_gTwo_dev gAD 1 (by decide) fun k hk => by fin_cases k <;> simp_all

theorem pfState_gDA : pfState Nat.one_pos Nat.zero_lt_two gTwoCycle [gDA] =
    Sum.inr ((0 : Fin 2), ⟨1, by norm_num⟩) :=
  pfState_gTwo_dev gDA 0 (by decide) fun k hk => by fin_cases k <;> simp_all

/-- In `G₂`, after the history `[(A, D)]`, if player 1 plays `A` whenever the machines are in a
normal state, the machines are in `P(2, ·)` for two periods and the outcome is `(A, A)` from the
third period on. -/
theorem gTwoPF_after_gAD (τ : RStrategy (fun _ : Fin 2 => Fin 2) 0)
    (hτ : ∀ g k d, pfState Nat.one_pos Nat.zero_lt_two gTwoCycle g = Sum.inl (k, d) → τ g = 0) :
    (∀ t, t < 2 → ∃ r, pfState Nat.one_pos Nat.zero_lt_two gTwoCycle
        (histFrom (Function.update gTwoPF 0 τ) [gAD] t) = Sum.inr ((1 : Fin 2), r)) ∧
      ∀ t, 2 ≤ t → pathFrom (Function.update gTwoPF 0 τ) [gAD] t = gAA := by
  set s' := Function.update gTwoPF 0 τ
  set σ : ℕ → PFState (Fin 2) 1 2 := fun t =>
    pfState Nat.one_pos Nat.zero_lt_two gTwoCycle (histFrom s' [gAD] t)
  have hσ : ∀ t, σ (t + 1) = pfTrans Nat.one_pos Nat.zero_lt_two gTwoCycle (σ t)
      (pathFrom s' [gAD] t) := pf_run_trans _ _ _ s' [gAD]
  obtain ⟨hP, hback⟩ := pf_punish_run hσ 1 (by norm_num) 0 pfState_gAD
  refine ⟨fun t ht => by simpa using hP t (by omega), fun t ht => ?_⟩
  have hnorm : ∀ s (k : Fin 1) d, 2 ≤ s → σ s = Sum.inl (k, d) →
      pathFrom s' [gAD] s = gTwoCycle k := by
    intro s k d _ hs
    funext j
    rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl | rfl
    · simp only [s', pathFrom, play, Function.update_self]
      exact hτ _ k d hs
    · have h1 : pathFrom s' [gAD] s 1 = pfOut gTwoU gTwoCycle 1 (σ s) :=
        pf_run_out gTwoU Nat.one_pos Nat.zero_lt_two gTwoCycle τ [gAD] s 1 (by decide)
      rw [h1, hs]
      rfl
  have := (pf_conform_run hσ (t := 2) (by simpa using hback) hnorm (t - 2)).2
  rwa [show 2 + (t - 2) = t by omega] at this

/-- After `[(A, D)]`, player 1's stream under `gTwoPF` is `(0, 0, 2, 2, …)`, and if he plays `A`
in every period it is pointwise at least as large and larger in the first period. -/
theorem gTwoPF_streams :
    (∀ t, stream gTwoU gTwoPF [gAD] 0 t ≤
      stream gTwoU (Function.update gTwoPF 0 fun _ => 0) [gAD] 0 t) ∧
    stream gTwoU gTwoPF [gAD] 0 0 <
      stream gTwoU (Function.update gTwoPF 0 fun _ => 0) [gAD] 0 0 := by
  have hτs : ∀ g k d, pfState Nat.one_pos Nat.zero_lt_two gTwoCycle g = Sum.inl (k, d) →
      gTwoPF 0 g = 0 := by
    intro g k d hs
    change pfOut gTwoU gTwoCycle 0 (pfState Nat.one_pos Nat.zero_lt_two gTwoCycle g) = 0
    rw [hs]
    rfl
  obtain ⟨hP₁, hA₁⟩ := gTwoPF_after_gAD (gTwoPF 0) hτs
  obtain ⟨hP₂, hA₂⟩ := gTwoPF_after_gAD (fun _ => 0) fun _ _ _ _ => rfl
  rw [Function.update_eq_self] at hP₁ hA₁
  have hlow : ∀ t, t < 2 → stream gTwoU gTwoPF [gAD] 0 t = 0 := by
    intro t ht
    obtain ⟨r, hr⟩ := hP₁ t ht
    have h0 : pathFrom gTwoPF [gAD] t 0 = 1 := by
      change pfOut gTwoU gTwoCycle 0 (pfState Nat.one_pos Nat.zero_lt_two gTwoCycle
        (histFrom gTwoPF [gAD] t)) = 1
      rw [hr]
      simpa [pfOut] using punish_gTwoU_one
    change gTwoU 0 (pathFrom gTwoPF [gAD] t) = 0
    rw [eq_prof2 (pathFrom gTwoPF [gAD] t), h0]
    generalize pathFrom gTwoPF [gAD] t 1 = y
    fin_cases y <;> norm_num [gTwoU]
  have hdev : ∀ t, t < 2 → 1 ≤ stream gTwoU (Function.update gTwoPF 0 fun _ => 0) [gAD] 0 t := by
    intro t _
    change 1 ≤ gTwoU 0 (pathFrom (Function.update gTwoPF 0 fun _ => 0) [gAD] t)
    have h0 : pathFrom (Function.update gTwoPF 0 fun _ => (0 : Fin 2)) [gAD] t 0 = 0 := by
      simp [pathFrom, play]
    rw [eq_prof2 (pathFrom _ [gAD] t), h0]
    generalize pathFrom (Function.update gTwoPF 0 fun _ => (0 : Fin 2)) [gAD] t 1 = y
    fin_cases y <;> norm_num [gTwoU]
  refine ⟨fun t => ?_, by linarith [hlow 0 (by norm_num), hdev 0 (by norm_num)]⟩
  rcases Nat.lt_or_ge t 2 with ht | ht
  · linarith [hlow t ht, hdev t ht]
  · change gTwoU 0 (pathFrom gTwoPF [gAD] t) ≤
      gTwoU 0 (pathFrom (Function.update gTwoPF 0 fun _ => 0) [gAD] t)
    rw [hA₁ t ht, hA₂ t ht]

/-- From a history after which the machines are in `(Norm_1, 0)`, the profile of Proposition
146.2 repeats the cycle. -/
theorem pathFrom_pfProfile_of_start [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (u : ι → Profile A → ℝ) {γ m : ℕ} (hγ : 0 < γ) (hm : 0 < m)
    (c : Fin γ → Profile A) {h : RHist A} (hh : pfState hγ hm c h = pfStart hγ m) (n : ℕ) :
    pathFrom (pfProfile u hγ hm c) h n = cyclePath hγ c n := by
  set s := pfProfile u hγ hm c
  set σ : ℕ → PFState ι γ m := fun t => pfState hγ hm c (histFrom s h t)
  have hnorm : ∀ s' (k : Fin γ) d, 0 ≤ s' → σ s' = Sum.inl (k, d) → pathFrom s h s' = c k :=
    fun s' k d _ hs => by funext j; change pfOut u c j (σ s') = _; rw [hs]; rfl
  simpa using (pf_conform_run (pf_run_trans hγ hm c s h) (t := 0) hh hnorm n).2

/-- The profile `gTwoPF` is a subgame perfect equilibrium of the limit of means repeated game of
`G₂` (Proposition 146.2 with `w = (2, 3)`, `g* = 2`, `m* = 2`). -/
theorem gTwoPF_isSPE : IsSPE lomPrefers gTwoU gTwoPF := by
  refine (pfProfile_isSPE gTwoU Nat.one_pos Nat.zero_lt_two gTwoCycle (w := payoffVec gTwoU gAA)
    (g := 2) (fun i => ?_) (fun i k b => ?_) fun i => ?_).1
  · simp [gTwoCycle, payoffVec]
  · change Fin 2 at b
    fin_cases i <;> fin_cases b <;> norm_num [gTwoCycle, gTwoU]
  · rw [(claim_8_5_i i).2.1]
    fin_cases i <;> norm_num [payoffVec, gTwoU]

theorem gTwoPF_apply (i : Fin 2) (h : RHist (fun _ : Fin 2 => Fin 2)) :
    gTwoPF i h = pfOut gTwoU gTwoCycle i (pfState Nat.one_pos Nat.zero_lt_two gTwoCycle h) := rfl

/-- **Claim** (O&R, §8.6, p. 148). In `G₂`, `v₁ = v₂ = 1`; for the constant path `(A, A)`
(`γ = 1`, `w = (2, 3)`) the maximal gain is `g* = 2` and `m* = 2` satisfies
`γ g* + m* vᵢ ≤ m* wᵢ` while `m* = 1` does not. The resulting profile `gTwoPF` has the outcome
`(A, A)` in every period; after a deviation by the other player, each player chooses `D` for
`m* = 2` periods (whatever happens) and then reverts to `A`. -/
theorem claim_8_6_f :
    (∀ i, minimaxValue gTwoU i = 1) ∧ maxGain gTwoU = 2 ∧
    (∀ i, 1 * maxGain gTwoU + 2 * minimaxValue gTwoU i ≤ 2 * gTwoU i gAA) ∧
    (∃ i, ¬ 1 * maxGain gTwoU + 1 * minimaxValue gTwoU i ≤ 1 * gTwoU i gAA) ∧
    outcome gTwoPF = (fun _ => gAA) ∧
    (gTwoPF 0 [gAD] = 1 ∧ (∀ a, gTwoPF 0 [gAD, a] = 1) ∧ ∀ a b, gTwoPF 0 [gAD, a, b] = 0) ∧
    (gTwoPF 1 [gDA] = 1 ∧ (∀ a, gTwoPF 1 [gDA, a] = 1) ∧ ∀ a b, gTwoPF 1 [gDA, a, b] = 0) := by
  have hv : ∀ i, minimaxValue gTwoU i = 1 := fun i => (claim_8_5_i i).2.1
  have hP1 : ∀ (a : Profile (fun _ : Fin 2 => Fin 2)) (j : Fin 2),
      pfState Nat.one_pos Nat.zero_lt_two gTwoCycle [a] = Sum.inr (j, ⟨1, by norm_num⟩) →
      ∀ b, pfState Nat.one_pos Nat.zero_lt_two gTwoCycle [a, b] =
        Sum.inr (j, ⟨0, by norm_num⟩) := by
    intro a j ha b
    rw [show [a, b] = [a] ++ [b] from rfl, pfState_append_singleton, ha]
    simp [pfTrans]
  have hP0 : ∀ (a b : Profile (fun _ : Fin 2 => Fin 2)) (j : Fin 2),
      pfState Nat.one_pos Nat.zero_lt_two gTwoCycle [a, b] = Sum.inr (j, ⟨0, by norm_num⟩) →
      ∀ e, pfState Nat.one_pos Nat.zero_lt_two gTwoCycle [a, b, e] =
        pfStart Nat.one_pos 2 := by
    intro a b j hab e
    rw [show [a, b, e] = [a, b] ++ [e] from rfl, pfState_append_singleton, hab]
    simp [pfTrans]
  refine ⟨hv, maxGain_gTwoU, fun i => ?_, ⟨0, ?_⟩, ?_, ⟨?_, fun a => ?_, fun a b => ?_⟩,
    ⟨?_, fun a => ?_, fun a b => ?_⟩⟩
  · rw [hv, maxGain_gTwoU]
    fin_cases i <;> norm_num [gTwoU]
  · rw [hv, maxGain_gTwoU]
    norm_num [gTwoU]
  · funext t
    exact pathFrom_pfProfile_of_start gTwoU Nat.one_pos Nat.zero_lt_two gTwoCycle rfl t
  · rw [gTwoPF_apply, pfState_gAD]
    simpa [pfOut] using punish_gTwoU_one
  · rw [gTwoPF_apply, hP1 _ _ pfState_gAD]
    simpa [pfOut] using punish_gTwoU_one
  · rw [gTwoPF_apply, hP0 _ _ _ (hP1 _ _ pfState_gAD a)]
    rfl
  · rw [gTwoPF_apply, pfState_gDA]
    simpa [pfOut] using punish_gTwoU_zero
  · rw [gTwoPF_apply, hP1 _ _ pfState_gDA]
    simpa [pfOut] using punish_gTwoU_zero
  · rw [gTwoPF_apply, hP0 _ _ _ (hP1 _ _ pfState_gDA a)]
    rfl

/-- **Claim** (O&R, pp. 148-149), the payoff streams. The sequence `(1, 1, 2, 2, …)` is preferred
to `(0, 0, 2, 2, …)` under the overtaking criterion and under the discounting criterion for every
`δ ∈ (0, 1)`, while the two are indifferent under the limit of means. -/
theorem claim_8_6_g_streams :
    overtakes (fun t => if t < 2 then 1 else 2) (fun t => if t < 2 then 0 else 2) ∧
    (∀ δ : ℝ, 0 < δ → δ < 1 →
      discPrefers δ (fun t => if t < 2 then 1 else 2) (fun t => if t < 2 then 0 else 2)) ∧
    ¬ lomPrefers (fun t => if t < 2 then 1 else 2) (fun t => if t < 2 then 0 else 2) ∧
    ¬ lomPrefers (fun t => if t < 2 then 0 else 2) (fun t => if t < 2 then 1 else 2) := by
  have hge : ∀ t : ℕ, (if t < 2 then (0 : ℝ) else 2) ≤ if t < 2 then 1 else 2 := by
    intro t
    split_ifs <;> norm_num
  have hlt : (if (0 : ℕ) < 2 then (0 : ℝ) else 2) < if (0 : ℕ) < 2 then 1 else 2 := by norm_num
  have hb : ∀ c : ℝ, 0 ≤ c → c ≤ 2 → BoundedStream fun t : ℕ => if t < 2 then c else 2 :=
    fun c h0 h2 => ⟨2, fun t => by
      simp only
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith⟩
  have hl := claim_8_3_l_lom (v := fun t : ℕ => if t < 2 then (1 : ℝ) else 2)
    (v' := fun t : ℕ => if t < 2 then (0 : ℝ) else 2) (N := 2) fun t ht => by
      simp [show ¬ t < 2 by omega]
  exact ⟨claim_8_3_p hge 0 hlt, fun δ h0 h1 => claim_8_3_l_disc_of_le (hb 1 (by norm_num)
    (by norm_num)) (hb 0 le_rfl (by norm_num)) h0 h1 hge 0 hlt, hl.1, hl.2.1⟩

/-- **Claim** (O&R, pp. 148-149). The profile `gTwoPF` of Proposition 146.2 in `G₂` is a subgame
perfect equilibrium under the limit of means, but not under the overtaking criterion and not
under the discounting criterion for any `δ ∈ (0, 1)`: after `(A, D)` (player 2 deviated),
player 1's punishment gives him the stream `(0, 0, 2, 2, …)`, while choosing `A` throughout
gives him at least `1` in the two punishment periods and the same afterwards. -/
theorem claim_8_6_g :
    IsSPE lomPrefers gTwoU gTwoPF ∧ ¬ IsSPE overtakes gTwoU gTwoPF ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 → ¬ IsSPE (discPrefers δ) gTwoU gTwoPF := by
  obtain ⟨hge, hlt⟩ := gTwoPF_streams
  obtain ⟨M, hM⟩ := def_8_3_a_finite gTwoU
  refine ⟨gTwoPF_isSPE, fun hs => hs [gAD] 0 (fun _ => 0) (claim_8_3_p hge 0 hlt),
    fun δ h0 h1 hs => hs [gAD] 0 (fun _ => 0) ?_⟩
  exact claim_8_3_l_disc_of_le (boundedStream_stream hM _ _ _) (boundedStream_stream hM _ _ _)
    h0 h1 hge 0 hlt

/-! ## Claim 8.2 (b): the infinitely repeated Prisoner's Dilemma -/

/-- **Claim** (O&R, §8.2, pp. 134-135: "in the infinitely repeated game the set of subgame
perfect equilibrium payoff profiles is huge"), limit of means kernel. In the infinitely repeated
Prisoner's Dilemma every feasible payoff profile `w` with `w₁, w₂ > 1` (the minmax payoffs) is a
subgame perfect equilibrium payoff profile of the limit of means repeated game; in particular
`(3, 3)` is. (The discounting kernel, the grim profile for `δ ≥ 1/3`, is `claim_8_1_b`.) -/
theorem claim_8_2_b :
    (∀ w : Fin 2 → ℝ, IsFeasible pdU w → (∀ i, 1 < w i) →
      ∃ s, IsSPE lomPrefers pdU s ∧ HasLoMValue pdU s w) ∧
    ∃ s, IsSPE lomPrefers pdU s ∧ HasLoMValue pdU s fun _ => 3 := by
  have key : ∀ w : Fin 2 → ℝ, IsFeasible pdU w → (∀ i, 1 < w i) →
      ∃ s, IsSPE lomPrefers pdU s ∧ HasLoMValue pdU s w :=
    fun w hf h1 => proposition_146_2 pdU hf fun i => by rw [(claim_8_5_i i).1.1]; exact h1 i
  refine ⟨key, key _ (def_8_3_v pdU ⟨prof2 0 0, ?_⟩) fun i => by norm_num⟩
  funext i
  fin_cases i <;> norm_num [payoffVec, pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁,
    prisonersDilemmaU₂]

/-! ## Exercise 148.1: a long-lived player against short-lived players -/

variable {B : Fin 2 → Type*}

/-- **Exercise 148.1** (O&R, p. 148), the game. The strategic game `G = ⟨{1, 2}, (Bᵢ), (uᵢ)⟩` is
played in every period between the long-lived player 1 and a short-lived player `2_t` who lives
only in period `t` and observes all previous actions. A strategy profile is an `RProfile B`:
`s 0` is player 1's strategy and `s 1 h` is the action of the short-lived player of the period
after `h`. Player 1 compares payoff streams by the limit of means; player `2_t` cares only about
his payoff in period `t`. A subgame perfect equilibrium: after every history `h`, player 1 has no
profitable deviation, and no short-lived player `2_t` who has yet to move (Lean period
`t ≥ |h|`) gains by changing his strategy (his action after histories of length `t`). -/
def IsLongShortSPE (u : Fin 2 → Profile B → ℝ) (s : RProfile B) : Prop :=
  (∀ (h : RHist B) (τ : RStrategy B 0),
      ¬ lomPrefers (stream u (Function.update s 0 τ) h 0) (stream u s h 0)) ∧
    ∀ (h : RHist B) (t : ℕ) (σ : RStrategy B 1), h.length ≤ t →
      u 1 (pathFrom (Function.update s 1 fun g => if g.length = t then σ g else s 1 g) h
        (t - h.length)) ≤ u 1 (pathFrom s h (t - h.length))

/-- The condition on the short-lived players reduces to: after every history, the short-lived
player of that period best-responds to player 1's action. -/
theorem isLongShortSPE_iff (u : Fin 2 → Profile B → ℝ) (s : RProfile B) :
    IsLongShortSPE u s ↔
      (∀ (h : RHist B) (τ : RStrategy B 0),
        ¬ lomPrefers (stream u (Function.update s 0 τ) h 0) (stream u s h 0)) ∧
      ∀ (h : RHist B) (b : B 1), u 1 (Function.update (play s h) 1 b) ≤ u 1 (play s h) := by
  refine and_congr_right fun _ => ⟨fun hs h b => ?_, fun hs h t σ ht => ?_⟩
  · have := hs h h.length (fun _ => b) le_rfl
    rw [Nat.sub_self] at this
    have e1 : pathFrom (Function.update s 1 fun g => if g.length = h.length then b else s 1 g) h 0
        = Function.update (play s h) 1 b := by
      funext j
      rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl | rfl
      · simp [pathFrom, play, histFrom]
      · simp [pathFrom, play, histFrom]
    rw [e1] at this
    exact this
  · set s' := Function.update s 1 fun g => if g.length = t then σ g else s 1 g
    have hplay : ∀ g : RHist B, g.length ≠ t → play s' g = play s g := by
      intro g hg
      funext j
      rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl | rfl
      · simp [s', play]
      · simp [s', play, hg]
    have hhist : ∀ n, n ≤ t - h.length → histFrom s' h n = histFrom s h n := by
      intro n
      induction n with
      | zero => exact fun _ => rfl
      | succ n ih =>
        intro hn
        rw [histFrom_succ', histFrom_succ', ih (by omega)]
        congr 2
        unfold pathFrom
        rw [ih (by omega), hplay]
        rw [length_histFrom]
        omega
    have hlen : (histFrom s h (t - h.length)).length = t := by
      rw [length_histFrom]
      omega
    unfold pathFrom
    rw [hhist _ le_rfl]
    have hupd : play s' (histFrom s h (t - h.length)) =
        Function.update (play s (histFrom s h (t - h.length))) 1
          (σ (histFrom s h (t - h.length))) := by
      funext j
      rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl | rfl
      · simp [s', play]
      · simp [s', play, hlen]
    rw [hupd]
    exact hs _ _

/-- The indicator that player 1 plays `C` (action `0`) in period `t` after `h` under `s`. -/
noncomputable def coopInd (s : RProfile (fun _ : Fin 2 => Fin 2))
    (h : RHist (fun _ : Fin 2 => Fin 2)) (t : ℕ) : ℝ :=
  if pathFrom s h t 0 = 0 then 1 else 0

/-- When the short-lived players always play `D`, player 1's Prisoner's Dilemma payoff is `0`
when he plays `C` and `1` when he plays `D`. -/
theorem stream_pdU_of_shortD {s : RProfile (fun _ : Fin 2 => Fin 2)} (hD : ∀ g, s 1 g = 1)
    (h : RHist (fun _ : Fin 2 => Fin 2)) (t : ℕ) : stream pdU s h 0 t = 1 - coopInd s h t := by
  have h1 : pathFrom s h t 1 = 1 := hD _
  change pdU 0 (pathFrom s h t) = 1 - coopInd s h t
  unfold coopInd
  rw [eq_prof2 (pathFrom s h t), h1]
  simp only [prof2_zero]
  generalize pathFrom s h t 0 = a
  fin_cases a <;> norm_num [pdU, prisonersDilemmaPayoff, prisonersDilemmaU₁]

/-- **Exercise 148.1 (a)** (O&R, p. 148). With `G` the Prisoner's Dilemma, a profile is a
subgame perfect equilibrium of the game with the long-lived player 1 (limit of means) and the
short-lived players `2_t` iff (i) after every history the short-lived player plays `D`, and (ii)
after every history `h`, along the continuation path player 1 plays `C` with lower asymptotic
density `0`: for every `ε > 0` the fraction of periods up to `T` in which he plays `C` is
infinitely often at most `ε`. (The limit of means does not penalise `C` in a set of periods of
density zero.) -/
theorem exercise_148_1_a (s : RProfile (fun _ : Fin 2 => Fin 2)) :
    IsLongShortSPE pdU s ↔ (∀ h, s 1 h = 1) ∧
      ∀ h, ∀ ε > 0, ∃ᶠ T in Filter.atTop,
        (∑ t ∈ Finset.range T, coopInd s h t) / (T : ℝ) ≤ ε := by
  rw [isLongShortSPE_iff]
  have hdom := (claim_8_5_j).1 1
  have hBR : (∀ (h : RHist (fun _ : Fin 2 => Fin 2)) (b : Fin 2),
      pdU 1 (Function.update (play s h) 1 b) ≤ pdU 1 (play s h)) ↔ ∀ h, s 1 h = 1 := by
    constructor
    · intro hs h
      by_contra hne
      have h0 : s 1 h = 0 := by
        have : ∀ a : Fin 2, a ≠ 1 → a = 0 := by decide
        exact this _ hne
      have hfix : Function.update (play s h) 1 0 = play s h := by
        rw [Function.update_eq_self_iff]
        exact h0.symm
      have := hdom (play s h)
      rw [hfix] at this
      linarith [hs h 1]
    · intro hD h b
      have hfix : play s h = Function.update (play s h) 1 1 := by
        rw [eq_comm, Function.update_eq_self_iff]
        exact (hD h).symm
      rw [hfix, Function.update_idem]
      fin_cases b
      · exact (hdom _).le
      · exact le_rfl
  rw [hBR, and_comm]
  refine and_congr_right fun hD => ?_
  have hD' : ∀ τ g, Function.update s 0 τ 1 g = 1 := fun τ g => by
    rw [Function.update_of_ne (by decide)]
    exact hD g
  constructor
  · intro hs h ε hε
    by_contra hfreq
    rw [Filter.not_frequently] at hfreq
    refine hs h (fun _ => 1) ⟨ε, hε, ?_⟩
    filter_upwards [hfreq] with T hT
    have hdiff : ∀ t, stream pdU (Function.update s 0 fun _ => 1) h 0 t - stream pdU s h 0 t =
        coopInd s h t := by
      intro t
      rw [stream_pdU_of_shortD (hD' _) h t, stream_pdU_of_shortD hD h t]
      simp [coopInd, pathFrom, play]
    simp only [hdiff]
    exact lt_of_not_ge hT
  · rintro hdens h τ ⟨ε, hε, hev⟩
    obtain ⟨T, h1, h2⟩ := (hev.and_frequently (hdens h ε hε)).exists
    have hle : ∑ t ∈ Finset.range T,
        (stream pdU (Function.update s 0 τ) h 0 t - stream pdU s h 0 t) ≤
        ∑ t ∈ Finset.range T, coopInd s h t := by
      refine Finset.sum_le_sum fun t _ => ?_
      rw [stream_pdU_of_shortD (hD' τ) h t, stream_pdU_of_shortD hD h t]
      have : 0 ≤ coopInd (Function.update s 0 τ) h t := by unfold coopInd; split_ifs <;> norm_num
      linarith
    have := div_le_div_of_nonneg_right hle (Nat.cast_nonneg (α := ℝ) T)
    linarith

/-- **Exercise 148.1 (a)** (O&R, p. 148), consequences. In every subgame perfect equilibrium of
the game with the Prisoner's Dilemma, player 1's limit of means payoff after any history is `1`
whenever it exists; the profile in which everybody always plays `D` is a subgame perfect
equilibrium, and so is the profile in which player 1 plays `C` in the first period only (so that
the equilibria do not all have player 1 play `D` after every history). -/
theorem exercise_148_1_a_payoff :
    (∀ s : RProfile (fun _ : Fin 2 => Fin 2), IsLongShortSPE pdU s →
      ∀ h x, HasLoMPayoff (stream pdU s h 0) x → x = 1) ∧
    IsLongShortSPE pdU (fun _ _ => 1) ∧
    IsLongShortSPE pdU (fun i h => if i = 0 ∧ h = [] then 0 else 1) := by
  refine ⟨fun s hs h x hx => ?_, ?_, ?_⟩
  · obtain ⟨hD, hdens⟩ := (exercise_148_1_a s).1 hs
    have hstr := stream_pdU_of_shortD hD h
    have hle : x ≤ 1 := by
      refine le_of_tendsto' hx fun T => ?_
      rcases Nat.eq_zero_or_pos T with rfl | hT
      · simp
      · rw [div_le_one (by exact_mod_cast hT)]
        refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun t _ => ?_).trans
          (le_of_eq (by simp))
        rw [hstr t]
        have : 0 ≤ coopInd s h t := by unfold coopInd; split_ifs <;> norm_num
        linarith
    by_contra hne
    have hlt : x < 1 := lt_of_le_of_ne hle hne
    have hev := (tendsto_order.1 hx).2 ((1 + x) / 2) (by linarith)
    obtain ⟨T, h1, h2, hT⟩ := (hev.and_frequently ((hdens h ((1 - x) / 2)
      (by linarith)).and_eventually (Filter.eventually_ge_atTop 1))).exists
    have hTR : (0 : ℝ) < T := by exact_mod_cast hT
    have hsum : ∑ t ∈ Finset.range T, stream pdU s h 0 t =
        T - ∑ t ∈ Finset.range T, coopInd s h t := by
      simp [hstr, Finset.sum_sub_distrib]
    rw [hsum, sub_div, div_self hTR.ne'] at h1
    linarith
  · rw [exercise_148_1_a]
    refine ⟨fun _ => rfl, fun h ε hε => Filter.Eventually.frequently ?_⟩
    filter_upwards with T
    have : ∀ t, coopInd (fun _ _ => 1) h t = 0 := fun t => by simp [coopInd, pathFrom, play]
    simp only [this, Finset.sum_const_zero, zero_div]
    exact hε.le
  · rw [exercise_148_1_a]
    refine ⟨fun _ => rfl, fun h ε hε => Filter.Eventually.frequently ?_⟩
    have hzero : ∀ t, 1 ≤ t →
        coopInd (fun i h => if i = 0 ∧ h = [] then 0 else 1) h t = 0 := by
      intro t ht
      have hne : histFrom (fun i (h : RHist (fun _ : Fin 2 => Fin 2)) =>
          if i = 0 ∧ h = [] then (0 : Fin 2) else 1) h t ≠ [] := by
        intro he
        have := congrArg List.length he
        rw [length_histFrom] at this
        simp at this
        omega
      simp [coopInd, pathFrom, play, hne]
    have hsum : ∀ T, ∑ t ∈ Finset.range T,
        coopInd (fun i h => if i = 0 ∧ h = [] then 0 else 1) h t ≤ 1 := by
      intro T
      rcases Nat.eq_zero_or_pos T with rfl | hT
      · simp
      · rw [← Nat.sub_add_cancel hT, Finset.sum_range_succ']
        rw [Finset.sum_eq_zero fun t _ => hzero (t + 1) (by omega), zero_add]
        unfold coopInd
        split_ifs <;> norm_num
    filter_upwards [(tendsto_order.1 (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))).2 ε hε,
      Filter.eventually_ge_atTop 1] with T h1 hT
    have hTR : (0 : ℝ) < T := by exact_mod_cast hT
    exact (div_le_div_of_nonneg_right (hsum T) hTR.le).trans h1.le

/-- The modified Prisoner's Dilemma of Exercise 148.1 (b): `(C, C) ↦ (3, 3)`, `(C, D) ↦ (0, 0)`,
`(D, C) ↦ (4, 0)`, `(D, D) ↦ (1, 1)` (player 2's payoff at `(C, D)` is `0` instead of `4`). -/
def pdModU : Fin 2 → Profile (fun _ : Fin 2 => Fin 2) → ℝ :=
  (payoffTable ![![3, 0], ![4, 1]] ![![3, 0], ![0, 1]]).payoff

/-- Player 1's target action in (Lean) period `n`: `C` if `n mod q < p`, otherwise `D` (a cycle
of length `q` with `p` periods of `C`). -/
def lsTarget (p q n : ℕ) : Fin 2 := if n % q < p then 0 else 1

/-- Player 1 has deviated from his target actions in the history `h`. -/
def LSDev (p q : ℕ) (h : RHist (fun _ : Fin 2 => Fin 2)) : Prop :=
  ∃ k, ∃ hk : k < h.length, h[k] 0 ≠ lsTarget p q k

open Classical in
/-- The profile of Exercise 148.1 (b): player 1 follows his target actions until he first
deviates from them, and plays `D` forever after; each short-lived player plays the action
prescribed for player 1 (his strict best response in the modified game). -/
noncomputable def lsProfile (p q : ℕ) : RProfile (fun _ : Fin 2 => Fin 2) :=
  fun _ h => if LSDev p q h then 1 else lsTarget p q h.length

theorem lsDev_append_singleton (p q : ℕ) (h : RHist (fun _ : Fin 2 => Fin 2))
    (a : Profile (fun _ : Fin 2 => Fin 2)) :
    LSDev p q (h ++ [a]) ↔ LSDev p q h ∨ a 0 ≠ lsTarget p q h.length := by
  constructor
  · rintro ⟨k, hk, hne⟩
    rw [List.getElem_append] at hne
    split_ifs at hne with hkh
    · exact Or.inl ⟨k, hkh, hne⟩
    · right
      simp only [List.length_append, List.length_singleton] at hk
      obtain rfl : k = h.length := by omega
      simpa using hne
  · rintro (⟨k, hk, hne⟩ | hne)
    · refine ⟨k, by simp; omega, ?_⟩
      rwa [List.getElem_append_left hk]
    · exact ⟨h.length, by simp, by simpa using hne⟩

/-- Along any path, once player 1 has deviated he stays a deviant. -/
theorem lsDev_histFrom_mono (p q : ℕ) (r : RProfile (fun _ : Fin 2 => Fin 2))
    (h : RHist (fun _ : Fin 2 => Fin 2)) {t : ℕ} (ht : LSDev p q (histFrom r h t)) (n : ℕ) :
    LSDev p q (histFrom r h (t + n)) := by
  induction n with
  | zero => exact ht
  | succ n ih =>
    rw [← add_assoc, histFrom_succ', lsDev_append_singleton]
    exact Or.inl ih

/-- The payoff of player 1 on the target path in (Lean) period `n`. -/
def lsPay (p q n : ℕ) : ℝ := if n % q < p then 3 else 1

theorem pdModU_target (p q n : ℕ) :
    pdModU 0 (prof2 (lsTarget p q n) (lsTarget p q n)) = lsPay p q n := by
  unfold lsTarget lsPay
  split_ifs <;> norm_num [pdModU]

/-- On a path along which player 1 has not deviated, the outcome is the target outcome. -/
theorem ls_path_of_nodev {p q : ℕ} {r : RProfile (fun _ : Fin 2 => Fin 2)}
    (hr : r 1 = lsProfile p q 1) (h : RHist (fun _ : Fin 2 => Fin 2)) (t : ℕ)
    (hn : ¬ LSDev p q (histFrom r h (t + 1))) :
    pathFrom r h t = prof2 (lsTarget p q (h.length + t)) (lsTarget p q (h.length + t)) := by
  rw [histFrom_succ', lsDev_append_singleton, not_or, not_not] at hn
  obtain ⟨hn1, hn2⟩ := hn
  rw [length_histFrom] at hn2
  rw [eq_prof2 (pathFrom r h t), hn2]
  congr 1
  change r 1 (histFrom r h t) = _
  rw [hr]
  simp [lsProfile, hn1, length_histFrom]

/-- Without deviations, `lsProfile` follows the target path. -/
theorem ls_nodev_self {p q : ℕ} {h : RHist (fun _ : Fin 2 => Fin 2)} (hh : ¬ LSDev p q h)
    (t : ℕ) : ¬ LSDev p q (histFrom (lsProfile p q) h t) := by
  induction t with
  | zero => exact hh
  | succ t ih =>
    rw [histFrom_succ', lsDev_append_singleton, not_or, not_not]
    refine ⟨ih, ?_⟩
    change lsProfile p q 0 (histFrom (lsProfile p q) h t) = _
    simp [lsProfile, ih]

/-- The limit of means payoff of player 1 under `lsProfile`: `(2p + q)/q` after a history without
deviation (the average over the cycle) and `1` after a deviation. -/
theorem ls_stream_lom {p q : ℕ} (hq : 0 < q) (hpq : p ≤ q) (h : RHist (fun _ : Fin 2 => Fin 2)) :
    (LSDev p q h → HasLoMPayoff (stream pdModU (lsProfile p q) h 0) 1) ∧
      (¬ LSDev p q h → HasLoMPayoff (stream pdModU (lsProfile p q) h 0)
        (((2 * p + q : ℕ) : ℝ) / q)) := by
  refine ⟨fun hh => ?_, fun hh => ?_⟩
  · have hc : stream pdModU (lsProfile p q) h 0 = fun _ => 1 := by
      funext t
      have hd := lsDev_histFrom_mono p q (lsProfile p q) h (t := 0) hh t
      rw [zero_add] at hd
      change pdModU 0 (pathFrom (lsProfile p q) h t) = 1
      have : pathFrom (lsProfile p q) h t = prof2 1 1 := by
        rw [eq_prof2 (pathFrom (lsProfile p q) h t)]
        simp [pathFrom, play, lsProfile, hd]
      rw [this]
      norm_num [pdModU]
    rw [hc]
    exact hasLoMPayoff_const 1
  · have hs : stream pdModU (lsProfile p q) h 0 = fun t => lsPay p q (h.length + t) := by
      funext t
      change pdModU 0 (pathFrom (lsProfile p q) h t) = _
      rw [ls_path_of_nodev rfl h t (ls_nodev_self hh (t + 1)), pdModU_target]
    have hper : ∀ n, lsPay p q (n + q) = lsPay p q n := fun n => by simp [lsPay]
    have hper' : ∀ t, lsPay p q (h.length + (t + q)) = lsPay p q (h.length + t) :=
      fun t => by rw [← add_assoc, hper]
    have hB : ∀ t, |lsPay p q (h.length + t)| ≤ 3 := fun t => by
      unfold lsPay
      split_ifs <;> norm_num
    have hlom := hasLoMPayoff_periodic hq hper' hB
    have hsum : ∑ t ∈ Finset.range q, lsPay p q (h.length + t) = ((2 * p + q : ℕ) : ℝ) := by
      rw [sum_range_periodic_window hper, ← Finset.sum_range_add_sum_Ico _ hpq]
      have h1 : ∑ t ∈ Finset.range p, lsPay p q t = 3 * p := by
        rw [Finset.sum_congr rfl (g := fun _ => (3 : ℝ)) fun t ht => by
          simp [lsPay, Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_range.1 ht) hpq),
            Finset.mem_range.1 ht]]
        simp [mul_comm]
      have h2 : ∑ t ∈ Finset.Ico p q, lsPay p q t = (q - p : ℕ) := by
        rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) fun t ht => by
          have := Finset.mem_Ico.1 ht
          simp [lsPay, Nat.mod_eq_of_lt this.2, show ¬ t < p by omega]]
        simp
      rw [h1, h2]
      push_cast [hpq]
      ring
    rw [hs]
    rwa [hsum] at hlom

/-- `lsProfile` is a subgame perfect equilibrium of the game with the long-lived player 1 and
short-lived players, with `G` the modified Prisoner's Dilemma. -/
theorem lsProfile_isLongShortSPE {p q : ℕ} (hq : 0 < q) (hpq : p ≤ q) :
    IsLongShortSPE pdModU (lsProfile p q) := by
  rw [isLongShortSPE_iff]
  refine ⟨fun h τ => ?_, fun h b => ?_⟩
  · set r := Function.update (lsProfile p q) 0 τ
    have hr : r 1 = lsProfile p q 1 := by simp [r]
    obtain ⟨y, hy, hval⟩ : ∃ y : ℝ, 1 ≤ y ∧ HasLoMPayoff (stream pdModU (lsProfile p q) h 0) y := by
      by_cases hh : LSDev p q h
      · exact ⟨1, le_rfl, (ls_stream_lom hq hpq h).1 hh⟩
      · refine ⟨_, ?_, (ls_stream_lom hq hpq h).2 hh⟩
        rw [le_div_iff₀ (by exact_mod_cast hq)]
        push_cast
        linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
    by_cases hdev : ∃ t₀, LSDev p q (histFrom r h t₀)
    · obtain ⟨t₀, ht₀⟩ := hdev
      refine not_lomPrefers_of_eventually_le (N := t₀) (v := 1) (fun t ht => ?_) hval hy
      have hd := lsDev_histFrom_mono p q r h ht₀ (t - t₀)
      rw [Nat.add_sub_cancel' ht] at hd
      change pdModU 0 (pathFrom r h t) ≤ 1
      have h1 : pathFrom r h t 1 = 1 := by
        change r 1 (histFrom r h t) = 1
        rw [hr]
        simp [lsProfile, hd]
      rw [eq_prof2 (pathFrom r h t), h1]
      generalize pathFrom r h t 0 = a
      fin_cases a <;> norm_num [pdModU]
    · simp only [not_exists] at hdev
      have hh : ¬ LSDev p q h := hdev 0
      have heq : stream pdModU r h 0 = stream pdModU (lsProfile p q) h 0 := by
        funext t
        change pdModU 0 (pathFrom r h t) = pdModU 0 (pathFrom (lsProfile p q) h t)
        rw [ls_path_of_nodev hr h t (hdev (t + 1)),
          ls_path_of_nodev rfl h t (ls_nodev_self hh (t + 1))]
      rw [heq]
      exact lomPrefers_irrefl _
  · have hplay : play (lsProfile p q) h = prof2 (lsProfile p q 0 h) (lsProfile p q 0 h) := by
      rw [eq_prof2 (play (lsProfile p q) h)]
      rfl
    rw [hplay]
    change Fin 2 at b
    generalize lsProfile p q 0 h = a
    fin_cases a <;> fin_cases b <;> norm_num [pdModU]

/-- **Exercise 148.1 (b)** (O&R, p. 148). When `G` is the Prisoner's Dilemma modified so that
player 2's payoff at `(C, D)` is `0`, for every rational `x ∈ [1, 3]` there is a subgame perfect
equilibrium of the game with the long-lived player 1 and short-lived players in which player 1's
average (limit of means) payoff is `x`: player 1 plays `C` in a fraction `(x − 1)/2` of the
periods of a cycle, `D` otherwise, and `D` forever after a deviation; each short-lived player
matches player 1's prescribed action. -/
theorem exercise_148_1_b (x : ℚ) (h1 : 1 ≤ x) (h3 : x ≤ 3) :
    ∃ s : RProfile (fun _ : Fin 2 => Fin 2), IsLongShortSPE pdModU s ∧
      HasLoMPayoff (stream pdModU s [] 0) x := by
  set f : ℚ := (x - 1) / 2
  have hf0 : 0 ≤ f := by simp only [f]; linarith
  have hf1 : f ≤ 1 := by simp only [f]; linarith
  set p := f.num.toNat
  set q := f.den
  have hq : 0 < q := f.den_pos
  have hp : (p : ℤ) = f.num := Int.toNat_of_nonneg (Rat.num_nonneg.2 hf0)
  have hfpq : (f : ℝ) = (p : ℝ) / q := by
    rw [Rat.cast_def, ← hp]
    rfl
  have hpq : p ≤ q := by
    have : (p : ℝ) / q ≤ 1 := by rw [← hfpq]; exact_mod_cast hf1
    rw [div_le_one (by exact_mod_cast hq)] at this
    exact_mod_cast this
  refine ⟨lsProfile p q, lsProfile_isLongShortSPE hq hpq, ?_⟩
  have hnd : ¬ LSDev p q [] := fun ⟨k, hk, _⟩ => absurd hk (Nat.not_lt_zero _)
  have := (ls_stream_lom hq hpq []).2 hnd
  convert this using 1
  have hx : (x : ℝ) = 1 + 2 * (f : ℝ) := by
    simp only [f]
    push_cast
    ring
  rw [hx, hfpq]
  field_simp
  push_cast
  ring

end OR.RepeatedGames
