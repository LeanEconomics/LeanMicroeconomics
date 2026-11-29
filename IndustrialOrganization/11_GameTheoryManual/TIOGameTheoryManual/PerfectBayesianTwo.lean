/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOGameTheoryManual.PerfectBayesian

/-!
# The chain store (Exercise 11.12) and sequential bargaining (§11.5.2)

Tirole, Exercise 11.12 with Figure 11.12 (p. 440) and its Answer (p. 456), and §11.5.2 with
equations (11.5)-(11.6) (pp. 440-441).

* **Chain store** (Figure 11.12: out gives the incumbent `3/4`; entry followed by predation
  `(−1, −1)`, by acquiescence `(0, 1)`). The tough incumbent (probability `x`) always preys.
  With `k` markets left and posterior `x` the soft incumbent's equilibrium payoffs are the set
  `csVals k x`, defined by backward induction over one-market stages (`CSStage`): the entrant's
  entry probability `e`, the soft type's predation probability `y`, the Bayes posterior `q`
  after predation, and continuation payoffs drawn from the equilibrium payoff sets at the
  posteriors after predation (`q`), acquiescence (`0`) and no entry (`x`). Continuations may
  depend on the history, not only on the posterior.
* **Exercise 11.12 (i)** (`exercise_11_12_i`): with complete information (`x = 0`) every entrant
  enters and the incumbent never preys, for every number of markets (Selten's paradox).
* **Exercise 11.12 (ii)** (`exercise_11_12_ii`): with `n` markets left, the entrant enters for
  sure if `x < 1/2^⌈n/2⌉` and stays out for sure if `x > 1/2^⌈n/2⌉`; the one-entrant case
  (`exercise_11_12_ii_one`, threshold `1/2`); the soft incumbent never preys at date `n − 1`,
  preys for sure when `x > 1/2^(⌈n/2⌉ − 1)` and otherwise randomises to bring the posterior to
  `1/2^(⌈n/2⌉ − 1)` (`answer_11_12_soft_prey`, `answer_11_12_soft_target`), with the Answer's
  computations at date `n − 2` (`answer_11_12_date_n_minus_2`).
* **Correction**: the Answer's "entrant 1 stays out if `x > 1/2^(n−1)`" holds only for
  `n = 2, 3`; for `n ≥ 4` the entrant enters in every equilibrium when
  `1/2^(n−1) < x < 1/2^⌈n/2⌉` (`answer_11_12_false`), e.g. `n = 4`, `x = 3/16`, where an
  equilibrium exists (`answer_11_12_counterexample`); for `n = 1` the formula gives `1` instead
  of `1/2` (`answer_11_12_false_one`).
* **Sequential bargaining** (§11.5.2, `BargParams`): second-period acceptance
  (`claim_11_5_g`), (11.5) (`eq_11_5`), monotonicity in the buyer's value (`claim_11_5_h`),
  the posterior after refusal is at most `1/2` (`claim_11_5_i`), the second offer is `b̲`
  (`claim_11_5_j`), the first-period acceptance rules and `b̃ = δ_b b̲ + (1 − δ_b) b̄`
  (`claim_11_5_k`), the seller's choice between `b̲` and `b̃` (`eq_11_6`); the equilibrium
  outcome is unique when `b̲ ≠ (b̃ + δ_s b̲)/2` (`claim_11_5_l`), a PBE exists
  (`claim_11_5_l_exists`), but off-path beliefs and second offers are not unique
  (`claim_11_5_l_not_unique`), and at equality both first offers are equilibria
  (`claim_11_5_l_tie`).
Departures (see the corrections file): the chain-store equilibrium is characterised through
the posterior (the book's "posterior beliefs `x_i` at the beginning of date `i`") with the
tough type committed to preying and the belief after acquiescence `0`; in the bargaining game
the buyer's ties are broken towards acceptance (Tirole's "buys if and only if `p₂ ≤ b`" and
(11.5) with `≥`) and the seller uses pure strategies; "unique PBE" holds for the outcome, not
for off-path beliefs.
-/

namespace TIO.GameTheoryManual

/-! ### Exercise 11.12: the chain store (Figure 11.12) -/

/-- The entrant's expected payoff from entering when the incumbent preys with total probability
`x + (1 − x)y` (`−1` against predation, `1` against acquiescence; staying out gives `0`). -/
def csGain (x y : ℝ) : ℝ := 1 - 2 * (x + (1 - x) * y)

/-- **Exercise 11.12, one market** (Tirole, pp. 440, 456). Equilibrium conditions in a market
with prior `x` that the incumbent is tough, given the sets `W p` of the soft incumbent's
equilibrium payoffs in the remaining markets at posterior `p`: entry probability `e`, the soft
type's predation probability `y`, Bayes' rule `q(x + (1 − x)y) = x` for the posterior `q` after
predation, continuation payoffs `wP ∈ W q` (after predation), `wA ∈ W 0` (after acquiescence,
which reveals the soft type) and `wO ∈ W x` (after no entry), and optimality of `e` and `y`. -/
structure CSStage (W : ℝ → Set ℝ) (x : ℝ) where
  /-- Entry probability. -/
  e : ℝ
  /-- The soft incumbent's predation probability. -/
  y : ℝ
  /-- Posterior after predation. -/
  q : ℝ
  /-- Continuation payoff after predation. -/
  wP : ℝ
  /-- Continuation payoff after acquiescence. -/
  wA : ℝ
  /-- Continuation payoff after no entry. -/
  wO : ℝ
  he : e ∈ Set.Icc (0 : ℝ) 1
  hy : y ∈ Set.Icc (0 : ℝ) 1
  hq : q ∈ Set.Icc (0 : ℝ) 1
  bayes : q * (x + (1 - x) * y) = x
  memP : wP ∈ W q
  memA : wA ∈ W 0
  memO : wO ∈ W x
  entPos : 0 < e → 0 ≤ csGain x y
  entLt : e < 1 → csGain x y ≤ 0
  softPos : 0 < y → wA ≤ -1 + wP
  softLt : y < 1 → -1 + wP ≤ wA

/-- The soft incumbent's payoff in a stage: after entry `y(−1 + wP) + (1 − y)wA`, after no entry
`3/4 + wO`. -/
noncomputable def CSStage.value {W : ℝ → Set ℝ} {x : ℝ} (s : CSStage W x) : ℝ :=
  s.e * (s.y * (-1 + s.wP) + (1 - s.y) * s.wA) + (1 - s.e) * (3 / 4 + s.wO)

/-- **Exercise 11.12** (Tirole, p. 440). The soft incumbent's equilibrium payoffs with `k`
markets left and posterior `x`: `{0}` when no market is left, otherwise the values of the
stage equilibria whose continuations are equilibrium payoffs with `k − 1` markets left. -/
def csVals : ℕ → ℝ → Set ℝ
  | 0 => fun _ => {0}
  | k + 1 => fun x => {v | ∃ s : CSStage (csVals k) x, s.value = v}

theorem csVals_zero (x : ℝ) : csVals 0 x = {0} := rfl

theorem mem_csVals_succ {k : ℕ} {x v : ℝ} :
    v ∈ csVals (k + 1) x ↔ ∃ s : CSStage (csVals k) x, s.value = v := Iff.rfl

/-- **Exercise 11.12 (i)** (Tirole, p. 440; Answer, p. 456): Selten's chain-store paradox. With
complete information (the incumbent is soft, `x = 0`), whatever the number `k + 1` of markets
left, in every equilibrium of the current market the entrant enters for sure and the incumbent
acquiesces for sure, and the incumbent's payoff is `0`; such an equilibrium exists. -/
theorem exercise_11_12_i (k : ℕ) :
    csVals k 0 = {0} ∧ ∀ s : CSStage (csVals k) 0, s.e = 1 ∧ s.y = 0 ∧ s.value = 0 := by
  have hstage : ∀ k, csVals k 0 = {0} →
      ∀ s : CSStage (csVals k) 0, s.e = 1 ∧ s.y = 0 ∧ s.value = 0 := by
    intro k hk s
    have hA : s.wA = 0 := by simpa [hk] using s.memA
    have hy : s.y = 0 := by
      by_contra hne
      have hpos : 0 < s.y := lt_of_le_of_ne s.hy.1 (Ne.symm hne)
      have hb := s.bayes
      have hq : s.q = 0 := by
        have : s.q * s.y = 0 := by simpa using hb
        rcases mul_eq_zero.1 this with h | h
        · exact h
        · exact absurd h hne
      have hP : s.wP = 0 := by
        have := s.memP
        rw [hq, hk] at this
        simpa using this
      have := s.softPos hpos
      rw [hA, hP] at this
      norm_num at this
    have he : s.e = 1 := by
      by_contra hne
      have := s.entLt (lt_of_le_of_ne s.he.2 hne)
      rw [csGain, hy] at this
      norm_num at this
    refine ⟨he, hy, ?_⟩
    simp only [CSStage.value, he, hy, hA]
    ring
  have hset : ∀ k, csVals k 0 = {0} := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      ext v
      rw [mem_csVals_succ, Set.mem_singleton_iff]
      constructor
      · rintro ⟨s, rfl⟩
        exact (hstage k ih s).2.2
      · rintro rfl
        have h0 : (0 : ℝ) ∈ csVals k 0 := by rw [ih]; rfl
        refine ⟨⟨1, 0, 0, 0, 0, 0, ⟨zero_le_one, le_refl _⟩, ⟨le_refl _, zero_le_one⟩,
          ⟨le_refl _, zero_le_one⟩, by ring, h0, h0, h0, fun _ => ?_,
          fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _), fun _ => ?_⟩, ?_⟩
        · norm_num [csGain]
        · norm_num
        · simp [CSStage.value]
  exact ⟨hset k, hstage k (hset k)⟩

/-- Zero is an equilibrium payoff of the soft incumbent once it is known to be soft. -/
theorem zero_mem_csVals (k : ℕ) : (0 : ℝ) ∈ csVals k 0 := by
  rw [(exercise_11_12_i k).1]; rfl

/-- The bounds on the soft incumbent's equilibrium payoffs proved by induction on the number
`k` of markets left: `0 ≤ v ≤ 3k/4`; if `x < 1/2^j` then `v ≤ (3/4)max(0, k − 2j)`; if
`j ≥ 1` and `x > 1/2^j` then `v ≥ (3/4)(k − 2j + 2)`. -/
def CSBounds (k : ℕ) : Prop :=
  ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ csVals k x,
    0 ≤ v ∧ v ≤ 3 / 4 * k ∧ (∀ j : ℕ, x * 2 ^ j < 1 → v ≤ 3 / 4 * max 0 ((k : ℝ) - 2 * j)) ∧
      (∀ j : ℕ, 1 ≤ j → 1 < x * 2 ^ j → 3 / 4 * ((k : ℝ) - 2 * j + 2) ≤ v)

theorem csBounds_zero : CSBounds 0 := by
  intro x _ v hv
  rw [csVals_zero, Set.mem_singleton_iff] at hv
  subst hv
  refine ⟨le_refl _, by norm_num, fun j _ => ?_, fun j hj _ => ?_⟩
  · have : max (0 : ℝ) ((0 : ℕ) - 2 * (j : ℝ)) = 0 := by
      apply max_eq_left; push_cast
      have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); linarith
    rw [this]; norm_num
  · have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    push_cast; nlinarith

/-- After acquiescence the soft incumbent's continuation payoff is `0`. -/
theorem csStage_wA {k : ℕ} (hk : CSBounds k) {x : ℝ} (s : CSStage (csVals k) x) : s.wA = 0 := by
  obtain ⟨h0, -, hC, -⟩ := hk 0 ⟨le_refl _, zero_le_one⟩ s.wA s.memA
  have := hC k (by norm_num)
  have hm : max (0 : ℝ) ((k : ℝ) - 2 * k) = 0 := by
    apply max_eq_left; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  rw [hm] at this
  linarith

theorem two_pow_ge_one (j : ℕ) : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)

theorem mul_two_pow_mono {x : ℝ} (hx : 0 ≤ x) {i j : ℕ} (h : i ≤ j) :
    x * 2 ^ i ≤ x * 2 ^ j :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) hx

/-- **Entry below the threshold** (Answer 11.12). With `k + 1` markets left and `h + 1 =
⌈(k + 1)/2⌉`, if `x < 1/2^(h+1)` the entrant's gain from entry is positive in every
equilibrium. -/
theorem csStage_gain_pos {k h : ℕ} (hk : CSBounds k) (hh : (k + 2) / 2 = h + 1) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (s : CSStage (csVals k) x) (hlt : x * 2 ^ (h + 1) < 1) :
    0 < csGain x s.y := by
  have hA := csStage_wA hk s
  have hy0 := s.hy.1
  have hx0 := hx.1
  have hpr : 0 ≤ x + (1 - x) * s.y := by nlinarith [hx.2]
  have h2 : (2 : ℝ) ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ]; ring
  have h1h := two_pow_ge_one h
  unfold csGain
  rcases eq_or_lt_of_le hy0 with hy | hy
  · rw [← hy]
    nlinarith
  · have hP := s.softPos hy
    rw [hA] at hP
    have hq : 1 ≤ s.q * 2 ^ h := by
      by_contra hn
      obtain ⟨-, -, hC, -⟩ := hk s.q s.hq s.wP s.memP
      have := hC h (not_le.1 hn)
      have hkr : (k : ℝ) - 2 * h ≤ 1 := by
        have : k ≤ 2 * h + 1 := by omega
        have : (k : ℝ) ≤ 2 * h + 1 := by exact_mod_cast this
        linarith
      have : max (0 : ℝ) ((k : ℝ) - 2 * h) ≤ 1 := max_le (by norm_num) hkr
      nlinarith
    have hb := s.bayes
    nlinarith [mul_le_mul_of_nonneg_left hq hpr]

/-- **No entry above the threshold** (Answer 11.12). With `k + 1` markets left and
`h + 1 = ⌈(k + 1)/2⌉`, if `x > 1/2^(h+1)` the entrant's gain from entry is negative in every
equilibrium. -/
theorem csStage_gain_neg {k h : ℕ} (hk : CSBounds k) (hh : (k + 2) / 2 = h + 1) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (s : CSStage (csVals k) x) (hgt : 1 < x * 2 ^ (h + 1)) :
    csGain x s.y < 0 := by
  have hA := csStage_wA hk s
  have hy0 := s.hy.1
  have hy1 := s.hy.2
  have hx0 := hx.1
  have hx1 := hx.2
  have h2 : (2 : ℝ) ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ]; ring
  have h1h := two_pow_ge_one h
  unfold csGain
  by_contra hn
  have hpr : x + (1 - x) * s.y ≤ 1 / 2 := by linarith [not_lt.1 hn]
  have hb := s.bayes
  have hq0 := s.hq.1
  have hqx : 2 * x ≤ s.q := by nlinarith [mul_le_mul_of_nonneg_left hpr hq0]
  rcases Nat.eq_zero_or_pos h with h0 | hpos
  · subst h0
    have : (1 : ℝ) / 2 < x := by norm_num at hgt; linarith
    nlinarith [mul_nonneg (sub_nonneg.2 hx1) hy0]
  · have hq : 1 < s.q * 2 ^ h := by nlinarith
    obtain ⟨-, -, -, hD⟩ := hk s.q s.hq s.wP s.memP
    have hw := hD h hpos hq
    have hkr : (0 : ℝ) ≤ (k : ℝ) - 2 * h := by
      have : 2 * h ≤ k := by omega
      have : (2 * h : ℝ) ≤ k := by exact_mod_cast this
      linarith
    have hy : s.y = 1 := by
      by_contra hne
      have := s.softLt (lt_of_le_of_ne hy1 hne)
      rw [hA] at this
      nlinarith
    rw [hy] at hpr
    linarith

/-- The stage payoff after entry is nonnegative, zero unless the soft type preys for sure, and
when it preys for sure the posterior is unchanged. -/
theorem csStage_entryVal {k : ℕ} (hk : CSBounds k) {x : ℝ} (s : CSStage (csVals k) x) :
    0 ≤ s.y * (-1 + s.wP) + (1 - s.y) * s.wA ∧
      (s.y < 1 → s.y * (-1 + s.wP) + (1 - s.y) * s.wA = 0) ∧
      (s.y = 1 → s.q = x ∧ 1 ≤ s.wP) := by
  have hA := csStage_wA hk s
  rw [hA]
  have hy0 := s.hy.1
  refine ⟨?_, fun hy => ?_, fun hy => ?_⟩
  · rcases eq_or_lt_of_le hy0 with h | h
    · rw [← h]; ring_nf; rfl
    · have := s.softPos h; rw [hA] at this; nlinarith
  · have h2 := s.softLt hy
    rw [hA] at h2
    rcases eq_or_lt_of_le hy0 with h | h
    · rw [← h]; ring
    · have := s.softPos h; rw [hA] at this
      have : s.wP = 1 := by linarith
      rw [this]; ring
  · have hb := s.bayes
    rw [hy] at hb
    have hP := s.softPos (by rw [hy]; norm_num)
    rw [hA] at hP
    exact ⟨by linarith, by linarith⟩

/-- The induction step for the payoff bounds. -/
theorem csBounds_succ {k : ℕ} (hk : CSBounds k) : CSBounds (k + 1) := by
  obtain ⟨h, hh⟩ : ∃ h, (k + 2) / 2 = h + 1 := ⟨k / 2, by omega⟩
  intro x hx v hv
  obtain ⟨s, rfl⟩ := hv
  obtain ⟨hev0, hevlt, hev1⟩ := csStage_entryVal hk s
  obtain ⟨hO0, hO1, hOC, hOD⟩ := hk x hx s.wO s.memO
  have he0 := s.he.1
  have he1 := s.he.2
  have hy1 := s.hy.2
  set ev := s.y * (-1 + s.wP) + (1 - s.y) * s.wA with hev
  have hval : s.value = s.e * ev + (1 - s.e) * (3 / 4 + s.wO) := rfl
  have hkc : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by push_cast; ring
  -- the payoff after entry when the soft type preys for sure
  have hevP : s.y = 1 → ev = -1 + s.wP := by
    intro hy; rw [hev, hy]; ring
  have hentry : x * 2 ^ (h + 1) < 1 → s.e = 1 := by
    intro hlt
    by_contra hne
    have := s.entLt (lt_of_le_of_ne he1 hne)
    linarith [csStage_gain_pos hk hh hx s hlt]
  have hout : 1 < x * 2 ^ (h + 1) → s.e = 0 := by
    intro hgt
    by_contra hne
    have := s.entPos (lt_of_le_of_ne he0 (Ne.symm hne))
    linarith [csStage_gain_neg hk hh hx s hgt]
  refine ⟨?_, ?_, fun j hj => ?_, fun j hj1 hj => ?_⟩
  · rw [hval]; nlinarith [mul_nonneg he0 hev0, mul_nonneg (sub_nonneg.2 he1) hO0]
  · rw [hval, hkc]
    have hevb : ev ≤ 3 / 4 * (k + 1) := by
      rcases eq_or_lt_of_le hy1 with hy | hy
      · obtain ⟨hq, -⟩ := hev1 hy
        have := (hk s.q s.hq s.wP s.memP).2.1
        rw [hevP hy]; linarith
      · rw [hevlt hy]; positivity
    nlinarith [mul_le_mul_of_nonneg_left hevb he0,
      mul_le_mul_of_nonneg_left (by linarith : 3 / 4 + s.wO ≤ 3 / 4 * ((k : ℝ) + 1))
        (sub_nonneg.2 he1)]
  · rw [hval, hkc]
    by_cases hjh : h + 1 ≤ j
    · have hlt : x * 2 ^ (h + 1) < 1 := lt_of_le_of_lt (mul_two_pow_mono hx.1 hjh) hj
      rw [hentry hlt]
      have hev0' : ev ≤ 0 := by
        rcases eq_or_lt_of_le hy1 with hy | hy
        · exfalso
          obtain ⟨hq, hw⟩ := hev1 hy
          obtain ⟨-, -, hC, -⟩ := hk s.q s.hq s.wP s.memP
          have hqx : s.q * 2 ^ h < 1 := by
            rw [hq]; exact lt_of_le_of_lt (mul_two_pow_mono hx.1 (by omega)) hj
          have := hC h hqx
          have hkr : (k : ℝ) - 2 * h ≤ 1 := by
            have : k ≤ 2 * h + 1 := by omega
            have : (k : ℝ) ≤ 2 * h + 1 := by exact_mod_cast this
            linarith
          have : max (0 : ℝ) ((k : ℝ) - 2 * h) ≤ 1 := max_le (by norm_num) hkr
          nlinarith
        · rw [hevlt hy]
      have := le_max_left (0 : ℝ) ((k : ℝ) + 1 - 2 * j)
      nlinarith
    · have hjk : 2 * j ≤ k := by omega
      have hjr : (2 * j : ℝ) ≤ k := by exact_mod_cast hjk
      have hm : max (0 : ℝ) ((k : ℝ) + 1 - 2 * j) = (k : ℝ) + 1 - 2 * j :=
        max_eq_right (by linarith)
      have hm' : max (0 : ℝ) ((k : ℝ) - 2 * j) = (k : ℝ) - 2 * j := max_eq_right (by linarith)
      have hO := hOC j hj
      rw [hm'] at hO
      have hevb : ev ≤ 3 / 4 * ((k : ℝ) + 1 - 2 * j) := by
        rcases eq_or_lt_of_le hy1 with hy | hy
        · obtain ⟨hq, -⟩ := hev1 hy
          obtain ⟨-, -, hC, -⟩ := hk s.q s.hq s.wP s.memP
          have := hC j (by rw [hq]; exact hj)
          rw [hm'] at this
          rw [hevP hy]; linarith
        · rw [hevlt hy]; nlinarith
      rw [hm]
      nlinarith [mul_le_mul_of_nonneg_left hevb he0,
        mul_le_mul_of_nonneg_left (by linarith : 3 / 4 + s.wO ≤ 3 / 4 * ((k : ℝ) + 1 - 2 * j))
          (sub_nonneg.2 he1)]
  · rw [hval, hkc]
    by_cases hjk : 2 * j ≤ k + 2
    · have hjh : j ≤ h + 1 := by omega
      have hgt : 1 < x * 2 ^ (h + 1) := lt_of_lt_of_le hj (mul_two_pow_mono hx.1 hjh)
      rw [hout hgt]
      have := hOD j hj1 hj
      linarith
    · have hjr : ((k : ℝ) + 3) ≤ 2 * j := by exact_mod_cast (by omega : k + 3 ≤ 2 * j)
      nlinarith [mul_nonneg he0 hev0, mul_nonneg (sub_nonneg.2 he1) hO0]

/-- The payoff bounds hold for every number of markets. -/
theorem csBounds (k : ℕ) : CSBounds k := by
  induction k with
  | zero => exact csBounds_zero
  | succ k ih => exact csBounds_succ ih

/-- **Exercise 11.12 (ii)** (Tirole, p. 440; Answer, p. 456). With `k + 1` markets left and
posterior `x` that the incumbent is tough, in every equilibrium the entrant enters for sure if
`x < 1/2^⌈(k+1)/2⌉` and stays out for sure if `x > 1/2^⌈(k+1)/2⌉` (`⌈(k+1)/2⌉ = (k+2)/2`). In
particular entrant 1 of an `n`-market chain store (`k + 1 = n`) is kept out iff
`x > 1/2^⌈n/2⌉` (up to the threshold itself). -/
theorem exercise_11_12_ii (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (s : CSStage (csVals k) x) :
    (x * 2 ^ ((k + 2) / 2) < 1 → s.e = 1) ∧ (1 < x * 2 ^ ((k + 2) / 2) → s.e = 0) := by
  obtain ⟨h, hh⟩ : ∃ h, (k + 2) / 2 = h + 1 := ⟨k / 2, by omega⟩
  rw [hh]
  refine ⟨fun hlt => ?_, fun hgt => ?_⟩
  · by_contra hne
    have := s.entLt (lt_of_le_of_ne s.he.2 hne)
    linarith [csStage_gain_pos (csBounds k) hh hx s hlt]
  · by_contra hne
    have := s.entPos (lt_of_le_of_ne s.he.1 (Ne.symm hne))
    linarith [csStage_gain_neg (csBounds k) hh hx s hgt]

/-- **Answer 11.12 (ii), late dates** (Tirole, p. 456). With one or two markets left the soft
incumbent never preys: one period of deterrence is worth at most `3/4 < 1`. -/
theorem answer_11_12_soft_acquiesce {k : ℕ} (hk : k ≤ 1) {x : ℝ} (s : CSStage (csVals k) x) :
    s.y = 0 := by
  have hA := csStage_wA (csBounds k) s
  have hP := (csBounds k s.q s.hq s.wP s.memP).2.1
  have hk' : (k : ℝ) ≤ 1 := by exact_mod_cast hk
  by_contra hne
  have := s.softPos (lt_of_le_of_ne s.hy.1 (Ne.symm hne))
  rw [hA] at this
  linarith

/-- **Exercise 11.12 (ii), one entrant** (Tirole, p. 440; Answer, p. 456). With a single
market the soft incumbent acquiesces; the entrant stays out if `x > 1/2`, enters if `x < 1/2`
and is indifferent if `x = 1/2`. -/
theorem exercise_11_12_ii_one {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (s : CSStage (csVals 0) x) :
    s.y = 0 ∧ (x < 1 / 2 → s.e = 1) ∧ (1 / 2 < x → s.e = 0) ∧ (x = 1 / 2 → csGain x s.y = 0) := by
  have hy := answer_11_12_soft_acquiesce (le_of_lt Nat.zero_lt_one) s
  obtain ⟨h1, h2⟩ := exercise_11_12_ii 0 hx s
  refine ⟨hy, fun h => h1 (by norm_num; linarith), fun h => h2 (by norm_num; linarith),
    fun h => ?_⟩
  rw [hy, csGain, h]; norm_num

/-- **Answer 11.12 (ii)** (Tirole, p. 456: "if `x_{n−2} > 1/2`, the incumbent preys with
probability 1"). With `k + 1` markets left, `(k + 2)/2 = h + 1` and `h ≥ 1`, if
`x > 1/2^h` the soft incumbent preys for sure in every equilibrium. -/
theorem answer_11_12_soft_prey {k h : ℕ} (hh : (k + 2) / 2 = h + 1) (h1 : 1 ≤ h) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (s : CSStage (csVals k) x) (hgt : 1 < x * 2 ^ h) :
    s.y = 1 := by
  have hk := csBounds k
  have hA := csStage_wA hk s
  have hb := s.bayes
  have hy0 := s.hy.1
  have hy1 := s.hy.2
  have hq0 := s.hq.1
  have hpr : x + (1 - x) * s.y ≤ 1 := by nlinarith [hx.2]
  have hqx : x ≤ s.q := by nlinarith [mul_le_mul_of_nonneg_left hpr hq0]
  have hq : 1 < s.q * 2 ^ h := lt_of_lt_of_le hgt
    (mul_le_mul_of_nonneg_right hqx (by positivity))
  have hw := (hk s.q s.hq s.wP s.memP).2.2.2 h h1 hq
  have hkr : (0 : ℝ) ≤ (k : ℝ) - 2 * h := by
    have : 2 * h ≤ k := by omega
    have : (2 * h : ℝ) ≤ k := by exact_mod_cast this
    linarith
  by_contra hne
  have := s.softLt (lt_of_le_of_ne hy1 hne)
  rw [hA] at this
  nlinarith

/-- **Answer 11.12 (ii)** (Tirole, p. 456: "if `x_{n−2} < 1/2`, the soft incumbent must
randomize between preying and acquiescing, so that `x_{n−1} = 1/2`"). With `k + 1` markets
left, `(k + 2)/2 = h + 1`, `h ≥ 1` and `0 < x < 1/2^h`, in every equilibrium the posterior
after predation is exactly `1/2^h`. -/
theorem answer_11_12_soft_target {k h : ℕ} (hh : (k + 2) / 2 = h + 1) (h1 : 1 ≤ h) {x : ℝ}
    (hx0 : 0 < x) (s : CSStage (csVals k) x)
    (hlt : x * 2 ^ h < 1) : s.q * 2 ^ h = 1 ∧ 0 < s.y ∧ s.y < 1 := by
  have hk := csBounds k
  have hA := csStage_wA hk s
  have hb := s.bayes
  have hy0 := s.hy.1
  have hy1 := s.hy.2
  have hq0 := s.hq.1
  have hq1 := s.hq.2
  have hkr : (0 : ℝ) ≤ (k : ℝ) - 2 * h := by
    have : 2 * h ≤ k := by omega
    have : (2 * h : ℝ) ≤ k := by exact_mod_cast this
    linarith
  have h2h : (2 : ℝ) ≤ 2 ^ h := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ h := pow_le_pow_right₀ (by norm_num) h1
  -- a posterior above `1/2^h` makes predation strictly profitable
  have hstrict : 1 < s.q * 2 ^ h → s.y = 1 := by
    intro hq
    have hw := (hk s.q s.hq s.wP s.memP).2.2.2 h h1 hq
    by_contra hne
    have := s.softLt (lt_of_le_of_ne hy1 hne)
    rw [hA] at this
    nlinarith
  have hypos : 0 < s.y := by
    by_contra hn
    have hy : s.y = 0 := le_antisymm (not_lt.1 hn) hy0
    rw [hy] at hb
    have hq : s.q = 1 := by
      have : (s.q - 1) * x = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
    have := hstrict (by rw [hq]; linarith)
    linarith
  have hge : 1 ≤ s.q * 2 ^ h := by
    by_contra hn
    have hP := s.softPos hypos
    rw [hA] at hP
    have hC := (hk s.q s.hq s.wP s.memP).2.2.1 h (not_le.1 hn)
    have hkr' : (k : ℝ) - 2 * h ≤ 1 := by
      have : k ≤ 2 * h + 1 := by omega
      have : (k : ℝ) ≤ 2 * h + 1 := by exact_mod_cast this
      linarith
    have : max (0 : ℝ) ((k : ℝ) - 2 * h) ≤ 1 := max_le (by norm_num) hkr'
    nlinarith
  have hylt : s.y < 1 := by
    by_contra hn
    have hy : s.y = 1 := le_antisymm hy1 (not_lt.1 hn)
    rw [hy] at hb
    have hqx : s.q = x := by linarith
    rw [hqx] at hge
    linarith
  refine ⟨le_antisymm (not_lt.1 fun hq => ?_) hge, hypos, hylt⟩
  have := hstrict hq
  linarith

/-- **Answer 11.12 (ii), the algebra at date `n − 2`** (Tirole, p. 456). Bayes' rule
`1/2 = (1 − x)y/((1 − x)y + x)` means `(1 − x)y = x`; and then the entrant's condition
`(−1)[x + (1 − x)y] + (1)[(1 − x)(1 − y)] ≥ 0` is `x ≤ 1/4`. -/
theorem answer_11_12_algebra {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hx1 : x < 1) :
    ((1 - x) * y / ((1 - x) * y + x) = 1 / 2 ↔ (1 - x) * y = x) ∧
      ((1 - x) * y = x →
        (0 ≤ (-1) * (x + (1 - x) * y) + 1 * ((1 - x) * (1 - y)) ↔ x ≤ 1 / 4)) := by
  have hd : 0 < (1 - x) * y + x := by nlinarith
  refine ⟨?_, fun h => ?_⟩
  · rw [div_eq_iff hd.ne']
    constructor <;> intro h <;> linarith
  · constructor <;> intro h' <;> nlinarith

/-- **Answer 11.12 (ii), date `n − 2`** (Tirole, p. 456). With three markets left: if
`x > 1/2` the soft incumbent preys for sure; if `0 < x < 1/2` it randomises, preying with
probability `x/(1 − x)` so that the posterior after predation is `1/2`; the entrant enters if
`x < 1/4`, stays out if `x > 1/4`, and is indifferent at `x = 1/4`. -/
theorem answer_11_12_date_n_minus_2 {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (s : CSStage (csVals 2) x) :
    (1 / 2 < x → s.y = 1) ∧ (0 < x → x < 1 / 2 → s.q = 1 / 2 ∧ s.y = x / (1 - x)) ∧
      (x < 1 / 4 → s.e = 1) ∧ (1 / 4 < x → s.e = 0) ∧ (x = 1 / 4 → csGain x s.y = 0) := by
  have hh : (2 + 2) / 2 = 1 + 1 := rfl
  obtain ⟨hE, hO⟩ := exercise_11_12_ii 2 hx s
  have htarget : 0 < x → x < 1 / 2 → s.q = 1 / 2 ∧ s.y = x / (1 - x) := by
    intro h0 h1
    obtain ⟨hq, -, -⟩ := answer_11_12_soft_target hh le_rfl h0 s (by norm_num; linarith)
    have hq' : s.q = 1 / 2 := by norm_num at hq; linarith
    refine ⟨hq', ?_⟩
    have hb := s.bayes
    rw [hq'] at hb
    rw [eq_div_iff (by linarith)]
    linarith
  refine ⟨fun h => answer_11_12_soft_prey hh le_rfl hx s (by norm_num; linarith), htarget,
    fun h => hE (by norm_num; linarith), fun h => hO (by norm_num; linarith), fun h => ?_⟩
  obtain ⟨-, hy⟩ := htarget (by rw [h]; norm_num) (by rw [h]; norm_num)
  rw [hy, h, csGain]
  norm_num

/-- **Figure 11.12** (Tirole, p. 440). The payoffs of one market: no entry gives the incumbent
`3/4` (the entrant `0`); entry and predation `(−1, −1)`; entry and acquiescence `(0, 1)`. The
entrant's gain from entry is `(−1)·Pr(predation) + 1·Pr(acquiescence)`, and the tough
incumbent (payoff `1/2` from preying) strictly prefers to prey in a single market. -/
theorem figure_11_12 (x y : ℝ) :
    csGain x y = (-1) * (x + (1 - x) * y) + 1 * ((1 - x) * (1 - y)) ∧ (0 : ℝ) < 1 / 2 := by
  refine ⟨?_, by norm_num⟩
  unfold csGain; ring

/-- Membership in `csVals (k + 1) x` from the data of a stage equilibrium. -/
theorem mem_csVals_of {k : ℕ} {x v : ℝ} (e y q wP wA wO : ℝ) (he : e ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hb : q * (x + (1 - x) * y) = x)
    (hP : wP ∈ csVals k q) (hA : wA ∈ csVals k 0) (hO : wO ∈ csVals k x)
    (h1 : 0 < e → 0 ≤ csGain x y) (h2 : e < 1 → csGain x y ≤ 0) (h3 : 0 < y → wA ≤ -1 + wP)
    (h4 : y < 1 → -1 + wP ≤ wA)
    (hv : e * (y * (-1 + wP) + (1 - y) * wA) + (1 - e) * (3 / 4 + wO) = v) :
    v ∈ csVals (k + 1) x :=
  ⟨⟨e, y, q, wP, wA, wO, he, hy, hq, hb, hP, hA, hO, h1, h2, h3, h4⟩, hv⟩

theorem cs_mem_1_1 : (3 / 4 : ℝ) ∈ csVals 1 1 :=
  mem_csVals_of 0 0 1 0 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl
    (fun h => by norm_num at h) (fun _ => by norm_num [csGain]) (fun h => by norm_num at h)
    (fun _ => by norm_num) (by norm_num)

theorem cs_mem_1_half : (3 / 4 : ℝ) ∈ csVals 1 (1 / 2) :=
  mem_csVals_of 0 0 1 0 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl
    (fun h => by norm_num at h) (fun _ => by norm_num [csGain]) (fun h => by norm_num at h)
    (fun _ => by norm_num) (by norm_num)

theorem cs_mem_1_c : (0 : ℝ) ∈ csVals 1 (3 / 16) :=
  mem_csVals_of 1 0 1 0 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl
    (fun _ => by norm_num [csGain]) (fun h => by norm_num at h) (fun h => by norm_num at h)
    (fun _ => by norm_num) (by norm_num)

/-- With two markets left and `x = 1/2` the entrant may mix so that the soft incumbent gets
`1` (entry with probability `1/3`). -/
theorem cs_mem_2_half_one : (1 : ℝ) ∈ csVals 2 (1 / 2) :=
  mem_csVals_of (1 / 3) 0 1 (3 / 4) 0 (3 / 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) cs_mem_1_1 (zero_mem_csVals 1) cs_mem_1_half
    (fun _ => by norm_num [csGain]) (fun _ => by norm_num [csGain]) (fun h => by norm_num at h)
    (fun _ => by norm_num) (by norm_num)

/-- With two markets left and `x = 1/2` the entrant may mix so that the soft incumbent gets
`1/4` (entry with probability `5/6`). -/
theorem cs_mem_2_half_quarter : (1 / 4 : ℝ) ∈ csVals 2 (1 / 2) :=
  mem_csVals_of (5 / 6) 0 1 (3 / 4) 0 (3 / 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) cs_mem_1_1 (zero_mem_csVals 1) cs_mem_1_half
    (fun _ => by norm_num [csGain]) (fun _ => by norm_num [csGain]) (fun h => by norm_num at h)
    (fun _ => by norm_num) (by norm_num)

theorem cs_mem_2_c : (0 : ℝ) ∈ csVals 2 (3 / 16) :=
  mem_csVals_of 1 0 1 (3 / 4) 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    cs_mem_1_1 (zero_mem_csVals 1) cs_mem_1_c
    (fun _ => by norm_num [csGain]) (fun h => by norm_num at h) (fun h => by norm_num at h)
    (fun _ => by norm_num) (by norm_num)

/-- With three markets left and `x = 1/2` the soft incumbent preys for sure (posterior stays
`1/2`, after which the next entrant mixes to give it `1`), the entrant stays out, and on the
path the next entrant mixes to give `1/4`: the soft incumbent's payoff is `3/4 + 1/4 = 1`.
The continuation after predation differs from the one after no entry at the same posterior. -/
theorem cs_mem_3_half : (1 : ℝ) ∈ csVals 3 (1 / 2) :=
  mem_csVals_of 0 1 (1 / 2) 1 0 (1 / 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) cs_mem_2_half_one (zero_mem_csVals 2) cs_mem_2_half_quarter
    (fun h => by norm_num at h) (fun _ => by norm_num [csGain]) (fun _ => by norm_num)
    (fun h => by norm_num at h) (by norm_num)

theorem cs_mem_3_c : (0 : ℝ) ∈ csVals 3 (3 / 16) :=
  mem_csVals_of 1 (3 / 13) (1 / 2) 1 0 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) cs_mem_2_half_one (zero_mem_csVals 2) cs_mem_2_c
    (fun _ => by norm_num [csGain]) (fun h => by norm_num at h) (fun _ => by norm_num)
    (fun _ => by norm_num) (by norm_num)

/-- An equilibrium of the first market of a four-market chain store with `x = 3/16`: entry, the
soft incumbent preying with probability `3/13` (posterior `1/2`). -/
noncomputable def csStage4 : CSStage (csVals 3) (3 / 16) where
  e := 1
  y := 3 / 13
  q := 1 / 2
  wP := 1
  wA := 0
  wO := 0
  he := by norm_num
  hy := by norm_num
  hq := by norm_num
  bayes := by norm_num
  memP := cs_mem_3_half
  memA := zero_mem_csVals 3
  memO := cs_mem_3_c
  entPos := fun _ => by norm_num [csGain]
  entLt := fun h => by norm_num at h
  softPos := fun _ => by norm_num
  softLt := fun _ => by norm_num

/-- **Answer 11.12, as printed, is false** (Tirole, p. 456: "More generally, entrant 1 stays out
if `x > 1/2^(n−1)` and enters if `x < 1/2^(n−1)`"). For every `n ≥ 4` the interval
`(1/2^(n−1), 1/2^⌈n/2⌉)` is nonempty and for every `x` in it entrant 1 of the `n`-market chain
store enters in every equilibrium. (One period of deterrence is worth `3/4 < 1`, the cost of
predation, so reputation is built only every other date and the true threshold is
`1/2^⌈n/2⌉`, `exercise_11_12_ii`.) -/
theorem answer_11_12_false (n : ℕ) (hn : 4 ≤ n) :
    (1 : ℝ) / 2 ^ (n - 1) < 1 / 2 ^ ((n + 1) / 2) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, 1 / 2 ^ (n - 1) < x → x < 1 / 2 ^ ((n + 1) / 2) →
        ∀ s : CSStage (csVals (n - 1)) x, s.e = 1 := by
  have hpos : ∀ m : ℕ, (0 : ℝ) < 2 ^ m := fun m => by positivity
  refine ⟨?_, fun x hx _ hlt s => ?_⟩
  · rw [div_lt_div_iff_of_pos_left one_pos (hpos _) (hpos _)]
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  · have hk : (n - 1 + 2) / 2 = (n + 1) / 2 := by omega
    have := (exercise_11_12_ii (n - 1) hx s).1
    rw [hk] at this
    apply this
    rw [lt_div_iff₀ (hpos _)] at hlt
    exact hlt

/-- **Answer 11.12, counterexample** (Tirole, p. 456). Four markets, `x = 3/16 > 1/8 =
1/2^(4−1)`: the printed rule says entrant 1 stays out, but an equilibrium exists
(`csStage4`) and in every equilibrium entrant 1 enters. -/
theorem answer_11_12_counterexample :
    (1 : ℝ) / 2 ^ (4 - 1) < 3 / 16 ∧ csStage4.e = 1 ∧
      ∀ s : CSStage (csVals 3) (3 / 16), s.e = 1 := by
  refine ⟨by norm_num, rfl, fun s => ?_⟩
  exact (exercise_11_12_ii 3 (by norm_num) s).1 (by norm_num)

/-- An equilibrium of the one-market chain store with `x = 3/4`: no entry. -/
def csStage1 : CSStage (csVals 0) (3 / 4) where
  e := 0
  y := 0
  q := 1
  wP := 0
  wA := 0
  wO := 0
  he := by norm_num
  hy := by norm_num
  hq := by norm_num
  bayes := by norm_num
  memP := rfl
  memA := rfl
  memO := rfl
  entPos := fun h => by norm_num at h
  entLt := fun _ => by norm_num [csGain]
  softPos := fun h => by norm_num at h
  softLt := fun _ => by norm_num

/-- **Answer 11.12, `n = 1`** (Tirole, p. 456). The general formula gives the threshold
`1/2^0 = 1`: with `x = 3/4 < 1` it says the entrant enters, but in every equilibrium it stays
out (the Answer's own one-entrant threshold `1/2` is right, `exercise_11_12_ii_one`). -/
theorem answer_11_12_false_one :
    (3 / 4 : ℝ) < 1 / 2 ^ (1 - 1) ∧ csStage1.e = 0 ∧ ∀ s : CSStage (csVals 0) (3 / 4), s.e = 0 := by
  refine ⟨by norm_num, rfl, fun s => ?_⟩
  exact (exercise_11_12_ii 0 (by norm_num) s).2 (by norm_num)

/-- **Answer 11.12** (Tirole, p. 456). The printed threshold `1/2^(n−1)` agrees with the true
one `1/2^⌈n/2⌉` exactly for `n = 2` and `n = 3`. -/
theorem answer_11_12_correct_n23 (n : ℕ) (hn : 1 ≤ n) :
    (n + 1) / 2 = n - 1 ↔ n = 2 ∨ n = 3 := by
  omega

/-- `if c then a else b = a` when `c` holds. -/
theorem pb_if_pos {c : Prop} [Decidable c] {α : Type*} {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

/-- `if c then a else b = b` when `c` fails. -/
theorem pb_if_neg {c : Prop} [Decidable c] {α : Type*} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

/-! ### §11.5.2 Sequential bargaining with incomplete information (pp. 440-441)

The seller offers `p₁`; if the buyer refuses, the seller offers `p₂(p₁)`; if that is refused
there is no trade. Utilities `(p₁, b − p₁)`, `(δ_s p₂, δ_b(b − p₂))`, `(δ_s s, 0)`. The buyer's
value is `b̲` or `b̄` with probability `1/2` each. The buyer follows Tirole's rules: in period 2
type `b` buys iff `p₂ ≤ b`; in period 1 it accepts iff (11.5) holds. -/

/-- **§11.5.2** (Tirole, p. 440). Bargaining parameters: `s < b̲ < b̄`, `b̲ > (b̄ + s)/2`,
discount factors `δ_s ∈ (0, 1]`, `δ_b ∈ (0, 1)`, and `b̲ > 0`. -/
structure BargParams where
  /-- Seller's value. -/
  s : ℝ
  /-- Low buyer value `b̲`. -/
  bl : ℝ
  /-- High buyer value `b̄`. -/
  bh : ℝ
  /-- Seller's discount factor. -/
  δs : ℝ
  /-- Buyer's discount factor. -/
  δb : ℝ
  hs : s < bl
  hb : bl < bh
  hhalf : (bh + s) / 2 < bl
  hbl : 0 < bl
  hδs0 : 0 < δs
  hδs1 : δs ≤ 1
  hδb0 : 0 < δb
  hδb1 : δb < 1

/-- A concrete bargaining game: `s = 0`, `b̲ = 2`, `b̄ = 3`, `δ_s = δ_b = 1/2`. -/
noncomputable def bargExample : BargParams where
  s := 0
  bl := 2
  bh := 3
  δs := 1 / 2
  δb := 1 / 2
  hs := by norm_num
  hb := by norm_num
  hhalf := by norm_num
  hbl := by norm_num
  hδs0 := by norm_num
  hδs1 := by norm_num
  hδb0 := by norm_num
  hδb1 := by norm_num

/-- `b̃ = δ_b b̲ + (1 − δ_b) b̄` (Tirole, p. 441). -/
noncomputable def BargParams.bt (B : BargParams) : ℝ := B.δb * B.bl + (1 - B.δb) * B.bh

/-- **(11.5)** The buyer of value `b` accepts `p₁` when the seller's second offer would be `r`:
`b − p₁ ≥ δ_b max(b − r, 0)`. -/
abbrev bAcc (B : BargParams) (r b p1 : ℝ) : Prop := B.δb * max (b - r) 0 ≤ b - p1

/-- The seller's second-period revenue (before discounting) from offer `r` when it believes the
buyer is `b̄` with probability `μ` (type `b` buys iff `r ≤ b`; otherwise the seller keeps the
good worth `s`). -/
noncomputable def secRev (B : BargParams) (μ r : ℝ) : ℝ :=
  μ * (if r ≤ B.bh then r else B.s) + (1 - μ) * (if r ≤ B.bl then r else B.s)

/-- The seller's expected payoff from the first offer `p₁` given the second-offer rule `p₂`. -/
noncomputable def bargU (B : BargParams) (p2 : ℝ → ℝ) (p1 : ℝ) : ℝ :=
  1 / 2 * (if bAcc B (p2 p1) B.bh p1 then p1
    else B.δs * (if p2 p1 ≤ B.bh then p2 p1 else B.s)) +
  1 / 2 * (if bAcc B (p2 p1) B.bl p1 then p1
    else B.δs * (if p2 p1 ≤ B.bl then p2 p1 else B.s))

/-- Bayes' rule for the seller's posterior `μ` on `b̄` after the first offer `p₁` is refused:
`1/2` if both types refuse, `1` if only `b̄` refuses, `0` if only `b̲` refuses, free in
`[0, 1]` if nobody refuses. -/
def BargBayes (B : BargParams) (p2 : ℝ → ℝ) (μ p1 : ℝ) : Prop :=
  μ ∈ Set.Icc (0 : ℝ) 1 ∧
    (¬ bAcc B (p2 p1) B.bh p1 → ¬ bAcc B (p2 p1) B.bl p1 → μ = 1 / 2) ∧
    (¬ bAcc B (p2 p1) B.bh p1 → bAcc B (p2 p1) B.bl p1 → μ = 1) ∧
    (bAcc B (p2 p1) B.bh p1 → ¬ bAcc B (p2 p1) B.bl p1 → μ = 0)

/-- **Perfect Bayesian equilibrium of the bargaining game** (Tirole, p. 441): after every first
offer the posterior follows Bayes' rule and the second offer is optimal given it, and the first
offer is optimal; the buyer follows Tirole's acceptance rules. -/
def IsBargPBE (B : BargParams) (p1 : ℝ) (p2 μ : ℝ → ℝ) : Prop :=
  (∀ q, BargBayes B p2 (μ q) q) ∧ (∀ q r, secRev B (μ q) r ≤ secRev B (μ q) (p2 q)) ∧
    ∀ q, bargU B p2 q ≤ bargU B p2 p1

/-- **Claim, step (1)** (Tirole, p. 441). In the second period type `b` buys iff `p₂ ≤ b`:
buying gives `b − p₂`, refusing `0`; the preference is strict unless `p₂ = b`. -/
theorem claim_11_5_g (b p2 : ℝ) : (0 ≤ b - p2 ↔ p2 ≤ b) ∧ (p2 < b → 0 < b - p2) ∧
    (b < p2 → b - p2 < 0) :=
  ⟨sub_nonneg, sub_pos.2, sub_neg.2⟩

/-- **Equation (11.5)** (Tirole, p. 441). If the buyer refuses `p₁` and the seller then offers
`r`, the buyer's (discounted) payoff from the second period is `δ_b max(b − r, 0)`; so type `b`
(weakly) prefers to accept `p₁` iff `b − p₁ ≥ δ_b max(b − r, 0)`. -/
theorem eq_11_5 (B : BargParams) (r b p1 : ℝ) :
    B.δb * (if r ≤ b then b - r else 0) = B.δb * max (b - r) 0 ∧
      (bAcc B r b p1 ↔ B.δb * max (b - r) 0 ≤ b - p1) := by
  refine ⟨?_, Iff.rfl⟩
  congr 1
  split_ifs with h
  · exact (max_eq_left (by linarith)).symm
  · exact (max_eq_right (by linarith)).symm

/-- **Claim** (Tirole, p. 441). If the buyer of type `b̲` accepts `p₁`, then a fortiori so does
type `b̄` (with the same continuation offer `r`). -/
theorem claim_11_5_h (B : BargParams) {r p1 : ℝ} (h : bAcc B r B.bl p1) : bAcc B r B.bh p1 := by
  unfold bAcc at *
  have hδ := B.hδb1
  have hδ0 := B.hδb0
  have hb := B.hb
  have hm : max (B.bh - r) 0 ≤ max (B.bl - r) 0 + (B.bh - B.bl) := by
    rcases le_total (B.bh - r) 0 with h1 | h1
    · rw [max_eq_right h1]; have := le_max_right (B.bl - r) 0; linarith
    · rw [max_eq_left h1]; have := le_max_left (B.bl - r) 0; linarith
  nlinarith [mul_le_mul_of_nonneg_left hm hδ0.le]

/-- **Claim, step (2)** (Tirole, p. 441). After a refusal that has positive probability, the
seller's posterior probability of `b̄` is at most `1/2`. (If nobody refuses the posterior is
not restricted by Bayes' rule.) -/
theorem claim_11_5_i (B : BargParams) {p2 : ℝ → ℝ} {μ q : ℝ} (hB : BargBayes B p2 μ q)
    (hr : ¬ bAcc B (p2 q) B.bh q ∨ ¬ bAcc B (p2 q) B.bl q) : μ ≤ 1 / 2 := by
  obtain ⟨-, h1, h2, h3⟩ := hB
  by_cases hh : bAcc B (p2 q) B.bh q
  · have hl : ¬ bAcc B (p2 q) B.bl q := hr.resolve_left (not_not.2 hh)
    rw [h3 hh hl]; norm_num
  · by_cases hl : bAcc B (p2 q) B.bl q
    · exact absurd (claim_11_5_h B hl) hh
    · rw [h1 hh hl]

/-- `secRev` at the price `b̲`: both types buy. -/
theorem secRev_bl (B : BargParams) (μ : ℝ) : secRev B μ B.bl = B.bl := by
  unfold secRev
  rw [pb_if_pos B.hb.le, pb_if_pos le_rfl]
  ring

/-- **Claim, step (3)** (Tirole, p. 441). With a single offer, if the seller's probability of
`b̄` is at most `1/2` (in particular the uniform prior: the assumption `b̲ > (b̄ + s)/2`), its
unique optimal price is `b̲`. -/
theorem claim_11_5_j (B : BargParams) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1 / 2) {r : ℝ}
    (hr : r ≠ B.bl) : secRev B μ r < secRev B μ B.bl := by
  rw [secRev_bl]
  unfold secRev
  have hs := B.hs
  have hb := B.hb
  have hh := B.hhalf
  rcases lt_or_gt_of_ne hr with h | h
  · rw [pb_if_pos (by linarith), pb_if_pos h.le]; linarith
  · rw [pb_if_neg (not_le.2 h)]
    by_cases h2 : r ≤ B.bh
    · rw [pb_if_pos h2]; nlinarith
    · rw [pb_if_neg h2]; linarith

/-- **Claim, step (4)** (Tirole, p. 441). Forecasting the second offer `b̲`, type `b̲` accepts
`p₁` iff `p₁ ≤ b̲` and type `b̄` accepts iff `b̄ − p₁ ≥ δ_b(b̄ − b̲)`, i.e.
`p₁ ≤ b̃ = δ_b b̲ + (1 − δ_b) b̄`. -/
theorem claim_11_5_k (B : BargParams) (p1 : ℝ) :
    (bAcc B B.bl B.bl p1 ↔ p1 ≤ B.bl) ∧ (bAcc B B.bl B.bh p1 ↔ p1 ≤ B.bt) := by
  unfold bAcc BargParams.bt
  have hb := B.hb
  rw [sub_self, max_self, mul_zero, max_eq_left (by linarith)]
  constructor <;> constructor <;> intro h <;> linarith

theorem bt_gt (B : BargParams) : B.bl < B.bt := by
  unfold BargParams.bt; nlinarith [B.hδb1, B.hb]

/-- The seller's first-period payoff when the second offer is `b̲` after every refused first
offer: `p₁` for `p₁ ≤ b̲`, `(p₁ + δ_s b̲)/2` for `b̲ < p₁ ≤ b̃`, `δ_s b̲` above `b̃`. -/
noncomputable def bargUstar (B : BargParams) (p1 : ℝ) : ℝ :=
  if p1 ≤ B.bl then p1 else if p1 ≤ B.bt then (p1 + B.δs * B.bl) / 2 else B.δs * B.bl

/-- **Equation (11.6)** (Tirole, p. 441). The seller's best first offer is `b̲` (accepted by
both types) or `b̃` (accepted by `b̄`, with `b̲` buying at `b̲` in period 2), according as `b̲`
is greater or less than `(b̃ + δ_s b̲)/2`: the maximal payoff is `max(b̲, (b̃ + δ_s b̲)/2)` and
it is attained exactly at those offers. -/
theorem eq_11_6 (B : BargParams) :
    bargUstar B B.bl = B.bl ∧ bargUstar B B.bt = (B.bt + B.δs * B.bl) / 2 ∧
      (∀ q, bargUstar B q ≤ max B.bl ((B.bt + B.δs * B.bl) / 2)) ∧
      ∀ q, (∀ r, bargUstar B r ≤ bargUstar B q) ↔
        (q = B.bl ∧ (B.bt + B.δs * B.bl) / 2 ≤ B.bl) ∨
          (q = B.bt ∧ B.bl ≤ (B.bt + B.δs * B.bl) / 2) := by
  have hbt := bt_gt B
  have hδ1 := B.hδs1
  have hδ0 := B.hδs0
  have hbl := B.hbl
  have hsl : B.δs * B.bl ≤ B.bl := by nlinarith
  have h1 : bargUstar B B.bl = B.bl := by unfold bargUstar; rw [pb_if_pos le_rfl]
  have h2 : bargUstar B B.bt = (B.bt + B.δs * B.bl) / 2 := by
    unfold bargUstar; rw [pb_if_neg (not_le.2 hbt), pb_if_pos le_rfl]
  have hle : ∀ q, bargUstar B q ≤ max B.bl ((B.bt + B.δs * B.bl) / 2) := by
    intro q
    unfold bargUstar
    split_ifs with ha hb
    · exact le_trans ha (le_max_left _ _)
    · exact le_trans (by linarith) (le_max_right _ _)
    · exact le_trans hsl (le_max_left _ _)
  -- strict below the maximum away from `b̲` and `b̃`
  have hlt : ∀ q, q ≠ B.bl → q ≠ B.bt → bargUstar B q < max B.bl ((B.bt + B.δs * B.bl) / 2) := by
    intro q hq1 hq2
    unfold bargUstar
    split_ifs with ha hb
    · exact lt_of_lt_of_le (lt_of_le_of_ne ha hq1) (le_max_left _ _)
    · exact lt_of_lt_of_le (by linarith [lt_of_le_of_ne hb hq2]) (le_max_right _ _)
    · exact lt_of_lt_of_le (by linarith : B.δs * B.bl < (B.bt + B.δs * B.bl) / 2)
        (le_max_right _ _)
  refine ⟨h1, h2, hle, fun q => ⟨fun hq => ?_, fun hq => ?_⟩⟩
  · have hm : max B.bl ((B.bt + B.δs * B.bl) / 2) ≤ bargUstar B q :=
      max_le (h1 ▸ hq B.bl) (h2 ▸ hq B.bt)
    by_cases hq1 : q = B.bl
    · left; refine ⟨hq1, ?_⟩; rw [hq1, h1] at hm; exact le_trans (le_max_right _ _) hm
    · by_cases hq2 : q = B.bt
      · right; refine ⟨hq2, ?_⟩; rw [hq2, h2] at hm; exact le_trans (le_max_left _ _) hm
      · exact absurd hm (not_le.2 (hlt q hq1 hq2))
  · intro r
    rcases hq with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · rw [h1]; exact le_trans (hle r) (max_le le_rfl h)
    · rw [h2]; exact le_trans (hle r) (max_le h le_rfl)

/-- In any PBE the second offer after any first offer is at least `b̲` (any lower price earns
less than `b̲`, which both types accept). -/
theorem bargPBE_p2_ge {B : BargParams} {p1 : ℝ} {p2 μ : ℝ → ℝ} (h : IsBargPBE B p1 p2 μ)
    (q : ℝ) : B.bl ≤ p2 q := by
  by_contra hn
  have hlt := not_le.1 hn
  have := h.2.1 q B.bl
  rw [secRev_bl] at this
  unfold secRev at this
  rw [pb_if_pos (by linarith [B.hb]), pb_if_pos hlt.le] at this
  linarith

/-- In any PBE, after a first offer above `b̲` the second offer is `b̲`. -/
theorem bargPBE_p2_eq {B : BargParams} {p1 : ℝ} {p2 μ : ℝ → ℝ} (h : IsBargPBE B p1 p2 μ)
    {q : ℝ} (hq : B.bl < q) : p2 q = B.bl := by
  have hnl : ¬ bAcc B (p2 q) B.bl q := by
    unfold bAcc
    intro ha
    have : 0 ≤ B.δb * max (B.bl - p2 q) 0 := mul_nonneg B.hδb0.le (le_max_right _ _)
    linarith
  have hμ := claim_11_5_i B (h.1 q) (Or.inr hnl)
  by_contra hne
  have := claim_11_5_j B (h.1 q).1.1 hμ hne
  linarith [h.2.1 q B.bl]

/-- In any PBE the seller's payoff from every first offer is `bargUstar`. -/
theorem bargPBE_U {B : BargParams} {p1 : ℝ} {p2 μ : ℝ → ℝ} (h : IsBargPBE B p1 p2 μ) (q : ℝ) :
    bargU B p2 q = bargUstar B q := by
  have hb := B.hb
  have hδ0 := B.hδb0
  have hδ1 := B.hδb1
  unfold bargU bargUstar
  by_cases hq : q ≤ B.bl
  · have hge := bargPBE_p2_ge h q
    have hl : bAcc B (p2 q) B.bl q := by
      unfold bAcc; rw [max_eq_right (by linarith)]; linarith
    have hh : bAcc B (p2 q) B.bh q := claim_11_5_h B hl
    rw [pb_if_pos hh, pb_if_pos hl, pb_if_pos hq]; ring
  · have hq' := not_le.1 hq
    have he := bargPBE_p2_eq h hq'
    rw [he, pb_if_neg hq]
    have hk := claim_11_5_k B q
    have hl : ¬ bAcc B B.bl B.bl q := by rw [hk.1]; exact hq
    by_cases ht : q ≤ B.bt
    · rw [pb_if_pos (hk.2.2 ht), pb_if_neg hl, pb_if_pos le_rfl, pb_if_pos ht]; ring
    · rw [pb_if_neg (by rw [hk.2]; exact ht), pb_if_neg hl, pb_if_pos hb.le, pb_if_pos le_rfl,
        pb_if_neg ht]
      ring

/-- **Claim** (Tirole, p. 441: "the game has a unique perfect Bayesian equilibrium"), precise
form. If `b̲ ≠ (b̃ + δ_s b̲)/2`, every PBE has the same first offer (`b̲` if
`b̲ > (b̃ + δ_s b̲)/2`, `b̃` otherwise), the same second offer `b̲` after every first offer
above `b̲`, and the same payoff from every first offer. -/
theorem claim_11_5_l {B : BargParams} (hne : B.bl ≠ (B.bt + B.δs * B.bl) / 2) {p1 : ℝ}
    {p2 μ : ℝ → ℝ} (h : IsBargPBE B p1 p2 μ) :
    p1 = (if (B.bt + B.δs * B.bl) / 2 < B.bl then B.bl else B.bt) ∧
      (∀ q, B.bl < q → p2 q = B.bl) ∧ ∀ q, bargU B p2 q = bargUstar B q := by
  have hU := bargPBE_U h
  have hopt : ∀ r, bargUstar B r ≤ bargUstar B p1 := fun r => by
    rw [← hU, ← hU]; exact h.2.2 r
  refine ⟨?_, fun q hq => bargPBE_p2_eq h hq, hU⟩
  rcases ((eq_11_6 B).2.2.2 p1).1 hopt with ⟨rfl, h1⟩ | ⟨rfl, h1⟩
  · rw [pb_if_pos (lt_of_le_of_ne h1 (Ne.symm hne))]
  · rw [pb_if_neg (not_lt.2 h1)]

/-- The posterior of the equilibrium constructed in `claim_11_5_l_exists`. -/
noncomputable def bargMu (B : BargParams) (q : ℝ) : ℝ := if B.bt < q then 1 / 2 else 0

/-- The equilibrium second offer `b̲` satisfies Bayes' rule with `bargMu` and is optimal. -/
theorem bargPBE_of {B : BargParams} {p1 : ℝ} (hp1 : ∀ r, bargUstar B r ≤ bargUstar B p1) :
    IsBargPBE B p1 (fun _ => B.bl) (bargMu B) := by
  have hk := claim_11_5_k B
  have hbt := bt_gt B
  have hU : ∀ q, bargU B (fun _ => B.bl) q = bargUstar B q := by
    intro q
    unfold bargU bargUstar
    simp only
    by_cases hq : q ≤ B.bl
    · rw [pb_if_pos ((hk q).2.2 (le_trans hq hbt.le)), pb_if_pos ((hk q).1.2 hq), pb_if_pos hq]
      ring
    · have hl : ¬ bAcc B B.bl B.bl q := by rw [(hk q).1]; exact hq
      rw [pb_if_neg hq]
      by_cases ht : q ≤ B.bt
      · rw [pb_if_pos ((hk q).2.2 ht), pb_if_neg hl, pb_if_pos le_rfl, pb_if_pos ht]; ring
      · rw [pb_if_neg (by rw [(hk q).2]; exact ht), pb_if_neg hl, pb_if_pos B.hb.le,
          pb_if_pos le_rfl, pb_if_neg ht]
        ring
  refine ⟨fun q => ⟨?_, fun hh hl => ?_, fun hh hl => ?_, fun hh hl => ?_⟩, fun q r => ?_,
    fun q => by rw [hU, hU]; exact hp1 q⟩
  · unfold bargMu; split_ifs <;> norm_num
  · simp only at hh hl
    rw [(hk q).2] at hh
    unfold bargMu; rw [pb_if_pos (not_le.1 hh)]
  · simp only at hh hl
    exact absurd ((hk q).2.2 (le_trans ((hk q).1.1 hl) hbt.le)) hh
  · simp only at hh hl
    unfold bargMu; rw [pb_if_neg (not_lt.2 ((hk q).2.1 hh))]
  · have hμ0 : 0 ≤ bargMu B q := by unfold bargMu; split_ifs <;> norm_num
    have hμ : bargMu B q ≤ 1 / 2 := by unfold bargMu; split_ifs <;> norm_num
    by_cases hr : r = B.bl
    · rw [hr]
    · exact (claim_11_5_j B hμ0 hμ hr).le

/-- **Claim** (Tirole, p. 441), existence. The assessment "first offer `b̲` if
`b̲ ≥ (b̃ + δ_s b̲)/2`, else `b̃`; second offer `b̲` after every first offer; posterior `1/2`
after a refused offer above `b̃` and `0` otherwise" is a PBE. -/
theorem claim_11_5_l_exists (B : BargParams) :
    IsBargPBE B (if (B.bt + B.δs * B.bl) / 2 ≤ B.bl then B.bl else B.bt) (fun _ => B.bl)
      (bargMu B) := by
  apply bargPBE_of
  have h6 := (eq_11_6 B).2.2.2
  split_ifs with h
  · exact (h6 _).2 (Or.inl ⟨rfl, h⟩)
  · exact (h6 _).2 (Or.inr ⟨rfl, (not_le.1 h).le⟩)

/-- **Claim** (Tirole, p. 441), the literal uniqueness is false: off the equilibrium path
(after a first offer `p₁ ≤ b̲`, which both types accept) Bayes' rule does not restrict the
posterior, and with posterior `1` the seller's second offer is `b̄`. So there are two PBE with
different second-offer rules (and beliefs) but the same outcome. -/
theorem claim_11_5_l_not_unique (B : BargParams) :
    ∃ p1 p2 μ p2' μ', IsBargPBE B p1 p2 μ ∧ IsBargPBE B p1 p2' μ' ∧ p2 B.bl ≠ p2' B.bl := by
  have hk := claim_11_5_k B
  have hbt := bt_gt B
  have hb := B.hb
  set p1 := if (B.bt + B.δs * B.bl) / 2 ≤ B.bl then B.bl else B.bt with hp1
  set p2' : ℝ → ℝ := fun q => if q ≤ B.bl then B.bh else B.bl with hp2'
  set μ' : ℝ → ℝ := fun q => if q ≤ B.bl then 1 else bargMu B q with hμ'
  have hE := claim_11_5_l_exists B
  refine ⟨p1, fun _ => B.bl, bargMu B, p2', μ', hE, ?_, by simp [hp2', hb.ne]⟩
  -- the second equilibrium agrees with the first above `b̲`
  have hacc : ∀ q, q ≤ B.bl → bAcc B (p2' q) B.bh q ∧ bAcc B (p2' q) B.bl q := by
    intro q hq
    simp only [hp2', pb_if_pos hq]
    unfold bAcc
    rw [sub_self, max_self, mul_zero, max_eq_right (by linarith)]
    constructor <;> linarith
  have hU : ∀ q, bargU B p2' q = bargU B (fun _ => B.bl) q := by
    intro q
    by_cases hq : q ≤ B.bl
    · obtain ⟨hh, hl⟩ := hacc q hq
      have hl' := (hk q).1.2 hq
      have hh' := (hk q).2.2 (le_trans hq hbt.le)
      unfold bargU
      rw [pb_if_pos hh, pb_if_pos hl]
      simp only
      rw [pb_if_pos hh', pb_if_pos hl']
    · unfold bargU
      simp only [hp2', pb_if_neg hq]
  obtain ⟨hB, hS, hO⟩ := hE
  refine ⟨fun q => ?_, fun q r => ?_, fun q => by rw [hU, hU]; exact hO q⟩
  · by_cases hq : q ≤ B.bl
    · obtain ⟨hh, hl⟩ := hacc q hq
      refine ⟨by simp only [hμ', pb_if_pos hq]; norm_num, fun h => absurd hh h,
        fun h => absurd hh h, fun _ h => absurd hl h⟩
    · have := hB q
      unfold BargBayes at this ⊢
      simp only [hp2', hμ', pb_if_neg hq] at this ⊢
      exact this
  · by_cases hq : q ≤ B.bl
    · simp only [hp2', hμ', pb_if_pos hq]
      unfold secRev
      rw [pb_if_pos le_rfl]
      simp only [sub_self, zero_mul, add_zero, one_mul]
      split_ifs with h1
      · exact h1
      · linarith [B.hs]
    · have := hS q r
      simp only [hp2', hμ', pb_if_neg hq] at this ⊢
      exact this

/-- **Claim** (Tirole, p. 441), the tie. If `b̲ = (b̃ + δ_s b̲)/2` the seller is indifferent and
both first offers `b̲` and `b̃` are PBE first offers. -/
theorem claim_11_5_l_tie {B : BargParams} (heq : B.bl = (B.bt + B.δs * B.bl) / 2) :
    IsBargPBE B B.bl (fun _ => B.bl) (bargMu B) ∧ IsBargPBE B B.bt (fun _ => B.bl) (bargMu B) := by
  have h6 := (eq_11_6 B).2.2.2
  exact ⟨bargPBE_of ((h6 _).2 (Or.inl ⟨rfl, heq.symm.le⟩)),
    bargPBE_of ((h6 _).2 (Or.inr ⟨rfl, heq.le⟩))⟩

/-- A bargaining game with the tie `b̲ = (b̃ + δ_s b̲)/2`: `s = 0`, `b̲ = 2`, `b̄ = 3`,
`δ_b = 1/2` (so `b̃ = 5/2`), `δ_s = 3/4`. -/
noncomputable def bargTie : BargParams where
  s := 0
  bl := 2
  bh := 3
  δs := 3 / 4
  δb := 1 / 2
  hs := by norm_num
  hb := by norm_num
  hhalf := by norm_num
  hbl := by norm_num
  hδs0 := by norm_num
  hδs1 := by norm_num
  hδb0 := by norm_num
  hδb1 := by norm_num

theorem bargTie_tie : bargTie.bl = (bargTie.bt + bargTie.δs * bargTie.bl) / 2 := by
  norm_num [bargTie, BargParams.bt]

/-- In `bargExample` (`b̃ = 5/2`, `(b̃ + δ_s b̲)/2 = 7/4 < 2 = b̲`) the seller's first offer in
every PBE is `b̲`, accepted by both types. -/
theorem bargExample_offer {p1 : ℝ} {p2 μ : ℝ → ℝ} (h : IsBargPBE bargExample p1 p2 μ) :
    p1 = 2 := by
  have hne : bargExample.bl ≠ (bargExample.bt + bargExample.δs * bargExample.bl) / 2 := by
    norm_num [bargExample, BargParams.bt]
  have := (claim_11_5_l hne h).1
  rw [this, pb_if_pos (by norm_num [bargExample, BargParams.bt])]
  rfl

end TIO.GameTheoryManual
