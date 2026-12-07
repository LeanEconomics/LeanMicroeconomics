/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORMixedCorrelatedEvolutionary.Evolutionary
import ORMixedCorrelatedEvolutionary.AirStrike

/-!
# Evolutionarily stable strategies: examples

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 3, §3.4 (pp. 49-51): Example 49.2,
the game of Figure 50.2 and Exercise 51.1. Throughout, `B` is the set of mixed strategies over a
finite set and the payoff is the bilinear extension `essMixedPayoff v` (claim 3.4 (e)).

* **Example 49.2 (Hawk-Dove).** `hawkDoveESSU c` is Figure 50.1 (action `0` = D, `1` = H).
  For `c > 1`: the unique symmetric mixed strategy Nash equilibrium is `(1 - 1/c, 1/c)`
  (`example_49_2_i`), it is the only ESS (`example_49_2_ii`), and `e(H)` is not an ESS
  (`example_49_2_iii`). For `c < 1`: the unique mixed strategy Nash equilibrium is
  `(e(H), e(H))` (`example_49_2_iv`) and `e(H)` is the only ESS (`example_49_2_v`). The case
  `c = 1`, omitted in the book, is `example_49_2_c_eq_one`: `e(H)` is the only ESS and
  `(e(H), e(H))` the only symmetric equilibrium, but there are asymmetric equilibria. For
  `c > 1` the pure game is project 01's Hawk-Dove of Figure 17.2 (`claim_3_4_f`).
* **Figure 50.2.** `rpsESSU γ`. For `0 < γ < 1` the unique symmetric mixed strategy Nash
  equilibrium is `(1/3, 1/3, 1/3)` (`claim_3_4_i`); at `γ = 1`, which the book allows, this is
  false (`claim_3_4_i_printed_false`, `claim_3_4_i_gamma_one`). The payoffs of pure mutants
  (`claim_3_4_j`) show that `(1/3, 1/3, 1/3)` is not an ESS for every `γ > 0`, and for
  `0 < γ ≤ 1` the game has a Nash equilibrium but no ESS (`claim_3_4_k`); for `γ > 1` the pure
  strategies are ESSs (`claim_3_4_k_gamma_gt_one`).
* **Exercise 51.1.** A symmetric two-action game with pairwise distinct payoffs has an ESS
  (`exercise_51_1`); it suffices that `u(a, a) ≠ u(b, a)` and `u(a, b) ≠ u(b, b)`
  (`exercise_51_1_weak`). Without such a hypothesis there may be no ESS (`claim_3_4_h_mixed`).
-/

namespace OR.MixedCorrelatedEvolutionary

open MWG.NoncooperativeGames MWG.SimultaneousMoveGames OR.StrategicGames Function

/-! ### Mixed strategies on two actions -/

/-- A mixed strategy on two actions is determined by the probability of the second action. -/
theorem essFinTwo_ext_one {σ τ : MixedStrategy (Fin 2)} (h : σ.1 1 = τ.1 1) : σ = τ :=
  mixedStrategy_fin_two_ext (by linarith [mixedStrategy_fin_two_one σ, mixedStrategy_fin_two_one τ])

/-- The probability of the second action lies in `[0, 1]`. -/
theorem essFinTwo_bounds (σ : MixedStrategy (Fin 2)) : 0 ≤ σ.1 1 ∧ σ.1 1 ≤ 1 :=
  ⟨σ.2.1 1, by linarith [mixedStrategy_fin_two_one σ, σ.2.1 0]⟩

/-- The bilinear payoff of a two-action symmetric game in terms of the probabilities `p(0)`,
`q(0)` of the first action. -/
theorem essFinTwo_payoff (v : Fin 2 → Fin 2 → ℝ) (p q : MixedStrategy (Fin 2)) :
    essMixedPayoff v p q = p.1 0 * q.1 0 * v 0 0 + p.1 0 * (1 - q.1 0) * v 0 1 +
      (1 - p.1 0) * q.1 0 * v 1 0 + (1 - p.1 0) * (1 - q.1 0) * v 1 1 := by
  simp only [essMixedPayoff, Fin.sum_univ_two, mixedStrategy_fin_two_one]
  ring

/-! ### Example 49.2: Hawk-Dove -/

/-- **Example 49.2** (O&R, Figure 50.1, p. 50). The Hawk-Dove game with prey value `1` and cost
of fighting `c`: `u(D, D) = 1/2`, `u(D, H) = 0`, `u(H, D) = 1`, `u(H, H) = (1 - c)/2` (action
`0` = D, `1` = H). -/
noncomputable def hawkDoveESSU (c : ℝ) : Fin 2 → Fin 2 → ℝ := ![![1 / 2, 0], ![1, (1 - c) / 2]]

/-- The key identity of Example 49.2: with `p(H)`, `q(H)` the probabilities of H,
`u(p, q) = (1 - q(H))/2 + p(H)(1 - c q(H))/2`. -/
theorem hawkDoveESS_payoff (c : ℝ) (p q : MixedStrategy (Fin 2)) :
    essMixedPayoff (hawkDoveESSU c) p q = (1 - q.1 1) / 2 + p.1 1 * (1 - c * q.1 1) / 2 := by
  rw [essFinTwo_payoff, mixedStrategy_fin_two_one p, mixedStrategy_fin_two_one q]
  simp only [hawkDoveESSU, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Deviations in Hawk-Dove: `u(p', q) - u(p, q) = (p'(H) - p(H))(1 - c q(H))/2`. -/
theorem hawkDoveESS_dev (c : ℝ) (p p' q : MixedStrategy (Fin 2)) :
    essMixedPayoff (hawkDoveESSU c) p' q - essMixedPayoff (hawkDoveESSU c) p q =
      (p'.1 1 - p.1 1) * (1 - c * q.1 1) / 2 := by
  rw [hawkDoveESS_payoff, hawkDoveESS_payoff]
  ring

/-- The mixed strategy `(1 - 1/c, 1/c)` of Example 49.2 (probability `1/c` on H), for `c > 1`. -/
noncomputable def hawkDoveMixedESS (c : ℝ) (hc : 1 < c) : MixedStrategy (Fin 2) :=
  mix2 (1 - 1 / c) (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hc.le))
    (by linarith [div_nonneg zero_le_one (by linarith : (0 : ℝ) ≤ c)])

/-- The strategy `(1 - 1/c, 1/c)` plays H with probability `1/c`. -/
theorem hawkDoveMixedESS_one (c : ℝ) (hc : 1 < c) : (hawkDoveMixedESS c hc).1 1 = 1 / c := by
  change 1 - (1 - 1 / c) = 1 / c
  ring

/-- `e(H)` plays H with probability one. -/
theorem essHawk_prob_hawk : (degenerate (1 : Fin 2)).1 1 = 1 := degenerate_apply_self 1

/-- `e(D)` plays H with probability zero. -/
theorem essDove_prob_hawk : (degenerate (0 : Fin 2)).1 1 = 0 := by simp [pureMixed]

/-- For `c > 1`, `(p, p)` is a symmetric equilibrium iff `p = (1 - 1/c, 1/c)`. -/
theorem hawkDoveESS_symNE_iff {c : ℝ} (hc : 1 < c) (p : MixedStrategy (Fin 2)) :
    (∀ q, essMixedPayoff (hawkDoveESSU c) q p ≤ essMixedPayoff (hawkDoveESSU c) p p) ↔
      p = hawkDoveMixedESS c hc := by
  obtain ⟨hs0, hs1⟩ := essFinTwo_bounds p
  constructor
  · intro h
    have hH := hawkDoveESS_dev c p (degenerate 1) p
    have hD := hawkDoveESS_dev c p (degenerate 0) p
    rw [essHawk_prob_hawk] at hH
    rw [essDove_prob_hawk] at hD
    have hH' := h (degenerate 1)
    have hD' := h (degenerate 0)
    have hcs : c * p.1 1 = 1 := by
      rcases lt_trichotomy (c * p.1 1) 1 with hlt | heq | hgt
      · have h1 : p.1 1 = 1 := by nlinarith
        rw [h1] at hlt
        linarith
      · exact heq
      · have hpos : 0 < p.1 1 := by nlinarith
        nlinarith
    apply essFinTwo_ext_one
    rw [hawkDoveMixedESS_one, eq_div_iff (by linarith)]
    linarith
  · rintro rfl q
    have := hawkDoveESS_dev c (hawkDoveMixedESS c hc) q (hawkDoveMixedESS c hc)
    rw [hawkDoveMixedESS_one, mul_one_div_cancel (by linarith), sub_self, mul_zero,
      zero_div] at this
    linarith

/-- **Example 49.2** (O&R, p. 50), first claim. If `c > 1`, the Hawk-Dove game has a unique
symmetric mixed strategy Nash equilibrium, in which each player uses `(1 - 1/c, 1/c)`. -/
theorem example_49_2_i {c : ℝ} (hc : 1 < c) (α : MixedProfile fun _ : Fin 2 => Fin 2) :
    IsMixedNE (essPayoffTable (hawkDoveESSU c)) α ∧ α 0 = α 1 ↔
      α = prof2 (hawkDoveMixedESS c hc) (hawkDoveMixedESS c hc) := by
  rw [isMixedNE_essPayoffTable_symm_iff]
  constructor
  · rintro ⟨p, rfl, h⟩
    rw [(hawkDoveESS_symNE_iff hc p).mp h]
  · rintro rfl
    exact ⟨_, rfl, (hawkDoveESS_symNE_iff hc _).mpr rfl⟩

/-- **Example 49.2** (O&R, p. 50), second claim. If `c > 1`, the strategy `(1 - 1/c, 1/c)` is
the only ESS: `u(p*, q) - u(q, q) = (1 - c q(H))²/(2c) > 0` for `q ≠ p*`. -/
theorem example_49_2_ii {c : ℝ} (hc : 1 < c) (p : MixedStrategy (Fin 2)) :
    IsESS (essMixedPayoff (hawkDoveESSU c)) p ↔ p = hawkDoveMixedESS c hc := by
  constructor
  · exact fun h => (hawkDoveESS_symNE_iff hc p).mp h.1
  · rintro rfl
    refine ⟨(hawkDoveESS_symNE_iff hc _).mpr rfl, fun q hne _ => ?_⟩
    have hc0 : 0 < c := by linarith
    have hd := hawkDoveESS_dev c q (hawkDoveMixedESS c hc) q
    rw [hawkDoveMixedESS_one] at hd
    have hne' : 1 - c * q.1 1 ≠ 0 := by
      intro h0
      apply hne
      apply essFinTwo_ext_one
      rw [hawkDoveMixedESS_one, eq_div_iff hc0.ne']
      linarith
    have hkey : (1 / c - q.1 1) * (1 - c * q.1 1) / 2 = (1 - c * q.1 1) ^ 2 / (2 * c) := by
      field_simp
    have hpos : 0 < (1 - c * q.1 1) ^ 2 / (2 * c) := by positivity
    linarith

/-- **Example 49.2** (O&R, p. 50). If `c > 1`, a population exclusively of hawks is not
evolutionarily stable: `e(H)` is not an ESS. -/
theorem example_49_2_iii {c : ℝ} (hc : 1 < c) :
    ¬IsESS (essMixedPayoff (hawkDoveESSU c)) (degenerate 1) := by
  intro h
  have h1 := congrArg (fun σ : MixedStrategy (Fin 2) => σ.1 1) ((example_49_2_ii hc _).mp h)
  simp only [essHawk_prob_hawk, hawkDoveMixedESS_one] at h1
  rw [eq_div_iff (by linarith), one_mul] at h1
  linarith

/-- **Example 49.2** (O&R, p. 50), third claim. If `0 < c < 1`, the Hawk-Dove game has a
unique mixed strategy Nash equilibrium (symmetric or not), in which each player uses the pure
strategy H. -/
theorem example_49_2_iv {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (α : MixedProfile fun _ : Fin 2 => Fin 2) :
    IsMixedNE (essPayoffTable (hawkDoveESSU c)) α ↔ α = prof2 (degenerate 1) (degenerate 1) := by
  obtain ⟨p, q, rfl⟩ : ∃ p q, α = prof2 p q := ⟨α 0, α 1, eq_prof2 α⟩
  rw [isMixedNE_essPayoffTable_iff, essGame_isNashEquilibrium_iff, prof2_inj]
  obtain ⟨hp0, hp1⟩ := essFinTwo_bounds p
  obtain ⟨hq0, hq1⟩ := essFinTwo_bounds q
  constructor
  · rintro ⟨h1, h2⟩
    have e1 := hawkDoveESS_dev c p (degenerate 1) q
    have e2 := hawkDoveESS_dev c q (degenerate 1) p
    rw [essHawk_prob_hawk] at e1 e2
    have f1 := h1 (degenerate 1)
    have f2 := h2 (degenerate 1)
    have g1 : 0 < 1 - c * q.1 1 := by nlinarith
    have g2 : 0 < 1 - c * p.1 1 := by nlinarith
    have hp : p.1 1 = 1 := by nlinarith
    have hq : q.1 1 = 1 := by nlinarith
    exact ⟨essFinTwo_ext_one (hp.trans essHawk_prob_hawk.symm),
      essFinTwo_ext_one (hq.trans essHawk_prob_hawk.symm)⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun x => ?_, fun y => ?_⟩
    · have e := hawkDoveESS_dev c (degenerate 1) x (degenerate 1)
      rw [essHawk_prob_hawk] at e
      have := (essFinTwo_bounds x).2
      nlinarith
    · have e := hawkDoveESS_dev c (degenerate 1) y (degenerate 1)
      rw [essHawk_prob_hawk] at e
      have := (essFinTwo_bounds y).2
      nlinarith

/-- **Example 49.2** (O&R, p. 50), fourth claim. If `0 < c < 1`, the pure strategy H is the only
ESS. -/
theorem example_49_2_v {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (p : MixedStrategy (Fin 2)) :
    IsESS (essMixedPayoff (hawkDoveESSU c)) p ↔ p = degenerate 1 := by
  constructor
  · intro h
    have hNE : IsMixedNE (essPayoffTable (hawkDoveESSU c)) (prof2 p p) := by
      rw [isMixedNE_essPayoffTable_iff, essGame_isNashEquilibrium_diag_iff]
      exact h.1
    exact (prof2_inj.mp ((example_49_2_iv hc0 hc1 _).mp hNE)).1
  · rintro rfl
    refine claim_3_4_g _ _ fun q hq => ?_
    have e := hawkDoveESS_dev c (degenerate 1) q (degenerate 1)
    rw [essHawk_prob_hawk] at e
    have hlt : q.1 1 < 1 := lt_of_le_of_ne (essFinTwo_bounds q).2 fun h1 =>
      hq (essFinTwo_ext_one (h1.trans essHawk_prob_hawk.symm))
    nlinarith

/-- **Example 49.2** (O&R, p. 50), the case `c = 1` omitted by the book. Then H is weakly
dominant: `e(H)` is the only ESS and `(e(H), e(H))` the only symmetric mixed strategy Nash
equilibrium, but unlike the case `c < 1` it is not the only mixed strategy Nash equilibrium:
`(e(H), e(D))` is another. -/
theorem example_49_2_c_eq_one :
    (∀ p, IsESS (essMixedPayoff (hawkDoveESSU 1)) p ↔ p = degenerate 1) ∧
      (∀ α : MixedProfile fun _ : Fin 2 => Fin 2,
        IsMixedNE (essPayoffTable (hawkDoveESSU 1)) α ∧ α 0 = α 1 ↔
          α = prof2 (degenerate 1) (degenerate 1)) ∧
      IsMixedNE (essPayoffTable (hawkDoveESSU 1)) (prof2 (degenerate 1) (degenerate 0)) ∧
      (prof2 (degenerate 1) (degenerate 0) : MixedProfile fun _ : Fin 2 => Fin 2) ≠
        prof2 (degenerate 1) (degenerate 1) := by
  have hsym : ∀ p : MixedStrategy (Fin 2), (∀ q, essMixedPayoff (hawkDoveESSU 1) q p ≤
      essMixedPayoff (hawkDoveESSU 1) p p) ↔ p = degenerate 1 := by
    intro p
    obtain ⟨hs0, hs1⟩ := essFinTwo_bounds p
    constructor
    · intro h
      have e := hawkDoveESS_dev 1 p (degenerate 1) p
      rw [essHawk_prob_hawk] at e
      have := h (degenerate 1)
      have hp : p.1 1 = 1 := by nlinarith
      exact essFinTwo_ext_one (hp.trans essHawk_prob_hawk.symm)
    · rintro rfl q
      have e := hawkDoveESS_dev 1 (degenerate 1) q (degenerate 1)
      rw [essHawk_prob_hawk] at e
      linarith
  have h01 : degenerate (1 : Fin 2) ≠ degenerate 0 := fun h => by
    simpa using degenerate_injective h
  refine ⟨fun p => ⟨fun h => (hsym p).mp h.1, ?_⟩, fun α => ?_, ?_, ?_⟩
  · rintro rfl
    refine ⟨(hsym _).mpr rfl, fun q hne _ => ?_⟩
    have e := hawkDoveESS_dev 1 q (degenerate 1) q
    rw [essHawk_prob_hawk] at e
    have hlt : q.1 1 < 1 := lt_of_le_of_ne (essFinTwo_bounds q).2 fun h1 =>
      hne (essFinTwo_ext_one (h1.trans essHawk_prob_hawk.symm))
    nlinarith
  · rw [isMixedNE_essPayoffTable_symm_iff]
    constructor
    · rintro ⟨p, rfl, h⟩
      rw [(hsym p).mp h]
    · rintro rfl
      exact ⟨_, rfl, (hsym _).mpr rfl⟩
  · rw [isMixedNE_essPayoffTable_iff, essGame_isNashEquilibrium_iff]
    refine ⟨fun x => ?_, fun y => ?_⟩
    · have e := hawkDoveESS_dev 1 (degenerate 1) x (degenerate 0)
      rw [essHawk_prob_hawk, essDove_prob_hawk] at e
      have := (essFinTwo_bounds x).2
      nlinarith
    · have e := hawkDoveESS_dev 1 (degenerate 0) y (degenerate 1)
      rw [essHawk_prob_hawk, essDove_prob_hawk] at e
      linarith
  · rw [Ne, prof2_inj]
    exact fun h => h01.symm h.2

/-- **Claim** (O&R, §3.4, p. 50). If `c > 1` the pure Hawk-Dove game of Figure 50.1 "has the
same structure as" that of Figure 17.2: as an O&R strategic game (preferences) it *is* project
01's `hawkDove`, so it has the same Nash equilibria `(D, H)` and `(H, D)`. -/
theorem claim_3_4_f {c : ℝ} (hc : 1 < c) :
    essGame (hawkDoveESSU c) = hawkDove ∧
      {a | (essGame (hawkDoveESSU c)).IsNashEquilibrium a} =
        {prof2 HD.dove HD.hawk, prof2 HD.hawk HD.dove} := by
  have h : essGame (hawkDoveESSU c) = hawkDove := by
    ext i a b
    obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, a = prof2 x y := ⟨a 0, a 1, eq_prof2 a⟩
    obtain ⟨x', y', rfl⟩ : ∃ x y : Fin 2, b = prof2 x y := ⟨b 0, b 1, eq_prof2 b⟩
    fin_cases i
    · change hawkDoveESSU c x' y' ≤ hawkDoveESSU c x y ↔ hawkDoveU₁ x' y' ≤ hawkDoveU₁ x y
      fin_cases x <;> fin_cases y <;> fin_cases x' <;> fin_cases y' <;>
        norm_num [hawkDoveESSU, hawkDoveU₁] <;> linarith
    · change hawkDoveESSU c y' x' ≤ hawkDoveESSU c y x ↔ hawkDoveU₂ x' y' ≤ hawkDoveU₂ x y
      fin_cases x <;> fin_cases y <;> fin_cases x' <;> fin_cases y' <;>
        norm_num [hawkDoveESSU, hawkDoveU₂] <;> linarith
  exact ⟨h, by rw [h]; exact example_16_3⟩

/-! ### Figure 50.2: a game without an ESS -/

/-- **Claim** (O&R, Figure 50.2, p. 50). The symmetric game of Figure 50.2 with parameter `γ`:
player 1's payoffs are the rows `(γ, 1, -1)`, `(-1, γ, 1)`, `(1, -1, γ)`. -/
noncomputable def rpsESSU (γ : ℝ) : Fin 3 → Fin 3 → ℝ := ![![γ, 1, -1], ![-1, γ, 1], ![1, -1, γ]]

/-- The bilinear payoff in the game of Figure 50.2. -/
theorem rpsESS_payoff (γ : ℝ) (p q : MixedStrategy (Fin 3)) :
    essMixedPayoff (rpsESSU γ) p q =
      p.1 0 * (γ * q.1 0 + q.1 1 - q.1 2) + p.1 1 * (-q.1 0 + γ * q.1 1 + q.1 2) +
        p.1 2 * (q.1 0 - q.1 1 + γ * q.1 2) := by
  simp only [essMixedPayoff, Fin.sum_univ_three, rpsESSU]
  simp
  ring

/-- The payoffs of the pure strategies against `q` in the game of Figure 50.2. -/
theorem rpsESS_payoff_degenerate_left (γ : ℝ) (q : MixedStrategy (Fin 3)) :
    essMixedPayoff (rpsESSU γ) (degenerate 0) q = γ * q.1 0 + q.1 1 - q.1 2 ∧
      essMixedPayoff (rpsESSU γ) (degenerate 1) q = -q.1 0 + γ * q.1 1 + q.1 2 ∧
      essMixedPayoff (rpsESSU γ) (degenerate 2) q = q.1 0 - q.1 1 + γ * q.1 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [rpsESS_payoff] <;> simp [pureMixed]

/-- The payoffs of `p` against the pure strategies in the game of Figure 50.2. -/
theorem rpsESS_payoff_degenerate_right (γ : ℝ) (p : MixedStrategy (Fin 3)) :
    essMixedPayoff (rpsESSU γ) p (degenerate 0) = γ * p.1 0 - p.1 1 + p.1 2 ∧
      essMixedPayoff (rpsESSU γ) p (degenerate 1) = p.1 0 + γ * p.1 1 - p.1 2 ∧
      essMixedPayoff (rpsESSU γ) p (degenerate 2) = -p.1 0 + p.1 1 + γ * p.1 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [rpsESS_payoff] <;> simp [pureMixed] <;> ring

/-- The uniform strategy `(1/3, 1/3, 1/3)` puts probability `1/3` on each action. -/
theorem uniformGuess_three_apply (a : Fin 3) : (uniformGuess 3).1 a = 1 / 3 := by
  rw [uniformGuess_apply]
  norm_num

/-- Against `(1/3, 1/3, 1/3)` every mixed strategy yields `γ/3`. -/
theorem rpsESS_payoff_uniform (γ : ℝ) (q : MixedStrategy (Fin 3)) :
    essMixedPayoff (rpsESSU γ) q (uniformGuess 3) = γ / 3 := by
  rw [rpsESS_payoff]
  simp only [uniformGuess_three_apply]
  linear_combination γ / 3 * mixedStrategy_fin_three_sum q

/-- `(1/3, 1/3, 1/3)` against itself yields `γ/3`, and against a pure strategy also `γ/3`. -/
theorem rpsESS_uniform_degenerate (γ : ℝ) (a : Fin 3) :
    essMixedPayoff (rpsESSU γ) (uniformGuess 3) (degenerate a) = γ / 3 := by
  rw [essMixedPayoff_eq_sum_left]
  simp only [Fin.sum_univ_three, uniformGuess_three_apply, essMixedPayoff_degenerate_left]
  fin_cases a <;> simp [pureMixed, rpsESSU] <;> ring

/-- In the game of Figure 50.2, `((1/3, 1/3, 1/3), (1/3, 1/3, 1/3))` is a symmetric mixed
strategy Nash equilibrium for every `γ`. -/
theorem rpsESS_uniform_symNE (γ : ℝ) (q : MixedStrategy (Fin 3)) :
    essMixedPayoff (rpsESSU γ) q (uniformGuess 3) ≤
      essMixedPayoff (rpsESSU γ) (uniformGuess 3) (uniformGuess 3) := by
  rw [rpsESS_payoff_uniform, rpsESS_payoff_uniform]

/-- An auxiliary real-arithmetic step for claim 3.4 (i): for `0 < γ < 1`, a symmetric
equilibrium `(p, p)` of the game of Figure 50.2 puts positive probability on the third action.
Here `U = u(p, p)` and the hypotheses `H₀`-`H₂` say that no pure strategy does better than `p`
against `p`. -/
theorem rpsESS_pos_aux {γ p0 p1 p2 U : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (h0 : 0 ≤ p0) (h1 : 0 ≤ p1)
    (h2 : 0 ≤ p2) (hs : p0 + p1 + p2 = 1)
    (hU : U = p0 * (γ * p0 + p1 - p2) + p1 * (-p0 + γ * p1 + p2) + p2 * (p0 - p1 + γ * p2))
    (H0 : γ * p0 + p1 - p2 ≤ U) (H1 : -p0 + γ * p1 + p2 ≤ U) (H2 : p0 - p1 + γ * p2 ≤ U) :
    0 < p2 := by
  by_contra hneg
  have hp2 : p2 = 0 := le_antisymm (not_lt.mp hneg) h2
  subst hp2
  have hsum : p0 * (U - (γ * p0 + p1 - 0)) + p1 * (U - (-p0 + γ * p1 + 0)) = 0 := by
    linear_combination U * hs + hU
  have t0 : 0 ≤ p0 * (U - (γ * p0 + p1 - 0)) := mul_nonneg h0 (by linarith)
  have t1 : 0 ≤ p1 * (U - (-p0 + γ * p1 + 0)) := mul_nonneg h1 (by linarith)
  rcases h0.eq_or_lt with e0 | e0
  · subst e0
    have hp1 : p1 = 1 := by linarith
    subst hp1
    norm_num at hU H0
    linarith
  · have z0 : p0 * (U - (γ * p0 + p1 - 0)) = 0 := by linarith
    have hU0 : U - (γ * p0 + p1 - 0) = 0 := (mul_eq_zero.mp z0).resolve_left e0.ne'
    rcases h1.eq_or_lt with e1 | e1
    · subst e1
      have hp0 : p0 = 1 := by linarith
      subst hp0
      norm_num at hU H2
      linarith
    · have z1 : p1 * (U - (-p0 + γ * p1 + 0)) = 0 := by linarith
      have hU1 : U - (-p0 + γ * p1 + 0) = 0 := (mul_eq_zero.mp z1).resolve_left e1.ne'
      nlinarith [mul_pos e0 hγ0, mul_pos e1 (sub_pos.mpr hγ1)]

/-- An auxiliary real-arithmetic step for claim 3.4 (i): if every action yields the same payoff
against `p`, then `p(1) = 1/3` (for every `γ`; the determinant is `3γ² + 9`). -/
theorem rpsESS_full_aux {γ p0 p1 p2 : ℝ} (hs : p0 + p1 + p2 = 1)
    (e1 : γ * p0 + p1 - p2 = -p0 + γ * p1 + p2) (e2 : -p0 + γ * p1 + p2 = p0 - p1 + γ * p2) :
    p0 = 1 / 3 := by
  have h : (3 * γ ^ 2 + 9) * (p0 - 1 / 3) = 0 := by
    linear_combination (2 * γ) * e1 - (3 - γ) * e2 + (4 * γ - (3 - γ) * (γ - 1)) * hs
  have hpos : 3 * γ ^ 2 + 9 ≠ 0 := by positivity
  linarith [(mul_eq_zero.mp h).resolve_left hpos]

/-- The real-arithmetic core of claim 3.4 (i): for `0 < γ < 1`, if no pure strategy does better
than `p` against `p` in the game of Figure 50.2, then `p = (1/3, 1/3, 1/3)`. -/
theorem rpsESS_symNE_real {γ p0 p1 p2 U : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (h0 : 0 ≤ p0)
    (h1 : 0 ≤ p1) (h2 : 0 ≤ p2) (hs : p0 + p1 + p2 = 1)
    (hU : U = p0 * (γ * p0 + p1 - p2) + p1 * (-p0 + γ * p1 + p2) + p2 * (p0 - p1 + γ * p2))
    (H0 : γ * p0 + p1 - p2 ≤ U) (H1 : -p0 + γ * p1 + p2 ≤ U) (H2 : p0 - p1 + γ * p2 ≤ U) :
    p0 = 1 / 3 ∧ p1 = 1 / 3 ∧ p2 = 1 / 3 := by
  have pos2 := rpsESS_pos_aux hγ0 hγ1 h0 h1 h2 hs hU H0 H1 H2
  have pos0 := rpsESS_pos_aux (p0 := p1) (p1 := p2) (p2 := p0) (U := U) hγ0 hγ1 h1 h2 h0
    (by linarith)
    (by rw [hU]; ring) (by linarith) (by linarith) (by linarith)
  have pos1 := rpsESS_pos_aux (p0 := p2) (p1 := p0) (p2 := p1) (U := U) hγ0 hγ1 h2 h0 h1
    (by linarith)
    (by rw [hU]; ring) (by linarith) (by linarith) (by linarith)
  have hsum : p0 * (U - (γ * p0 + p1 - p2)) + p1 * (U - (-p0 + γ * p1 + p2)) +
      p2 * (U - (p0 - p1 + γ * p2)) = 0 := by
    linear_combination U * hs + hU
  have t0 : 0 ≤ p0 * (U - (γ * p0 + p1 - p2)) := mul_nonneg h0 (by linarith)
  have t1 : 0 ≤ p1 * (U - (-p0 + γ * p1 + p2)) := mul_nonneg h1 (by linarith)
  have t2 : 0 ≤ p2 * (U - (p0 - p1 + γ * p2)) := mul_nonneg h2 (by linarith)
  have r0 := (mul_eq_zero.mp (show p0 * (U - (γ * p0 + p1 - p2)) = 0 by linarith)).resolve_left
    pos0.ne'
  have r1 := (mul_eq_zero.mp (show p1 * (U - (-p0 + γ * p1 + p2)) = 0 by linarith)).resolve_left
    pos1.ne'
  have r2 := (mul_eq_zero.mp (show p2 * (U - (p0 - p1 + γ * p2)) = 0 by linarith)).resolve_left
    pos2.ne'
  have q0 := rpsESS_full_aux (γ := γ) hs (by linarith) (by linarith)
  have q1 := rpsESS_full_aux (γ := γ) (p0 := p1) (p1 := p2) (p2 := p0) (by linarith)
    (by linarith) (by linarith)
  exact ⟨q0, q1, by linarith⟩

/-- For `0 < γ < 1`, `(p, p)` is a symmetric equilibrium of the game of Figure 50.2 iff
`p = (1/3, 1/3, 1/3)`. -/
theorem rpsESS_symNE_iff {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (p : MixedStrategy (Fin 3)) :
    (∀ q, essMixedPayoff (rpsESSU γ) q p ≤ essMixedPayoff (rpsESSU γ) p p) ↔
      p = uniformGuess 3 := by
  constructor
  · intro h
    obtain ⟨d0, d1, d2⟩ := rpsESS_payoff_degenerate_left γ p
    have H0 := h (degenerate 0)
    have H1 := h (degenerate 1)
    have H2 := h (degenerate 2)
    rw [d0] at H0
    rw [d1] at H1
    rw [d2] at H2
    obtain ⟨q0, q1, q2⟩ := rpsESS_symNE_real hγ0 hγ1 (p.2.1 0) (p.2.1 1) (p.2.1 2)
      (mixedStrategy_fin_three_sum p) (rpsESS_payoff γ p p) H0 H1 H2
    refine Subtype.ext (fin_three_funext_iff.mpr ?_)
    simp only [uniformGuess_three_apply]
    exact ⟨q0, q1, q2⟩
  · rintro rfl q
    exact rpsESS_uniform_symNE γ q

/-- **Claim** (O&R, §3.4, pp. 50-51), corrected. For `0 < γ < 1` the game of Figure 50.2 has a
unique symmetric mixed strategy Nash equilibrium, in which each player's mixed strategy is
`(1/3, 1/3, 1/3)`. (The book allows `0 < γ ≤ 1`; see `claim_3_4_i_printed_false`.) -/
theorem claim_3_4_i {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (α : MixedProfile fun _ : Fin 2 => Fin 3) :
    IsMixedNE (essPayoffTable (rpsESSU γ)) α ∧ α 0 = α 1 ↔
      α = prof2 (uniformGuess 3) (uniformGuess 3) := by
  rw [isMixedNE_essPayoffTable_symm_iff]
  constructor
  · rintro ⟨p, rfl, h⟩
    rw [(rpsESS_symNE_iff hγ0 hγ1 p).mp h]
  · rintro rfl
    exact ⟨_, rfl, rpsESS_uniform_symNE γ⟩

/-- At `γ = 1` every pure strategy `e(k)` of Figure 50.2 gives a symmetric mixed strategy Nash
equilibrium `(e(k), e(k))`. -/
theorem claim_3_4_i_gamma_one (k : Fin 3) :
    IsMixedNE (essPayoffTable (rpsESSU 1)) (prof2 (degenerate k) (degenerate k)) := by
  rw [isMixedNE_essPayoffTable_iff, essGame_isNashEquilibrium_diag_iff]
  intro q
  obtain ⟨c0, c1, c2⟩ := rpsESS_payoff_degenerate_right 1 q
  have hs := mixedStrategy_fin_three_sum q
  have n0 := q.2.1 0
  have n1 := q.2.1 1
  have n2 := q.2.1 2
  fin_cases k
  · rw [show ((⟨0, by norm_num⟩ : Fin 3)) = 0 from rfl, c0, (claim_3_4_e _).1]
    simp only [rpsESSU]
    norm_num
    linarith
  · rw [show ((⟨1, by norm_num⟩ : Fin 3)) = 1 from rfl, c1, (claim_3_4_e _).1]
    simp only [rpsESSU]
    norm_num
    linarith
  · rw [show ((⟨2, by norm_num⟩ : Fin 3)) = 2 from rfl, c2, (claim_3_4_e _).1]
    simp only [rpsESSU]
    norm_num
    linarith

/-- **Claim** (O&R, §3.4, pp. 50-51), printed version false. At `γ = 1`, which the book allows,
`(1/3, 1/3, 1/3)` is not the unique symmetric mixed strategy Nash equilibrium: `(e(1), e(1))`
is another. -/
theorem claim_3_4_i_printed_false :
    ¬∀ α : MixedProfile fun _ : Fin 2 => Fin 3,
      IsMixedNE (essPayoffTable (rpsESSU 1)) α ∧ α 0 = α 1 ↔
        α = prof2 (uniformGuess 3) (uniformGuess 3) := by
  intro h
  have := (h (prof2 (degenerate 0) (degenerate 0))).mp ⟨claim_3_4_i_gamma_one 0, rfl⟩
  have h0 := congrArg (fun σ : MixedStrategy (Fin 3) => σ.1 0) (prof2_inj.mp this).1
  simp only [degenerate_apply_self, uniformGuess_three_apply] at h0
  norm_num at h0

/-- **Claim** (O&R, §3.4, p. 51). In the equilibrium `((1/3, 1/3, 1/3), (1/3, 1/3, 1/3))` of
Figure 50.2 each player's payoff is `γ/3`; a mutant using a pure strategy obtains `γ/3` against
a non-mutant but `γ` against another mutant, while a non-mutant obtains `γ/3` against a mutant.
Hence for `γ > 0` the equilibrium strategy is not an ESS. -/
theorem claim_3_4_j {γ : ℝ} (hγ : 0 < γ) :
    essMixedPayoff (rpsESSU γ) (uniformGuess 3) (uniformGuess 3) = γ / 3 ∧
      (∀ k : Fin 3, essMixedPayoff (rpsESSU γ) (degenerate k) (uniformGuess 3) = γ / 3 ∧
        essMixedPayoff (rpsESSU γ) (degenerate k) (degenerate k) = γ ∧
        essMixedPayoff (rpsESSU γ) (uniformGuess 3) (degenerate k) = γ / 3) ∧
      ¬IsESS (essMixedPayoff (rpsESSU γ)) (uniformGuess 3) := by
  have hkk : ∀ k : Fin 3, essMixedPayoff (rpsESSU γ) (degenerate k) (degenerate k) = γ := by
    intro k
    rw [(claim_3_4_e _).1]
    fin_cases k <;> rfl
  refine ⟨rpsESS_payoff_uniform γ _, fun k => ⟨rpsESS_payoff_uniform γ _, hkk k,
    rpsESS_uniform_degenerate γ k⟩, fun h => ?_⟩
  have hne : degenerate (0 : Fin 3) ≠ uniformGuess 3 := fun e => by
    have h0 := congrArg (fun σ : MixedStrategy (Fin 3) => σ.1 0) e
    simp only [degenerate_apply_self, uniformGuess_three_apply] at h0
    norm_num at h0
  have := h.2 (degenerate 0) hne (by rw [rpsESS_payoff_uniform, rpsESS_payoff_uniform])
  rw [hkk, rpsESS_uniform_degenerate] at this
  linarith

/-- A pure strategy `e(a)` of Figure 50.2 is not an ESS when `0 < γ ≤ 1`: some `e(b)` does as
well as `e(a)` against `e(a)` (payoff `1 ≥ γ`) and better against itself. -/
theorem rpsESS_degenerate_not_ess {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (a b : Fin 3)
    (hab : a ≠ b) (hba : rpsESSU γ b a = 1) (haa : rpsESSU γ a a = γ) (hbb : rpsESSU γ b b = γ)
    (hab' : rpsESSU γ a b = -1) : ¬IsESS (essMixedPayoff (rpsESSU γ)) (degenerate a) := by
  intro h
  have e := (claim_3_4_e (rpsESSU γ)).1
  have h1 := h.1 (degenerate b)
  rw [e, e, hba, haa] at h1
  have hγ : γ = 1 := le_antisymm hγ1 h1
  have h2 := h.2 (degenerate b) (fun hb => hab (degenerate_injective hb).symm)
    (by rw [e, e, hba, haa, hγ])
  rw [e, e, hbb, hab'] at h2
  linarith

/-- An auxiliary real-arithmetic step for claim 3.4 (k): no strategy `p` of Figure 50.2 can be
beaten, as the book's ESS condition requires, by every action in its support. -/
theorem rpsESS_noESS_real {γ p0 p1 p2 : ℝ} (hγ : 0 < γ) (h0 : 0 ≤ p0) (h1 : 0 ≤ p1)
    (h2 : 0 ≤ p2) (hs : p0 + p1 + p2 = 1) (C0 : 0 < p0 → γ < γ * p0 - p1 + p2)
    (C1 : 0 < p1 → γ < p0 + γ * p1 - p2) (C2 : 0 < p2 → γ < -p0 + p1 + γ * p2) : False := by
  have key : p0 * (γ * p0 - p1 + p2) + p1 * (p0 + γ * p1 - p2) + p2 * (-p0 + p1 + γ * p2) =
      γ * (p0 ^ 2 + p1 ^ 2 + p2 ^ 2) := by ring
  have hsq : γ * (p0 ^ 2 + p1 ^ 2 + p2 ^ 2) ≤ γ := by
    have : p0 ^ 2 + p1 ^ 2 + p2 ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have k0 : p0 * γ ≤ p0 * (γ * p0 - p1 + p2) := by
    rcases h0.eq_or_lt with e | e
    · rw [← e, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (C0 e).le h0
  have k1 : p1 * γ ≤ p1 * (p0 + γ * p1 - p2) := by
    rcases h1.eq_or_lt with e | e
    · rw [← e, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (C1 e).le h1
  have k2 : p2 * γ ≤ p2 * (-p0 + p1 + γ * p2) := by
    rcases h2.eq_or_lt with e | e
    · rw [← e, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (C2 e).le h2
  have hγs : p0 * γ + p1 * γ + p2 * γ = γ := by linear_combination γ * hs
  rcases h0.eq_or_lt with e0 | e0
  · rcases h1.eq_or_lt with e1 | e1
    · have e2 : 0 < p2 := by linarith
      have := mul_lt_mul_of_pos_left (C2 e2) e2
      linarith
    · have := mul_lt_mul_of_pos_left (C1 e1) e1
      linarith
  · have := mul_lt_mul_of_pos_left (C0 e0) e0
    linarith

/-- **Claim** (O&R, §3.4, p. 51). Not every game that has a Nash equilibrium has an ESS: for
`0 < γ ≤ 1` the game of Figure 50.2 has a (symmetric) mixed strategy Nash equilibrium but no
ESS. -/
theorem claim_3_4_k {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (∃ α, IsMixedNE (essPayoffTable (rpsESSU γ)) α) ∧
      ∀ p, ¬IsESS (essMixedPayoff (rpsESSU γ)) p := by
  refine ⟨⟨prof2 (uniformGuess 3) (uniformGuess 3),
    ((isMixedNE_essPayoffTable_symm_iff _ _).mpr ⟨_, rfl, rpsESS_uniform_symNE γ⟩).1⟩,
    fun p h => ?_⟩
  by_cases hpure : ∃ k, p = degenerate k
  · obtain ⟨k, rfl⟩ := hpure
    fin_cases k
    · exact rpsESS_degenerate_not_ess hγ0 hγ1 0 2 (by decide) rfl rfl rfl rfl h
    · exact rpsESS_degenerate_not_ess hγ0 hγ1 1 0 (by decide) rfl rfl rfl rfl h
    · exact rpsESS_degenerate_not_ess hγ0 hγ1 2 1 (by decide) rfl rfl rfl rfl h
  · simp only [not_exists] at hpure
    have C : ∀ a, 0 < p.1 a → γ < essMixedPayoff (rpsESSU γ) p (degenerate a) := by
      intro a ha
      have := h.2 _ (Ne.symm (hpure a))
        (essMixedPayoff_degenerate_eq_of_mem_support _ h.1 ha)
      rwa [(claim_3_4_e _).1, show rpsESSU γ a a = γ by fin_cases a <;> rfl] at this
    obtain ⟨c0, c1, c2⟩ := rpsESS_payoff_degenerate_right γ p
    exact rpsESS_noESS_real hγ0 (p.2.1 0) (p.2.1 1) (p.2.1 2) (mixedStrategy_fin_three_sum p)
      (fun ha => c0 ▸ C 0 ha) (fun ha => c1 ▸ C 1 ha) (fun ha => c2 ▸ C 2 ha)

/-- The bound `γ ≤ 1` in claim 3.4 (k) is needed: for `γ > 1` the pure strategy `e(1)` of
Figure 50.2 is a strict symmetric equilibrium strategy, hence an ESS. -/
theorem claim_3_4_k_gamma_gt_one {γ : ℝ} (hγ : 1 < γ) :
    IsESS (essMixedPayoff (rpsESSU γ)) (degenerate 0) := by
  refine claim_3_4_g _ _ fun q hq => ?_
  rw [(rpsESS_payoff_degenerate_right γ q).1, (claim_3_4_e _).1]
  change γ * q.1 0 - q.1 1 + q.1 2 < γ
  have hs := mixedStrategy_fin_three_sum q
  have n1 := q.2.1 1
  have n2 := q.2.1 2
  by_contra hle
  have z1 : q.1 1 = 0 := by nlinarith
  have z2 : q.1 2 = 0 := by nlinarith
  apply hq
  refine Subtype.ext (fin_three_funext_iff.mpr ⟨?_, ?_, ?_⟩)
  · simp [pureMixed]
    linarith
  · simp [pureMixed, z1]
  · simp [pureMixed, z2]

/-! ### Exercise 51.1 -/

/-- **Exercise 51.1** (O&R, p. 51), under the weaker hypothesis actually needed: in a symmetric
two-player game with two pure actions `a = 0`, `b = 1`, if `u(a, a) ≠ u(b, a)` and
`u(a, b) ≠ u(b, b)`, some mixed strategy is an ESS. If `u(a, a) > u(b, a)` then `e(a)` is a
strict equilibrium strategy, if `u(b, b) > u(a, b)` then `e(b)` is, and otherwise the mixed
strategy equalizing the payoffs of `a` and `b` is an ESS. -/
theorem exercise_51_1_weak (v : Fin 2 → Fin 2 → ℝ) (h1 : v 0 0 ≠ v 1 0) (h2 : v 0 1 ≠ v 1 1) :
    ∃ p, IsESS (essMixedPayoff v) p := by
  have d00 : (degenerate (0 : Fin 2)).1 0 = 1 := degenerate_apply_self 0
  have d10 : (degenerate (1 : Fin 2)).1 0 = 0 := by simp [pureMixed]
  rcases lt_or_gt_of_ne h1 with hA | hA
  · rcases lt_or_gt_of_ne h2 with hB | hB
    · refine ⟨degenerate 1, claim_3_4_g _ _ fun q hq => ?_⟩
      rw [essFinTwo_payoff, essFinTwo_payoff, d10]
      have hq0 : 0 < q.1 0 := lt_of_le_of_ne (q.2.1 0) fun h0 =>
        hq (mixedStrategy_fin_two_ext (h0.symm.trans d10.symm))
      nlinarith
    · set S := v 0 0 - v 1 0 + (v 1 1 - v 0 1) with hSdef
      have hS : S < 0 := by linarith
      set p0 := (v 1 1 - v 0 1) / S with hp0def
      have hp : p0 * S = v 1 1 - v 0 1 := div_mul_cancel₀ _ hS.ne
      have hp0 : 0 ≤ p0 := div_nonneg_of_nonpos (by linarith) hS.le
      have hp1 : p0 ≤ 1 := (div_le_one_of_neg hS).mpr (by linarith)
      refine ⟨mix2 p0 hp0 hp1, fun q => ?_, fun q hq _ => ?_⟩
      · rw [essFinTwo_payoff, essFinTwo_payoff, mix2_apply_zero]
        have e : q.1 0 * p0 * v 0 0 + q.1 0 * (1 - p0) * v 0 1 + (1 - q.1 0) * p0 * v 1 0 +
            (1 - q.1 0) * (1 - p0) * v 1 1 - (p0 * p0 * v 0 0 + p0 * (1 - p0) * v 0 1 +
              (1 - p0) * p0 * v 1 0 + (1 - p0) * (1 - p0) * v 1 1) =
            (q.1 0 - p0) * (p0 * S - (v 1 1 - v 0 1)) := by
          rw [hSdef]
          ring
        rw [hp, sub_self, mul_zero] at e
        linarith
      · rw [essFinTwo_payoff, essFinTwo_payoff, mix2_apply_zero]
        have hne : q.1 0 - p0 ≠ 0 := fun h0 =>
          hq (mixedStrategy_fin_two_ext (by rw [mix2_apply_zero]; linarith))
        have e : p0 * q.1 0 * v 0 0 + p0 * (1 - q.1 0) * v 0 1 + (1 - p0) * q.1 0 * v 1 0 +
            (1 - p0) * (1 - q.1 0) * v 1 1 - (q.1 0 * q.1 0 * v 0 0 +
              q.1 0 * (1 - q.1 0) * v 0 1 + (1 - q.1 0) * q.1 0 * v 1 0 +
              (1 - q.1 0) * (1 - q.1 0) * v 1 1) = -S * (q.1 0 - p0) ^ 2 := by
          rw [hSdef]
          linear_combination (p0 - q.1 0) * hp
        have : 0 < -S * (q.1 0 - p0) ^ 2 := mul_pos (by linarith) (by positivity)
        linarith
  · refine ⟨degenerate 0, claim_3_4_g _ _ fun q hq => ?_⟩
    rw [essFinTwo_payoff, essFinTwo_payoff, d00]
    have hq0 : q.1 0 < 1 := lt_of_le_of_ne (by linarith [mixedStrategy_fin_two_one q, q.2.1 1])
      fun h0 => hq (mixedStrategy_fin_two_ext (h0.trans d00.symm))
    nlinarith

/-- **Exercise 51.1** (O&R, p. 51). In every two-player symmetric strategic game in which each
player has two pure strategies and the payoffs `u(a, a)`, `u(a, b)`, `u(b, a)`, `u(b, b)` to the
four strategy profiles are different, there is a mixed strategy that is an ESS. -/
theorem exercise_51_1 (v : Fin 2 → Fin 2 → ℝ)
    (h : Injective fun x : Fin 2 × Fin 2 => v x.1 x.2) : ∃ p, IsESS (essMixedPayoff v) p := by
  refine exercise_51_1_weak v (fun e => ?_) (fun e => ?_)
  · exact absurd (congrArg Prod.fst (@h (0, 0) (1, 0) e)) (by decide)
  · exact absurd (congrArg Prod.fst (@h (0, 1) (1, 1) e)) (by decide)

end OR.MixedCorrelatedEvolutionary
