/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORPerfectBayesian.SpenceSE

/-!
# Mixed strategies in two-type, two-message, two-response signaling games

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.3.1 (p. 237) and §12.4
(pp. 244-247): the tools for Example 244.2 (Beer or Quiche) and Exercise 246.2 (pre-trial
negotiation), signaling games (`sigBEGOA`) in which player 1 has two types (`tl`, `tr`), two
messages (`Bool`) and player 2 two responses (`Bool`), with mixed strategies.

* `sigMix x y`: the behavioral profile in which type `t` sends `m` with probability `x t m` and
  player 2 answers `m` by `r` with probability `y m r`.
* `IsSigMixEq p u x y ν`: the reduced conditions — `x`, `y`, `ν` are probability vectors, every
  type's mixture is optimal against `y` (`sigU`), every response mixture is optimal given the
  belief `ν m` (`sigV`), and `ν m` is given by Bayes' rule when `m` is sent with positive
  probability.
* `isSigMixEq_of_isPBE`: in every perfect Bayesian equilibrium (Definition 232.1) of the game the
  reduced strategies `σ₁(t)(∅)`, `σ₂((m))` and beliefs `µ₁((m))` satisfy `IsSigMixEq`;
  conversely (`isPBE_sigMix`) every solution of `IsSigMixEq` is a PBE (`sigMix x y`, `sigBel p ν`).
* `sigMix_isSE`: every solution of `IsSigMixEq` is (through the associated extensive game) a
  sequential equilibrium (Definition 225.1): trembles `(1 − ε)x + εg` where, at a message sent by
  no type, the tremble weights are chosen so that the posterior is exactly `(ν + ε)/(1 + 2ε)`.
* `sig_SE_reduced`: every sequential equilibrium of the associated game comes from a profile `σ`
  whose reduced strategies, with some beliefs, satisfy `IsSigMixEq` (Proposition 234.1).
-/

namespace OR.PerfectBayesian

open OR.PerfectInformation OR.ImperfectInformation OR.SequentialEquilibrium Function Filter
  Topology

/-- The behavioral profile of a two-message, two-response signaling game in which type `t` of
player 1 sends `m` with probability `x t m` and player 2 answers `m` by `r` with probability
`y m r`. -/
def sigMix (x : exTypes 0 → Bool → ℝ) (y : Bool → Bool → ℝ) :
    (j : Fin 2) → exTypes j → List (Bool ⊕ Bool) → Bool ⊕ Bool → ℝ :=
  Fin.cons (fun t _ a => Sum.elim (x t) (fun _ => 0) a)
    (fun _ _ h a => match h with
      | Sum.inl m :: _ => Sum.elim (fun _ => 0) (y m) a
      | _ => 0)

theorem sigMix_zero (x : exTypes 0 → Bool → ℝ) (y : Bool → Bool → ℝ) (t : exTypes 0)
    (h : List (Bool ⊕ Bool)) (a : Bool ⊕ Bool) :
    sigMix x y 0 t h a = Sum.elim (x t) (fun _ => 0) a :=
  rfl

theorem sigMix_one (x : exTypes 0 → Bool → ℝ) (y : Bool → Bool → ℝ) (w : exTypes 1) (m : Bool)
    (h : List (Bool ⊕ Bool)) (a : Bool ⊕ Bool) :
    sigMix x y 1 w (Sum.inl m :: h) a = Sum.elim (fun _ => 0) (y m) a :=
  rfl

theorem sigMix_one_nil (x : exTypes 0 → Bool → ℝ) (y : Bool → Bool → ℝ) (w : exTypes 1)
    (a : Bool ⊕ Bool) : sigMix x y 1 w [] a = 0 :=
  rfl

theorem sigMix_one_inr (x : exTypes 0 → Bool → ℝ) (y : Bool → Bool → ℝ) (w : exTypes 1)
    (r : Bool) (h : List (Bool ⊕ Bool)) (a : Bool ⊕ Bool) :
    sigMix x y 1 w (Sum.inr r :: h) a = 0 :=
  rfl

/-- Type `t`'s expected payoff from the message `m` when player 2 answers `m` by `y m`. -/
def sigU (u : Fin 2 → exTypes 0 → Bool → Bool → ℝ) (y : Bool → Bool → ℝ) (t : exTypes 0)
    (m : Bool) : ℝ :=
  y m true * u 0 t m true + y m false * u 0 t m false

/-- Player 2's expected payoff from the response `r` to `m` given the belief `ν m`. -/
def sigV (u : Fin 2 → exTypes 0 → Bool → Bool → ℝ) (ν : Bool → exTypes 0 → ℝ) (m r : Bool) :
    ℝ :=
  ν m tl * u 1 tl m r + ν m tr * u 1 tr m r

/-- The reduced equilibrium conditions of a two-type, two-message, two-response signaling game
with priors `p` and payoffs `u`: `x t`, `y m`, `ν m` are probability vectors; every type's
mixture is optimal against `y`; every response mixture is optimal given `ν m`; `ν m` follows
Bayes' rule whenever some type sends `m` with positive probability. -/
def IsSigMixEq (p : (i : Fin 2) → exTypes i → ℝ) (u : Fin 2 → exTypes 0 → Bool → Bool → ℝ)
    (x : exTypes 0 → Bool → ℝ) (y : Bool → Bool → ℝ) (ν : Bool → exTypes 0 → ℝ) : Prop :=
  (∀ t m, 0 ≤ x t m) ∧ (∀ t, x t true + x t false = 1) ∧
  (∀ m r, 0 ≤ y m r) ∧ (∀ m, y m true + y m false = 1) ∧
  (∀ m t, 0 ≤ ν m t) ∧ (∀ m, ν m tl + ν m tr = 1) ∧
  (∀ t m', sigU u y t m' ≤ x t true * sigU u y t true + x t false * sigU u y t false) ∧
  (∀ m r', sigV u ν m r' ≤ y m true * sigV u ν m true + y m false * sigV u ν m false) ∧
  ∀ m, (∃ t, 0 < x t m) → ∀ t', ν m t' * (x tl m * p 0 tl + x tr m * p 0 tr) = x t' m * p 0 t'

/-! ### The profile `sigMix` -/

/-- `sigMix x y` is a profile of behavioral strategies when `x t` and `y m` are probability
vectors. -/
theorem sigMix_behav {x : exTypes 0 → Bool → ℝ} {y : Bool → Bool → ℝ} (hx0 : ∀ t m, 0 ≤ x t m)
    (hx1 : ∀ t, x t true + x t false = 1) (hy0 : ∀ m r, 0 ≤ y m r)
    (hy1 : ∀ m, y m true + y m false = 1) :
    ∀ j t, IsBehavStrategy (sigForm Bool Bool).toSimultaneous j (sigMix x y j t) := by
  intro j t h hn hj
  rw [mem_players_toSimultaneous] at hj
  rcases sigForm_isNonterminal_iff.mp hn with rfl | ⟨m, rfl⟩
  · rw [sigForm_player_nil] at hj
    subst hj
    refine ⟨fun a => ?_, fun a ha => ?_, ?_⟩
    · rcases a with m | r
      · exact hx0 t m
      · exact le_rfl
    · rcases a with m | r
      · exact absurd ((mem_actionSetOf_toSimultaneous _).mpr
          (sigForm_append_mem.mpr (Or.inl ⟨rfl, m, rfl⟩))) ha
      · rfl
    · rw [Fintype.sum_sum_type]
      simp only [sigMix_zero, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, add_zero,
        Fintype.sum_bool]
      exact hx1 t
  · rw [sigForm_player_cons] at hj
    subst hj
    refine ⟨fun a => ?_, fun a ha => ?_, ?_⟩
    · rcases a with m' | r
      · exact le_rfl
      · exact hy0 m r
    · rcases a with m' | r
      · rfl
      · exact absurd ((mem_actionSetOf_toSimultaneous _).mpr
          (sigForm_append_mem.mpr (Or.inr ⟨m, r, rfl, rfl⟩))) ha
    · rw [Fintype.sum_sum_type]
      simp only [sigMix_one, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, zero_add,
        Fintype.sum_bool]
      exact hy1 m

/-- A mixture of two values below `W` is below `W`. -/
theorem mix_le {a b c d W : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hc : c ≤ W)
    (hd : d ≤ W) : a * c + b * d ≤ W := by
  have h1 := mul_le_mul_of_nonneg_left hc ha
  have h2 := mul_le_mul_of_nonneg_left hd hb
  have h3 : a * W + b * W = W := by rw [← add_mul, hab, one_mul]
  linarith

/-! ### Expected payoffs -/

variable (p : (i : Fin 2) → exTypes i → ℝ) (hp : ∀ i t, 0 < p i t) (hp1 : ∀ i, ∑ t, p i t = 1)
  (u : Fin 2 → exTypes 0 → Bool → Bool → ℝ)

/-- Player 1's expected payoff at `∅` in a two-message, two-response signaling game. -/
theorem bsig_sender (σ : (j : Fin 2) → exTypes j → List (Bool ⊕ Bool) → Bool ⊕ Bool → ℝ)
    (μ : (j : Fin 2) → List (Bool ⊕ Bool) → exTypes j → ℝ)
    (s : List (Bool ⊕ Bool) → Bool ⊕ Bool → ℝ)
    (t : exTypes 0) :
    typePayoff (sigBEGOA Bool Bool p hp hp1 u) sigForm_finite σ μ 0 s t [] =
      μ 1 [] wu * (s [] (Sum.inl true) * (σ 1 wu [Sum.inl true] (Sum.inr true) * u 0 t true true +
          σ 1 wu [Sum.inl true] (Sum.inr false) * u 0 t true false) +
        s [] (Sum.inl false) * (σ 1 wu [Sum.inl false] (Sum.inr true) * u 0 t false true +
          σ 1 wu [Sum.inl false] (Sum.inr false) * u 0 t false false)) := by
  rw [sig_typePayoff_sender, sum_ex1]
  simp only [Fintype.sum_bool]

/-- Player 2's expected payoff after `(m)` in a two-type, two-response signaling game. -/
theorem bsig_receiver (σ : (j : Fin 2) → exTypes j → List (Bool ⊕ Bool) → Bool ⊕ Bool → ℝ)
    (μ : (j : Fin 2) → List (Bool ⊕ Bool) → exTypes j → ℝ)
    (s : List (Bool ⊕ Bool) → Bool ⊕ Bool → ℝ)
    (m : Bool) :
    typePayoff (sigBEGOA Bool Bool p hp hp1 u) sigForm_finite σ μ 1 s wu [Sum.inl m] =
      μ 0 [Sum.inl m] tl * (s [Sum.inl m] (Sum.inr true) * u 1 tl m true +
          s [Sum.inl m] (Sum.inr false) * u 1 tl m false) +
        μ 0 [Sum.inl m] tr * (s [Sum.inl m] (Sum.inr true) * u 1 tr m true +
          s [Sum.inl m] (Sum.inr false) * u 1 tr m false) := by
  rw [sig_typePayoff_receiver, sum_ex0]
  simp only [Fintype.sum_bool]

include hp1 in
theorem bsig_prior_one : p 1 wu = 1 := by
  have := hp1 1
  rwa [sum_ex1] at this

/-! ### Perfect Bayesian equilibria and the reduced conditions -/

/-- **Mixed PBE of a two-type signaling game, necessity.** In every perfect Bayesian
equilibrium (Definition 232.1) the reduced strategies `x t m = σ₁(t)(∅)(m)`,
`y m r = σ₂((m))(r)` and beliefs `ν m = µ₁((m))` satisfy `IsSigMixEq`. -/
theorem isSigMixEq_of_isPBE
    {σ : (j : Fin 2) → exTypes j → List (Bool ⊕ Bool) → Bool ⊕ Bool → ℝ}
    {μ : (j : Fin 2) → List (Bool ⊕ Bool) → exTypes j → ℝ}
    (hP : IsPBE (sigBEGOA Bool Bool p hp hp1 u) sigForm_finite σ μ) :
    IsSigMixEq p u (fun t m => σ 0 t [] (Sum.inl m)) (fun m r => σ 1 wu [Sum.inl m] (Sum.inr r))
      (fun m t => μ 0 [Sum.inl m] t) := by
  have hn0 : (sigForm Bool Bool).IsNonterminal [] := sigForm_isNonterminal_iff.mpr (Or.inl rfl)
  have hnm : ∀ m : Bool, (sigForm Bool Bool).IsNonterminal [Sum.inl m] := fun m =>
    sigForm_isNonterminal_iff.mpr (Or.inr ⟨m, rfl⟩)
  have hμ1 : μ 1 [] wu = 1 := by
    rw [hP.correctInitial 1]
    exact bsig_prior_one p hp1
  have hμ0 : μ 0 [] = p 0 := hP.correctInitial 0
  refine ⟨fun t m => (hP.behav 0 t [] hn0 rfl).1 _, fun t => ?_, fun m r =>
    (hP.behav 1 wu [Sum.inl m] (hnm m) rfl).1 _, fun m => ?_, fun m t =>
    (hP.beliefs 0 [Sum.inl m] (hnm m)).1 t, fun m => ?_, fun t m' => ?_, fun m r' => ?_,
    fun m ⟨t, ht⟩ t' => ?_⟩
  · have := sig_sum_inl (hP.behav 0 t)
    rwa [Fintype.sum_bool] at this
  · have := sig_sum_inr (hP.behav 1 wu) m
    rwa [Fintype.sum_bool] at this
  · have := (hP.beliefs 0 [Sum.inl m] (hnm m)).2
    rwa [sum_ex0] at this
  · have hs := sigPure_behav (fun _ => m') (fun _ => true) 0 t
    have := hP.seqRational [] hn0 0 rfl t _ hs
    rw [bsig_sender, bsig_sender, hμ1, one_mul, one_mul] at this
    unfold sigU
    cases m' <;> simpa [sigPure_zero] using this
  · have hs := sigPure_behav (fun _ => m) (fun _ => r') 1 wu
    have := hP.seqRational [Sum.inl m] (hnm m) 1 rfl wu _ hs
    rw [bsig_receiver, bsig_receiver] at this
    unfold sigV
    cases r' <;> simp only [sigPure_one, Sum.inr.injEq, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, one_mul, zero_mul, add_zero, zero_add] at this <;> linarith
  · have hm : [] ++ [Sum.inl m] ∈ (sigForm Bool Bool).H :=
      sigForm_append_mem.mpr (Or.inl ⟨rfl, m, rfl⟩)
    have hbu := hP.bayes [] (Sum.inl m) hm 0 rfl
      ⟨t, by rw [hμ0]; exact hp 0 t, ht⟩ t'
    simp only [List.nil_append, hμ0] at hbu
    change μ 0 [Sum.inl m] t' = σ 0 t' [] (Sum.inl m) * p 0 t' /
      ∑ t, σ 0 t [] (Sum.inl m) * p 0 t at hbu
    rw [sum_ex0] at hbu
    have hpos : 0 < σ 0 tl [] (Sum.inl m) * p 0 tl + σ 0 tr [] (Sum.inl m) * p 0 tr := by
      have a0 := (hP.behav 0 tl [] hn0 rfl).1 (Sum.inl m)
      have a1 := (hP.behav 0 tr [] hn0 rfl).1 (Sum.inl m)
      have p0 := hp 0 tl
      have p1 := hp 0 tr
      rcases ex0_cases t with rfl | rfl
      · nlinarith [mul_pos ht p0, mul_nonneg a1 p1.le]
      · nlinarith [mul_pos ht p1, mul_nonneg a0 p0.le]
    dsimp only
    rw [hbu, div_mul_cancel₀ _ hpos.ne']

/-- **Mixed PBE of a two-type signaling game, sufficiency.** Every solution of `IsSigMixEq` is a
perfect Bayesian equilibrium (Definition 232.1): the profile `sigMix x y` with the beliefs
`ν m` after `m` (`sigBel`). -/
theorem isPBE_sigMix {x : exTypes 0 → Bool → ℝ} {y : Bool → Bool → ℝ}
    {ν : Bool → exTypes 0 → ℝ} (h : IsSigMixEq p u x y ν) :
    IsPBE (sigBEGOA Bool Bool p hp hp1 u) sigForm_finite (sigMix x y) (sigBel p ν) := by
  obtain ⟨hx0, hx1, hy0, hy1, hν0, hν1, hS, hR, hB⟩ := h
  have hpw := bsig_prior_one p hp1
  refine ⟨sigMix_behav hx0 hx1 hy0 hy1, fun i h hh => ?_, fun h hh i hi' t s hs => ?_,
    fun i => ?_, fun h a ha => ?_, fun h a ha i hi' hex t' => ?_⟩
  · -- beliefs
    rcases sigForm_isNonterminal_iff.mp hh with rfl | ⟨m, rfl⟩ <;>
      rcases fin_two_cases i with rfl | rfl
    · exact ⟨fun t => (hp 0 t).le, hp1 0⟩
    · exact ⟨fun t => (hp 1 t).le, hp1 1⟩
    · refine ⟨fun t => hν0 m t, ?_⟩
      rw [sum_ex0]
      exact hν1 m
    · exact ⟨fun t => (hp 1 t).le, hp1 1⟩
  · -- sequential rationality
    rw [mem_players_toSimultaneous] at hi'
    rcases sigForm_isNonterminal_iff.mp hh with rfl | ⟨m, rfl⟩
    · rw [sigForm_player_nil] at hi'
      subst hi'
      rw [bsig_sender, bsig_sender]
      simp only [sigBel_one, hpw, one_mul, sigMix_zero, sigMix_one, Sum.elim_inl, Sum.elim_inr]
      have hs1 := sig_sum_inl hs
      rw [Fintype.sum_bool] at hs1
      have hs0 := (hs [] hh rfl).1
      have e1 := hS t true
      have e2 := hS t false
      unfold sigU at e1 e2
      exact mix_le (hs0 _) (hs0 _) hs1 e1 e2
    · rw [sigForm_player_cons] at hi'
      subst hi'
      rw [ex1_eq t, bsig_receiver, bsig_receiver]
      simp only [sigBel_zero_msg, sigMix_one, Sum.elim_inr]
      have hs1 := sig_sum_inr hs m
      rw [Fintype.sum_bool] at hs1
      have hs0 := (hs [Sum.inl m] hh rfl).1
      have e1 := hR m true
      have e2 := hR m false
      unfold sigV at e1 e2
      have := mix_le (hs0 _) (hs0 _) hs1 e1 e2
      linarith
  · -- correct initial beliefs
    funext t
    rcases fin_two_cases i with rfl | rfl
    · rfl
    · rfl
  · -- action-determined beliefs
    rcases sigForm_append_mem.mp ha with ⟨rfl, m, rfl⟩ | ⟨m, r, rfl, rfl⟩
    · refine ⟨fun i hi => ?_, fun i _ a' _ e => by rw [sig_comp e]⟩
      rw [mem_players_toSimultaneous, sigForm_player_nil] at hi
      rcases fin_two_cases i with rfl | rfl
      · exact absurd rfl hi
      · rfl
    · refine ⟨fun i hi => ?_, fun i _ a' _ e => by rw [sig_comp e]⟩
      rw [mem_players_toSimultaneous, sigForm_player_cons] at hi
      rcases fin_two_cases i with rfl | rfl
      · rfl
      · exact absurd rfl hi
  · -- Bayesian updating
    rw [mem_players_toSimultaneous] at hi'
    rcases sigForm_append_mem.mp ha with ⟨rfl, m, rfl⟩ | ⟨m, r, rfl, rfl⟩
    · rw [sigForm_player_nil] at hi'
      subst hi'
      obtain ⟨θ', -, hσ⟩ := hex
      change 0 < x θ' m at hσ
      have hb := hB m ⟨θ', hσ⟩ t'
      have hpos : 0 < x tl m * p 0 tl + x tr m * p 0 tr := by
        have a0 := hx0 tl m
        have a1 := hx0 tr m
        rcases ex0_cases θ' with rfl | rfl
        · nlinarith [mul_pos hσ (hp 0 tl), mul_nonneg a1 (hp 0 tr).le]
        · nlinarith [mul_pos hσ (hp 0 tr), mul_nonneg a0 (hp 0 tl).le]
      change ν m t' = x t' m * p 0 t' / ∑ t, x t m * p 0 t
      rw [sum_ex0, eq_div_iff hpos.ne', hb]
    · rw [sigForm_player_cons] at hi'
      subst hi'
      obtain ⟨θ', -, hσ⟩ := hex
      change 0 < y m r at hσ
      change p 1 t' = y m r * p 1 t' / ∑ t, y m r * p 1 t
      rw [sum_ex1, ex1_eq t', hpw, mul_one, div_self hσ.ne']

/-! ### Sequential equilibrium -/

/-- The tremble weight of type `t` on a message `m` sent by no type:
`(1 − p(t))(ν(m)(t) + e)/4` (`1 − p(t)` is the prior of the other type). -/
noncomputable def offW (p : (i : Fin 2) → exTypes i → ℝ) (ν : Bool → exTypes 0 → ℝ) (e : ℝ)
    (t : exTypes 0) (m : Bool) : ℝ :=
  (1 - p 0 t) * (ν m t + e) / 4

/-- The tremble distribution of type `t`: the weight `offW` on a message sent by no type, the
rest on the other message; `1/2` each when both messages are sent. -/
noncomputable def trG (p : (i : Fin 2) → exTypes i → ℝ) (x : exTypes 0 → Bool → ℝ)
    (ν : Bool → exTypes 0 → ℝ) (e : ℝ) (t : exTypes 0) (m : Bool) : ℝ :=
  if x tl m = 0 ∧ x tr m = 0 then offW p ν e t m
  else if x tl (!m) = 0 ∧ x tr (!m) = 0 then 1 - offW p ν e t (!m) else 1 / 2

/-- The trembled sender strategy `(1 − e)x + e·g`. -/
noncomputable def trX (p : (i : Fin 2) → exTypes i → ℝ) (x : exTypes 0 → Bool → ℝ)
    (ν : Bool → exTypes 0 → ℝ) (e : ℝ) (t : exTypes 0) (m : Bool) : ℝ :=
  (1 - e) * x t m + e * trG p x ν e t m

/-- The trembled response strategy `(1 − e)y + e/2`. -/
noncomputable def trY (y : Bool → Bool → ℝ) (e : ℝ) (m r : Bool) : ℝ :=
  (1 - e) * y m r + e / 2

variable {p}

include hp hp1 in
theorem offW_bounds {ν : Bool → exTypes 0 → ℝ} (hν0 : ∀ m t, 0 ≤ ν m t)
    (hν1 : ∀ m, ν m tl + ν m tr = 1) {e : ℝ} (he0 : 0 < e) (he1 : e ≤ 1 / 2) (t : exTypes 0)
    (m : Bool) : 0 < offW p ν e t m ∧ offW p ν e t m < 1 := by
  have hs : p 0 tl + p 0 tr = 1 := by
    have := hp1 0
    rwa [sum_ex0] at this
  have h1 := hp 0 tl
  have h2 := hp 0 tr
  have hq : 0 < 1 - p 0 t ∧ 1 - p 0 t ≤ 1 := by
    rcases ex0_cases t with rfl | rfl <;> constructor <;> linarith
  have hνt : ν m t ≤ 1 := by
    have a := hν0 m tl
    have b := hν0 m tr
    rcases ex0_cases t with rfl | rfl <;> linarith [hν1 m]
  unfold offW
  constructor
  · exact div_pos (mul_pos hq.1 (by linarith [hν0 m t])) (by norm_num)
  · rw [div_lt_one (by norm_num)]
    nlinarith [hν0 m t]

include hp hp1 in
theorem trG_bounds {x : exTypes 0 → Bool → ℝ} {ν : Bool → exTypes 0 → ℝ}
    (hν0 : ∀ m t, 0 ≤ ν m t) (hν1 : ∀ m, ν m tl + ν m tr = 1) {e : ℝ} (he0 : 0 < e)
    (he1 : e ≤ 1 / 2) (t : exTypes 0) (m : Bool) : 0 < trG p x ν e t m := by
  unfold trG
  have h1 := offW_bounds hp hp1 hν0 hν1 he0 he1 t m
  have h2 := offW_bounds hp hp1 hν0 hν1 he0 he1 t (!m)
  split_ifs
  · exact h1.1
  · linarith [h2.2]
  · norm_num

theorem trG_sum {x : exTypes 0 → Bool → ℝ} (hx1 : ∀ t, x t true + x t false = 1)
    (ν : Bool → exTypes 0 → ℝ) (e : ℝ) (t : exTypes 0) :
    trG p x ν e t true + trG p x ν e t false = 1 := by
  have a := hx1 tl
  have b := hx1 tr
  unfold trG
  by_cases hT : x tl true = 0 ∧ x tr true = 0
  · have hF : ¬ (x tl false = 0 ∧ x tr false = 0) := fun hF => by linarith [hT.1, hF.1]
    simp only [hT, and_self, ↓reduceIte, hF, Bool.not_false]
    ring
  · by_cases hF : x tl false = 0 ∧ x tr false = 0
    · simp only [hT, ↓reduceIte, Bool.not_true, hF, and_self]
      ring
    · simp only [hT, ↓reduceIte, Bool.not_true, hF, Bool.not_false]
      norm_num

theorem continuous_trX (x : exTypes 0 → Bool → ℝ) (ν : Bool → exTypes 0 → ℝ) (t : exTypes 0)
    (m : Bool) : Continuous fun e => trX p x ν e t m := by
  unfold trX trG offW
  split_ifs <;> fun_prop

/-- The trembles: `σⁿ = sigMix (trX εₙ) (trY εₙ)` with `εₙ = barEps n`. -/
noncomputable def sigTr (p : (i : Fin 2) → exTypes i → ℝ) (x : exTypes 0 → Bool → ℝ)
    (y : Bool → Bool → ℝ) (ν : Bool → exTypes 0 → ℝ) (n : ℕ) :
    (j : Fin 2) → exTypes j → List (Bool ⊕ Bool) → Bool ⊕ Bool → ℝ :=
  sigMix (trX p x ν (barEps n)) (trY y (barEps n))

/-- The posterior about player 1 after `(m)` in a two-type signaling game. -/
theorem bsig_post (σ' : (j : Fin 2) → exTypes j → List (Bool ⊕ Bool) → Bool ⊕ Bool → ℝ)
    (m : Bool) (t : exTypes 0) :
    typePosterior (sigBEGOA Bool Bool p hp hp1 u) σ' 0 [Sum.inl m] t =
      p 0 t * σ' 0 t [] (Sum.inl m) /
        (p 0 tl * σ' 0 tl [] (Sum.inl m) + p 0 tr * σ' 0 tr [] (Sum.inl m)) := by
  have hmem : [Sum.inl m] ∈ (sigForm Bool Bool).H := Or.inr (Or.inl ⟨m, rfl⟩)
  rw [typePosterior_of_mem _ _ hmem, sum_ex0]
  simp only [typeWeight, grid_like]
  rfl

/-- **Mixed equilibria are sequential equilibria.** Every solution of `IsSigMixEq` gives a
sequential equilibrium (Definition 225.1) of the extensive game associated with the signaling
game: the assessment of `sigMix x y` with the beliefs `sigBel p ν`. -/
theorem sigMix_isSE {x : exTypes 0 → Bool → ℝ} {y : Bool → Bool → ℝ}
    {ν : Bool → exTypes 0 → ℝ} (h : IsSigMixEq p u x y ν) :
    IsSeqEquilibrium (assocForm (sigBEGOA Bool Bool p hp hp1 u))
      (assoc_finite (sigBEGOA Bool Bool p hp hp1 u) sigForm_finite)
      (assoc_h0 (sigBEGOA Bool Bool p hp hp1 u)) (assocPayoff (sigBEGOA Bool Bool p hp hp1 u))
      (assocProfile (sigBEGOA Bool Bool p hp hp1 u) (sigMix x y))
      (prodBelief (sigBEGOA Bool Bool p hp hp1 u) (sigBel p ν)) := by
  have hP := isPBE_sigMix p hp hp1 u h
  obtain ⟨hx0, hx1, hy0, hy1, hν0, hν1, -, -, hB⟩ := h
  have hs : p 0 tl + p 0 tr = 1 := by
    have := hp1 0
    rwa [sum_ex0] at this
  -- the trembles are behavioral and completely mixed
  have hXpos : ∀ n t m, 0 < trX p x ν (barEps n) t m := fun n t m => by
    have he := barEps_pos n
    have he1 := barEps_le n
    unfold trX
    have := trG_bounds hp hp1 (x := x) hν0 hν1 he he1 t m
    nlinarith [hx0 t m]
  have hYpos : ∀ n m r, 0 < trY y (barEps n) m r := fun n m r => by
    have he := barEps_pos n
    have he1 := barEps_le n
    unfold trY
    nlinarith [hy0 m r]
  have hXsum : ∀ n t, trX p x ν (barEps n) t true + trX p x ν (barEps n) t false = 1 :=
    fun n t => by
      unfold trX
      linear_combination (1 - barEps n) * hx1 t + barEps n * trG_sum hx1 ν (barEps n) t
  have hYsum : ∀ n m, trY y (barEps n) m true + trY y (barEps n) m false = 1 := fun n m => by
    unfold trY
    linear_combination (1 - barEps n) * hy1 m
  have hb : ∀ n j t, IsBehavStrategy (sigForm Bool Bool).toSimultaneous j (sigTr p x y ν n j t) :=
    fun n => sigMix_behav (fun t m => (hXpos n t m).le) (hXsum n) (fun m r => (hYpos n m r).le)
      (hYsum n)
  have hpos : ∀ n j (t : exTypes j) h a, (sigForm Bool Bool).IsNonterminal h →
      (sigForm Bool Bool).player h = j → h ++ [a] ∈ (sigForm Bool Bool).H →
        0 < sigTr p x y ν n j t h a := by
    intro n j t h a _ hpl ha
    rcases sigForm_append_mem.mp ha with ⟨rfl, m, rfl⟩ | ⟨m, r, rfl, rfl⟩
    · rw [sigForm_player_nil] at hpl
      subst hpl
      exact hXpos n t m
    · rw [sigForm_player_cons] at hpl
      subst hpl
      exact hYpos n m r
  -- convergence of the trembles
  have hXc : ∀ t m, Tendsto (fun n => trX p x ν (barEps n) t m) atTop (𝓝 (x t m)) := by
    intro t m
    have := ((continuous_trX (p := p) x ν t m).tendsto 0).comp barEps_tendsto
    simp only [trX, sub_zero, one_mul, zero_mul, add_zero] at this
    exact this
  have hYc : ∀ m r, Tendsto (fun n => trY y (barEps n) m r) atTop (𝓝 (y m r)) := by
    intro m r
    have := ((show Continuous fun e : ℝ => (1 - e) * y m r + e / 2 by fun_prop).tendsto
      0).comp barEps_tendsto
    simp only [sub_zero, one_mul, zero_div, add_zero] at this
    exact this
  have hconv : ∀ j t h a, Tendsto (fun n => sigTr p x y ν n j t h a) atTop
      (𝓝 (sigMix x y j t h a)) := by
    intro j t h a
    rcases fin_two_cases j with rfl | rfl
    · rcases a with m | r
      · exact hXc t m
      · exact tendsto_const_nhds
    · rcases h with _ | ⟨b, h⟩
      · exact tendsto_const_nhds
      · rcases b with m | r
        · rcases a with m' | r'
          · exact tendsto_const_nhds
          · exact hYc m r'
        · exact tendsto_const_nhds
  -- convergence of the posteriors
  have hpost : ∀ (j : Fin 2) (h : List (Bool ⊕ Bool)) (t : exTypes j),
      (sigForm Bool Bool).IsNonterminal h →
      Tendsto (fun n => typePosterior (sigBEGOA Bool Bool p hp hp1 u) (sigTr p x y ν n) j h t)
        atTop (𝓝 (sigBel p ν j h t)) := by
    intro j h t hn
    rcases fin_two_cases j with rfl | rfl
    · rcases sigForm_isNonterminal_iff.mp hn with rfl | ⟨m, rfl⟩
      · simp only [typePosterior_nil, sigBel_zero_nil]
        exact tendsto_const_nhds
      · rw [sigBel_zero_msg]
        simp only [bsig_post, sigTr, sigMix_zero, Sum.elim_inl]
        by_cases hon : ∃ t', 0 < x t' m
        · have hden : 0 < p 0 tl * x tl m + p 0 tr * x tr m := by
            obtain ⟨t', ht'⟩ := hon
            have a0 := hx0 tl m
            have a1 := hx0 tr m
            rcases ex0_cases t' with rfl | rfl
            · nlinarith [mul_pos (hp 0 tl) ht', mul_nonneg (hp 0 tr).le a1]
            · nlinarith [mul_pos (hp 0 tr) ht', mul_nonneg (hp 0 tl).le a0]
          have hlim := (tendsto_const_nhds (x := p 0 t)).mul (hXc t m) |>.div
            (((tendsto_const_nhds (x := p 0 tl)).mul (hXc tl m)).add
              ((tendsto_const_nhds (x := p 0 tr)).mul (hXc tr m))) hden.ne'
          have hv : p 0 t * x t m / (p 0 tl * x tl m + p 0 tr * x tr m) = ν m t := by
            rw [div_eq_iff hden.ne']
            linear_combination -(hB m hon t)
          rw [hv] at hlim
          exact hlim
        · push Not at hon
          have hz : x tl m = 0 ∧ x tr m = 0 :=
            ⟨le_antisymm (hon tl) (hx0 tl m), le_antisymm (hon tr) (hx0 tr m)⟩
          have hg : ∀ n t', trX p x ν (barEps n) t' m =
              barEps n * ((1 - p 0 t') * (ν m t' + barEps n) / 4) := by
            intro n t'
            have hx := hx0 t' m
            have hxz : x t' m = 0 := by
              rcases ex0_cases t' with rfl | rfl
              · exact hz.1
              · exact hz.2
            simp only [trX, trG, hz.1, hz.2, and_self, ↓reduceIte, offW, hxz, mul_zero,
              zero_add]
          have hlim : Tendsto (fun n => (ν m t + barEps n) / (1 + 2 * barEps n)) atTop
              (𝓝 (ν m t)) := by
            have := ((tendsto_const_nhds (x := ν m t)).add barEps_tendsto).div
              ((tendsto_const_nhds (x := (1 : ℝ))).add
                ((tendsto_const_nhds (x := (2 : ℝ))).mul barEps_tendsto)) (by norm_num)
            simp only [add_zero, mul_zero, div_one] at this
            exact this
          refine hlim.congr fun n => ?_
          simp only [hg]
          have he := barEps_pos n
          have hq : ∀ t', 0 < 1 - p 0 t' := fun t' => by
            rcases ex0_cases t' with rfl | rfl
            · linarith [hp 0 tr]
            · linarith [hp 0 tl]
          have key : ∀ t', 0 < p 0 t' * (barEps n * ((1 - p 0 t') * (ν m t' + barEps n) / 4)) :=
            fun t' => mul_pos (hp 0 t') (mul_pos he (div_pos (mul_pos (hq t')
              (by linarith [hν0 m t'])) (by norm_num)))
          have hν := hν1 m
          rw [div_eq_div_iff (by linarith : (1 : ℝ) + 2 * barEps n ≠ 0)
            (by linarith [key tl, key tr])]
          rcases ex0_cases t with rfl | rfl <;>
            rw [show p 0 tr = 1 - p 0 tl by linarith, show ν m tr = 1 - ν m tl by linarith] <;>
            ring
    · have hh : h ∈ (sigForm Bool Bool).H := hn.1
      have hone : ∀ n, typePosterior (sigBEGOA Bool Bool p hp hp1 u) (sigTr p x y ν n) 1 h t =
          1 := by
        intro n
        have hL : ∀ t', 0 < typeLikelihood (sigForm Bool Bool).toSimultaneous
            (sigTr p x y ν n) 1 t' h :=
          fun t' => typeLikelihood_pos _ 1 t'
            (fun h' a hn' hpl ha => hpos n 1 t' h' a hn' hpl ha) h hh
        have hs1 := sum_typePosterior (sigBEGOA Bool Bool p hp hp1 u) _ hh
          (sum_typeWeight_pos (sigBEGOA Bool Bool p hp hp1 u) _ hL)
        rw [sum_ex1, ← ex1_eq t] at hs1
        exact hs1
      simp only [hone, sigBel_one]
      rw [ex1_eq t, bsig_prior_one p hp1]
      exact tendsto_const_nhds
  exact isSeqEquilibrium_of_isPBE (sigBEGOA Bool Bool p hp hp1 u) sigForm_finite hP
    (sigTr p x y ν) hb hpos hconv hpost

/-- **Sequential equilibria give the reduced conditions** (through Proposition 234.1). Every
sequential equilibrium `(β, µ)` of the extensive game associated with the signaling game comes
from a type-indexed profile `σ` (`βᵢ = σᵢ` on the information sets) whose reduced strategies,
with some beliefs `ν`, satisfy `IsSigMixEq`. -/
theorem sig_SE_reduced
    {β : (j : Fin 2) → (assocForm (sigBEGOA Bool Bool p hp hp1 u)).InfoSet j →
      AssocAct exTypes (Bool ⊕ Bool) → ℝ}
    {μ : (j : Fin 2) → (assocForm (sigBEGOA Bool Bool p hp hp1 u)).InfoSet j →
      List (AssocAct exTypes (Bool ⊕ Bool)) → ℝ}
    (hSE : IsSeqEquilibrium (assocForm (sigBEGOA Bool Bool p hp hp1 u))
      (assoc_finite (sigBEGOA Bool Bool p hp hp1 u) sigForm_finite)
      (assoc_h0 (sigBEGOA Bool Bool p hp hp1 u))
      (assocPayoff (sigBEGOA Bool Bool p hp hp1 u)) β μ) :
    ∃ σ : (j : Fin 2) → exTypes j → List (Bool ⊕ Bool) → Bool ⊕ Bool → ℝ,
      (∀ i, assocBehav (sigBEGOA Bool Bool p hp hp1 u) σ i = β i) ∧
      ∃ ν, IsSigMixEq p u (fun t m => σ 0 t [] (Sum.inl m))
        (fun m r => σ 1 wu [Sum.inl m] (Sum.inr r)) ν := by
  obtain ⟨σ, hσ, μ', -, -, hP⟩ := proposition_234_1 _ _ hSE
  exact ⟨σ, hσ, _, isSigMixEq_of_isPBE p hp hp1 u hP⟩

/-- The pure profile `sigPure aS sS` is `sigMix` of the corresponding point masses. -/
theorem sigMix_pure (aS : exTypes 0 → Bool) (sS : Bool → Bool) :
    sigMix (fun t m => if m = aS t then 1 else 0) (fun m r => if r = sS m then 1 else 0) =
      sigPure aS sS := by
  funext j t h a
  rcases fin_two_cases j with rfl | rfl
  · rcases a with m | r
    · simp only [sigMix_zero, sigPure_zero, Sum.elim_inl, Sum.inl.injEq]
    · simp only [sigMix_zero, sigPure_zero, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
  · rcases h with _ | ⟨b, h⟩
    · rfl
    · rcases b with m | r
      · rcases a with m' | r'
        · simp only [sigMix_one, sigPure_one, Sum.elim_inl, reduceCtorEq, ↓reduceIte]
        · simp only [sigMix_one, sigPure_one, Sum.elim_inr, Sum.inr.injEq]
      · rfl

end OR.PerfectBayesian
