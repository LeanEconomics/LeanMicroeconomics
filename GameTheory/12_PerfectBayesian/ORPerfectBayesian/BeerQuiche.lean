/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORPerfectBayesian.SigMixed

/-!
# Example 244.2: Beer or Quiche

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.4, pp. 244-246 (Example
244.2, Figure 245.1, and the discussion after it).

The game (`bqGame`, a signaling game `sigBEGOA`): player 1 is strong (`tl`, probability `0.9`)
or weak (`tr`, `0.1`), has breakfast `B = true` or `Q = false`; player 2 fights (`F = true`) or
not (`N = false`). Player 1 gets `2` if player 2 does not fight plus `1` for her preferred
breakfast (`B` if strong, `Q` if weak); player 2 gets `1` for fighting the weak or not fighting
the strong type (`bqU`).

* `bq_scalar`, `bq_iff`: **all equilibria.** With mixed strategies allowed, the reduced
  conditions `IsSigMixEq` hold iff the strategies and beliefs are of one of the two types of the
  book: type (a), `BQPoolB` (both types choose `B`, player 2 does not fight after `B` and believes
  `µ(weak | Q) ≥ 1/2` after `Q`, fighting after `Q` with probability `≥ 1/2`, for sure if
  `µ(weak | Q) > 1/2`), or type (b), `BQPoolQ` (symmetric). There are no separating or hybrid
  equilibria.
* `example_244_2_pbe`, `example_244_2_se`: every perfect Bayesian equilibrium (Definition 232.1)
  and every sequential equilibrium (Definition 225.1, through Proposition 234.1) is of type (a)
  or (b), and every profile of type (a) or (b) is a sequential equilibrium (and a PBE).
* `example_244_2_printed_false`: "player 2 fights if he observes `Q`" is not true of every
  equilibrium of the first type: at the belief `µ(weak | Q) = 1/2` player 2 may fight with any
  probability in `[1/2, 1]` (an explicit sequential equilibrium with probability `1/2`).
* `example_244_2_payoffs`: the equilibrium payoffs (type (a): strong `3`, weak `2`; type (b):
  strong `2`, weak `3`).
* `claim_12_4_d`: the argument against type (b), through MWG's intuitive criterion
  (`MWG.AdverseSelection.SignalingGame.ViolatesIC`, (13.AA.4)) on the bridge `toMWG13`: the pure
  equilibrium of type (b) is a PBE of MWG's signaling game and violates the intuitive criterion
  (`B` is equilibrium dominated for the weak type, not for the strong one, and against the belief
  "strong" the strong type gains by deviating); the pure equilibrium of type (a) with
  `µ(weak | Q) = 1` has reasonable beliefs and passes it.
* `claim_12_4_e`: the formal kernel of "the argument here is weaker than in Example 244.1": no
  message is strictly dominated for any type (`DominatedFor`, (13.AA.1)), unlike `M` in Example
  244.1 (`example_244_1_c`), so the argument needs the equilibrium payoffs.

## Departures

* The book's description of the two types has player 2 fight for sure after the off-path message;
  when his belief that player 1 is weak is exactly `1/2` he may also mix (fighting with
  probability at least `1/2`): `example_244_2_printed_false`, docs/corrections.md.
-/

namespace OR.PerfectBayesian

open OR.PerfectInformation OR.ImperfectInformation OR.SequentialEquilibrium Function
  MWG.AdverseSelection MWG.SimultaneousMoveGames

/-! ### The game -/

/-- The priors of Beer or Quiche: strong (`tl`) `0.9`, weak (`tr`) `0.1`; player 2 has one
type. -/
noncomputable def bqPrior : (i : Fin 2) → exTypes i → ℝ :=
  fun i t => if (i : ℕ) = 0 then (if (t : ℕ) = 1 then 1 / 10 else 9 / 10) else 1

theorem bqPrior_tl : bqPrior 0 tl = 9 / 10 := rfl

theorem bqPrior_tr : bqPrior 0 tr = 1 / 10 := rfl

theorem bqPrior_pos : ∀ i t, 0 < bqPrior i t := by
  intro i t
  rcases fin_two_cases i with rfl | rfl
  · rcases ex0_cases t with rfl | rfl
    · rw [bqPrior_tl]
      norm_num
    · rw [bqPrior_tr]
      norm_num
  · rw [show bqPrior 1 t = 1 from rfl]
    norm_num

theorem bqPrior_sum : ∀ i, ∑ t, bqPrior i t = 1 := by
  intro i
  rcases fin_two_cases i with rfl | rfl
  · rw [sum_ex0, bqPrior_tl, bqPrior_tr]
    norm_num
  · rw [sum_ex1]
    rfl

/-- The payoffs of Figure 245.1: player 1 (`0`) gets `2` if player 2 does not fight
(`r = false`) and `1` for her preferred breakfast (`B = true` for the strong type `tl`,
`Q = false` for the weak type `tr`); player 2 gets `1` for fighting the weak type or not
fighting the strong type. -/
def bqU (i : Fin 2) (t : exTypes 0) (m r : Bool) : ℝ :=
  if i = 0 then (if r then 0 else 2) + (if m = decide ((t : ℕ) = 0) then 1 else 0)
  else if (t : ℕ) = 1 then (if r then 1 else 0) else (if r then 0 else 1)

/-- Beer or Quiche (Figure 245.1) as a signaling game. -/
noncomputable abbrev bqGame : BEGOA (sigForm Bool Bool).toSimultaneous exTypes :=
  sigBEGOA Bool Bool bqPrior bqPrior_pos bqPrior_sum bqU

theorem bqU_s_B (r : Bool) : bqU 0 tl true r = if r then 1 else 3 := by
  cases r <;> norm_num [bqU, tl_val]

theorem bqU_s_Q (r : Bool) : bqU 0 tl false r = if r then 0 else 2 := by
  cases r <;> norm_num [bqU, tl_val]

theorem bqU_w_B (r : Bool) : bqU 0 tr true r = if r then 0 else 2 := by
  cases r <;> norm_num [bqU, tr_val]

theorem bqU_w_Q (r : Bool) : bqU 0 tr false r = if r then 1 else 3 := by
  cases r <;> norm_num [bqU, tr_val]

theorem bqU_2s (m r : Bool) : bqU 1 tl m r = if r then 0 else 1 := by
  simp [bqU, tl_val]

theorem bqU_2w (m r : Bool) : bqU 1 tr m r = if r then 1 else 0 := by
  simp [bqU, tr_val]

/-! ### The classification, on the reduced variables -/

/-- Equilibrium of the first type (`sB`, `wB`: probabilities of `B`; `fB`, `fQ`: probabilities
of fighting; `vB`, `vQ`: beliefs that player 1 is weak). -/
def BQA (sB wB fB fQ vB vQ : ℝ) : Prop :=
  sB = 1 ∧ wB = 1 ∧ fB = 0 ∧ vB = 1 / 10 ∧ 1 / 2 ≤ vQ ∧ 1 / 2 ≤ fQ ∧ (1 / 2 < vQ → fQ = 1)

/-- Equilibrium of the second type. -/
def BQB (sB wB fB fQ vB vQ : ℝ) : Prop :=
  sB = 0 ∧ wB = 0 ∧ fQ = 0 ∧ vQ = 1 / 10 ∧ 1 / 2 ≤ vB ∧ 1 / 2 ≤ fB ∧ (1 / 2 < vB → fB = 1)

theorem eq_zero_of_mul_nonpos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (h : a * b ≤ 0) : a = 0 :=
  le_antisymm (by nlinarith) ha

/-- **Beer or Quiche on the reduced variables.** For probabilities `sB, wB, fB, fQ, vB, vQ`
the equilibrium conditions (optimality of both types and of player 2's responses, Bayes' rule
on the path) hold iff the variables are of the first or the second type. -/
theorem bq_scalar {sB wB fB fQ vB vQ : ℝ} (hs0 : 0 ≤ sB) (hs1 : sB ≤ 1) (hw0 : 0 ≤ wB)
    (hw1 : wB ≤ 1) (hf0 : 0 ≤ fB) (hf1 : fB ≤ 1) (hg0 : 0 ≤ fQ) (hg1 : fQ ≤ 1) (hv0 : 0 ≤ vB)
    (hv1 : vB ≤ 1) (hq0 : 0 ≤ vQ) (hq1 : vQ ≤ 1) :
    ((1 - sB) * (1 + 2 * (fQ - fB)) ≤ 0 ∧ 0 ≤ sB * (1 + 2 * (fQ - fB)) ∧
      (1 - wB) * (2 * (fQ - fB) - 1) ≤ 0 ∧ 0 ≤ wB * (2 * (fQ - fB) - 1) ∧
      (1 - fB) * (2 * vB - 1) ≤ 0 ∧ fB * (1 - 2 * vB) ≤ 0 ∧
      (1 - fQ) * (2 * vQ - 1) ≤ 0 ∧ fQ * (1 - 2 * vQ) ≤ 0 ∧
      ((0 < sB ∨ 0 < wB) → vB * (9 * sB + wB) = wB) ∧
      ((sB < 1 ∨ wB < 1) → vQ * (9 * (1 - sB) + (1 - wB)) = 1 - wB)) ↔
    BQA sB wB fB fQ vB vQ ∨ BQB sB wB fB fQ vB vQ := by
  constructor
  · rintro ⟨SB, SQ, WB, WQ, RB1, RB2, RQ1, RQ2, BB, BQ⟩
    rcases lt_trichotomy (2 * (fQ - fB)) 1 with hD | hD | hD
    · rcases lt_trichotomy (2 * (fQ - fB)) (-1) with hE | hE | hE
      · -- both types strictly prefer `Q`
        have hsB : sB = 0 := le_antisymm (by nlinarith) hs0
        have hwB : wB = 0 := le_antisymm (by nlinarith) hw0
        have hvQ : vQ = 1 / 10 := by
          have := BQ (Or.inl (by linarith))
          rw [hsB, hwB] at this
          linarith
        have hfQ : fQ = 0 := eq_zero_of_mul_nonpos hg0 (by rw [hvQ]; norm_num) RQ2
        rw [hfQ] at hE
        have hvB : 1 / 2 ≤ vB := by nlinarith
        refine Or.inr ⟨hsB, hwB, hfQ, hvQ, hvB, by linarith, fun h => ?_⟩
        have := eq_zero_of_mul_nonpos (by linarith) (by linarith) RB1
        linarith
      · -- the strong type is indifferent
        have h2 : 2 * (fQ - fB) - 1 = -2 := by linarith
        rw [h2] at WQ
        have hwB : wB = 0 := by linarith
        have hsB : sB = 0 := by
          by_contra hne
          have hpos : 0 < sB := lt_of_le_of_ne hs0 (Ne.symm hne)
          have := BB (Or.inl hpos)
          rw [hwB, add_zero] at this
          have hvB : vB = 0 := by
            rcases mul_eq_zero.mp this with h | h
            · exact h
            · linarith
          have hfB : fB = 0 := eq_zero_of_mul_nonpos hf0 (by rw [hvB]; norm_num) RB2
          linarith
        have hvQ : vQ = 1 / 10 := by
          have := BQ (Or.inl (by linarith))
          rw [hsB, hwB] at this
          linarith
        have hfQ : fQ = 0 := eq_zero_of_mul_nonpos hg0 (by rw [hvQ]; norm_num) RQ2
        have hfB : fB = 1 / 2 := by linarith
        rw [hfB] at RB1 RB2
        refine Or.inr ⟨hsB, hwB, hfQ, hvQ, by linarith, by linarith, fun h => ?_⟩
        linarith
      · -- strong prefers `B`, weak prefers `Q`: separating, impossible
        have hsB : sB = 1 := by
          have := eq_zero_of_mul_nonpos (by linarith : 0 ≤ 1 - sB) (by linarith) SB
          linarith
        have hwB : wB = 0 := le_antisymm (by nlinarith) hw0
        have hvB : vB = 0 := by
          have := BB (Or.inl (by linarith))
          rw [hsB, hwB] at this
          linarith
        have hfB : fB = 0 := eq_zero_of_mul_nonpos hf0 (by rw [hvB]; norm_num) RB2
        have hvQ : vQ = 1 := by
          have := BQ (Or.inr (by linarith))
          rw [hsB, hwB] at this
          linarith
        have := eq_zero_of_mul_nonpos (by linarith : 0 ≤ 1 - fQ) (by rw [hvQ]; norm_num) RQ1
        linarith
    · -- the weak type is indifferent
      have hsB : sB = 1 := by
        have := eq_zero_of_mul_nonpos (by linarith : 0 ≤ 1 - sB) (by linarith) SB
        linarith
      have hB := BB (Or.inl (by linarith))
      rw [hsB] at hB
      have hvB : vB ≤ 1 / 9 := by nlinarith
      have hfB : fB = 0 := eq_zero_of_mul_nonpos hf0 (by linarith) RB2
      have hfQ : fQ = 1 / 2 := by linarith
      have hwB : wB = 1 := by
        by_contra hne
        have hlt : wB < 1 := lt_of_le_of_ne hw1 hne
        have := BQ (Or.inr hlt)
        rw [hsB] at this
        have h3 : (vQ - 1) * (1 - wB) = 0 := by linarith
        have hvQ : vQ = 1 := by
          rcases mul_eq_zero.mp h3 with h | h
          · linarith
          · linarith
        rw [hvQ, hfQ] at RQ1
        linarith
      rw [hwB] at hB
      rw [hfQ] at RQ1 RQ2
      refine Or.inl ⟨hsB, hwB, hfB, by linarith, by linarith, by linarith, fun h => ?_⟩
      linarith
    · -- both types strictly prefer `B`
      have hsB : sB = 1 := by
        have := eq_zero_of_mul_nonpos (by linarith : 0 ≤ 1 - sB) (by linarith) SB
        linarith
      have hwB : wB = 1 := by
        have := eq_zero_of_mul_nonpos (by linarith : 0 ≤ 1 - wB) (by linarith) WB
        linarith
      have hvB : vB = 1 / 10 := by
        have := BB (Or.inl (by linarith))
        rw [hsB, hwB] at this
        linarith
      have hfB : fB = 0 := eq_zero_of_mul_nonpos hf0 (by rw [hvB]; norm_num) RB2
      rw [hfB] at hD
      have hvQ : 1 / 2 ≤ vQ := by nlinarith
      refine Or.inl ⟨hsB, hwB, hfB, hvB, hvQ, by linarith, fun h => ?_⟩
      have := eq_zero_of_mul_nonpos (by linarith : 0 ≤ 1 - fQ) (by linarith) RQ1
      linarith
  · rintro (⟨rfl, rfl, rfl, rfl, hvQ, hfQ, hc⟩ | ⟨rfl, rfl, rfl, rfl, hvB, hfB, hc⟩)
    · refine ⟨by norm_num, by nlinarith, by norm_num, by nlinarith, by norm_num, by norm_num,
        ?_, by nlinarith, fun _ => by norm_num, fun h => by norm_num at h⟩
      rcases eq_or_lt_of_le hvQ with h | h
      · rw [← h]
        norm_num
      · rw [hc h]
        norm_num
    · refine ⟨by nlinarith, by norm_num, by nlinarith, by norm_num, ?_, by nlinarith,
        by norm_num, by norm_num, fun h => by norm_num at h, fun _ => by norm_num⟩
      rcases eq_or_lt_of_le hvB with h | h
      · rw [← h]
        norm_num
      · rw [hc h]
        norm_num

/-! ### All equilibria of Beer or Quiche -/

/-- The probability conditions of `IsSigMixEq` (the first six conjuncts). -/
def SigProb (x : exTypes 0 → Bool → ℝ) (y : Bool → Bool → ℝ) (ν : Bool → exTypes 0 → ℝ) :
    Prop :=
  (∀ t m, 0 ≤ x t m) ∧ (∀ t, x t true + x t false = 1) ∧
  (∀ m r, 0 ≤ y m r) ∧ (∀ m, y m true + y m false = 1) ∧
  (∀ m t, 0 ≤ ν m t) ∧ (∀ m, ν m tl + ν m tr = 1)

/-- **Example 244.2** (O&R, pp. 244-245), the classification. In Beer or Quiche the reduced
equilibrium conditions (which are those of every PBE and every sequential equilibrium:
`example_244_2_pbe`, `example_244_2_se`) hold iff the strategies are probabilities and either
(type (a)) both types choose `B`, player 2 does not fight after `B` (belief `µ(weak | B) = 0.1`),
believes `µ(weak | Q) ≥ 1/2` and fights after `Q` with probability at least `1/2` (for sure if
`µ(weak | Q) > 1/2`), or (type (b)) symmetrically with `B` and `Q` exchanged. -/
theorem bq_iff (x : exTypes 0 → Bool → ℝ) (y : Bool → Bool → ℝ) (ν : Bool → exTypes 0 → ℝ) :
    IsSigMixEq bqPrior bqU x y ν ↔ SigProb x y ν ∧
      (BQA (x tl true) (x tr true) (y true true) (y false true) (ν true tr) (ν false tr) ∨
        BQB (x tl true) (x tr true) (y true true) (y false true) (ν true tr) (ν false tr)) := by
  constructor
  · rintro ⟨hx0, hx1, hy0, hy1, hν0, hν1, hS, hR, hB⟩
    refine ⟨⟨hx0, hx1, hy0, hy1, hν0, hν1⟩, ?_⟩
    have e1 : x tl false = 1 - x tl true := by linarith [hx1 tl]
    have e2 : x tr false = 1 - x tr true := by linarith [hx1 tr]
    have e3 : y true false = 1 - y true true := by linarith [hy1 true]
    have e4 : y false false = 1 - y false true := by linarith [hy1 false]
    have e5 : ν true tl = 1 - ν true tr := by linarith [hν1 true]
    have e6 : ν false tl = 1 - ν false tr := by linarith [hν1 false]
    have hS1 := hS tl true
    have hS2 := hS tl false
    have hW1 := hS tr true
    have hW2 := hS tr false
    have hR1 := hR true true
    have hR2 := hR true false
    have hR3 := hR false true
    have hR4 := hR false false
    simp only [sigU, sigV, bqU_s_B, bqU_s_Q, bqU_w_B, bqU_w_Q, bqU_2s, bqU_2w, ↓reduceIte,
      Bool.false_eq_true, e1, e2, e3, e4, e5, e6] at hS1 hS2 hW1 hW2 hR1 hR2 hR3 hR4
    refine (bq_scalar (hx0 tl true) (by linarith [hx0 tl false]) (hx0 tr true)
      (by linarith [hx0 tr false]) (hy0 true true) (by linarith [hy0 true false])
      (hy0 false true) (by linarith [hy0 false false]) (hν0 true tr)
      (by linarith [hν0 true tl]) (hν0 false tr) (by linarith [hν0 false tl])).mp
      ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, fun h => ?_, fun h => ?_⟩
    · have hex : ∃ t, 0 < x t true := by
        rcases h with h | h
        · exact ⟨tl, h⟩
        · exact ⟨tr, h⟩
      have := hB true hex tr
      rw [bqPrior_tl, bqPrior_tr] at this
      linarith
    · have hex : ∃ t, 0 < x t false := by
        rcases h with h | h
        · exact ⟨tl, by linarith⟩
        · exact ⟨tr, by linarith⟩
      have := hB false hex tr
      rw [bqPrior_tl, bqPrior_tr, e1, e2] at this
      linarith
  · rintro ⟨⟨hx0, hx1, hy0, hy1, hν0, hν1⟩, hT⟩
    have e1 : x tl false = 1 - x tl true := by linarith [hx1 tl]
    have e2 : x tr false = 1 - x tr true := by linarith [hx1 tr]
    have e3 : y true false = 1 - y true true := by linarith [hy1 true]
    have e4 : y false false = 1 - y false true := by linarith [hy1 false]
    have e5 : ν true tl = 1 - ν true tr := by linarith [hν1 true]
    have e6 : ν false tl = 1 - ν false tr := by linarith [hν1 false]
    obtain ⟨SB, SQ, WB, WQ, RB1, RB2, RQ1, RQ2, BB, BQ⟩ :=
      (bq_scalar (hx0 tl true) (by linarith [hx0 tl false]) (hx0 tr true)
        (by linarith [hx0 tr false]) (hy0 true true) (by linarith [hy0 true false])
        (hy0 false true) (by linarith [hy0 false false]) (hν0 true tr)
        (by linarith [hν0 true tl]) (hν0 false tr) (by linarith [hν0 false tl])).mpr hT
    refine ⟨hx0, hx1, hy0, hy1, hν0, hν1, fun t m' => ?_, fun m r' => ?_, fun m hm t' => ?_⟩
    · rcases ex0_cases t with rfl | rfl <;> cases m' <;>
        simp only [sigU, bqU_s_B, bqU_s_Q, bqU_w_B, bqU_w_Q, ↓reduceIte, Bool.false_eq_true,
          e1, e2, e3, e4] <;> linarith
    · cases m <;> cases r' <;>
        simp only [sigV, bqU_2s, bqU_2w, ↓reduceIte, Bool.false_eq_true, e3, e4, e5, e6] <;>
        linarith
    · cases m
      · have hlt : x tl true < 1 ∨ x tr true < 1 := by
          obtain ⟨t, ht⟩ := hm
          rcases ex0_cases t with rfl | rfl
          · exact Or.inl (by linarith)
          · exact Or.inr (by linarith)
        have := BQ hlt
        rcases ex0_cases t' with rfl | rfl <;>
          simp only [bqPrior_tl, bqPrior_tr, e1, e2, e6] <;> linarith
      · have hlt : 0 < x tl true ∨ 0 < x tr true := by
          obtain ⟨t, ht⟩ := hm
          rcases ex0_cases t with rfl | rfl
          · exact Or.inl ht
          · exact Or.inr ht
        have := BB hlt
        rcases ex0_cases t' with rfl | rfl <;>
          simp only [bqPrior_tl, bqPrior_tr, e5] <;> linarith

/-- **Example 244.2** (O&R, pp. 244-245), perfect Bayesian equilibria. In every perfect Bayesian
equilibrium of Beer or Quiche (Definition 232.1, mixed strategies allowed) both types choose the
same breakfast, and the equilibrium is of type (a) or (b) (`bq_iff`). -/
theorem example_244_2_pbe {σ : (j : Fin 2) → exTypes j → List (Bool ⊕ Bool) → Bool ⊕ Bool → ℝ}
    {μ : (j : Fin 2) → List (Bool ⊕ Bool) → exTypes j → ℝ}
    (hP : IsPBE bqGame sigForm_finite σ μ) :
    BQA (σ 0 tl [] (Sum.inl true)) (σ 0 tr [] (Sum.inl true))
        (σ 1 wu [Sum.inl true] (Sum.inr true)) (σ 1 wu [Sum.inl false] (Sum.inr true))
        (μ 0 [Sum.inl true] tr) (μ 0 [Sum.inl false] tr) ∨
      BQB (σ 0 tl [] (Sum.inl true)) (σ 0 tr [] (Sum.inl true))
        (σ 1 wu [Sum.inl true] (Sum.inr true)) (σ 1 wu [Sum.inl false] (Sum.inr true))
        (μ 0 [Sum.inl true] tr) (μ 0 [Sum.inl false] tr) :=
  ((bq_iff _ _ _).mp (isSigMixEq_of_isPBE bqPrior bqPrior_pos bqPrior_sum bqU hP)).2

/-- **Example 244.2** (O&R, pp. 244-245): "this game has two types of sequential equilibrium".
Every sequential equilibrium of the associated extensive game comes from a profile of type (a)
or (b); conversely every profile of type (a) or (b), with its beliefs, is a sequential
equilibrium (and a perfect Bayesian equilibrium). -/
theorem example_244_2_se :
    (∀ β μ, IsSeqEquilibrium (assocForm bqGame) (assoc_finite bqGame sigForm_finite)
        (assoc_h0 bqGame) (assocPayoff bqGame) β μ →
      ∃ σ : (j : Fin 2) → exTypes j → List (Bool ⊕ Bool) → Bool ⊕ Bool → ℝ,
        (∀ i, assocBehav bqGame σ i = β i) ∧ ∃ ν : Bool → exTypes 0 → ℝ,
          BQA (σ 0 tl [] (Sum.inl true)) (σ 0 tr [] (Sum.inl true))
            (σ 1 wu [Sum.inl true] (Sum.inr true)) (σ 1 wu [Sum.inl false] (Sum.inr true))
            (ν true tr) (ν false tr) ∨
          BQB (σ 0 tl [] (Sum.inl true)) (σ 0 tr [] (Sum.inl true))
            (σ 1 wu [Sum.inl true] (Sum.inr true)) (σ 1 wu [Sum.inl false] (Sum.inr true))
            (ν true tr) (ν false tr)) ∧
    ∀ x y ν, SigProb x y ν →
      (BQA (x tl true) (x tr true) (y true true) (y false true) (ν true tr) (ν false tr) ∨
        BQB (x tl true) (x tr true) (y true true) (y false true) (ν true tr) (ν false tr)) →
      IsPBE bqGame sigForm_finite (sigMix x y) (sigBel bqPrior ν) ∧
      IsSeqEquilibrium (assocForm bqGame) (assoc_finite bqGame sigForm_finite)
        (assoc_h0 bqGame) (assocPayoff bqGame) (assocProfile bqGame (sigMix x y))
        (prodBelief bqGame (sigBel bqPrior ν)) := by
  refine ⟨fun β μ hSE => ?_, fun x y ν hp hT => ?_⟩
  · obtain ⟨σ, hσ, ν, hν⟩ := sig_SE_reduced bqPrior_pos bqPrior_sum bqU hSE
    exact ⟨σ, hσ, ν, ((bq_iff _ _ _).mp hν).2⟩
  · have h := (bq_iff x y ν).mpr ⟨hp, hT⟩
    exact ⟨isPBE_sigMix bqPrior bqPrior_pos bqPrior_sum bqU h,
      sigMix_isSE bqPrior_pos bqPrior_sum bqU h⟩

/-- The sender strategy "both types choose `m`". -/
def bqPool (m : Bool) : exTypes 0 → Bool → ℝ := fun _ m' => if m' = m then 1 else 0

/-- Player 2's strategy fighting after `B` with probability `a` and after `Q` with
probability `b`. -/
noncomputable def bqResp (a b : ℝ) : Bool → Bool → ℝ := fun m r =>
  if m then (if r then a else 1 - a) else (if r then b else 1 - b)

/-- The beliefs `µ(weak | B) = c`, `µ(weak | Q) = d`. -/
noncomputable def bqBel (c d : ℝ) : Bool → exTypes 0 → ℝ := fun m t =>
  if m then (if (t : ℕ) = 1 then c else 1 - c) else (if (t : ℕ) = 1 then d else 1 - d)

theorem bq_sigProb {m : Bool} {a b c d : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    SigProb (bqPool m) (bqResp a b) (bqBel c d) := by
  refine ⟨fun t m' => ?_, fun t => ?_, fun m' r => ?_, fun m' => ?_, fun m' t => ?_,
    fun m' => ?_⟩
  · unfold bqPool
    split_ifs <;> norm_num
  · cases m <;> simp [bqPool]
  · unfold bqResp
    split_ifs <;> linarith
  · cases m' <;> simp [bqResp]
  · rcases ex0_cases t with rfl | rfl <;> cases m' <;> simp [bqBel, tl_val, tr_val] <;>
      linarith
  · cases m' <;> simp [bqBel, tl_val, tr_val]

/-- **Example 244.2** (O&R, p. 244), printed claim false: "player 2 fights if he observes `Q`"
does not hold in every equilibrium of the first type. Both types choosing `B`, player 2 not
fighting after `B` and fighting after `Q` with probability `1/2`, with the belief
`µ(weak | Q) = 1/2`, is a sequential equilibrium. -/
theorem example_244_2_printed_false :
    IsSeqEquilibrium (assocForm bqGame) (assoc_finite bqGame sigForm_finite)
        (assoc_h0 bqGame) (assocPayoff bqGame)
        (assocProfile bqGame (sigMix (bqPool true) (bqResp 0 (1 / 2))))
        (prodBelief bqGame (sigBel bqPrior (bqBel (1 / 10) (1 / 2)))) ∧
      bqResp 0 (1 / 2) false true = 1 / 2 := by
  refine ⟨(example_244_2_se.2 _ _ _ (bq_sigProb (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_).2, rfl⟩
  left
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, fun h => ?_⟩ <;>
    norm_num [bqResp, bqBel, tr_val] at *

/-- **Example 244.2** (O&R, pp. 244-245), equilibrium payoffs. In type (a) the strong type gets
`3` and the weak type `2`; in type (b) the strong type gets `2` and the weak type `3`. -/
theorem example_244_2_payoffs {x : exTypes 0 → Bool → ℝ} {y : Bool → Bool → ℝ}
    {ν : Bool → exTypes 0 → ℝ} (hp : SigProb x y ν) :
    (BQA (x tl true) (x tr true) (y true true) (y false true) (ν true tr) (ν false tr) →
      sigU bqU y tl true = 3 ∧ sigU bqU y tr true = 2) ∧
    (BQB (x tl true) (x tr true) (y true true) (y false true) (ν true tr) (ν false tr) →
      sigU bqU y tl false = 2 ∧ sigU bqU y tr false = 3) := by
  obtain ⟨-, -, -, hy1, -, -⟩ := hp
  have e3 : y true false = 1 - y true true := by linarith [hy1 true]
  have e4 : y false false = 1 - y false true := by linarith [hy1 false]
  refine ⟨fun ⟨_, _, hf, _⟩ => ?_, fun ⟨_, _, hf, _⟩ => ?_⟩ <;>
    simp only [sigU, bqU_s_B, bqU_s_Q, bqU_w_B, bqU_w_Q, ↓reduceIte, Bool.false_eq_true, e3,
      e4, hf] <;> constructor <;> ring

/-! ### The argument against type (b): MWG's intuitive criterion -/

/-- The point-mass belief on type `t`. -/
noncomputable def ptB (t : exTypes 0) : exTypes 0 → ℝ := fun θ => if θ = t then 1 else 0

theorem ptB_isBeliefOn (t : exTypes 0) : SignalingGame.IsBeliefOn {t} (ptB t) := by
  refine ⟨fun θ => ?_, ?_, fun θ hθ => ?_⟩
  · unfold ptB
    split_ifs <;> norm_num
  · simp [ptB]
  · unfold ptB at hθ
    split_ifs at hθ with h
    · exact h
    · norm_num at hθ

/-- Against the belief "strong", player 2's unique best response to any breakfast is `N`. -/
theorem bq_ne_strong (a : Bool) (s : (j : Unit) → Bool) :
    IsNashEquilibrium ((toMWG13 bqU).responseGame a (ptB tl)) s ↔ s () = false := by
  have hsum : ∀ s' : (j : Unit) → Bool, ((toMWG13 bqU).responseGame a (ptB tl)).payoff () s' =
      bqU 1 tl a (s' ()) := by
    intro s'
    simp [SignalingGame.responseGame, toMWG13, ptB]
  constructor
  · intro h
    have := h () false
    rw [hsum, hsum, update_self, bqU_2s, bqU_2s] at this
    by_contra hne
    simp only [Bool.not_eq_false] at hne
    norm_num [hne] at this
  · intro h j t
    cases j
    rw [hsum, hsum, update_self, h, bqU_2s, bqU_2s]
    cases t <;> norm_num

theorem bq_N_mem (a : Bool) :
    (fun _ => false) ∈ (toMWG13 bqU).eqResponses Set.univ a :=
  ⟨ptB tl, ⟨(ptB_isBeliefOn tl).1, (ptB_isBeliefOn tl).2.1, fun _ _ => Set.mem_univ _⟩,
    (bq_ne_strong a _).mpr rfl⟩

/-- **Claim** (O&R, §12.4, p. 245), the argument against equilibria of the second type, via
MWG's intuitive criterion (13.AA.4). The pure equilibrium of type (b) — both types choose `Q`,
player 2 fights after `B` and not after `Q`, believing `µ(weak | B) = 1` — is a perfect Bayesian
equilibrium of O&R (Definition 232.1) and of MWG's signaling game (`toMWG13`, through
`sig_isPBE_iff`). For the weak type `B` is equilibrium dominated (it yields at most `2` whatever
player 2 does, less than her equilibrium payoff `3`), for the strong type it is not; and against
the only reasonable belief (strong) the strong type gets `3 > 2` from `B`: the equilibrium
violates the intuitive criterion. -/
theorem claim_12_4_d :
    IsPBE bqGame sigForm_finite (sigPure (fun _ => false) id) (sigBel bqPrior (bqBel 1 (1 / 10)))
      ∧ (toMWG13 bqU).IsPBE (bqPrior 0) (fun _ => false) (fun m _ => m) (bqBel 1 (1 / 10)) ∧
      (∀ r, bqU 0 tr true r < sigU bqU (bqResp 1 0) tr false) ∧
      sigU bqU (bqResp 1 0) tl false < bqU 0 tl true false ∧
      (toMWG13 bqU).typesNotEqDominated
        ((toMWG13 bqU).eqPayoff (fun _ => false) (fun m _ => m)) true = {tl} ∧
      (toMWG13 bqU).ViolatesIC ((toMWG13 bqU).eqPayoff (fun _ => false) (fun m _ => m)) := by
  have hmix : sigMix (bqPool false) (bqResp 1 0) = sigPure (fun _ => false) id := by
    rw [← sigMix_pure]
    congr 1
    funext m r
    cases m <;> cases r <;> norm_num [bqResp]
  have hP : IsPBE bqGame sigForm_finite (sigPure (fun _ => false) id)
      (sigBel bqPrior (bqBel 1 (1 / 10))) := by
    rw [← hmix]
    refine (example_244_2_se.2 _ _ _ (bq_sigProb (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_).1
    right
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, fun _ => ?_⟩ <;>
      norm_num [bqPool, bqResp, bqBel, tr_val]
  have huS : ∀ θ, (toMWG13 bqU).eqPayoff (fun _ => false) (fun m _ => m) θ =
      bqU 0 θ false false := fun θ => rfl
  have hT : (toMWG13 bqU).typesNotEqDominated
      ((toMWG13 bqU).eqPayoff (fun _ => false) (fun m _ => m)) true = {tl} := by
    ext θ
    rcases ex0_cases θ with rfl | rfl
    · refine ⟨fun _ => rfl, fun _ => ?_⟩
      change ¬ (toMWG13 bqU).EqDominated _ true tl
      intro h
      have := h _ (bq_N_mem true)
      rw [huS] at this
      simp only [toMWG13, bqU_s_B, bqU_s_Q] at this
      norm_num at this
    · have hne : tr ≠ tl := by decide
      refine ⟨fun h => ?_, fun h => absurd (Set.mem_singleton_iff.mp h) hne⟩
      exfalso
      change ¬ (toMWG13 bqU).EqDominated _ true tr at h
      apply h
      intro s _
      rw [huS]
      simp only [toMWG13, bqU_w_B, bqU_w_Q]
      cases s () <;> norm_num
  refine ⟨hP, (sig_isPBE_iff bqPrior bqPrior_pos bqPrior_sum bqU _ _ _).mp hP, fun r => ?_, ?_,
    hT, ⟨tl, true, fun s hs => ?_⟩⟩
  · simp only [sigU, bqResp, bqU_w_B, bqU_w_Q]
    cases r <;> norm_num
  · simp only [sigU, bqResp, bqU_s_B, bqU_s_Q]
    norm_num
  · have hic : (toMWG13 bqU).icTypes
        ((toMWG13 bqU).eqPayoff (fun _ => false) (fun m _ => m)) true = {tl} := by
      simp [SignalingGame.icTypes, hT]
    rw [hic] at hs
    obtain ⟨μ, hμ, hne⟩ := hs
    have hμtr : μ tr = 0 := by
      by_contra h
      have := hμ.2.2 tr (lt_of_le_of_ne (hμ.1 tr) (Ne.symm h))
      exact absurd (Set.mem_singleton_iff.mp this) (by decide)
    have hμtl : μ tl = 1 := by
      have := hμ.2.1
      rw [sum_ex0, hμtr] at this
      linarith
    have hμe : μ = ptB tl := by
      funext θ
      rcases ex0_cases θ with rfl | rfl
      · simp [ptB, hμtl]
      · have : tr ≠ tl := by decide
        simp [ptB, hμtr, this]
    rw [hμe, bq_ne_strong] at hne
    rw [huS]
    simp only [toMWG13, hne, bqU_s_B, bqU_s_Q]
    norm_num

/-- **Claim** (O&R, §12.4, p. 245), type (a) survives: the pure equilibrium of type (a) with
`µ(weak | Q) = 1` (both types choose `B`, player 2 does not fight after `B` and fights after
`Q`) is a PBE of O&R and of MWG's signaling game whose beliefs are reasonable relative to
`Θ**` (only the weak type is not equilibrium dominated at `Q`), so it passes the intuitive
criterion. -/
theorem claim_12_4_d_typeA :
    IsPBE bqGame sigForm_finite (sigPure (fun _ => true) (fun m => !m))
        (sigBel bqPrior (bqBel (1 / 10) 1)) ∧
      ¬ (toMWG13 bqU).ViolatesIC ((toMWG13 bqU).eqPayoff (fun _ => true) (fun m _ => !m)) := by
  have hmix : sigMix (bqPool true) (bqResp 0 1) = sigPure (fun _ => true) (fun m => !m) := by
    rw [← sigMix_pure]
    congr 1
    funext m r
    cases m <;> cases r <;> norm_num [bqResp]
  have hP : IsPBE bqGame sigForm_finite (sigPure (fun _ => true) (fun m => !m))
      (sigBel bqPrior (bqBel (1 / 10) 1)) := by
    rw [← hmix]
    refine (example_244_2_se.2 _ _ _ (bq_sigProb (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_).1
    left
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, fun _ => ?_⟩ <;>
      norm_num [bqPool, bqResp, bqBel, tr_val]
  refine ⟨hP, SignalingGame.passesIC_of_reasonable
    ((sig_isPBE_iff bqPrior bqPrior_pos bqPrior_sum bqU _ _ _).mp hP) ?_⟩
  intro a _ θ hθ
  change ¬ (toMWG13 bqU).EqDominated _ a θ
  intro h
  have := h _ (bq_N_mem a)
  simp only [SignalingGame.eqPayoff, toMWG13] at this
  cases a
  · -- at `Q` only the weak type has positive belief
    rcases ex0_cases θ with rfl | rfl
    · norm_num [bqBel, tl_val] at hθ
    · simp only [Bool.not_true, bqU_w_B, bqU_w_Q] at this
      norm_num at this
  · rcases ex0_cases θ with rfl | rfl
    · simp only [Bool.not_true, bqU_s_B] at this
      norm_num at this
    · simp only [Bool.not_true, bqU_w_B] at this
      norm_num at this

/-- **Claim** (O&R, §12.4, pp. 245-246), formal kernel: unlike `M` in Example 244.1
(`example_244_1_c`), no breakfast is strictly dominated for any type in Beer or Quiche
((13.AA.1): `N` after the first breakfast beats `F` after the other), so the argument against
type (b) must use the equilibrium payoffs ("relative to the equilibrium that is eliminated"). -/
theorem claim_12_4_e (a : Bool) (θ : exTypes 0) :
    ¬ (toMWG13 bqU).DominatedFor (fun _ => Set.univ) a θ ∧
      θ ∈ (toMWG13 bqU).typesUndominated a := by
  have h : ¬ (toMWG13 bqU).DominatedFor (fun _ => Set.univ) a θ := by
    rintro ⟨a', h⟩
    have := h (fun _ => false) trivial (fun _ => true) trivial
    simp only [toMWG13] at this
    rcases ex0_cases θ with rfl | rfl <;> cases a <;> cases a' <;>
      norm_num [bqU_s_B, bqU_s_Q, bqU_w_B, bqU_w_Q] at this
  exact ⟨h, h⟩

end OR.PerfectBayesian
