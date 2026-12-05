/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORPerfectBayesian.Examples

/-!
# Example 236.1: no perfect Bayesian equilibrium satisfies "no reversal"

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.3, p. 236: the refinement
of perfect Bayesian equilibrium in which a type, once excluded, is never considered again (claim
12.3.l), Example 236.1 (Figure 236.1) and the claims that no perfect Bayesian equilibrium of
that game satisfies the refinement (claim 12.3.m) and that in every sequential equilibrium player
2 is sure of `r` at `I¹` but gives `ℓ` positive probability at `I²` (the caption, claim 12.3.n).

* `form236`, `G236`: the game of Figure 236.1 (chance's move is player 1's type `ℓ` or `r`,
  each with probability `1/2`; `X = 0`, `C = 1`); `exp236_*`, `tp236_*`: expected payoffs.
* `example_236_1_pbe`: in EVERY perfect Bayesian equilibrium, player 1 chooses `C` after `r`
  and `X` after `(r, C, C)`, player 2 chooses `C` at `I¹` and `X` with probability at least
  `4/5` at `I²`, player 1 chooses `X` after `ℓ`; player 2's belief at `I¹` puts probability `1`
  on `r` and at `I²` probability at least `1/11` on `ℓ`.
* `example_236_1`: the same for every sequential equilibrium of the associated game (through
  Proposition 234.1); sequential equilibria exist (`example_236_1_exists`).
* `NoReversal`, `IsPBENoReversal`, `claim_12_3_l`; `claim_12_3_m`: the game has perfect Bayesian
  equilibria and none of them satisfies no-reversal; `claim_12_3_n`: the caption.

## Departures

* The paragraph before the example claims that no PERFECT BAYESIAN equilibrium satisfies the
  refinement, while the example argues about sequential equilibria only. Both are proved
  (`example_236_1_pbe` for PBE; `example_236_1` for SE).
* The book's reason for "player 1 chooses `X` after `ℓ`" (if `q = β₂(I²)(C) > 1/5` then `ℓ`
  chooses `C`) does not cover all cases; the proof here argues: if `q > 0` then `ℓ` chooses `C`
  after `(ℓ, C, C)`, so if `ℓ` had positive probability at `I¹` Bayesian updating would make
  player 2 sure of `ℓ` at `I²`, where `X` is then strictly better, contradicting `q > 0`; if
  `q = 0` then `C` gives `ℓ` nothing. The bound `1/11` (player 2 is willing to choose `X` at
  `I²` iff `µ(ℓ) ≥ 1/11`) makes "positive probability" quantitative.
-/

namespace OR.PerfectBayesian

open OR.PerfectInformation OR.ImperfectInformation OR.SequentialEquilibrium Function

/-! ### Example 236.1 -/

/-- The histories of Figure 236.1 (O&R, p. 236), without the chance move (player 1's type
`ℓ` or `r`): `X = 0`, `C = 1`. -/
def hist236 : List (List (Fin 2)) :=
  [[], [0], [1], [1, 0], [1, 1], [1, 1, 0], [1, 1, 1], [1, 1, 1, 0], [1, 1, 1, 1]]

/-- The game form of Figure 236.1: player 1 (`0`) moves at `∅` and `(C, C)`, player 2 (`1`) at
`(C)` (information set `I¹`) and `(C, C, C)` (information set `I²`). -/
abbrev form236 : ExtensiveGameForm (Fin 2) (Fin 2) :=
  ExtensiveGameForm.ofList hist236 (by decide) (by decide)
    fun h => if h.length % 2 = 0 then 0 else 1

theorem mem236 {h : List (Fin 2)} : h ∈ form236.H ↔ h ∈ hist236 :=
  ExtensiveGameForm.mem_ofList

theorem fin236 : form236.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp (ExtensiveGameForm.ofList_isFinite _ _ _ _)

theorem p236_a : (if ([] : List (Fin 2)).length % 2 = 0 then (0 : Fin 2) else 1) = 0 := rfl

theorem p236_b : (if [(1 : Fin 2)].length % 2 = 0 then (0 : Fin 2) else 1) = 1 := rfl

theorem p236_c : (if [(1 : Fin 2), 1].length % 2 = 0 then (0 : Fin 2) else 1) = 0 := rfl

theorem p236_d : (if [(1 : Fin 2), 1, 1].length % 2 = 0 then (0 : Fin 2) else 1) = 1 := rfl

theorem nt236 {h : List (Fin 2)} (hh : h ∈ hist236) (a : Fin 2) (ha : h ++ [a] ∈ hist236) :
    form236.toSimultaneous.form.IsNonterminal h :=
  ⟨mem236.mpr hh, a, mem236.mpr ha⟩

theorem exp236_term {z : List (Fin 2)} (hz : z ∈ hist236 ∧ ∀ a : Fin 2, z ++ [a] ∉ hist236)
    (s : (j : Fin 2) → List (Fin 2) → Fin 2 → ℝ) (g : List (Fin 2) → ℝ) :
    expectFrom form236.toSimultaneous fin236 s z g = g z :=
  expectFrom_of_terminal _ _ _ ⟨mem236.mpr hz.1, fun a ha => hz.2 a (mem236.mp ha)⟩ g

/-- Expected values at `I²`. -/
theorem exp236_3 (s : (j : Fin 2) → List (Fin 2) → Fin 2 → ℝ) (g : List (Fin 2) → ℝ) :
    expectFrom form236.toSimultaneous fin236 s [1, 1, 1] g =
      s 1 [1, 1, 1] 0 * g [1, 1, 1, 0] + s 1 [1, 1, 1] 1 * g [1, 1, 1, 1] := by
  rw [expectFrom_of_nonterminal _ _ _ (nt236 (by decide) 0 (by decide)), Fin.sum_univ_two]
  simp (disch := decide) only [moveProb_toSimultaneous, p236_d, List.cons_append,
    List.nil_append, exp236_term]

/-- Expected values after `(C, C)`. -/
theorem exp236_2 (s : (j : Fin 2) → List (Fin 2) → Fin 2 → ℝ) (g : List (Fin 2) → ℝ) :
    expectFrom form236.toSimultaneous fin236 s [1, 1] g =
      s 0 [1, 1] 0 * g [1, 1, 0] +
        s 0 [1, 1] 1 * (s 1 [1, 1, 1] 0 * g [1, 1, 1, 0] + s 1 [1, 1, 1] 1 * g [1, 1, 1, 1]) := by
  rw [expectFrom_of_nonterminal _ _ _ (nt236 (by decide) 0 (by decide)), Fin.sum_univ_two]
  simp (disch := decide) only [moveProb_toSimultaneous, p236_c, List.cons_append,
    List.nil_append, exp236_term]
  rw [exp236_3]

/-- Expected values at `I¹`. -/
theorem exp236_1 (s : (j : Fin 2) → List (Fin 2) → Fin 2 → ℝ) (g : List (Fin 2) → ℝ) :
    expectFrom form236.toSimultaneous fin236 s [1] g =
      s 1 [1] 0 * g [1, 0] + s 1 [1] 1 * (s 0 [1, 1] 0 * g [1, 1, 0] +
        s 0 [1, 1] 1 * (s 1 [1, 1, 1] 0 * g [1, 1, 1, 0] + s 1 [1, 1, 1] 1 * g [1, 1, 1, 1])) := by
  rw [expectFrom_of_nonterminal _ _ _ (nt236 (by decide) 0 (by decide)), Fin.sum_univ_two]
  simp (disch := decide) only [moveProb_toSimultaneous, p236_b, List.cons_append,
    List.nil_append, exp236_term]
  rw [exp236_2]

/-- Expected values at the start. -/
theorem exp236_0 (s : (j : Fin 2) → List (Fin 2) → Fin 2 → ℝ) (g : List (Fin 2) → ℝ) :
    expectFrom form236.toSimultaneous fin236 s [] g =
      s 0 [] 0 * g [0] + s 0 [] 1 * (s 1 [1] 0 * g [1, 0] + s 1 [1] 1 * (s 0 [1, 1] 0 *
        g [1, 1, 0] + s 0 [1, 1] 1 * (s 1 [1, 1, 1] 0 * g [1, 1, 1, 0] +
          s 1 [1, 1, 1] 1 * g [1, 1, 1, 1]))) := by
  rw [expectFrom_of_nonterminal _ _ _ (nt236 (by decide) 0 (by decide)), Fin.sum_univ_two]
  simp (disch := decide) only [moveProb_toSimultaneous, p236_a, List.nil_append, exp236_term]
  rw [exp236_1]

/-- The payoffs of Figure 236.1: `pay236 i t z` is player `i`'s payoff at the terminal history
`z` when chance chose `ℓ` (`t = 0`) or `r` (`t = 1`). -/
def pay236 (i : Fin 2) (t : ℕ) : List (Fin 2) → ℝ
  | [0] => if t = 0 then 2 else 0
  | [1, 0] => if t = 0 then 0 else (if i = 0 then 1 else 0)
  | [1, 1, 0] => if t = 0 then 0 else 5
  | [1, 1, 1, 0] => if t = 0 then 0 else 1
  | [1, 1, 1, 1] => if t = 0 then (if i = 0 then 10 else -10) else 2
  | _ => 0

/-- **Example 236.1** (O&R, p. 236): the game of Figure 236.1 as a Bayesian extensive game with
observable actions (chance's move is player 1's type, `ℓ = 0` or `r = 1`, each with probability
`1/2`; player 2 has one type). -/
noncomputable def G236 : BEGOA form236.toSimultaneous exTypes where
  prior := exPrior
  prior_pos := exPrior_pos
  prior_sum := exPrior_sum
  payoff i θ z := pay236 i (θ 0) z

/-- Type `ℓ`. -/
def tl : exTypes 0 := ⟨0, by decide⟩
/-- Type `r`. -/
def tr : exTypes 0 := ⟨1, by decide⟩
/-- Player 2's type. -/
def wu : exTypes 1 := ⟨0, by decide⟩

theorem tl_val : (tl : ℕ) = 0 := rfl

theorem tr_val : (tr : ℕ) = 1 := rfl

theorem sum_ex0 (f : exTypes 0 → ℝ) : ∑ a, f a = f tl + f tr := sum_exTypes0 f

theorem sum_ex1 (f : exTypes 1 → ℝ) : ∑ a, f a = f wu := sum_exTypes1 f

theorem ex0_cases (t : exTypes 0) : t = tl ∨ t = tr := exTypes0_cases t

theorem ex1_eq (t : exTypes 1) : t = wu := exTypes1_eq t

variable (σ : (j : Fin 2) → exTypes j → List (Fin 2) → Fin 2 → ℝ)
  (μ : (j : Fin 2) → List (Fin 2) → exTypes j → ℝ)

/-- Player 1's payoff at `∅` in Figure 236.1. -/
theorem tp236_nil (s : List (Fin 2) → Fin 2 → ℝ) (t : exTypes 0) :
    typePayoff G236 fin236 σ μ 0 s t [] =
      μ 1 [] wu * (s [] 0 * pay236 0 t [0] + s [] 1 * (σ 1 wu [1] 0 * pay236 0 t [1, 0] +
        σ 1 wu [1] 1 * (s [1, 1] 0 * pay236 0 t [1, 1, 0] + s [1, 1] 1 *
          (σ 1 wu [1, 1, 1] 0 * pay236 0 t [1, 1, 1, 0] +
            σ 1 wu [1, 1, 1] 1 * pay236 0 t [1, 1, 1, 1])))) := by
  rw [typePayoff_fin_two_zero, sum_ex1, exp236_0]
  simp only [dev_zero_zero, dev_zero_one, prof2_one, prof2_zero, G236]

/-- Player 1's payoff after `(C, C)` in Figure 236.1. -/
theorem tp236_cc (s : List (Fin 2) → Fin 2 → ℝ) (t : exTypes 0) :
    typePayoff G236 fin236 σ μ 0 s t [1, 1] =
      μ 1 [1, 1] wu * (s [1, 1] 0 * pay236 0 t [1, 1, 0] + s [1, 1] 1 *
          (σ 1 wu [1, 1, 1] 0 * pay236 0 t [1, 1, 1, 0] +
            σ 1 wu [1, 1, 1] 1 * pay236 0 t [1, 1, 1, 1])) := by
  rw [typePayoff_fin_two_zero, sum_ex1, exp236_2]
  simp only [dev_zero_zero, dev_zero_one, prof2_one, prof2_zero, G236]

/-- Player 2's payoff at `I¹` in Figure 236.1. -/
theorem tp236_c (s : List (Fin 2) → Fin 2 → ℝ) :
    typePayoff G236 fin236 σ μ 1 s wu [1] =
      μ 0 [1] tl * (s [1] 0 * pay236 1 tl [1, 0] + s [1] 1 * (σ 0 tl [1, 1] 0 *
        pay236 1 tl [1, 1, 0] + σ 0 tl [1, 1] 1 * (s [1, 1, 1] 0 * pay236 1 tl [1, 1, 1, 0] +
          s [1, 1, 1] 1 * pay236 1 tl [1, 1, 1, 1]))) +
      μ 0 [1] tr * (s [1] 0 * pay236 1 tr [1, 0] + s [1] 1 * (σ 0 tr [1, 1] 0 *
        pay236 1 tr [1, 1, 0] + σ 0 tr [1, 1] 1 * (s [1, 1, 1] 0 * pay236 1 tr [1, 1, 1, 0] +
          s [1, 1, 1] 1 * pay236 1 tr [1, 1, 1, 1]))) := by
  rw [typePayoff_fin_two_one, sum_ex0, exp236_1, exp236_1]
  simp only [dev_one_one, dev_one_zero, prof2_zero, G236]

/-- Player 2's payoff at `I²` in Figure 236.1. -/
theorem tp236_ccc (s : List (Fin 2) → Fin 2 → ℝ) :
    typePayoff G236 fin236 σ μ 1 s wu [1, 1, 1] =
      μ 0 [1, 1, 1] tl * (s [1, 1, 1] 0 * pay236 1 tl [1, 1, 1, 0] +
        s [1, 1, 1] 1 * pay236 1 tl [1, 1, 1, 1]) +
      μ 0 [1, 1, 1] tr * (s [1, 1, 1] 0 * pay236 1 tr [1, 1, 1, 0] +
        s [1, 1, 1] 1 * pay236 1 tr [1, 1, 1, 1]) := by
  rw [typePayoff_fin_two_one, sum_ex0, exp236_3, exp236_3]
  simp only [dev_one_one, prof2_zero, G236]

theorem n236_0 : form236.toSimultaneous.form.IsNonterminal [] := nt236 (by decide) 0 (by decide)
theorem n236_1 : form236.toSimultaneous.form.IsNonterminal [1] :=
  nt236 (by decide) 0 (by decide)
theorem n236_2 : form236.toSimultaneous.form.IsNonterminal [1, 1] :=
  nt236 (by decide) 0 (by decide)
theorem n236_3 : form236.toSimultaneous.form.IsNonterminal [1, 1, 1] :=
  nt236 (by decide) 0 (by decide)

omit σ μ in
theorem mem236_act {h : List (Fin 2)} (a : Fin 2) (ha : h ++ [a] ∈ hist236)
    (i : Fin 2) : a ∈ form236.toSimultaneous.actionSetOf i h :=
  (mem_actionSetOf_toSimultaneous form236).mpr (mem236.mpr ha)

variable {σ μ}

/-- Behavioral strategies in Figure 236.1 (two actions after every nonterminal history). -/
theorem bh236 (hP : IsPBE G236 fin236 σ μ) (i : Fin 2) (t : exTypes i) {h : List (Fin 2)}
    (hn : form236.toSimultaneous.form.IsNonterminal h) (hp : form236.player h = i) :
    0 ≤ σ i t h 0 ∧ 0 ≤ σ i t h 1 ∧ σ i t h 0 + σ i t h 1 = 1 := by
  obtain ⟨h0, -, h1⟩ := hP.behav i t h hn hp.symm
  rw [Fin.sum_univ_two] at h1
  exact ⟨h0 0, h0 1, h1⟩

/-- Player 2 has one type: the beliefs about him are `1`. -/
theorem m1_236 (hP : IsPBE G236 fin236 σ μ) {h : List (Fin 2)}
    (hn : form236.toSimultaneous.form.IsNonterminal h) : μ 1 h wu = 1 := by
  have := (hP.beliefs 1 h hn).2
  rwa [sum_ex1] at this

/-- The beliefs about player 1 are probabilities. -/
theorem ma236 (hP : IsPBE G236 fin236 σ μ) {h : List (Fin 2)}
    (hn : form236.toSimultaneous.form.IsNonterminal h) :
    0 ≤ μ 0 h tl ∧ 0 ≤ μ 0 h tr ∧ μ 0 h tl + μ 0 h tr = 1 := by
  obtain ⟨h0, h1⟩ := hP.beliefs 0 h hn
  rw [sum_ex0] at h1
  exact ⟨h0 _, h0 _, h1⟩

/-- Step 1: type `r` chooses `X` after `(r, C, C)` (`5` against at most `2`). -/
theorem pbe236_r_cc (hP : IsPBE G236 fin236 σ μ) : σ 0 tr [1, 1] 1 = 0 := by
  obtain ⟨-, cr2, sr2⟩ := bh236 hP 0 tr n236_2 rfl
  obtain ⟨q0, q1, sq⟩ := bh236 hP 1 wu n236_3 rfl
  have S1 := hP.seqRational [1, 1] n236_2 0 rfl tr _
    (isBehavStrategy_pureAt (hP.behav 0 tr) [1, 1] (mem236_act 0 (by decide) 0))
  rw [tp236_cc, tp236_cc, m1_236 hP n236_2] at S1
  simp only [Fin.isValue, ↓reduceIte, pay236, ↓dreduceIte, tr_val, one_ne_zero, one_mul, mul_one,
    zero_mul, add_zero] at S1
  have h2 : σ 0 tr [1, 1] 1 * (σ 1 wu [1, 1, 1] 0 + σ 1 wu [1, 1, 1] 1 * 2) ≤
      σ 0 tr [1, 1] 1 * 2 := mul_le_mul_of_nonneg_left (by linarith) cr2
  nlinarith

/-- Step 2: type `r` chooses `C` at the start (`C` gives at least `1`, `X` gives `0`). -/
theorem pbe236_r_nil (hP : IsPBE G236 fin236 σ μ) : σ 0 tr [] 1 = 1 := by
  obtain ⟨xr0, cr0, sr0⟩ := bh236 hP 0 tr n236_0 rfl
  obtain ⟨p0, p1, sp⟩ := bh236 hP 1 wu n236_1 rfl
  have hcr2 := pbe236_r_cc hP
  have hxr2 : σ 0 tr [1, 1] 0 = 1 := by
    obtain ⟨-, -, sr2⟩ := bh236 hP 0 tr n236_2 rfl
    linarith
  have S2 := hP.seqRational [] n236_0 0 rfl tr _
    (isBehavStrategy_pureAt (hP.behav 0 tr) [] (mem236_act 1 (by decide) 0))
  rw [tp236_nil, tp236_nil, m1_236 hP n236_0] at S2
  simp only [↓reduceIte, Fin.isValue, zero_ne_one, pay236, ↓dreduceIte, tr_val, one_ne_zero,
    mul_zero, mul_one, reduceCtorEq, hxr2, one_mul, hcr2, zero_mul, add_zero, zero_add] at S2
  have hW : 1 ≤ σ 1 wu [1] 0 + σ 1 wu [1] 1 * 5 := by linarith
  have hc1 : σ 0 tr [] 1 ≤ 1 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hW (sub_nonneg.2 hc1)]

/-- Step 3: after `(ℓ, C, C)`, if player 2 chooses `C` at `I²` with positive probability then
type `ℓ` chooses `C` (`10 q` against `0`). -/
theorem pbe236_l_cc (hP : IsPBE G236 fin236 σ μ) :
    σ 0 tl [1, 1] 1 * σ 1 wu [1, 1, 1] 1 = σ 1 wu [1, 1, 1] 1 := by
  obtain ⟨xl2, cl2, sl2⟩ := bh236 hP 0 tl n236_2 rfl
  obtain ⟨-, q1, -⟩ := bh236 hP 1 wu n236_3 rfl
  have S3 := hP.seqRational [1, 1] n236_2 0 rfl tl _
    (isBehavStrategy_pureAt (hP.behav 0 tl) [1, 1] (mem236_act 1 (by decide) 0))
  rw [tp236_cc, tp236_cc, m1_236 hP n236_2] at S3
  simp only [Fin.isValue, ↓reduceIte, zero_ne_one, pay236, ↓dreduceIte, tl_val, mul_zero, zero_add,
    one_mul] at S3
  have : σ 0 tl [1, 1] 1 * σ 1 wu [1, 1, 1] 1 ≤ σ 1 wu [1, 1, 1] 1 :=
    mul_le_of_le_one_left q1 (by linarith)
  nlinarith

/-- Step 4: type `ℓ`'s two comparisons at the start (`X` gives `2`, `C` gives `10 p q`). -/
theorem pbe236_l_nil (hP : IsPBE G236 fin236 σ μ) :
    2 ≤ 2 * σ 0 tl [] 0 + 10 * (σ 0 tl [] 1 * σ 1 wu [1] 1 * σ 1 wu [1, 1, 1] 1) ∧
      10 * (σ 1 wu [1] 1 * σ 1 wu [1, 1, 1] 1) ≤
        2 * σ 0 tl [] 0 + 10 * (σ 0 tl [] 1 * σ 1 wu [1] 1 * σ 1 wu [1, 1, 1] 1) := by
  have hq := pbe236_l_cc hP
  have S4a := hP.seqRational [] n236_0 0 rfl tl _
    (isBehavStrategy_pureAt (hP.behav 0 tl) [] (mem236_act 0 (by decide) 0))
  have S4b := hP.seqRational [] n236_0 0 rfl tl _
    (isBehavStrategy_pureAt (hP.behav 0 tl) [] (mem236_act 1 (by decide) 0))
  rw [tp236_nil, tp236_nil, m1_236 hP n236_0] at S4a S4b
  simp only [↓reduceIte, Fin.isValue, pay236, ↓dreduceIte, tl_val, one_mul, one_ne_zero, mul_zero,
    reduceCtorEq, zero_add, zero_mul, add_zero, zero_ne_one] at S4a S4b
  have hK : σ 0 tl [] 1 * σ 1 wu [1] 1 *
      (σ 0 tl [1, 1] 1 * σ 1 wu [1, 1, 1] 1 - σ 1 wu [1, 1, 1] 1) = 0 := by
    rw [hq, sub_self, mul_zero]
  have hK' : σ 1 wu [1] 1 * (σ 0 tl [1, 1] 1 * σ 1 wu [1, 1, 1] 1 - σ 1 wu [1, 1, 1] 1) = 0 := by
    rw [hq, sub_self, mul_zero]
  exact ⟨by linarith, by linarith⟩

/-- Step 5: Bayesian updating after `(C)` (type `r` chooses `C`):
`µ(ℓ | C) = c_ℓ / (c_ℓ + 1)`. -/
theorem pbe236_bayes1 (hP : IsPBE G236 fin236 σ μ) :
    μ 0 [1] tl * (σ 0 tl [] 1 + 1) = σ 0 tl [] 1 := by
  obtain ⟨-, cl0, -⟩ := bh236 hP 0 tl n236_0 rfl
  have hcr0 := pbe236_r_nil hP
  have hinit : μ 0 [] = exPrior 0 := hP.correctInitial 0
  have hl0 : μ 0 [] tl = 1 / 2 := by rw [hinit]; simp [exPrior]
  have hr0 : μ 0 [] tr = 1 / 2 := by rw [hinit]; simp [exPrior]
  have hcomp : ∀ a : Fin 2, form236.toSimultaneous.comp 0 a = a := fun _ => rfl
  have hr0pos : 0 < μ 0 [] tr := by rw [hr0]; norm_num
  have hσr : 0 < σ 0 tr [] (form236.toSimultaneous.comp 0 1) := by rw [hcomp, hcr0]; norm_num
  have S5 := hP.bayes [] 1 (mem236.mpr (by decide)) 0 rfl ⟨tr, hr0pos, hσr⟩ tl
  rw [sum_ex0, hcomp, hl0, hr0, hcr0] at S5
  have e : μ 0 [1] tl = σ 0 tl [] 1 * (1 / 2) / (σ 0 tl [] 1 * (1 / 2) + 1 * (1 / 2)) := S5
  have hden : 0 < σ 0 tl [] 1 * (1 / 2) + 1 * (1 / 2) := by linarith
  rw [e, div_mul_eq_mul_div, div_eq_iff hden.ne']
  ring

/-- Step 6: player 2's comparisons at `I²` (`X` gives `1 - m`, `C` gives `2 - 12 m`, where `m`
is the probability of `ℓ`). -/
theorem pbe236_I2 (hP : IsPBE G236 fin236 σ μ) :
    0 ≤ σ 1 wu [1, 1, 1] 1 * (1 - 11 * μ 0 [1, 1, 1] tl) ∧
      (1 - 11 * μ 0 [1, 1, 1] tl) * (1 - σ 1 wu [1, 1, 1] 1) ≤ 0 := by
  obtain ⟨-, -, sq⟩ := bh236 hP 1 wu n236_3 rfl
  obtain ⟨-, -, sm⟩ := ma236 hP n236_3
  have S8a := hP.seqRational [1, 1, 1] n236_3 1 rfl wu _
    (isBehavStrategy_pureAt (hP.behav 1 wu) [1, 1, 1] (mem236_act 0 (by decide) 1))
  have S8b := hP.seqRational [1, 1, 1] n236_3 1 rfl wu _
    (isBehavStrategy_pureAt (hP.behav 1 wu) [1, 1, 1] (mem236_act 1 (by decide) 1))
  rw [tp236_ccc, tp236_ccc] at S8a S8b
  simp only [Fin.isValue, ↓reduceIte, pay236, ↓dreduceIte, tl_val, mul_zero, one_ne_zero, mul_neg,
    zero_mul, neg_zero, add_zero, tr_val, mul_one, zero_add, le_neg_add_iff_add_le, zero_ne_one,
    one_mul] at S8a S8b
  have hr : μ 0 [1, 1, 1] tr = 1 - μ 0 [1, 1, 1] tl := by linarith
  have hq0 : σ 1 wu [1, 1, 1] 0 = 1 - σ 1 wu [1, 1, 1] 1 := by linarith
  rw [hr, hq0] at S8a S8b
  exact ⟨by linarith, by linarith⟩

/-- Step 7: player 2's comparison at `I¹` (`X` gives `0`, `C` gives
`5 µ(r) - 10 µ(ℓ) c_ℓ q`, type `r` choosing `X` after `(r, C, C)`). -/
theorem pbe236_I1 (hP : IsPBE G236 fin236 σ μ) :
    (1 - σ 1 wu [1] 1) *
      (5 * μ 0 [1] tr - 10 * (μ 0 [1] tl * (σ 0 tl [1, 1] 1 * σ 1 wu [1, 1, 1] 1))) ≤ 0 := by
  have hcr2 := pbe236_r_cc hP
  have hxr2 : σ 0 tr [1, 1] 0 = 1 := by
    obtain ⟨-, -, sr2⟩ := bh236 hP 0 tr n236_2 rfl
    linarith
  obtain ⟨-, -, sp⟩ := bh236 hP 1 wu n236_1 rfl
  have S9 := hP.seqRational [1] n236_1 1 rfl wu _
    (isBehavStrategy_pureAt (hP.behav 1 wu) [1] (mem236_act 1 (by decide) 1))
  rw [tp236_c, tp236_c] at S9
  simp only [Fin.isValue, ↓reduceIte, zero_ne_one, pay236, ↓dreduceIte, tl_val, mul_zero,
    List.cons.injEq, reduceCtorEq, and_false, one_ne_zero, mul_neg, zero_add, one_mul, tr_val, hxr2,
    hcr2, mul_one, zero_mul, add_zero, le_neg_add_iff_add_le] at S9
  linarith

/-- Step 8: if type `ℓ` has positive probability at `I¹` and chooses `C` after `(ℓ, C, C)`,
Bayesian updating makes player 2 sure of `ℓ` at `I²`. -/
theorem pbe236_bayes2 (hP : IsPBE G236 fin236 σ μ) (hapos : 0 < μ 0 [1] tl)
    (hcl2 : σ 0 tl [1, 1] 1 = 1) : μ 0 [1, 1, 1] tl = 1 := by
  have hcr2 := pbe236_r_cc hP
  have hcomp : ∀ a : Fin 2, form236.toSimultaneous.comp 0 a = a := fun _ => rfl
  have S6 : μ 0 [1, 1] = μ 0 [1] :=
    (hP.actionDetermined [1] 1 (mem236.mpr (by decide))).1 0 (by
      rw [mem_players_toSimultaneous]; decide)
  have hl11 : 0 < μ 0 [1, 1] tl := by rw [S6]; exact hapos
  have hσl : 0 < σ 0 tl [1, 1] (form236.toSimultaneous.comp 0 1) := by
    rw [hcomp, hcl2]; norm_num
  have S7 := hP.bayes [1, 1] 1 (mem236.mpr (by decide)) 0 rfl ⟨tl, hl11, hσl⟩ tl
  rw [sum_ex0, S6, hcomp, hcl2, hcr2] at S7
  have e : μ 0 [1, 1, 1] tl = 1 * μ 0 [1] tl / (1 * μ 0 [1] tl + 0 * μ 0 [1] tr) := S7
  rw [e, zero_mul, add_zero, div_self (mul_ne_zero one_ne_zero hapos.ne')]

/-- **Example 236.1** (O&R, p. 236), for perfect Bayesian equilibria. In every PBE of the game
of Figure 236.1: player 1 chooses `C` after `r`; `X` after `(r, C, C)`; player 2 chooses `C` at
`I¹`; `X` with probability at least `4/5` at `I²`; player 1 chooses `X` after `ℓ`; player 2's
belief at `I¹` puts probability `1` on `r`, and at `I²` probability at least `1/11` on `ℓ`. -/
theorem example_236_1_pbe (hP : IsPBE G236 fin236 σ μ) :
    σ 0 tr [] 1 = 1 ∧ σ 0 tr [1, 1] 0 = 1 ∧ σ 1 wu [1] 1 = 1 ∧ 4 / 5 ≤ σ 1 wu [1, 1, 1] 0 ∧
      σ 0 tl [] 0 = 1 ∧ μ 0 [1] tr = 1 ∧ 1 / 11 ≤ μ 0 [1, 1, 1] tl := by
  obtain ⟨-, cl0, sl0⟩ := bh236 hP 0 tl n236_0 rfl
  obtain ⟨-, -, sr2⟩ := bh236 hP 0 tr n236_2 rfl
  obtain ⟨p0, p1, sp⟩ := bh236 hP 1 wu n236_1 rfl
  obtain ⟨q0, q1, sq⟩ := bh236 hP 1 wu n236_3 rfl
  obtain ⟨a0, -, sa⟩ := ma236 hP n236_1
  have hcr2 := pbe236_r_cc hP
  have hcr0 := pbe236_r_nil hP
  have hq := pbe236_l_cc hP
  obtain ⟨L4a, L4b⟩ := pbe236_l_nil hP
  have ha := pbe236_bayes1 hP
  obtain ⟨L6a, L6b⟩ := pbe236_I2 hP
  have L7 := pbe236_I1 hP
  have hcl0 : σ 0 tl [] 1 = 0 := by
    by_cases hqpos : 0 < σ 1 wu [1, 1, 1] 1
    · have hcl2 : σ 0 tl [1, 1] 1 = 1 :=
        mul_right_cancel₀ hqpos.ne' (hq.trans (one_mul _).symm)
      by_contra hne
      have hcl0pos : 0 < σ 0 tl [] 1 := lt_of_le_of_ne cl0 (Ne.symm hne)
      have hapos : 0 < μ 0 [1] tl := by nlinarith
      have hm1 := pbe236_bayes2 hP hapos hcl2
      rw [hm1] at L6a
      linarith
    · have hq0 : σ 1 wu [1, 1, 1] 1 = 0 := le_antisymm (not_lt.mp hqpos) q1
      rw [hq0] at L4a
      linarith
  have hal : μ 0 [1] tl = 0 := by
    rw [hcl0] at ha
    linarith
  have har : μ 0 [1] tr = 1 := by linarith
  have hp1 : σ 1 wu [1] 1 = 1 := by
    rw [hal, har] at L7
    linarith
  have hxl0 : σ 0 tl [] 0 = 1 := by linarith
  have hq15 : σ 1 wu [1, 1, 1] 1 ≤ 1 / 5 := by
    rw [hcl0, hp1, hxl0] at L4b
    linarith
  have hm : 1 / 11 ≤ μ 0 [1, 1, 1] tl := by
    by_contra hlt'
    have hlt := not_le.mp hlt'
    nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - 11 * μ 0 [1, 1, 1] tl)
      (by linarith : (0 : ℝ) < 1 - σ 1 wu [1, 1, 1] 1)]
  exact ⟨hcr0, by linarith, hp1, by linarith, hxl0, har, hm⟩

/-! ### Sequential equilibria -/

/-- Sequential equilibria of the associated game of Figure 236.1 exist (project 11's existence
theorem, `claim_12_2_k`; the associated game has perfect recall and chance has full support),
and hence (Proposition 234.1) so do perfect Bayesian equilibria. -/
theorem example_236_1_exists :
    (∃ β μ, IsSeqEquilibrium (assocForm G236) (assoc_finite G236 fin236) (assoc_h0 G236)
      (assocPayoff G236) β μ) ∧ ∃ σ μ, IsPBE G236 fin236 σ μ := by
  obtain ⟨β, μ, hSE⟩ := claim_12_2_k (assocForm G236) (assoc_finite G236 fin236)
    (assoc_h0 G236) (assocPayoff G236) (assoc_hasPerfectRecall G236)
    (assoc_chanceFullSupport G236)
  obtain ⟨σ, -, μ', -, -, hP⟩ := proposition_234_1 G236 fin236 hSE
  exact ⟨⟨β, μ, hSE⟩, σ, μ', hP⟩

/-- **Example 236.1** (O&R, p. 236). In every sequential equilibrium `(β, µ)` of the game of
Figure 236.1 (the associated game of `G236`): for the type-indexed strategies `σ` of `β`
(`βᵢ(I(θᵢ, h)) = σᵢ(θᵢ)(h)`) player 1 chooses `C` after `r` and `X` after `(r, C, C)`, player 2
chooses `C` at `I¹` and `X` with probability at least `4/5` at `I²`, player 1 chooses `X` after
`ℓ`; player 2's belief at `I¹` assigns probability `1` to `(r, C)` and at `I²` probability at
least `1/11` to `(ℓ, C, C, C)`. -/
theorem example_236_1 {β : (j : Fin 2) → (assocForm G236).InfoSet j → AssocAct exTypes (Fin 2) → ℝ}
    {μ : (j : Fin 2) → (assocForm G236).InfoSet j → List (AssocAct exTypes (Fin 2)) → ℝ}
    (hSE : IsSeqEquilibrium (assocForm G236) (assoc_finite G236 fin236) (assoc_h0 G236)
      (assocPayoff G236) β μ) :
    (∀ σ : (j : Fin 2) → exTypes j → List (Fin 2) → Fin 2 → ℝ,
      (∀ i, assocBehav G236 σ i = β i) →
        σ 0 tr [] 1 = 1 ∧ σ 0 tr [1, 1] 0 = 1 ∧ σ 1 wu [1] 1 = 1 ∧
          4 / 5 ≤ σ 1 wu [1, 1, 1] 0 ∧ σ 0 tl [] 0 = 1) ∧
    (∀ S : (assocForm G236).InfoSet 1, assocHist (prof2 tr wu) [1] ∈ S.1 →
      μ 1 S (assocHist (prof2 tr wu) [1]) = 1) ∧
    (∀ S : (assocForm G236).InfoSet 1, assocHist (prof2 tl wu) [1, 1, 1] ∈ S.1 →
      1 / 11 ≤ μ 1 S (assocHist (prof2 tl wu) [1, 1, 1])) := by
  obtain ⟨σ0, hσ0, μ', -, hμ, hP⟩ := proposition_234_1 G236 fin236 hSE
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := example_236_1_pbe hP
  have he : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  refine ⟨fun σ hσ => ?_, fun S hS => ?_, fun S hS => ?_⟩
  · have hag : ∀ i t h, form236.IsNonterminal h → form236.player h = i →
        σ i t h = σ0 i t h := fun i =>
      (assocBehav_eq_iff G236 σ σ0 i).mp ((hσ i).trans (hσ0 i).symm)
    rw [hag 0 tr [] n236_0 rfl, hag 0 tr [1, 1] n236_2 rfl, hag 1 wu [1] n236_1 rfl,
      hag 1 wu [1, 1, 1] n236_3 rfl, hag 0 tl [] n236_0 rfl]
    exact ⟨h1, h2, h3, h4, h5⟩
  · rw [hμ 1 S _ _ hS, he, Finset.prod_singleton, prof2_zero]
    exact h6
  · rw [hμ 1 S _ _ hS, he, Finset.prod_singleton, prof2_zero]
    exact h7

/-! ### The "no reversal" refinement -/

/-- **Claim** (O&R, §12.3, p. 236), definition. The common beliefs `µ` *never reverse a type
exclusion*: if at some (nonterminal) history `h` the players other than `i` conclude that `i`
is certainly not of type `θᵢ` (`µᵢ(h)(θᵢ) = 0`), then `µᵢ(h')(θᵢ) = 0` at every later
(nonterminal) history `h'`. -/
def NoReversal {N X : Type*} {B : N → Type*} {Θ : N → Type*} (F : SimultaneousGameForm N X B)
    (μ : (j : N) → List X → Θ j → ℝ) : Prop :=
  ∀ i (t : Θ i) h h', F.form.IsNonterminal h → F.form.IsNonterminal h' → h <+: h' →
    μ i h t = 0 → μ i h' t = 0

/-- The refinement of perfect Bayesian equilibrium by "no reversal" (O&R, p. 236; used in
Osborne and Rubinstein (1990, pp. 96-97)). -/
def IsPBENoReversal {N X : Type*} {B : N → Type*} {Θ : N → Type*} [Fintype N] [DecidableEq N]
    [∀ j, Fintype (B j)] [∀ i, Fintype (Θ i)] {F : SimultaneousGameForm N X B} (G : BEGOA F Θ)
    (hfin : F.form.H.Finite) (σ : (j : N) → Θ j → List X → B j → ℝ)
    (μ : (j : N) → List X → Θ j → ℝ) : Prop :=
  IsPBE G hfin σ μ ∧ NoReversal F μ

/-- **Claim** (O&R, §12.3, p. 236). The refined notion: a perfect Bayesian equilibrium in which,
once the players other than `i` conclude that `i` is certainly not of type `θᵢ`, they never
subsequently reverse this conclusion. -/
theorem claim_12_3_l {N X : Type*} {B : N → Type*} {Θ : N → Type*} [Fintype N] [DecidableEq N]
    [∀ j, Fintype (B j)] [∀ i, Fintype (Θ i)] {F : SimultaneousGameForm N X B} (G : BEGOA F Θ)
    (hfin : F.form.H.Finite) (σ : (j : N) → Θ j → List X → B j → ℝ)
    (μ : (j : N) → List X → Θ j → ℝ) :
    IsPBENoReversal G hfin σ μ ↔ IsPBE G hfin σ μ ∧
      ∀ i (t : Θ i) h h', F.form.IsNonterminal h → F.form.IsNonterminal h' → h <+: h' →
        μ i h t = 0 → μ i h' t = 0 :=
  Iff.rfl

/-- **Claim** (O&R, §12.3, p. 236). There are games in which no perfect Bayesian equilibrium
satisfies the no-reversal refinement: the game of Figure 236.1 has perfect Bayesian
equilibria, and in every one of them player 2 assigns probability `0` to type `ℓ` (the
history `(ℓ, C)`) at `I¹` but positive probability to `ℓ` (the history `(ℓ, C, C, C)`) at the
later information set `I²`. -/
theorem claim_12_3_m :
    (∃ σ μ, IsPBE G236 fin236 σ μ) ∧
      ∀ σ μ, IsPBE G236 fin236 σ μ →
        μ 0 [1] tl = 0 ∧ 0 < μ 0 [1, 1, 1] tl ∧ ¬ IsPBENoReversal G236 fin236 σ μ := by
  refine ⟨example_236_1_exists.2, fun σ μ hP => ?_⟩
  obtain ⟨-, -, -, -, -, h6, h7⟩ := example_236_1_pbe hP
  have hs := (hP.beliefs 0 [1] n236_1).2
  rw [sum_ex0, h6] at hs
  have h0 : μ 0 [1] tl = 0 := by linarith
  have hpos : 0 < μ 0 [1, 1, 1] tl := lt_of_lt_of_le (by norm_num) h7
  refine ⟨h0, hpos, fun ⟨_, hNR⟩ => ?_⟩
  have := hNR 0 tl [1] [1, 1, 1] n236_1 n236_3 ⟨[1, 1], rfl⟩ h0
  linarith

/-- **Claim** (O&R, §12.3, p. 236, caption of Figure 236.1). In all sequential equilibria of the
game of Figure 236.1 (which exist), player 2 believes at his first information set `I¹` that
chance chose `r` with certainty, but believes at his second information set `I²` that there is
a positive probability that chance chose `ℓ`. -/
theorem claim_12_3_n :
    (∃ β μ, IsSeqEquilibrium (assocForm G236) (assoc_finite G236 fin236) (assoc_h0 G236)
      (assocPayoff G236) β μ) ∧
    ∀ β μ, IsSeqEquilibrium (assocForm G236) (assoc_finite G236 fin236) (assoc_h0 G236)
      (assocPayoff G236) β μ →
      (∀ S : (assocForm G236).InfoSet 1, assocHist (prof2 tr wu) [1] ∈ S.1 →
        μ 1 S (assocHist (prof2 tr wu) [1]) = 1) ∧
      (∀ S : (assocForm G236).InfoSet 1, assocHist (prof2 tl wu) [1, 1, 1] ∈ S.1 →
        0 < μ 1 S (assocHist (prof2 tl wu) [1, 1, 1])) := by
  refine ⟨example_236_1_exists.1, fun β μ hSE => ⟨(example_236_1 hSE).2.1, fun S hS => ?_⟩⟩
  exact lt_of_lt_of_le (by norm_num) ((example_236_1 hSE).2.2 S hS)

end OR.PerfectBayesian
