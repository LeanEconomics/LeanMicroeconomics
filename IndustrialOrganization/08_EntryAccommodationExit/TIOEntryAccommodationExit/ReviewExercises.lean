/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOEntryAccommodationExit.StackelbergSpenceDixit
import TIOEntryAccommodationExit.Applications

/-!
# Review Exercises for Chapter 8

Tirole, Review Exercises 28, 29, 30, 32, 33 and 34 (pp. 468–469), the review exercises whose
first tag is `[8]`.

* Exercise 28 (three-firm sequential quantity game, `C(q) = 5 + 2q`, `P = 18 − Q`):
  `IsSeqSPE3` (subgame perfection, three movers), the bridge to the Stackelberg game
  (`review_exercise_28_b`, via `IsStackelbergSPE`). If the fixed cost `5` is unavoidable
  (`C(0) = 5`) the subgame-perfect outcome is `(8, 4, 2)` and it is unique
  (`review_exercise_28_a`); if it is avoidable (`C(0) = 0`), firm 1 deters both rivals with
  `q₁ = 16 − 2√5` (`review_exercise_28_a_avoidable`, with indifferent followers staying out).
* Exercise 29: (i) via `figure_8_10`; (ii)(a) via `exercise_8_8` (false); (ii)(c) via
  `tax_clientele` (ambiguous); (ii)(d) via `claim_8_4_b` (true).
* Exercise 30 (`Dᵢ = 1 − 2pᵢ + pⱼ`): (i) in the perfect equilibrium the incumbent does not
  invest; (ii) with unobserved investment, investing is an equilibrium and not investing is not;
  (iii) investment lowers the entrant's profit from `8/25` to `2/9`.
* Exercise 33(ii): the Areeda–Turner test as a predicate, and its average-variable-cost proxy
  disagreeing with it under increasing marginal cost.
* Exercises 29(ii)(b), 33(iv) and 34 are verbal (source map); 30(iii) (timing), 32 and
  33(i), (iii) are made precise in `ReviewExercisesPrecise`.
-/

namespace TIO.EntryAccommodationExit

/-! ## Exercise 28 -/

/-- **Subgame perfection with three sequential movers** (Tirole, Review Exercise 28, p. 468):
firm 1 chooses `q₁`, firm 2 observes it and plays `s₂`, firm 3 observes both and plays `s₃`;
`Pᵢ(q₁, q₂, q₃)` is firm `i`'s payoff. Each strategy is a best response at every history. -/
def IsSeqSPE3 {A : Type*} (P₁ P₂ P₃ : A → A → A → ℝ) (q₁ : A) (s₂ : A → A) (s₃ : A → A → A) :
    Prop :=
  (∀ a b c, P₃ a b c ≤ P₃ a b (s₃ a b)) ∧
    (∀ a b, P₂ a b (s₃ a b) ≤ P₂ a (s₂ a) (s₃ a (s₂ a))) ∧
    ∀ a, P₁ a (s₂ a) (s₃ a (s₂ a)) ≤ P₁ q₁ (s₂ q₁) (s₃ q₁ (s₂ q₁))

/-- **Review Exercise 28 (b)** (Tirole, p. 468): the game extends the Stackelberg duopoly. With
a dummy third firm (payoff `0`, its move irrelevant to the others) subgame perfection in the
three-firm game is exactly `IsStackelbergSPE` (Ch 8, §8.2). -/
theorem review_exercise_28_b {A : Type*} (P₁ P₂ : A → A → ℝ) (x q₁ : A) (s₂ : A → A) :
    IsSeqSPE3 (fun a b _ => P₁ a b) (fun a b _ => P₂ a b) (fun _ _ _ => 0) q₁ s₂
        (fun _ _ => x) ↔ IsStackelbergSPE P₁ P₂ q₁ s₂ := by
  unfold IsSeqSPE3 IsStackelbergSPE
  simp

/-- Fixed cost unavoidable: `C(q) = 5 + 2q` for all `q ≥ 0`. -/
def rxCostA (q : ℝ) : ℝ := 5 + 2 * q

/-- Fixed cost avoidable: `C(0) = 0`, `C(q) = 5 + 2q` for `q > 0`. -/
noncomputable def rxCostB (q : ℝ) : ℝ := if q = 0 then 0 else 5 + 2 * q

/-- Firm 1's profit `q₁(18 − Q) − C(q₁)`. -/
def rxP₁ (C : ℝ → ℝ) (a b c : SDCap) : ℝ := a.1 * (18 - (a.1 + b.1 + c.1)) - C a.1

/-- Firm 2's profit `q₂(18 − Q) − C(q₂)`. -/
def rxP₂ (C : ℝ → ℝ) (a b c : SDCap) : ℝ := b.1 * (18 - (a.1 + b.1 + c.1)) - C b.1

/-- Firm 3's profit `q₃(18 − Q) − C(q₃)`. -/
def rxP₃ (C : ℝ → ℝ) (a b c : SDCap) : ℝ := c.1 * (18 - (a.1 + b.1 + c.1)) - C c.1

/-- Firm 3's best response, unavoidable fixed cost: `max((16 − q₁ − q₂)/2, 0)`. -/
noncomputable def rxs₃A (a b : SDCap) : SDCap :=
  ⟨max ((16 - a.1 - b.1) / 2) 0, le_max_right _ _⟩

/-- Firm 2's strategy, unavoidable fixed cost: `max((16 − q₁)/2, 0)`. -/
noncomputable def rxs₂A (a : SDCap) : SDCap := ⟨max ((16 - a.1) / 2) 0, le_max_right _ _⟩

theorem rx_eq_of_sq {x y : ℝ} (h : (x - y) ^ 2 ≤ 0) : x = y := by
  have := (pow_eq_zero_iff (n := 2) two_ne_zero).1 (le_antisymm h (sq_nonneg _))
  linarith

theorem rx3A_bound (a b c : SDCap) :
    rxP₃ rxCostA a b c ≤ rxP₃ rxCostA a b (rxs₃A a b) - (c.1 - (rxs₃A a b).1) ^ 2 := by
  obtain ⟨c, hc⟩ := c
  have hv : (rxs₃A a b).1 = max ((16 - a.1 - b.1) / 2) 0 := rfl
  simp only [rxP₃, rxCostA]
  rw [hv]
  rcases le_total 0 (16 - a.1 - b.1) with h | h
  · rw [max_eq_left (by linarith)]; nlinarith
  · rw [max_eq_right (by linarith)]; nlinarith [mul_nonneg hc (by linarith : 0 ≤ -(16 - a.1 - b.1))]

theorem rx2A_bound (a b : SDCap) :
    rxP₂ rxCostA a b (rxs₃A a b) ≤
      rxP₂ rxCostA a (rxs₂A a) (rxs₃A a (rxs₂A a)) - (b.1 - (rxs₂A a).1) ^ 2 / 2 := by
  obtain ⟨b, hb⟩ := b
  have hv2 : (rxs₂A a).1 = max ((16 - a.1) / 2) 0 := rfl
  have hv3 : ∀ y : SDCap, (rxs₃A a y).1 = max ((16 - a.1 - y.1) / 2) 0 := fun _ => rfl
  simp only [rxP₂, rxCostA]
  rw [hv3, hv3, hv2]
  dsimp only
  rcases le_total 0 (16 - a.1) with hA | hA
  · rw [max_eq_left (by linarith : 0 ≤ (16 - a.1) / 2),
      max_eq_left (by linarith : 0 ≤ (16 - a.1 - (16 - a.1) / 2) / 2)]
    rcases le_total 0 (16 - a.1 - b) with hR | hR
    · rw [max_eq_left (by linarith)]; nlinarith
    · rw [max_eq_right (by linarith)]; nlinarith [mul_nonneg hb (by linarith : 0 ≤ -(16 - a.1 - b))]
  · rw [max_eq_right (by linarith : (16 - a.1) / 2 ≤ 0),
      max_eq_right (by linarith : (16 - a.1 - 0) / 2 ≤ 0),
      max_eq_right (by linarith : (16 - a.1 - b) / 2 ≤ 0)]
    nlinarith [mul_nonneg hb (by linarith : 0 ≤ -(16 - a.1))]

theorem rx1A_bound (a : SDCap) :
    rxP₁ rxCostA a (rxs₂A a) (rxs₃A a (rxs₂A a)) ≤ 11 - (a.1 - 8) ^ 2 / 4 := by
  have hv2 : (rxs₂A a).1 = max ((16 - a.1) / 2) 0 := rfl
  have hv3 : (rxs₃A a (rxs₂A a)).1 = max ((16 - a.1 - (rxs₂A a).1) / 2) 0 := rfl
  simp only [rxP₁, rxCostA]
  rw [hv3, hv2]
  rcases le_total 0 (16 - a.1) with hA | hA
  · rw [max_eq_left (by linarith : 0 ≤ (16 - a.1) / 2),
      max_eq_left (by linarith : 0 ≤ (16 - a.1 - (16 - a.1) / 2) / 2)]
    nlinarith
  · rw [max_eq_right (by linarith : (16 - a.1) / 2 ≤ 0),
      max_eq_right (by linarith : (16 - a.1 - 0) / 2 ≤ 0)]
    nlinarith

/-- **Review Exercise 28 (a)** (Tirole, p. 468), fixed cost unavoidable (`C(0) = 5`). The
strategies `s₃ = max((16 − q₁ − q₂)/2, 0)`, `s₂ = max((16 − q₁)/2, 0)`, `q₁ = 8` form a
subgame-perfect equilibrium with outcome `(q₁, q₂, q₃) = (8, 4, 2)`, price `4` and profits
`11`, `3`, `−1`; every subgame-perfect equilibrium has this outcome. -/
theorem review_exercise_28_a :
    IsSeqSPE3 (rxP₁ rxCostA) (rxP₂ rxCostA) (rxP₃ rxCostA) ⟨8, by norm_num⟩ rxs₂A rxs₃A ∧
      (rxs₂A ⟨8, by norm_num⟩).1 = 4 ∧ (rxs₃A ⟨8, by norm_num⟩ (rxs₂A ⟨8, by norm_num⟩)).1 = 2 ∧
      rxP₁ rxCostA ⟨8, by norm_num⟩ (rxs₂A ⟨8, by norm_num⟩)
        (rxs₃A ⟨8, by norm_num⟩ (rxs₂A ⟨8, by norm_num⟩)) = 11 ∧
      rxP₂ rxCostA ⟨8, by norm_num⟩ (rxs₂A ⟨8, by norm_num⟩)
        (rxs₃A ⟨8, by norm_num⟩ (rxs₂A ⟨8, by norm_num⟩)) = 3 ∧
      rxP₃ rxCostA ⟨8, by norm_num⟩ (rxs₂A ⟨8, by norm_num⟩)
        (rxs₃A ⟨8, by norm_num⟩ (rxs₂A ⟨8, by norm_num⟩)) = -1 ∧
      ∀ q₁ s₂ s₃, IsSeqSPE3 (rxP₁ rxCostA) (rxP₂ rxCostA) (rxP₃ rxCostA) q₁ s₂ s₃ →
        q₁.1 = 8 ∧ (s₂ q₁).1 = 4 ∧ (s₃ q₁ (s₂ q₁)).1 = 2 := by
  have h2 : (rxs₂A ⟨8, by norm_num⟩).1 = 4 := by
    change max ((16 - 8) / 2) 0 = (4 : ℝ); norm_num
  have h3 : (rxs₃A ⟨8, by norm_num⟩ (rxs₂A ⟨8, by norm_num⟩)).1 = 2 := by
    change max ((16 - 8 - (rxs₂A ⟨8, by norm_num⟩).1) / 2) 0 = (2 : ℝ)
    rw [h2]; norm_num
  have h1v : rxP₁ rxCostA ⟨8, by norm_num⟩ (rxs₂A ⟨8, by norm_num⟩)
      (rxs₃A ⟨8, by norm_num⟩ (rxs₂A ⟨8, by norm_num⟩)) = 11 := by
    simp only [rxP₁, rxCostA]; rw [h2, h3]; norm_num
  have hspe : IsSeqSPE3 (rxP₁ rxCostA) (rxP₂ rxCostA) (rxP₃ rxCostA) ⟨8, by norm_num⟩ rxs₂A
      rxs₃A := by
    refine ⟨fun a b c => ?_, fun a b => ?_, fun a => ?_⟩
    · have := rx3A_bound a b c; nlinarith [sq_nonneg (c.1 - (rxs₃A a b).1)]
    · have := rx2A_bound a b; nlinarith [sq_nonneg (b.1 - (rxs₂A a).1)]
    · have := rx1A_bound a; nlinarith [sq_nonneg (a.1 - 8)]
  refine ⟨hspe, h2, h3, h1v, ?_, ?_, fun q₁ s₂ s₃ h => ?_⟩
  · simp only [rxP₂, rxCostA]; rw [h2, h3]; norm_num
  · simp only [rxP₃, rxCostA]; rw [h2, h3]; norm_num
  have e3 : s₃ = rxs₃A := by
    funext a b
    apply Subtype.ext
    have h' := h.1 a b (rxs₃A a b)
    have hb := rx3A_bound a b (s₃ a b)
    exact rx_eq_of_sq (by linarith)
  subst e3
  have e2 : s₂ = rxs₂A := by
    funext a
    apply Subtype.ext
    have h' := h.2.1 a (rxs₂A a)
    have hb := rx2A_bound a (s₂ a)
    exact rx_eq_of_sq (by nlinarith)
  subst e2
  have h' := h.2.2 ⟨8, by norm_num⟩
  rw [h1v] at h'
  have hb := rx1A_bound q₁
  have hq : q₁.1 = 8 := rx_eq_of_sq (by nlinarith)
  have hq' : q₁ = ⟨8, by norm_num⟩ := Subtype.ext hq
  subst hq'
  exact ⟨rfl, h2, h3⟩

/-- Firm 3's strategy, avoidable fixed cost: it enters with `(16 − q₁ − q₂)/2` iff this earns a
strictly positive profit (`16 − q₁ − q₂ > 2√5`), and stays out when indifferent. -/
noncomputable def rxs₃B (a b : SDCap) : SDCap :=
  ⟨if 2 * Real.sqrt 5 < 16 - a.1 - b.1 then (16 - a.1 - b.1) / 2 else 0, by
    have := Real.sqrt_nonneg 5
    split_ifs <;> linarith⟩

/-- Firm 2's strategy, avoidable fixed cost (`A = 16 − q₁`): stay out if `A ≤ 2√5` (indifferent
at equality), produce the monopoly quantity `A/2` (which keeps firm 3 out) if
`2√5 < A ≤ 4√5`, and the limit quantity `A − 2√5` otherwise. -/
noncomputable def rxs₂B (a : SDCap) : SDCap :=
  ⟨if 16 - a.1 ≤ 2 * Real.sqrt 5 then 0 else if 16 - a.1 ≤ 4 * Real.sqrt 5 then (16 - a.1) / 2
    else 16 - a.1 - 2 * Real.sqrt 5, by
    have := Real.sqrt_nonneg 5
    split_ifs <;> linarith⟩

theorem rx_sqrt5 : Real.sqrt 5 ^ 2 = 5 ∧ 2 < Real.sqrt 5 ∧ Real.sqrt 5 < 3 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have h0 := Real.sqrt_nonneg 5
  exact ⟨h, by nlinarith, by nlinarith⟩

/-- Firm 1's limit output `16 − 2√5`, avoidable fixed cost. -/
noncomputable def rxq₁B : SDCap :=
  ⟨16 - 2 * Real.sqrt 5, by linarith [rx_sqrt5.2.2]⟩

theorem rxCostB_zero : rxCostB 0 = 0 := by simp [rxCostB]

theorem rxP_B_eq (x y : ℝ) (hx : x ≠ 0) : x * y - rxCostB x = x * y - (5 + 2 * x) := by
  simp only [rxCostB, hx, ↓reduceIte]

theorem rx3B_bound (a b c : SDCap) : rxP₃ rxCostB a b c ≤ rxP₃ rxCostB a b (rxs₃B a b) := by
  obtain ⟨hs5, hs2, -⟩ := rx_sqrt5
  set s := Real.sqrt 5 with hs
  set R := 16 - a.1 - b.1 with hR
  have hv : (rxs₃B a b).1 = if 2 * s < R then R / 2 else 0 := rfl
  have e : ∀ y, 18 - (a.1 + b.1 + y) = R + 2 - y := fun y => by rw [hR]; ring
  obtain ⟨c, hc⟩ := c
  simp only [rxP₃, e]
  rw [hv]
  by_cases h1 : 2 * s < R
  · simp only [h1, ↓reduceIte]
    rw [rxP_B_eq (R / 2) _ (by linarith)]
    by_cases hc0 : c = 0
    · rw [hc0, rxCostB_zero]
      nlinarith [mul_pos (by linarith : 0 < R - 2 * s) (by linarith : 0 < R + 2 * s)]
    · rw [rxP_B_eq _ _ hc0]
      nlinarith [sq_nonneg (c - R / 2)]
  · simp only [h1, ↓reduceIte, rxCostB]
    by_cases hc0 : c = 0
    · simp [hc0]
    · simp only [hc0, ↓reduceIte]
      nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 h1) hc, sq_nonneg (c - s)]

theorem rx2B_bound (a b : SDCap) :
    rxP₂ rxCostB a b (rxs₃B a b) ≤ rxP₂ rxCostB a (rxs₂B a) (rxs₃B a (rxs₂B a)) := by
  obtain ⟨hs5, hs2, hs3⟩ := rx_sqrt5
  set s := Real.sqrt 5 with hs
  set A := 16 - a.1 with hA
  have hA16 : A ≤ 16 := by linarith [a.2]
  have hv2 : (rxs₂B a).1 = if A ≤ 2 * s then 0 else if A ≤ 4 * s then A / 2 else A - 2 * s :=
    rfl
  have hv3 : ∀ y : SDCap, (rxs₃B a y).1 = if 2 * s < A - y.1 then (A - y.1) / 2 else 0 :=
    fun _ => rfl
  have e : ∀ y z, 18 - (a.1 + y + z) = A + 2 - y - z := fun y z => by rw [hA]; ring
  -- the deviation payoff
  have hdev : rxP₂ rxCostB a b (rxs₃B a b) ≤
      if b.1 = 0 then 0 else if 2 * s < A - b.1 then b.1 * (A - b.1) / 2 - 5
        else b.1 * (A - b.1) - 5 := by
    simp only [rxP₂, e, hv3]
    by_cases h1 : b.1 = 0
    · simp [h1, rxCostB]
    · rw [rxP_B_eq _ _ h1]
      by_cases h2 : 2 * s < A - b.1
      · simp only [h1, h2, ↓reduceIte]; nlinarith
      · simp only [h1, h2, ↓reduceIte]; nlinarith
  refine hdev.trans ?_
  have hb := b.2
  simp only [rxP₂, e, hv3, hv2]
  by_cases hA1 : A ≤ 2 * s
  · simp only [hA1, ↓reduceIte, rxCostB, zero_mul, sub_zero]
    split_ifs with h1 h2
    · exact le_rfl
    · linarith
    · nlinarith [sq_nonneg (b.1 - A / 2), mul_le_mul_of_nonneg_left hA1 hb, sq_nonneg (b.1 - s)]
  by_cases hA2 : A ≤ 4 * s
  · have hn : ¬ 2 * s < A - A / 2 := by linarith
    simp only [hA1, hA2, hn, ↓reduceIte]
    rw [rxP_B_eq _ _ (by linarith)]
    split_ifs with h1 h2
    · nlinarith
    · nlinarith [sq_nonneg (b.1 - A / 2)]
    · nlinarith [sq_nonneg (b.1 - A / 2)]
  · have hn : ¬ 2 * s < A - (A - 2 * s) := by linarith
    simp only [hA1, hA2, hn, ↓reduceIte]
    rw [rxP_B_eq _ _ (by linarith)]
    split_ifs with h1 h2
    · nlinarith
    · nlinarith [sq_nonneg (b.1 - A / 2), mul_nonneg (by linarith : 0 ≤ A - 4 * s)
        (by linarith : 0 ≤ 16 - A), mul_nonneg (by linarith : 0 ≤ A - 4 * s)
        (by linarith : 0 ≤ 12 * s - 16)]
    · nlinarith [mul_nonneg (by linarith : 0 ≤ b.1 - 2 * s)
        (by linarith : 0 ≤ b.1 - (A - 2 * s))]

theorem rx1B_bound (a : SDCap) :
    rxP₁ rxCostB a (rxs₂B a) (rxs₃B a (rxs₂B a)) ≤ 32 * Real.sqrt 5 - 25 := by
  obtain ⟨hs5, hs2, hs3⟩ := rx_sqrt5
  set s := Real.sqrt 5 with hs
  set A := 16 - a.1 with hA
  have ha := a.2
  have hv2 : (rxs₂B a).1 = if A ≤ 2 * s then 0 else if A ≤ 4 * s then A / 2 else A - 2 * s :=
    rfl
  have hv3 : (rxs₃B a (rxs₂B a)).1 =
      if 2 * s < A - (rxs₂B a).1 then (A - (rxs₂B a).1) / 2 else 0 := rfl
  simp only [rxP₁]
  rw [hv3, hv2]
  by_cases ha0 : a.1 = 0
  · rw [ha0, zero_mul, rxCostB_zero]; linarith
  rw [rxP_B_eq _ _ ha0]
  by_cases hA1 : A ≤ 2 * s
  · have hn : ¬ 2 * s < A - 0 := by linarith
    simp only [hA1, hn, ↓reduceIte]
    nlinarith [mul_nonneg (by linarith : 0 ≤ a.1 - (16 - 2 * s)) (by linarith : 0 ≤ a.1 - 2 * s)]
  by_cases hA2 : A ≤ 4 * s
  · have hn : ¬ 2 * s < A - A / 2 := by linarith
    simp only [hA1, hA2, hn, ↓reduceIte]
    nlinarith [sq_nonneg (a.1 - 8)]
  · have hn : ¬ 2 * s < A - (A - 2 * s) := by linarith
    simp only [hA1, hA2, hn, ↓reduceIte]
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : a.1 ≤ 16 - 2 * s) (by linarith : 0 ≤ s)]

/-- **Review Exercise 28 (a)** (Tirole, p. 468), fixed cost avoidable (`C(0) = 0`; an entry
chapter's natural reading), with indifferent followers staying out. The strategies `rxs₃B`,
`rxs₂B` and `q₁ = 16 − 2√5` form a subgame-perfect equilibrium with outcome
`(16 − 2√5, 0, 0)`: firm 1 deters both rivals and earns `32√5 − 25 ≈ 46.6`, more than the
`27` it would get by accommodating at `q₁ = 8`. -/
theorem review_exercise_28_a_avoidable :
    IsSeqSPE3 (rxP₁ rxCostB) (rxP₂ rxCostB) (rxP₃ rxCostB) rxq₁B rxs₂B rxs₃B ∧
      rxq₁B.1 = 16 - 2 * Real.sqrt 5 ∧ (rxs₂B rxq₁B).1 = 0 ∧ (rxs₃B rxq₁B (rxs₂B rxq₁B)).1 = 0 ∧
      rxP₁ rxCostB rxq₁B (rxs₂B rxq₁B) (rxs₃B rxq₁B (rxs₂B rxq₁B)) = 32 * Real.sqrt 5 - 25 ∧
      (27 : ℝ) < 32 * Real.sqrt 5 - 25 := by
  obtain ⟨hs5, hs2, hs3⟩ := rx_sqrt5
  have e2 : (rxs₂B rxq₁B).1 = 0 := by
    have h : 16 - (16 - 2 * Real.sqrt 5) ≤ 2 * Real.sqrt 5 := by linarith
    simp only [rxs₂B, rxq₁B, h, ↓reduceIte]
  have e3 : (rxs₃B rxq₁B (rxs₂B rxq₁B)).1 = 0 := by
    have h : ¬ 2 * Real.sqrt 5 < 16 - rxq₁B.1 - (rxs₂B rxq₁B).1 := by
      rw [e2]
      exact not_lt.2 (by simp only [rxq₁B]; linarith)
    simp only [rxs₃B, h, ↓reduceIte]
  have hv : rxP₁ rxCostB rxq₁B (rxs₂B rxq₁B) (rxs₃B rxq₁B (rxs₂B rxq₁B)) =
      32 * Real.sqrt 5 - 25 := by
    simp only [rxP₁, e2, e3]
    rw [rxP_B_eq _ _ (by simp only [rxq₁B]; linarith)]
    simp only [rxq₁B]
    linear_combination (-4) * hs5
  refine ⟨⟨rx3B_bound, rx2B_bound, fun a => ?_⟩, rfl, e2, e3, hv, by linarith⟩
  rw [hv]
  exact rx1B_bound a

/-! ## Exercise 29 -/

/-- **Review Exercise 29 (i)** (Tirole, p. 468), the formal core of the taxonomy of business
strategies (puppy dog, top dog, fat cat, lean and hungry): Figure 8.10. The description asked
for is verbal. -/
theorem review_exercise_29_i :
    taxTable true false false = taxPuppyDog ∧ taxTable true false true = taxTopDog ∧
    taxTable false false false = taxFatCat ∧ taxTable false false true = taxLeanHungry ∧
    taxTable true true false = taxTopDog ∧ taxTable true true true = taxTopDog ∧
    taxTable false true false = taxLeanHungry ∧ taxTable false true true = taxLeanHungry :=
  figure_8_10

/-- **Review Exercise 29 (ii), first item** (Tirole, p. 468), = Exercise 8.8: "a foreign firm
competing in prices suffers from facing a quota" is **false** (`exercise_8_8`). -/
theorem review_exercise_29_ii_a {a d c ε : ℝ} (hd0 : 0 < d) (hd2 : d ^ 2 < 2)
    (hq : c < appNash a d c) (hε : 0 < ε) (hεd : ε < (appNash a d c - c) * d ^ 2 / 2) :
    appNash a d c - c - ε < appNash a d c - c ∧
      ShortRunPriceCompetition.IsNashPair (quotaProfit a d c (appNash a d c - c - ε))
        (appProfit a d c) (appNash a d c + ε / (1 - d ^ 2 / 2))
        (appR a d c (appNash a d c + ε / (1 - d ^ 2 / 2))) ∧
      quotaProfit a d c (appNash a d c - c - ε) (appNash a d c + ε / (1 - d ^ 2 / 2))
          (appR a d c (appNash a d c + ε / (1 - d ^ 2 / 2))) =
        (appNash a d c + ε / (1 - d ^ 2 / 2) - c) * (appNash a d c - c - ε) ∧
      appProfit a d c (appNash a d c) (appNash a d c) <
        quotaProfit a d c (appNash a d c - c - ε) (appNash a d c + ε / (1 - d ^ 2 / 2))
          (appR a d c (appNash a d c + ε / (1 - d ^ 2 / 2))) :=
  exercise_8_8 hd0 hd2 hq hε hεd

/-- **Review Exercise 29 (ii), third item** (Tirole, p. 468): "advertising is like capital; an
incumbent should over-invest to deter entry" is not true in general. Advertising that builds a
clientele has a negative direct effect on the rival but a positive strategic effect (fat cat),
so it makes the incumbent tough (over-investment deters) iff the strategic effect is smaller
than the direct effect in absolute value, and soft (under-investment deters) iff larger
(`tax_clientele`, §8.3.1). -/
theorem review_exercise_29_ii_c {P₁ P₂ : ℝ → ℝ → ℝ → ℝ} {x₁ x₂ : ℝ → ℝ}
    {K gK g₁ g₂ d₁ d₂ : ℝ} (hN : TaxSecondStageNash P₁ P₂ x₁ x₂)
    (hF : HasTaxPartials P₂ gK g₁ g₂ K (x₁ K) (x₂ K)) (h₁ : HasDerivAt x₁ d₁ K)
    (h₂ : HasDerivAt x₂ d₂ K) :
    (IsInvestmentTough P₂ x₁ x₂ K ↔ g₁ * d₁ < -gK) ∧
      (IsInvestmentSoft P₂ x₁ x₂ K ↔ -gK < g₁ * d₁) :=
  tax_clientele hN hF h₁ h₂

/-- **Review Exercise 29 (ii), fourth item** (Tirole, p. 468): "the principle of differentiation
is an instance of a puppy dog effect" is **true** (Example 2, §8.4, `claim_8_4_b`): moving to
the centre raises firm 1's profit at fixed prices, but lowers its equilibrium profit, and the
firms locate at the extremes. -/
theorem review_exercise_29_ii_d {t c a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (ha2 : a ≤ 1 / 2)
    (hb : 0 ≤ b) (hab : a + b < 1) :
    HasDerivAt (fun x => (TIO.ProductDifferentiation.locPrice₁ t c a b - c) *
        TIO.ProductDifferentiation.xq t x b (TIO.ProductDifferentiation.locPrice₁ t c a b)
          (TIO.ProductDifferentiation.locPrice₂ t c a b))
      ((TIO.ProductDifferentiation.locPrice₁ t c a b - c) *
        ((3 - 5 * a - b) / (6 * (1 - a - b)))) a ∧
      0 < (TIO.ProductDifferentiation.locPrice₁ t c a b - c) *
        ((3 - 5 * a - b) / (6 * (1 - a - b))) ∧
      HasDerivAt (fun x => TIO.ProductDifferentiation.locProfit₁ t c x b)
        (-(t * (3 + a - b) * (1 + 3 * a + b)) / 18) a ∧
      -(t * (3 + a - b) * (1 + 3 * a + b)) / 18 < 0 ∧
      (TIO.ProductDifferentiation.IsLocationEqm t c a b ↔ a = 0 ∧ b = 0) :=
  claim_8_4_b ht ha ha2 hb hab

/-! ## Exercise 30 -/

/-- Review Exercise 30's profit `(pᵢ − cᵢ)(1 − 2pᵢ + pⱼ)` (Tirole, p. 468). -/
def rx30Profit (c p q : ℝ) : ℝ := (p - c) * (1 - 2 * p + q)

theorem rx30_br (c p q : ℝ) :
    rx30Profit c p q =
      rx30Profit c ((1 + q + 2 * c) / 4) q - 2 * (p - (1 + q + 2 * c) / 4) ^ 2 := by
  unfold rx30Profit; ring

/-- The price game has a unique Nash equilibrium, given by the reaction functions
`pᵢ = (1 + pⱼ + 2cᵢ)/4` (global best responses). -/
theorem rx30_nash_iff (c₁ c₂ p₁ p₂ : ℝ) :
    ShortRunPriceCompetition.IsNashPair (rx30Profit c₁) (rx30Profit c₂) p₁ p₂ ↔
      p₁ = (1 + p₂ + 2 * c₁) / 4 ∧ p₂ = (1 + p₁ + 2 * c₂) / 4 := by
  constructor
  · rintro ⟨h1, h2⟩
    have a1 := h1 ((1 + p₂ + 2 * c₁) / 4)
    have a2 := h2 ((1 + p₁ + 2 * c₂) / 4)
    rw [rx30_br c₁ p₁ p₂] at a1
    rw [rx30_br c₂ p₂ p₁] at a2
    exact ⟨rx_eq_of_sq (by nlinarith), rx_eq_of_sq (by nlinarith)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun b => ?_, fun b => ?_⟩
    · rw [rx30_br c₁ b p₂, h1]; nlinarith [sq_nonneg (b - (1 + p₂ + 2 * c₁) / 4)]
    · rw [rx30_br c₂ b p₁, h2]; nlinarith [sq_nonneg (b - (1 + p₁ + 2 * c₂) / 4)]

/-- Firm 1's marginal cost: `0` after investing (`true`), `1/2` otherwise. -/
noncomputable def rx30Cost (i : Bool) : ℝ := if i then 0 else 1 / 2

/-- The investment outlay `I = 0.205`. -/
noncomputable def rx30I (i : Bool) : ℝ := if i then 41 / 200 else 0

/-- **Perfect equilibrium with observed investment** (Tirole, Review Exercise 30 (i)): prices
`σ(i)` are a Nash equilibrium of the price game after each investment decision `i`, and the
incumbent's decision maximises its profit net of the outlay. -/
def IsRx30PerfectEqm (inv : Bool) (σ : Bool → ℝ × ℝ) : Prop :=
  (∀ i, ShortRunPriceCompetition.IsNashPair (rx30Profit (rx30Cost i)) (rx30Profit 0) (σ i).1
    (σ i).2) ∧
    ∀ i, rx30Profit (rx30Cost i) (σ i).1 (σ i).2 - rx30I i ≤
      rx30Profit (rx30Cost inv) (σ inv).1 (σ inv).2 - rx30I inv

/-- **Review Exercise 30 (i)** (Tirole, p. 468). Without investment the price equilibrium is
`(3/5, 2/5)` and the incumbent earns `1/50 = 0.02`; with it, `(1/3, 1/3)` and `2/9 − 0.205 =
31/1800 ≈ 0.0172`. In every perfect equilibrium the incumbent does not invest, and such an
equilibrium exists. -/
theorem review_exercise_30_i :
    IsRx30PerfectEqm false (fun i => if i then (1 / 3, 1 / 3) else (3 / 5, 2 / 5)) ∧
      (∀ inv σ, IsRx30PerfectEqm inv σ →
        inv = false ∧ σ false = (3 / 5, 2 / 5) ∧ σ true = (1 / 3, 1 / 3)) ∧
      rx30Profit (1 / 2) (3 / 5) (2 / 5) = 1 / 50 ∧
      rx30Profit 0 (1 / 3) (1 / 3) - 41 / 200 = 31 / 1800 := by
  have hp : ∀ σ : Bool → ℝ × ℝ, (∀ i, ShortRunPriceCompetition.IsNashPair
      (rx30Profit (rx30Cost i)) (rx30Profit 0) (σ i).1 (σ i).2) →
      σ false = (3 / 5, 2 / 5) ∧ σ true = (1 / 3, 1 / 3) := by
    intro σ h
    have hf := (rx30_nash_iff _ _ _ _).1 (h false)
    have ht := (rx30_nash_iff _ _ _ _).1 (h true)
    simp only [rx30Cost, Bool.false_eq_true, ↓reduceIte] at hf ht
    exact ⟨Prod.ext (by simp only; linarith) (by simp only; linarith),
      Prod.ext (by simp only; linarith) (by simp only; linarith)⟩
  refine ⟨⟨fun i => ?_, fun i => ?_⟩, fun inv σ h => ?_, by norm_num [rx30Profit],
    by norm_num [rx30Profit]⟩
  · rw [rx30_nash_iff]; cases i <;> norm_num [rx30Cost]
  · cases i <;> norm_num [rx30Cost, rx30I, rx30Profit]
  · obtain ⟨h0, h1⟩ := hp σ h.1
    refine ⟨?_, h0, h1⟩
    cases inv
    · rfl
    · have := h.2 false
      simp only [h0, h1, rx30Cost, rx30I, Bool.false_eq_true, ↓reduceIte] at this
      norm_num [rx30Profit] at this

/-- Firm 1's payoff when its investment is not observed: it chooses `(i, p₁)` simultaneously
with firm 2's price. -/
noncomputable def rx30U₁ (a : Bool × ℝ) (p₂ : ℝ) : ℝ := rx30Profit (rx30Cost a.1) a.2 p₂ - rx30I a.1

/-- Firm 2's payoff when firm 1's investment is not observed. -/
def rx30U₂ (p₂ : ℝ) (a : Bool × ℝ) : ℝ := rx30Profit 0 p₂ a.2

/-- **Review Exercise 30 (ii)** (Tirole, p. 468). If the investment is not observed, investing
(with prices `1/3`, `1/3`) is a Nash equilibrium: not investing against `p₂ = 1/3` would give
only `1/72 < 31/1800`. Not investing is in no equilibrium: against the no-investment prices
`(3/5, 2/5)` a secret investment with price `7/20` earns `1/25 > 1/50`. (Comment: the
observable investment softens the entrant's price, a puppy-dog reason not to invest; when
unobserved it has no strategic effect and is made for its direct cost saving.) -/
theorem review_exercise_30_ii :
    ShortRunPriceCompetition.IsNashPair rx30U₁ rx30U₂ (true, 1 / 3) (1 / 3) ∧
      (∀ p₁ p₂, ¬ ShortRunPriceCompetition.IsNashPair rx30U₁ rx30U₂ (false, p₁) p₂) ∧
      rx30Profit (1 / 2) (7 / 12) (1 / 3) = 1 / 72 ∧ (1 : ℝ) / 72 < 31 / 1800 := by
  refine ⟨⟨fun b => ?_, fun b => ?_⟩, fun p₁ p₂ h => ?_, by norm_num [rx30Profit],
    by norm_num⟩
  · obtain ⟨i, p⟩ := b
    cases i <;> simp only [rx30U₁, rx30Cost, rx30I, Bool.false_eq_true, ↓reduceIte, rx30Profit]
    · nlinarith [sq_nonneg (p - 7 / 12)]
    · nlinarith [sq_nonneg (p - 1 / 3)]
  · simp only [rx30U₂, rx30Profit]; nlinarith [sq_nonneg (b - 1 / 3)]
  · obtain ⟨h1, h2⟩ := h
    have a1 := h1 (false, (1 + p₂ + 2 * (1 / 2)) / 4)
    simp only [rx30U₁, rx30Cost, rx30I, Bool.false_eq_true, ↓reduceIte, sub_zero] at a1
    rw [rx30_br (1 / 2) p₁ p₂] at a1
    have e1 := rx_eq_of_sq (x := p₁) (y := (1 + p₂ + 2 * (1 / 2)) / 4) (by nlinarith)
    have a2 := h2 ((1 + p₁ + 2 * 0) / 4)
    simp only [rx30U₂] at a2
    rw [rx30_br 0 p₂ p₁] at a2
    have e2 := rx_eq_of_sq (x := p₂) (y := (1 + p₁ + 2 * 0) / 4) (by nlinarith)
    have hp₁ : p₁ = 3 / 5 := by linarith
    have hp₂ : p₂ = 2 / 5 := by linarith
    have a3 := h1 (true, 7 / 20)
    simp only [rx30U₁, rx30Cost, rx30I, Bool.false_eq_true, ↓reduceIte, sub_zero, hp₁, hp₂]
      at a3
    norm_num [rx30Profit] at a3

/-- **Review Exercise 30 (iii)** (Tirole, p. 468), the precise piece. The investment lowers the
entrant's duopoly profit from `8/25` to `2/9` (it makes the incumbent tough), so with an entry
cost `E` strictly between them an investment observed before the entry decision deters entry
(top dog); the rest of the question asks for an argument only. -/
theorem review_exercise_30_iii :
    rx30Profit 0 (2 / 5) (3 / 5) = 8 / 25 ∧ rx30Profit 0 (1 / 3) (1 / 3) = 2 / 9 ∧
      (2 : ℝ) / 9 < 8 / 25 ∧
      ∀ E : ℝ, 2 / 9 < E → E < 8 / 25 →
        rx30Profit 0 (1 / 3) (1 / 3) - E < 0 ∧ 0 < rx30Profit 0 (2 / 5) (3 / 5) - E := by
  refine ⟨by norm_num [rx30Profit], by norm_num [rx30Profit], by norm_num, fun E h1 h2 => ?_⟩
  norm_num [rx30Profit]
  constructor <;> linarith

/-! ## Exercise 33 -/

/-- The **Areeda–Turner test** (Tirole, Review Exercise 33 (ii), p. 469): a price is
predatory iff it is below short-run marginal cost. -/
def IsPredatoryAT (p srmc : ℝ) : Prop := p < srmc

/-- **Review Exercise 33 (ii)** (Tirole, p. 469), the precise piece of "evaluate both
components": with increasing marginal cost (variable cost `αq + βq²`, `β > 0`) average variable
cost `α + βq` lies strictly below short-run marginal cost `α + 2βq`, so the proxy is lenient:
the price `α + 3βq/2` is predatory by the marginal-cost test but not by the average-variable-cost
proxy. The rest of the evaluation is verbal. -/
theorem review_exercise_33_ii {α β q : ℝ} (hβ : 0 < β) (hq : 0 < q) :
    (α * q + β * q ^ 2) / q = α + β * q ∧
      HasDerivAt (fun x => α * x + β * x ^ 2) (α + 2 * β * q) q ∧
      α + β * q < α + 2 * β * q ∧ IsPredatoryAT (α + 3 * β * q / 2) (α + 2 * β * q) ∧
      ¬ IsPredatoryAT (α + 3 * β * q / 2) (α + β * q) := by
  refine ⟨by field_simp, ?_, by nlinarith, by unfold IsPredatoryAT; nlinarith, ?_⟩
  · have h1 : HasDerivAt (fun x => α * x) α q := by simpa using (hasDerivAt_id q).const_mul α
    have h2 : HasDerivAt (fun x => β * x ^ 2) (β * (2 * q)) q := by
      simpa using (hasDerivAt_pow 2 q).const_mul β
    convert h1.add h2 using 1
    ring
  · unfold IsPredatoryAT; nlinarith

end TIO.EntryAccommodationExit
