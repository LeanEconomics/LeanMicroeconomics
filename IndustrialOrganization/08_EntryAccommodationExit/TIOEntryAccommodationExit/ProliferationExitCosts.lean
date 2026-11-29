/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOEntryAccommodationExit.Preemption

/-!
# Exercise 8.10 (iii) and (iv): the explanation and the conclusion, made precise

Tirole, Exercise 8.10 (p. 350; Answer p. 355), the apples-and-oranges model of
`TIOEntryAccommodationExit.Preemption` (`mpLeft`, `mpProfit₁`, `mpProfit₂`, `exitPay₁`,
`exitPay₂`).

* (iii) "Explain": firm 1's apple profit is the value `(q + t − c)²/8t` of its best reply to the
  orange price `q` (`apple_value`), strictly increasing in `q`. With firm 2 alone selling
  oranges the orange price is `c + t` (value `t/2`); with both selling oranges, homogeneous
  Bertrand competition drives it to `c` (value `t/8`). The factor `4` is the product of two
  halvings: the apple margin falls from `t` to `t/2` and apple sales from `1/2` to `1/4`, and
  firm 1 earns nothing on oranges (`exercise_8_10_iii_explain`).
* (iv) The conclusion: after firm 2 has sunk its entry cost `E` into oranges, firms play the
  stay/exit game with exit costs `x₁`, `x₂ ≥ 0` (present values at rate `r`). Staying is weakly
  dominant for firm 2 (`prolif_stay_dominant`). In every subgame-perfect equilibrium in which
  firm 2 does not play a weakly dominated strategy (`IsProlifSPE`), for `0 < E ≤ t/2r`:
  if `x₁ < 3t/8r` firm 2 enters and firm 1 exits the orange market (proliferation is not
  credible; this covers zero exit costs, `exercise_8_10_iv_zero_exit_cost`); if `x₁ > 3t/8r`
  firm 1 would stay, so firm 2 does not enter (proliferation deters entry)
  (`exercise_8_10_iv_exit_cost`). The threshold `3t/8r` is the present value of firm 1's flow
  gain `t/2 − t/8` from exiting. Firm 1's sunk cost of its orange line enters no payoff
  difference: sunk costs do not commit, exit costs do. If `E > t/2r` entry is blockaded
  whatever `x₁` (`exercise_8_10_iv_blockaded`).
-/

namespace TIO.EntryAccommodationExit

open TIO.ProductDifferentiation in
/-- **Firm 1's apple profit as a function of the orange price** (Exercise 8.10 (iii)). For an
orange price `q` with `c − t ≤ q ≤ c + 3t`, firm 1's apple profit `(p − c)·D₁(p, q)` is at
most `(q + t − c)²/8t`, attained at the apple price `(q + t + c)/2`. -/
theorem apple_value {t c q : ℝ} (ht : 0 < t) (h0 : c - t ≤ q) (h4 : q ≤ c + 3 * t) :
    (∀ p, (p - c) * mpLeft t p q ≤ (q + t - c) ^ 2 / (8 * t)) ∧
      ((q + t + c) / 2 - c) * mpLeft t ((q + t + c) / 2) q = (q + t - c) ^ 2 / (8 * t) := by
  have he : ∀ p, (p - c) * mpLeft t p q = lcgProfit t t c p q := fun p => by
    rw [lcgProfit, mpLeft, show q + t - p = q - p + t by ring]
  obtain ⟨hv, hbr, -⟩ := lcg_br_interior (T := t) (K := t) (c := c) (q := q) ht
    (by linarith) (by linarith)
  refine ⟨fun p => ?_, ?_⟩
  · rw [he, ← hv]; exact hbr p
  · rw [he]; exact hv

open TIO.ProductDifferentiation in
/-- **Exercise 8.10 (iii), the explanation** (Tirole, p. 350; Answer p. 355). Firm 1's apple
profit is the value `V(q) = (q + t − c)²/8t` of its best reply to the orange price `q`, and `V`
is strictly increasing on `[c − t, c + 3t]`. In (ii) the orange price is `c + t` and
`V = t/2`; in (iii) the two homogeneous orange sellers drive it to `c` and `V = t/8`. The ratio
`4` decomposes into two halvings: the apple margin falls from `t` to `t/2` and apple sales from
`1/2` to `1/4` (closer competition from a cheaper orange); firm 1 earns nothing on oranges. -/
theorem exercise_8_10_iii_explain {t c : ℝ} (ht : 0 < t) :
    (∀ q₁ q₂, c - t ≤ q₁ → q₁ < q₂ →
      (q₁ + t - c) ^ 2 / (8 * t) < (q₂ + t - c) ^ 2 / (8 * t)) ∧
      ((c + t) + t - c) ^ 2 / (8 * t) = t / 2 ∧ (c + t - c) ^ 2 / (8 * t) = t / 8 ∧
      quadProfit₁ t c 0 0 (c + t) (c + t) = t * mpLeft t (c + t) (c + t) ∧
      mpLeft t (c + t) (c + t) = 1 / 2 ∧
      mpProfit₁ t c (c + t / 2, c) c = (t / 2) * mpLeft t (c + t / 2) c ∧
      mpLeft t (c + t / 2) c = 1 / 4 ∧
      (c - c) * mpShare c c * (1 - mpLeft t (c + t / 2) c) = 0 ∧
      mpProfit₁ t c (c + t / 2, c) c = quadProfit₁ t c 0 0 (c + t) (c + t) / 4 := by
  have h12 : mpLeft t (c + t) (c + t) = 1 / 2 := by
    rw [mpLeft, show (c + t - (c + t) + t) / (2 * t) = 1 / 2 by field_simp; ring]
    exact clamp01_of_mem (by norm_num) (by norm_num)
  have h14 : mpLeft t (c + t / 2) c = 1 / 4 := by
    rw [mpLeft, show (c - (c + t / 2) + t) / (2 * t) = 1 / 4 by field_simp; ring]
    exact clamp01_of_mem (by norm_num) (by norm_num)
  obtain ⟨-, h1, -⟩ := mp_nash (c := c) ht
  have hq := (eq_7_2 (c := c) ht).1
  refine ⟨fun q₁ q₂ hq₁ hlt => ?_, by field_simp; ring, by field_simp; ring, ?_, h12, ?_, h14,
    by ring, ?_⟩
  · apply div_lt_div_of_pos_right _ (by positivity)
    nlinarith
  · rw [hq, h12]; ring
  · rw [h1, h14]; ring
  · rw [h1, hq]; ring

open MWG.SimultaneousMoveGames MWG.MarketPower in
/-- **The post-entry stay/exit game with exit costs** (Exercise 8.10 (iv)), present values at
rate `r`: both in oranges, firm 1 earns `t/8r` (its apple store only) and firm 2 `0`; if firm 1
exits the orange market it earns `t/2r` and firm 2 `t/2r`; an exit costs `x₁` (firm 1) or `x₂`
(firm 2). Staying is weakly dominant for firm 2 when `x₂ ≥ 0`: exiting is weakly dominated and
staying is not. -/
theorem prolif_stay_dominant {t r x₁ x₂ M M₀ : ℝ} (ht : 0 < t) (hr : 0 < r) (hx₂ : 0 ≤ x₂) :
    WeaklyDominated (bcGame Bool (exitPay₁ (t / (8 * r)) (t / (2 * r)) M M₀ (-x₁))
        (exitPay₂ (t / (2 * r)) (-x₂))) 1 false ∧
      ¬ WeaklyDominated (bcGame Bool (exitPay₁ (t / (8 * r)) (t / (2 * r)) M M₀ (-x₁))
        (exitPay₂ (t / (2 * r)) (-x₂))) 1 true := by
  have hd : 0 < t / (2 * r) := by positivity
  constructor
  · rw [bcGame_weaklyDominated_one]
    refine ⟨true, fun s => ?_, false, ?_⟩
    · cases s <;> simp [exitPay₂] <;> linarith
    · simp [exitPay₂]; linarith
  · rw [bcGame_weaklyDominated_one]
    rintro ⟨s', hall, s, hs⟩
    cases s'
    · have := hall false; simp [exitPay₂] at this; linarith
    · exact lt_irrefl _ hs

open MWG.SimultaneousMoveGames MWG.MarketPower in
/-- **Subgame-perfect equilibrium of the orange-entry game** (Exercise 8.10 (iv)). Firm 1 is
in both markets; firm 2 decides whether to enter oranges (`e`) at the sunk cost `E`; then the
firms play the stay/exit game (`s₁`, `s₂`, `true` = stay) with exit costs `x₁`, `x₂`. The
stay/exit profile is a Nash equilibrium in which firm 2 does not play a weakly dominated
strategy, and firm 2 enters iff its continuation payoff covers `E` (ties: enter). If it does not
enter, firm 1 keeps both monopolies (`M`; `M₀` is its payoff if both exit). -/
def IsProlifSPE (t r x₁ x₂ E M M₀ : ℝ) (e s₁ s₂ : Bool) : Prop :=
  ShortRunPriceCompetition.IsNashPair (exitPay₁ (t / (8 * r)) (t / (2 * r)) M M₀ (-x₁))
      (exitPay₂ (t / (2 * r)) (-x₂)) s₁ s₂ ∧
    ¬ WeaklyDominated (bcGame Bool (exitPay₁ (t / (8 * r)) (t / (2 * r)) M M₀ (-x₁))
      (exitPay₂ (t / (2 * r)) (-x₂))) 1 s₂ ∧
    (e = true ↔ E ≤ exitPay₂ (t / (2 * r)) (-x₂) s₂ s₁)

/-- **Exercise 8.10 (iv), the conclusion** (Tirole, p. 350; Answer p. 355). Let `0 < E ≤ t/2r`
(firm 2 would enter if firm 1 left the orange market) and `x₂ ≥ 0`. The exact threshold for
firm 1's exit cost is `3t/8r`, the present value of its flow gain `t/2 − t/8` from exiting.
If `x₁ < 3t/8r`, the unique equilibrium has firm 2 enter and firm 1 exit the orange market:
proliferation is not credible. If `x₁ > 3t/8r`, the unique equilibrium has firm 1 committed to
stay, and firm 2, which would then earn `0` in oranges, stays out: proliferation deters entry.
Only the exit cost matters; firm 1's sunk cost of its orange line appears in no comparison. -/
theorem exercise_8_10_iv_exit_cost {t r x₁ x₂ E M M₀ : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hx₂ : 0 ≤ x₂) (hE0 : 0 < E) (hE : E ≤ t / (2 * r)) :
    t / (2 * r) - t / (8 * r) = 3 * t / (8 * r) ∧
      pvTail r 0 (t / 2 - t / 8) = 3 * t / (8 * r) ∧
      (x₁ < 3 * t / (8 * r) → ∀ e s₁ s₂,
        IsProlifSPE t r x₁ x₂ E M M₀ e s₁ s₂ ↔ e = true ∧ s₁ = false ∧ s₂ = true) ∧
      (3 * t / (8 * r) < x₁ → ∀ e s₁ s₂,
        IsProlifSPE t r x₁ x₂ E M M₀ e s₁ s₂ ↔ e = false ∧ s₁ = true ∧ s₂ = true) := by
  obtain ⟨hWD, hND⟩ := prolif_stay_dominant (x₁ := x₁) (M := M) (M₀ := M₀) ht hr hx₂
  have hd : 0 < t / (2 * r) := by positivity
  have hsplit : t / (2 * r) - t / (8 * r) = 3 * t / (8 * r) := by field_simp; ring
  refine ⟨hsplit, ?_, fun hx e s₁ s₂ => ⟨fun ⟨hN, hU, he⟩ => ?_, ?_⟩,
    fun hx e s₁ s₂ => ⟨fun ⟨hN, hU, he⟩ => ?_, ?_⟩⟩
  · rw [pvTail_eq hr, mul_zero, Real.exp_zero, mul_one]; field_simp; ring
  · cases s₂
    · exact absurd hWD hU
    · cases s₁
      · cases e
        · simp [exitPay₂] at he; linarith
        · exact ⟨rfl, rfl, rfl⟩
      · have := hN.1 false; simp [exitPay₁] at this; linarith
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨⟨fun b => ?_, fun b => ?_⟩, hND, ?_⟩
    · cases b
      · simp [exitPay₁]
      · simp [exitPay₁]; linarith
    · cases b
      · simp [exitPay₂]; linarith
      · simp [exitPay₂]
    · simp only [exitPay₂, ↓reduceIte, true_iff]; exact hE
  · cases s₂
    · exact absurd hWD hU
    · cases s₁
      · have := hN.1 true; simp [exitPay₁] at this; linarith
      · cases e
        · exact ⟨rfl, rfl, rfl⟩
        · simp [exitPay₂] at he; linarith
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨⟨fun b => ?_, fun b => ?_⟩, hND, ?_⟩
    · cases b
      · simp [exitPay₁]; linarith
      · simp [exitPay₁]
    · cases b
      · simp [exitPay₂]; linarith
      · simp [exitPay₂]
    · simp only [exitPay₂, ↓reduceIte, Bool.false_eq_true, false_iff, not_le]; exact hE0

/-- **Exercise 8.10 (iv) with no exit costs** (Tirole, p. 350; Answer p. 355): with
`x₁ = x₂ = 0` and `0 < E ≤ t/2r`, the unique equilibrium has firm 2 enter and firm 1 exit the
orange market: entry deterrence by proliferation fails. -/
theorem exercise_8_10_iv_zero_exit_cost {t r E M M₀ : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hE0 : 0 < E) (hE : E ≤ t / (2 * r)) (e s₁ s₂ : Bool) :
    IsProlifSPE t r 0 0 E M M₀ e s₁ s₂ ↔ e = true ∧ s₁ = false ∧ s₂ = true :=
  (exercise_8_10_iv_exit_cost (x₁ := 0) ht hr le_rfl hE0 hE).2.2.1 (by positivity) e s₁ s₂

/-- **Exercise 8.10 (iv), blockaded entry**: if the entry cost exceeds the present value
`t/2r` of firm 2's best post-entry payoff, firm 2 never enters, whatever the exit costs. -/
theorem exercise_8_10_iv_blockaded {t r x₁ x₂ E M M₀ : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hx₂ : 0 ≤ x₂) (hE : t / (2 * r) < E) (e s₁ s₂ : Bool)
    (h : IsProlifSPE t r x₁ x₂ E M M₀ e s₁ s₂) : e = false := by
  obtain ⟨hWD, -⟩ := prolif_stay_dominant (x₁ := x₁) (M := M) (M₀ := M₀) ht hr hx₂
  obtain ⟨-, hU, he⟩ := h
  have hd : 0 < t / (2 * r) := by positivity
  cases s₂
  · exact absurd hWD hU
  · cases e
    · rfl
    · have := he.1 rfl
      cases s₁ <;> simp [exitPay₂] at this <;> linarith

end TIO.EntryAccommodationExit
