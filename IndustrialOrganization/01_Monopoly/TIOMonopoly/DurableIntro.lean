/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.IntervalCases

/-!
# The durable-good example and rent seeking

Tirole, §1.1.3, p. 73; §1.3, pp. 76-77; footnote 45, p. 86.

* `claim_1_1_3_a`: with seven consumers of valuations `1, …, 7` and zero cost, the
  once-and-for-all monopoly price is `4` and the profit `16`.
* `claim_1_1_3_b`: in the last period the residual demand `{1, 2, 3}` gives the price `2`.
* `footnote_1_17`, `claim_1_1_3_c`: a consumer accepts `4` in period 1 (rather than `2` in
  period 2) iff `v ≥ (4 − 2δ)/(1 − δ)`; such valuations among `1, …, 7` exist iff `δ ≤ 3/5`;
  the consumer of valuation 4 waits whenever `δ > 0`.
* `claim_1_3_b`: ten firms spending `1` each for a 10 percent chance of a rent of `10` dissipate
  the rent exactly (axiom 1), and `claim_1_3_c`: with symmetric bidders for a franchise, a bid
  equal to the rent leaves the winner nothing.
* `footnote_1_45`: in the quality example, immediate trade at a price `≥ 4` gives the buyer an
  expected surplus at most `−1 < 0`.
-/

namespace TIO.Monopoly

/-- The number of the seven consumers (valuations `1, …, 7`) with valuation at least `p`. -/
noncomputable def sevenCount (p : ℝ) : ℕ :=
  ((Finset.Icc 1 7 : Finset ℕ).filter (fun v : ℕ => p ≤ (v : ℝ))).card

/-- The count for natural prices. -/
def sevenCountNat (k : ℕ) : ℕ := ((Finset.Icc 1 7 : Finset ℕ).filter (fun v : ℕ => k ≤ v)).card

theorem sevenCount_eq_ceil (p : ℝ) : sevenCount p = sevenCountNat ⌈p⌉₊ := by
  unfold sevenCount sevenCountNat
  congr 1
  apply Finset.filter_congr
  intro v _
  rw [Nat.ceil_le]

theorem sevenCountNat_bound (k : ℕ) : k * sevenCountNat k ≤ 16 := by
  rcases Nat.lt_or_ge k 8 with h | h
  · unfold sevenCountNat
    interval_cases k <;> decide
  · have : sevenCountNat k = 0 := by
      unfold sevenCountNat
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv
      simp only [Finset.mem_Icc] at hv
      omega
    rw [this]; omega

/-- **Claim** (Tirole, §1.1.3, p. 73). With a once-and-for-all offer to the seven consumers
(zero cost), every price earns at most `16`, and the monopoly price `4` earns `16`. -/
theorem claim_1_1_3_a :
    (∀ p : ℝ, 0 < p → p * sevenCount p ≤ 16) ∧ (4 : ℝ) * sevenCount 4 = 16 := by
  refine ⟨fun p hp => ?_, ?_⟩
  · rw [sevenCount_eq_ceil p]
    have h1 : p ≤ (⌈p⌉₊ : ℝ) := Nat.le_ceil p
    have h2 : ((⌈p⌉₊ * sevenCountNat ⌈p⌉₊ : ℕ) : ℝ) ≤ 16 := by
      exact_mod_cast sevenCountNat_bound _
    push_cast at h2
    have : p * (sevenCountNat ⌈p⌉₊ : ℝ) ≤ (⌈p⌉₊ : ℝ) * sevenCountNat ⌈p⌉₊ :=
      mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
    linarith
  · rw [sevenCount_eq_ceil 4]
    have : ⌈(4 : ℝ)⌉₊ = 4 := by norm_num
    rw [this]
    have : sevenCountNat 4 = 4 := by decide
    rw [this]; norm_num

/-- **Claim** (Tirole, §1.1.3, p. 73). Facing the residual demand of the consumers with
valuations `1, 2, 3` in the last period, the monopolist charges `2` (profit `4`); this is the
best among all prices. -/
theorem claim_1_1_3_b :
    (∀ p : ℝ, 0 < p →
      p * ((Finset.Icc 1 3 : Finset ℕ).filter (fun v : ℕ => p ≤ (v : ℝ))).card ≤ 4) ∧
      (2 : ℝ) * ((Finset.Icc 1 3 : Finset ℕ).filter (fun v : ℕ => (2 : ℝ) ≤ (v : ℝ))).card = 4 := by
  refine ⟨fun p hp => ?_, ?_⟩
  · have hcongr : (Finset.Icc 1 3 : Finset ℕ).filter (fun v : ℕ => p ≤ (v : ℝ)) =
        (Finset.Icc 1 3 : Finset ℕ).filter (fun v : ℕ => ⌈p⌉₊ ≤ v) := by
      apply Finset.filter_congr
      intro v _
      rw [Nat.ceil_le]
    rw [hcongr]
    have hb : ∀ k : ℕ, k * ((Finset.Icc 1 3 : Finset ℕ).filter (fun v : ℕ => k ≤ v)).card ≤ 4 := by
      intro k
      rcases Nat.lt_or_ge k 4 with h | h
      · interval_cases k <;> decide
      · have : ((Finset.Icc 1 3 : Finset ℕ).filter (fun v : ℕ => k ≤ v)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro v hv
          simp only [Finset.mem_Icc] at hv
          omega
        rw [this]; omega
    have h2 : ((⌈p⌉₊ * ((Finset.Icc 1 3 : Finset ℕ).filter (fun v : ℕ => ⌈p⌉₊ ≤ v)).card : ℕ) : ℝ)
        ≤ 4 := by exact_mod_cast hb _
    push_cast at h2
    have := mul_le_mul_of_nonneg_right (Nat.le_ceil p)
      (Nat.cast_nonneg (α := ℝ) ((Finset.Icc 1 3 : Finset ℕ).filter (fun v : ℕ => ⌈p⌉₊ ≤ v)).card)
    linarith
  · have hcongr : (Finset.Icc 1 3 : Finset ℕ).filter (fun v : ℕ => (2 : ℝ) ≤ (v : ℝ)) =
        (Finset.Icc 1 3 : Finset ℕ).filter (fun v : ℕ => 2 ≤ v) := by
      apply Finset.filter_congr
      intro v _
      constructor
      · intro h; exact_mod_cast h
      · intro h; exact_mod_cast h
    rw [hcongr]
    have : ((Finset.Icc 1 3 : Finset ℕ).filter (fun v : ℕ => 2 ≤ v)).card = 2 := by decide
    rw [this]; norm_num

/-- **Footnote 17** (Tirole, p. 73). A consumer of valuation `v` accepts the price `4` in period
1, rather than wait for the price `2` in period 2, iff `v − 4 ≥ δ(v − 2)`, i.e. iff
`v ≥ (4 − 2δ)/(1 − δ)` (for `δ < 1`). -/
theorem footnote_1_17 {v δ : ℝ} (hδ : δ < 1) :
    v - 4 ≥ δ * (v - 2) ↔ v ≥ (4 - 2 * δ) / (1 - δ) := by
  rw [ge_iff_le, ge_iff_le, div_le_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- **Claim** (Tirole, footnote 17, p. 73: "Such v's exist if the discount factor is not too
close to unity"). Among the valuations `1, …, 7`, some consumer accepts `4` in period 1 iff
`δ ≤ 3/5`; and the consumer of valuation 4 does not buy at `4` when `δ > 0`. -/
theorem claim_1_1_3_c {δ : ℝ} (hδ : δ < 1) :
    ((∃ v ∈ (Finset.Icc 1 7 : Finset ℕ), (v : ℝ) - 4 ≥ δ * ((v : ℝ) - 2)) ↔ δ ≤ 3 / 5) ∧
      (0 < δ → (4 : ℝ) - 4 < δ * (4 - 2)) := by
  refine ⟨⟨fun ⟨v, hv, h⟩ => ?_, fun h => ⟨7, by simp, by push_cast; linarith⟩⟩,
    fun h => by linarith⟩
  simp only [Finset.mem_Icc] at hv
  have : (v : ℝ) ≤ 7 := by exact_mod_cast hv.2
  nlinarith

/-! ### Rent seeking (§1.3) -/

/-- **Claim** (Tirole, §1.3, p. 77). Ten firms each spending `1` for a 10 percent chance of the
rent `10`: each firm's expected rent equals its cost, and the total cost equals the rent
(rent dissipation, axiom 1). -/
theorem claim_1_3_b :
    (1 / 10 : ℝ) * 10 = 1 ∧ (∑ _i ∈ Finset.range 10, (1 : ℝ)) = 10 := by
  refine ⟨by norm_num, ?_⟩
  simp

/-- **Claim** (Tirole, §1.3, p. 77). Free entry into rent seeking: with `n` symmetric firms each
spending `e` for an equal chance `1/n` of the rent `R`, zero expected profit (`R/n = e`) means
the total expenditure `n e` equals the rent. -/
theorem claim_1_3_c {n : ℕ} {R e : ℝ} (hn : 0 < n) (hzero : R / n - e = 0) : n * e = R := by
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp at hzero
  linarith

/-- **Claim** (Tirole, §1.3, p. 77). When firms bid for a franchise monopoly worth `Rᵢ` to firm
`i`, with the franchise going to the highest bidder at its bid: if all firms are symmetric
(`Rᵢ = R`) and competition drives the winning bid `b` to the rent, the winner keeps nothing
(the highest bid equals the common rent); with asymmetric bidders, a winning bid equal to the
second-highest valuation `R₂ < R₁` leaves the strongest firm `R₁ − R₂ > 0`. -/
theorem claim_1_3_d {R R₁ R₂ : ℝ} (h : R₂ < R₁) : R - R = 0 ∧ 0 < R₁ - R₂ :=
  ⟨sub_self R, sub_pos.2 h⟩

/-! ### Footnote 45 -/

/-- **Footnote 45** (Tirole, p. 86). A high-quality good is worth `5` to the buyer and costs `4`;
a low-quality good is worth `1` and costs `0`; both equally likely. If trade occurs immediately
at a single price `p ≥ 4` (needed for the high-quality seller to trade), the buyer's expected
surplus is at most `(1/2)5 + (1/2)1 − 4 = −1 < 0`. -/
theorem footnote_1_45 {p : ℝ} (hp : 4 ≤ p) :
    (1 / 2 : ℝ) * 5 + (1 / 2) * 1 - p ≤ -1 ∧ (1 / 2 : ℝ) * 5 + (1 / 2) * 1 - 4 = -1 := by
  exact ⟨by linarith, by norm_num⟩

end TIO.Monopoly
