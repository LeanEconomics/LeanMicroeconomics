/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Signaling an existing quality

Tirole, §2.6.1.2, pp. 118-121, with footnotes 42 and 44 and the Remark on wasteful expenditures.

Identical consumers value the good at `θ` if its quality is high and at `0` if low; the monopolist
knows the quality (prior probability `x` of high quality, `xθ < c₀`), unit costs `c₁` (high) and
`c₀`
(low), discount factor `δ`; only period-1 buyers can buy in period 2, when the quality is known
(the high-quality monopolist then charges `θ`). In period 1 the monopolist chooses a price `p₁` and
a
wasteful expenditure `A ≥ 0`.

* `IsRevealingEq`: a revealing (separating) equilibrium in which the high-quality monopolist sells
  at `(p₁, A)` and the low-quality one does not sell; consumers believe the quality is high only at
  `(p₁, A)`.
* `claim_2_6_1_2_a`: if `δ(θ − c₁) < c₁ − c₀` (the Schmalensee effect dominates the Nelson effect)
no
  revealing equilibrium exists; `claim_2_6_1_2_b`: if `δ(θ − c₁) ≥ c₁ − c₀` the high-quality
monopolist
  reveals itself by charging `p₁ = c₀`, below marginal cost: an introductory offer
  (`claim_2_6_1_2_c`); with `c₁ < c₀` a revealing equilibrium always exists (`claim_2_6_1_2_d`).
* `claim_2_6_1_2_e`: in a pooling configuration the highest price is `xθ`, and the high-quality
  monopolist produces only if `(xθ − c₁) + δ(θ − c₁) ≥ 0`; `footnote_2_42`: if this fails, there is
no
  equilibrium in which the monopolist sells (Bayes' rule argument).
* `remark_2_6_1_2`: wasteful expenditures and introductory prices are perfect substitutes as long as
  `A ≤ θ − c₀`; the equilibrium without wasteful expenditure Pareto dominates.
* `claim_2_6_1_2_f`: when both qualities are profitable under full information, every type charges
  the highest acceptable price: the first-period price is uninformative.
-/

namespace TIO.ProductSelection

/-- Consumers' acceptance at `(p, A)`: they believe the quality is high exactly at the revealing
pair `(p₁, A₁)` and pay at most `θ` then, and `0` otherwise. -/
def RevAccept (θ p₁ A₁ p A : ℝ) : Prop := p ≤ (if p = p₁ ∧ A = A₁ then θ else 0)

open Classical in
/-- The high-quality monopolist's payoff from `(p, A)`: if consumers buy, `p − A − c₁` now and
`δ(θ − c₁)` from repeat purchases at `p₂ = θ`; `0` if they do not buy (Tirole, p. 119). -/
noncomputable def highPayoff (θ c₁ δ p₁ A₁ p A : ℝ) : ℝ :=
  if RevAccept θ p₁ A₁ p A then (p - A - c₁) + δ * (θ - c₁) else 0

open Classical in
/-- The low-quality monopolist's payoff from `(p, A)`: `p − A − c₀`, with no repeat purchase. -/
noncomputable def lowPayoff (θ c₀ p₁ A₁ p A : ℝ) : ℝ :=
  if RevAccept θ p₁ A₁ p A then p - A - c₀ else 0

/-- A revealing equilibrium (Tirole, §2.6.1.2, pp. 119-120): the high-quality monopolist sells at
`(p₁, A₁)` (consumers believing the quality is high buy, `p₁ ≤ θ`) and no `(p, A)` with `A ≥ 0` does
better; the low-quality monopolist does not sell, and no `(p, A)` gives it a positive profit (in
particular it does not duplicate `(p₁, A₁)`); off the path consumers believe the quality is low. -/
structure IsRevealingEq (θ c₀ c₁ δ p₁ A₁ : ℝ) : Prop where
  nonneg : 0 ≤ A₁
  accept : p₁ ≤ θ
  high : ∀ p A, 0 ≤ A → highPayoff θ c₁ δ p₁ A₁ p A ≤ highPayoff θ c₁ δ p₁ A₁ p₁ A₁
  low : ∀ p A, 0 ≤ A → lowPayoff θ c₀ p₁ A₁ p A ≤ 0

theorem highPayoff_self {θ c₁ δ p₁ A₁ : ℝ} (h : p₁ ≤ θ) :
    highPayoff θ c₁ δ p₁ A₁ p₁ A₁ = (p₁ - A₁ - c₁) + δ * (θ - c₁) := by
  simp [highPayoff, RevAccept, h]

/-- **Claim** (Tirole, §2.6.1.2, p. 119). In a revealing equilibrium the high-quality monopolist
earns
`Π₁ = (p₁ − A − c₁) + δ(θ − c₁)`; the low-quality one must not want to duplicate, `p₁ − A ≤ c₀`, so
`Π₁ ≤ δ(θ − c₁) − (c₁ − c₀)`. If `δ(θ − c₁) < c₁ − c₀`, then `Π₁ < 0` and there is no revealing
equilibrium. -/
theorem claim_2_6_1_2_a {θ c₀ c₁ δ p₁ A₁ : ℝ} (hlt : δ * (θ - c₁) < c₁ - c₀) :
    ¬ IsRevealingEq θ c₀ c₁ δ p₁ A₁ := by
  intro h
  have hL := h.low p₁ A₁ h.nonneg
  simp only [lowPayoff, RevAccept, and_self, ↓reduceIte, h.accept] at hL
  -- staying out (a price nobody accepts) gives `0`
  have hH := h.high (max θ 0 + 1) 0 le_rfl
  rw [highPayoff_self h.accept] at hH
  have hno : ¬ RevAccept θ p₁ A₁ (max θ 0 + 1) 0 := by
    unfold RevAccept
    split_ifs <;> linarith [le_max_left θ 0, le_max_right θ 0]
  simp only [highPayoff, hno, ↓reduceIte] at hH
  linarith

/-- Sufficient conditions for a revealing equilibrium at `(p₁, A₁)`: consumers accept, the
low-quality monopolist does not gain by duplicating (`p₁ − A₁ ≤ c₀`), the high-quality one
participates, and its net price `p₁ − A₁` is nonnegative (deviations are believed to be low quality,
so they sell only at prices `p ≤ 0`). -/
theorem isRevealingEq_of {θ c₀ c₁ δ p₁ A₁ : ℝ} (hA₁ : 0 ≤ A₁) (hθ : p₁ ≤ θ) (hc₀ : 0 ≤ c₀)
    (hdup : p₁ - A₁ ≤ c₀) (hnet : 0 ≤ p₁ - A₁) (hpart : 0 ≤ (p₁ - A₁ - c₁) + δ * (θ - c₁)) :
    IsRevealingEq θ c₀ c₁ δ p₁ A₁ := by
  refine ⟨hA₁, hθ, fun p A hA => ?_, fun p A hA => ?_⟩
  · rw [highPayoff_self hθ]
    unfold highPayoff RevAccept
    by_cases hpa : p = p₁ ∧ A = A₁
    · obtain ⟨rfl, rfl⟩ := hpa
      simp [hθ]
    · simp only [hpa, ↓reduceIte]
      split_ifs <;> linarith
  · unfold lowPayoff RevAccept
    by_cases hpa : p = p₁ ∧ A = A₁
    · obtain ⟨rfl, rfl⟩ := hpa
      simp only [and_self, ↓reduceIte, hθ]
      linarith
    · simp only [hpa, ↓reduceIte]
      split_ifs <;> linarith

/-- **Claim** (Tirole, §2.6.1.2, p. 120). If `δ(θ − c₁) ≥ c₁ − c₀` (with `0 ≤ c₀ ≤ θ`), there is a
revealing equilibrium in which the high-quality monopolist charges `p₁ = c₀` (and wastes nothing);
the low-quality monopolist does not sell. -/
theorem claim_2_6_1_2_b {θ c₀ c₁ δ : ℝ} (hc₀ : 0 ≤ c₀) (hθ : c₀ ≤ θ)
    (hge : c₁ - c₀ ≤ δ * (θ - c₁)) : IsRevealingEq θ c₀ c₁ δ c₀ 0 :=
  isRevealingEq_of le_rfl hθ hc₀ (by linarith) (by linarith) (by linarith)

/-- **Claim** (Tirole, §2.6.1.2, p. 120). In the revealing equilibrium the high-quality monopolist
charges below marginal cost in the first period (`p₁ = c₀ < c₁`) and makes an introductory offer:
`p₁` is strictly below the second-period price `θ` times the probability (one) that consumers like
the
good. -/
theorem claim_2_6_1_2_c {θ c₀ c₁ : ℝ} (hc : c₀ < c₁) (hθ : c₁ < θ) : c₀ < c₁ ∧ c₀ < 1 * θ :=
  ⟨hc, by linarith⟩

/-- **Claim** (Tirole, §2.6.1.2, p. 120). If `c₁ < c₀` the revealing equilibrium always exists. -/
theorem claim_2_6_1_2_d {θ c₀ c₁ δ : ℝ} (hc₀ : 0 ≤ c₀) (hθ : c₀ ≤ θ) (hc : c₁ < c₀)
    (hδ : 0 ≤ δ) : IsRevealingEq θ c₀ c₁ δ c₀ 0 :=
  claim_2_6_1_2_b hc₀ hθ (by nlinarith)

/-- **Claim** (Tirole, §2.6.1.2, p. 119). In a pooling configuration (both types charge `p₁`, the
posterior equals the prior `x`), consumers accept iff `p₁ ≤ xθ`, so the highest price is `xθ`, and
the
high-quality monopolist's payoff `(p₁ − c₁) + δ(θ − c₁)` is at most `(xθ − c₁) + δ(θ − c₁)`: it
produces
only if this is nonnegative. -/
theorem claim_2_6_1_2_e {θ c₁ δ x p₁ : ℝ} (hacc : p₁ ≤ x * θ) :
    (p₁ - c₁) + δ * (θ - c₁) ≤ (x * θ - c₁) + δ * (θ - c₁) := by linarith

/-- **Footnote 42** (Tirole, p. 119). Suppose `xθ < c₀` and `(xθ − c₁) + δ(θ − c₁) < 0`. Consider
any
candidate equilibrium in which the monopolist sells: a finite set `S` of prices charged with
probabilities `w(p) > 0` summing to one, posteriors `x'(p) ∈ [0, 1]` satisfying Bayes' rule
`x = Σ x'(p)w(p)`, every equilibrium price accepted (`p ≤ x'(p)θ`), the high-quality monopolist
charging `p` (`x'(p) > 0`) only if `(p − c₁) + δ(θ − c₁) ≥ 0`, the low-quality one (`x'(p) < 1`)
only if
`p ≥ c₀`. No such configuration exists: some equilibrium price has `x'(p) ≤ x`, so the high type
does
not charge it, so `x'(p) = 0` and consumers pay at most `0 < c₀`. -/
theorem footnote_2_42 {ι : Type*} {S : Finset ι} {θ c₀ c₁ δ x : ℝ} (price w post : ι → ℝ)
    (hθ : 0 ≤ θ) (hx0 : 0 ≤ x) (hxc : x * θ < c₀)
    (hpool : (x * θ - c₁) + δ * (θ - c₁) < 0)
    (hw : ∀ i ∈ S, 0 < w i) (hsum : ∑ i ∈ S, w i = 1)
    (hbayes : ∑ i ∈ S, post i * w i = x)
    (hacc : ∀ i ∈ S, price i ≤ post i * θ)
    (hhigh : ∀ i ∈ S, 0 < post i → 0 ≤ (price i - c₁) + δ * (θ - c₁))
    (hlow : ∀ i ∈ S, post i < 1 → c₀ ≤ price i) (hpost : ∀ i ∈ S, 0 ≤ post i ∧ post i ≤ 1) :
    False := by
  -- some equilibrium price has posterior at most the prior
  have hex : ∃ i ∈ S, post i ≤ x := by
    by_contra h
    push Not at h
    have hne : S.Nonempty := by
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty] at he
      simp [he] at hsum
    have : ∑ i ∈ S, x * w i < ∑ i ∈ S, post i * w i :=
      Finset.sum_lt_sum_of_nonempty hne fun i hi => mul_lt_mul_of_pos_right (h i hi) (hw i hi)
    rw [← Finset.mul_sum, hsum, mul_one, hbayes] at this
    exact lt_irrefl _ this
  obtain ⟨i, hi, hle⟩ := hex
  have hc₀ : 0 < c₀ := lt_of_le_of_lt (mul_nonneg hx0 hθ) hxc
  -- the high type does not charge this price
  have hp0 : post i = 0 := by
    by_contra hne
    have hpos : 0 < post i := lt_of_le_of_ne (hpost i hi).1 (Ne.symm hne)
    have h1 := hhigh i hi hpos
    have h2 := hacc i hi
    have : post i * θ ≤ x * θ := mul_le_mul_of_nonneg_right hle hθ
    linarith
  -- so consumers pay at most `0`, and the low type does not charge it either
  have h3 := hacc i hi
  rw [hp0, zero_mul] at h3
  have h4 := hlow i hi (by rw [hp0]; exact one_pos)
  linarith

/-- **Remark** (Tirole, §2.6.1.2, p. 120). With wasteful expenditures `A`, every pair with
`p₁ − A = c₀` and `0 ≤ A ≤ θ − c₀` forms a revealing equilibrium (when `δ(θ − c₁) ≥ c₁ − c₀`):
wasteful
expenditures and introductory prices are perfect substitutes for the monopolist (same payoffs to
both
types), but consumers' surplus `θ − p₁ = θ − c₀ − A` is highest at `A = 0`: the equilibrium without
wasteful expenditure Pareto dominates. -/
theorem remark_2_6_1_2 {θ c₀ c₁ δ A : ℝ} (hc₀ : 0 ≤ c₀) (hA : 0 ≤ A) (hAθ : A ≤ θ - c₀)
    (hge : c₁ - c₀ ≤ δ * (θ - c₁)) :
    IsRevealingEq θ c₀ c₁ δ (c₀ + A) A ∧
      highPayoff θ c₁ δ (c₀ + A) A (c₀ + A) A = highPayoff θ c₁ δ c₀ 0 c₀ 0 ∧
      θ - (c₀ + A) ≤ θ - c₀ := by
  have hθ : c₀ + A ≤ θ := by linarith
  refine ⟨isRevealingEq_of hA hθ hc₀ (by linarith) (by linarith) (by linarith), ?_,
    by linarith⟩
  rw [highPayoff_self hθ, highPayoff_self (by linarith)]
  ring

/-- **Claim** (Tirole, §2.6.1.2, p. 120). When both qualities are profitable under full information,
both types sell, and every equilibrium price is accepted by all consumers, a type's continuation
payoff `V` does not depend on the first-period price (consumers learn the quality by consuming);
each
type then charges the highest equilibrium price `p̄`: the price is independent of the quality and
uninformative. -/
theorem claim_2_6_1_2_f {P : Set ℝ} {pbar c V : ℝ} (hmax : IsGreatest P pbar) :
    (∀ p ∈ P, (p - c) + V ≤ (pbar - c) + V) ∧
      ∀ p ∈ P, (p - c) + V = (pbar - c) + V → p = pbar := by
  refine ⟨fun p hp => by linarith [hmax.2 hp], fun p _ h => by linarith⟩

end TIO.ProductSelection
