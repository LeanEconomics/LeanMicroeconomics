/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Order.Interval.Set.Basic

/-!
# One-shot relationships: moral hazard

Tirole, §2.3.1.1, pp. 107-108, with Exercise 2.4 (Answers, p. 127) and §2.3.3.1 (p. 113).

Identical consumers value quality `s ∈ {0, 1}` at `θs`; the monopolist chooses a price `p` and
then a quality, at unit cost `c₁` (high) or `c₀ ∈ [0, c₁)` (low), with `θ > c₁`.

* Without informed consumers (`MHEquilibrium`): in every equilibrium a good that sells has low
  quality (`claim_2_3_1_1_a`); with `c₀ = 0` the equilibrium is `s = 0`, `p = 0`
  (`claim_2_3_1_1_b`); with `c₀ > 0` the market disappears (`claim_2_3_1_1_c`).
* With a fraction `α ∈ (0, 1)` of informed consumers, at a price `p` the continuation play is a
  mixed quality `β` and a fraction `γ` of uninformed buyers (`IsContEq`). The uninformed cannot
  all stay out (`claim_2_3_1_1_d`); if they all buy, the high quality is chosen iff
  `αp ≥ c₁ − (1 − α)c₀` (`claim_2_3_1_1_e`). If `θα ≥ c₁ − (1 − α)c₀`, there is an equilibrium with
  `p = θ` and high quality (`claim_2_3_1_1_f`, with a continuation equilibrium at every price,
  `contEq_exists`), and no equilibrium does better for the monopolist. `footnote_2_11`,
  `footnote_2_12`, `footnote_2_13`; `claim_2_3_1_1_g`: the condition holds exactly for `α` above
  the threshold `(c₁ − c₀)/(θ − c₀)`.
* Exercise 2.4: if `αp < c₁ − (1 − α)c₀` (at `c₁ < p < θ`), the unique continuation equilibrium has
  a fraction `γ = α(p − c₁)/((1 − α)(c₁ − c₀)) ∈ (0, 1)` of uninformed buyers, increasing in `α`,
  and the monopolist randomises with probability `β = p/θ` of high quality.
* §2.3.3.1, imperfect information: below the threshold no continuation equilibrium at any price
  gives the efficient outcome (high quality, everybody buys), above it the efficient outcome is an
  equilibrium; informed consumers exert a positive externality (`claim_2_3_3_1_a`).
-/

namespace TIO.ProductSelection

/-! ### No informed consumers -/

/-- The unit cost of quality `s` (`true` = high): `c₁` or `c₀`. -/
def qualCost (c₀ c₁ : ℝ) (s : Bool) : ℝ := if s then c₁ else c₀

/-- The value `θs` of quality `s` to a consumer. -/
def qualValue (θ : ℝ) (s : Bool) : ℝ := if s then θ else 0

/-- The monopolist's profit at price `p`, quality `s`, when consumers buy (`b`) or not
(Tirole, p. 107; the number of consumers is normalised to one). -/
def mhProfit (c₀ c₁ p : ℝ) (s : Bool) (b : Prop) [Decidable b] : ℝ :=
  if b then p - qualCost c₀ c₁ s else 0

variable (θ c₀ c₁ : ℝ) (p : ℝ) (σ : ℝ → Bool) (b : ℝ → Prop) [DecidablePred b] in
/-- An equilibrium of the one-shot experience-good game without informed consumers
(Tirole, §2.3.1.1, p. 107): a price `p`, a quality `σ(p')` after each price `p'`, and a
purchase rule `b(p')` such that (i) the quality is optimal given the purchase decision,
(ii) consumers buy iff `θE[s] − p' ≥ 0` with rational expectations `E[s] = σ(p')`, and
(iii) `p` is an optimal price. -/
structure MHEquilibrium : Prop where
  quality : ∀ p' s, mhProfit c₀ c₁ p' s (b p') ≤ mhProfit c₀ c₁ p' (σ p') (b p')
  buy : ∀ p', b p' ↔ p' ≤ qualValue θ (σ p')
  price : ∀ p', mhProfit c₀ c₁ p' (σ p') (b p') ≤ mhProfit c₀ c₁ p (σ p) (b p)

/-- **Claim** (Tirole, §2.3.1.1, p. 107). An equilibrium in which the monopolist sells and provides
high quality cannot exist: at any price at which consumers buy, the quality is low (it saves
`c₁ − c₀` without reducing demand), and consumers then buy exactly at the prices `p ≤ 0`. -/
theorem claim_2_3_1_1_a {θ c₀ c₁ p : ℝ} {σ : ℝ → Bool} {b : ℝ → Prop} [DecidablePred b]
    (hθ : 0 ≤ θ) (hc : c₀ < c₁) (he : MHEquilibrium θ c₀ c₁ p σ b) :
    (∀ p', b p' → σ p' = false) ∧ ∀ p', b p' ↔ p' ≤ 0 := by
  have h1 : ∀ p', b p' → σ p' = false := by
    intro p' hb
    by_contra h
    have hs : σ p' = true := by simpa using h
    have := he.quality p' false
    simp only [mhProfit, hb, ↓reduceIte, qualCost, hs, Bool.false_eq_true] at this
    linarith
  refine ⟨h1, fun p' => ⟨fun hb => ?_, fun hp => ?_⟩⟩
  · have := (he.buy p').1 hb
    rwa [h1 p' hb, qualValue] at this
  · apply (he.buy p').2
    unfold qualValue
    split_ifs <;> linarith

/-- **Claim** (Tirole, §2.3.1.1, p. 107). If `c₀ = 0`, the equilibrium consists of `s = 0` and
`p = 0`: such an equilibrium exists, and in every equilibrium the profit is `0` and any sale is of
the low quality at a price `p ≤ 0`. -/
theorem claim_2_3_1_1_b {θ c₁ : ℝ} (hθ : 0 ≤ θ) (hc : 0 < c₁) :
    MHEquilibrium θ 0 c₁ 0 (fun _ => false) (fun p' => p' ≤ 0) ∧
      ∀ p (σ : ℝ → Bool) (b : ℝ → Prop) [DecidablePred b], MHEquilibrium θ 0 c₁ p σ b →
        mhProfit 0 c₁ p (σ p) (b p) = 0 ∧ (b p → σ p = false ∧ p ≤ 0) := by
  refine ⟨⟨fun p' s => ?_, fun p' => ?_, fun p' => ?_⟩, fun p σ b _ he => ?_⟩
  · cases s <;> simp only [mhProfit, qualCost, Bool.false_eq_true, ↓reduceIte] <;>
      split_ifs <;> linarith
  · simp [qualValue]
  · unfold mhProfit qualCost
    simp only [Bool.false_eq_true, ↓reduceIte, le_refl, sub_zero]
    split_ifs <;> linarith
  · obtain ⟨h1, h2⟩ := claim_2_3_1_1_a hθ hc he
    have hle : mhProfit 0 c₁ p (σ p) (b p) ≤ 0 := by
      unfold mhProfit
      split_ifs with hb
      · rw [h1 p hb, qualCost]; simpa using (h2 p).1 hb
      · exact le_rfl
    have hge : 0 ≤ mhProfit 0 c₁ p (σ p) (b p) := by
      have := he.price 0
      have hb0 : b 0 := (h2 0).2 le_rfl
      unfold mhProfit at this
      simp only [hb0, ↓reduceIte, h1 0 hb0, qualCost, Bool.false_eq_true, sub_self] at this
      exact this
    exact ⟨le_antisymm hle hge, fun hb => ⟨h1 p hb, (h2 p).1 hb⟩⟩

/-- **Claim** (Tirole, §2.3.1.1, p. 107). If `c₀ > 0` the market disappears: consumers are
unwilling to pay for quality `0`, the monopolist cannot recover costs, and in every equilibrium
nothing is sold. Such an equilibrium exists. -/
theorem claim_2_3_1_1_c {θ c₀ c₁ : ℝ} (hθ : 0 ≤ θ) (hc₀ : 0 < c₀) (hc : c₀ < c₁) :
    MHEquilibrium θ c₀ c₁ 1 (fun _ => false) (fun p' => p' ≤ 0) ∧
      ∀ p (σ : ℝ → Bool) (b : ℝ → Prop) [DecidablePred b], MHEquilibrium θ c₀ c₁ p σ b → ¬ b p := by
  refine ⟨⟨fun p' s => ?_, fun p' => ?_, fun p' => ?_⟩, fun p σ b _ he hb => ?_⟩
  · cases s <;> simp only [mhProfit, qualCost, Bool.false_eq_true, ↓reduceIte] <;>
      split_ifs <;> linarith
  · simp [qualValue]
  · unfold mhProfit qualCost
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> linarith
  · obtain ⟨h1, h2⟩ := claim_2_3_1_1_a hθ hc he
    have hp := (h2 p).1 hb
    have := he.price 1
    have hb1 : ¬ b 1 := fun h => by linarith [(h2 1).1 h]
    unfold mhProfit at this
    simp only [hb1, hb, ↓reduceIte, h1 p hb, qualCost, Bool.false_eq_true] at this
    linarith

/-! ### A fraction `α` of informed consumers -/

/-- Profit from the high quality at price `p` when a fraction `γ` of the uninformed buy: informed
consumers buy iff `p ≤ θ` (Tirole, §2.3.1.1, p. 107). -/
noncomputable def highProfit (θ c₁ α p γ : ℝ) : ℝ :=
  ((if p ≤ θ then α else 0) + (1 - α) * γ) * (p - c₁)

/-- Profit from the low quality: informed consumers buy only if `p ≤ 0` (p. 108). -/
noncomputable def lowProfit (c₀ α p γ : ℝ) : ℝ :=
  ((if p ≤ 0 then α else 0) + (1 - α) * γ) * (p - c₀)

/-- A continuation equilibrium at price `p`: the monopolist provides the high quality with
probability `β` and a fraction `γ` of the uninformed consumers buy; each mixes only between best
responses, and the uninformed are rational, `θβ` being the expected value of the good
(Tirole, pp. 107-108; Answers to Exercise 2.4, p. 127). -/
structure IsContEq (θ c₀ c₁ α p β γ : ℝ) : Prop where
  β_mem : β ∈ Set.Icc (0 : ℝ) 1
  γ_mem : γ ∈ Set.Icc (0 : ℝ) 1
  high : 0 < β → lowProfit c₀ α p γ ≤ highProfit θ c₁ α p γ
  low : β < 1 → highProfit θ c₁ α p γ ≤ lowProfit c₀ α p γ
  buy : 0 < γ → p ≤ θ * β
  stay : γ < 1 → θ * β ≤ p

/-- The monopolist's expected profit in a continuation equilibrium. -/
noncomputable def contProfit (θ c₀ c₁ α p β γ : ℝ) : ℝ :=
  β * highProfit θ c₁ α p γ + (1 - β) * lowProfit c₀ α p γ

/-- An equilibrium with informed consumers: a continuation equilibrium `(β(p'), γ(p'))` after
every price and an optimal price `p` (Tirole, §2.3.1.1, pp. 107-108). -/
structure InfEquilibrium (θ c₀ c₁ α : ℝ) (p : ℝ) (β γ : ℝ → ℝ) : Prop where
  cont : ∀ p', IsContEq θ c₀ c₁ α p' (β p') (γ p')
  price : ∀ p', contProfit θ c₀ c₁ α p' (β p') (γ p') ≤ contProfit θ c₀ c₁ α p (β p) (γ p)

/-- **Claim** (Tirole, §2.3.1.1, p. 107). Suppose the uninformed consumers do not buy at a price
`p ∈ (c₁, θ)`. Then the only demand comes from the informed, the monopolist's optimal choice is
the high quality, so the uninformed should expect high quality and buy: a contradiction. -/
theorem claim_2_3_1_1_d {θ c₀ c₁ α p β γ : ℝ} (hα : 0 < α) (hc₁ : 0 < c₁) (hp : c₁ < p)
    (hpθ : p < θ)
    (h : IsContEq θ c₀ c₁ α p β γ) : 0 < γ := by
  by_contra hγ
  have hγ0 : γ = 0 := le_antisymm (not_lt.1 hγ) h.γ_mem.1
  have hβ : β = 1 := by
    by_contra hβ
    have := h.low (lt_of_le_of_ne h.β_mem.2 hβ)
    simp only [highProfit, lowProfit, hγ0, hpθ.le, ↓reduceIte, mul_zero, add_zero] at this
    have hp0 : ¬ p ≤ 0 := fun h => by linarith
    simp only [hp0, ↓reduceIte, zero_mul] at this
    nlinarith
  have := h.stay (by rw [hγ0]; norm_num)
  rw [hβ] at this
  linarith

/-- **Claim** (Tirole, §2.3.1.1, p. 108). If the uninformed consumers buy, the monopolist earns
`p − c₁` from the high quality and `(1 − α)(p − c₀)` from the low one, and provides the high
quality iff `p − c₁ ≥ (1 − α)(p − c₀)`, i.e. `αp ≥ c₁ − (1 − α)c₀`. -/
theorem claim_2_3_1_1_e {θ c₀ c₁ α p : ℝ} (hp0 : 0 < p) (hpθ : p ≤ θ) :
    highProfit θ c₁ α p 1 = p - c₁ ∧ lowProfit c₀ α p 1 = (1 - α) * (p - c₀) ∧
      (lowProfit c₀ α p 1 ≤ highProfit θ c₁ α p 1 ↔ c₁ - (1 - α) * c₀ ≤ α * p) := by
  have hp0' : ¬ p ≤ 0 := not_le.2 hp0
  have hh : highProfit θ c₁ α p 1 = p - c₁ := by simp [highProfit, hpθ]
  have hl : lowProfit c₀ α p 1 = (1 - α) * (p - c₀) := by simp [lowProfit, hp0']
  refine ⟨hh, hl, ?_⟩
  rw [hh, hl]
  constructor <;> intro h <;> linarith

/-- Any continuation equilibrium yields at most `θ − c₁` (when `θ > c₁ > c₀ ≥ 0`). -/
theorem contProfit_le {θ c₀ c₁ α p β γ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hc₀ : 0 ≤ c₀)
    (hc : c₀ < c₁) (hθ : c₁ < θ) (h : IsContEq θ c₀ c₁ α p β γ) :
    contProfit θ c₀ c₁ α p β γ ≤ θ - c₁ := by
  obtain ⟨⟨hβ0, hβ1⟩, ⟨hγ0, hγ1⟩, hhigh, hlow, hbuy, hstay⟩ := h
  have hw : 0 ≤ (1 - α) * γ := mul_nonneg (by linarith) hγ0
  -- the high-quality profit is at most `θ − c₁`
  have hH : highProfit θ c₁ α p γ ≤ θ - c₁ := by
    unfold highProfit
    split_ifs with hpθ
    · rcases le_or_gt c₁ p with hp | hp
      · have : α + (1 - α) * γ ≤ 1 := by nlinarith
        nlinarith
      · nlinarith
    · -- `p > θ`: the uninformed do not buy
      have : γ = 0 := by
        by_contra hne
        have := hbuy (lt_of_le_of_ne hγ0 (Ne.symm hne))
        nlinarith
      subst this
      simp only [mul_zero, add_zero, zero_mul]
      linarith
  -- the low-quality profit is at most `θ − c₁`
  have hL : lowProfit c₀ α p γ ≤ θ - c₁ ∨ β = 1 := by
    rcases eq_or_lt_of_le hβ0 with hb | hb
    · left
      have hp : p ≤ 0 ∨ γ = 0 := by
        by_cases hγ : γ = 0
        · exact Or.inr hγ
        · left; have := hbuy (lt_of_le_of_ne hγ0 (Ne.symm hγ)); rw [← hb] at this; linarith
      unfold lowProfit
      rcases hp with hp | hγ
      · have : 0 ≤ (if p ≤ 0 then α else 0) + (1 - α) * γ := by split_ifs; linarith
        nlinarith
      · subst hγ
        split_ifs with hp0
        · nlinarith
        · simp only [mul_zero, add_zero, zero_mul]; linarith
    · by_cases hb1 : β = 1
      · exact Or.inr hb1
      · left; exact (hhigh hb).trans hH
  unfold contProfit
  rcases hL with hL | hb1
  · nlinarith
  · rw [hb1]; linarith

/-- **Claim** (Tirole, §2.3.1.1, p. 108). If `θα ≥ c₁ − (1 − α)c₀`, there is an equilibrium in which
the monopolist charges `p = θ` and provides the high quality, everybody buying; no equilibrium
gives the monopolist more than `θ − c₁`. The continuation play off the equilibrium price is
constructed explicitly. -/
theorem claim_2_3_1_1_f {θ c₀ c₁ α : ℝ} (hα : 0 < α) (hα1 : α < 1) (hc₀ : 0 ≤ c₀)
    (hc : c₀ < c₁) (hθ : c₁ < θ) (hcond : c₁ - (1 - α) * c₀ ≤ θ * α) :
    ∃ β γ : ℝ → ℝ, InfEquilibrium θ c₀ c₁ α θ β γ ∧ β θ = 1 ∧ γ θ = 1 ∧
      contProfit θ c₀ c₁ α θ (β θ) (γ θ) = θ - c₁ := by
  -- continuation play: high quality and purchases on `(c₁, θ]` when the condition holds there;
  -- the mixed equilibrium of Exercise 2.4 otherwise; low quality and no uninformed purchases at
  -- prices in `(0, c₁]` or above `θ`; low quality and purchases at `p ≤ 0`
  let thr : ℝ → Prop := fun p => c₁ - (1 - α) * c₀ ≤ α * p
  let β : ℝ → ℝ := fun p =>
    if p ≤ 0 then 0 else if p ≤ c₁ then 0 else if p ≤ θ then (if thr p then 1 else p / θ) else 0
  let γ : ℝ → ℝ := fun p =>
    if p ≤ 0 then 1 else if p ≤ c₁ then 0 else if p ≤ θ then
      (if thr p then 1 else α * (p - c₁) / ((1 - α) * (c₁ - c₀))) else 0
  have hθ0 : 0 < θ := by linarith
  have hcθ : ¬ θ ≤ c₁ := not_le.2 hθ
  have hθn : ¬ θ ≤ 0 := not_le.2 hθ0
  have ht : thr θ := by simp only [thr]; linarith
  have hβθ : β θ = 1 := by simp only [β, hθn, hcθ, le_refl, ht, ↓reduceIte]
  have hγθ : γ θ = 1 := by simp only [γ, hθn, hcθ, le_refl, ht, ↓reduceIte]
  have hval : contProfit θ c₀ c₁ α θ (β θ) (γ θ) = θ - c₁ := by
    rw [hβθ, hγθ, contProfit]; simp [highProfit]
  have hce : ∀ p, IsContEq θ c₀ c₁ α p (β p) (γ p) := by
    intro p
    have hd : 0 < (1 - α) * (c₁ - c₀) := mul_pos (by linarith) (by linarith)
    by_cases h0 : p ≤ 0
    · have hb : β p = 0 := by simp [β, h0]
      have hg : γ p = 1 := by simp [γ, h0]
      rw [hb, hg]
      refine ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩, fun h => absurd h (lt_irrefl 0),
        fun _ => ?_, fun _ => by linarith, fun h => absurd h (lt_irrefl 1)⟩
      simp only [highProfit, lowProfit, h0, ↓reduceIte, h0.trans hθ0.le]
      nlinarith
    by_cases h1 : p ≤ c₁
    · have hb : β p = 0 := by simp [β, h0, h1]
      have hg : γ p = 0 := by simp [γ, h0, h1]
      rw [hb, hg]
      refine ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, fun h => absurd h (lt_irrefl 0),
        fun _ => ?_, fun h => absurd h (lt_irrefl 0), fun _ => by linarith⟩
      simp only [highProfit, lowProfit, h0, ↓reduceIte, mul_zero, add_zero, zero_mul]
      split_ifs <;> nlinarith
    by_cases h2 : p ≤ θ
    · push Not at h0 h1
      by_cases ht : thr p
      · have hb : β p = 1 := by simp [β, h0.not_ge, h1.not_ge, h2, ht]
        have hg : γ p = 1 := by simp [γ, h0.not_ge, h1.not_ge, h2, ht]
        rw [hb, hg]
        refine ⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩, fun _ => ?_,
          fun h => absurd h (lt_irrefl 1), fun _ => by linarith, fun h => absurd h (lt_irrefl 1)⟩
        exact (claim_2_3_1_1_e h0 h2).2.2.2 ht
      · have hb : β p = p / θ := by simp [β, h0.not_ge, h1.not_ge, h2, ht]
        have hg : γ p = α * (p - c₁) / ((1 - α) * (c₁ - c₀)) := by
          simp [γ, h0.not_ge, h1.not_ge, h2, ht]
        have ht' : α * p < c₁ - (1 - α) * c₀ := not_le.1 ht
        rw [hb, hg]
        have hγ1 : α * (p - c₁) / ((1 - α) * (c₁ - c₀)) < 1 := by
          rw [div_lt_one hd]; nlinarith
        have hγ0 : 0 < α * (p - c₁) / ((1 - α) * (c₁ - c₀)) :=
          div_pos (mul_pos hα (by linarith)) hd
        have heq : highProfit θ c₁ α p (α * (p - c₁) / ((1 - α) * (c₁ - c₀))) =
            lowProfit c₀ α p (α * (p - c₁) / ((1 - α) * (c₁ - c₀))) := by
          simp only [highProfit, lowProfit, h2, h0.not_ge, ↓reduceIte, zero_add]
          have h1α : 1 - α ≠ 0 := by linarith
          have hcc : c₁ - c₀ ≠ 0 := by linarith
          field_simp
          ring
        refine ⟨⟨div_nonneg (by linarith) hθ0.le, (div_le_one hθ0).2 h2⟩, ⟨hγ0.le, hγ1.le⟩,
          fun _ => heq.ge, fun _ => heq.le, fun _ => ?_, fun _ => ?_⟩ <;>
          rw [mul_div_cancel₀ _ hθ0.ne']
    · push Not at h0 h1 h2
      have hb : β p = 0 := by simp [β, h0.not_ge, h1.not_ge, h2.not_ge]
      have hg : γ p = 0 := by simp [γ, h0.not_ge, h1.not_ge, h2.not_ge]
      rw [hb, hg]
      refine ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, fun h => absurd h (lt_irrefl 0),
        fun _ => ?_, fun h => absurd h (lt_irrefl 0), fun _ => by linarith⟩
      simp [highProfit, lowProfit, h2.not_ge, h0.not_ge]
  refine ⟨β, γ, ⟨hce, fun p' => ?_⟩, hβθ, hγθ, hval⟩
  rw [hval]
  exact contProfit_le hα.le hα1.le hc₀ hc hθ (hce p')

/-- **Footnote 11** (Tirole, p. 108). The condition `θα ≥ c₁ − (1 − α)c₀` says
`θ − c₁ ≥ (1 − α)(θ − c₀)`; and `p = θ` is an upper bound on the price informed consumers pay for
the high quality. -/
theorem footnote_2_11 {θ c₀ c₁ α : ℝ} :
    (c₁ - (1 - α) * c₀ ≤ θ * α ↔ (1 - α) * (θ - c₀) ≤ θ - c₁) ∧
      ∀ γ p, θ < p → highProfit θ c₁ α p γ = (1 - α) * γ * (p - c₁) := by
  refine ⟨⟨fun h => by linarith, fun h => by linarith⟩, fun γ p hp => ?_⟩
  simp [highProfit, not_le.2 hp]

/-- **Footnote 12** (Tirole, p. 108). With `0 < α < 1` and `c₀ < c₁`, the condition
`αp ≥ c₁ − (1 − α)c₀` requires `p > c₁`, which implies `p > c₀`. -/
theorem footnote_2_12 {c₀ c₁ α p : ℝ} (hα : 0 < α) (hα1 : α < 1) (hc : c₀ < c₁)
    (h : c₁ - (1 - α) * c₀ ≤ α * p) : c₁ < p ∧ c₀ < p := by
  have : c₁ < p := by
    by_contra hp
    push Not at hp
    nlinarith
  exact ⟨this, hc.trans this⟩

/-- **Footnote 13** (Tirole, p. 108). In this simple model the producer realises all the efficiency
gains by charging `θ` for the high quality: consumers' surplus `θ − p` is zero and the monopolist's
profit `θ − c₁` is the maximal total surplus `max(θ − c₁, −c₀, 0)`. -/
theorem footnote_2_13 {θ c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hθ : c₁ < θ) :
    θ - θ = 0 ∧ max (θ - c₁) (max (0 - c₀) 0) = θ - c₁ := by
  refine ⟨sub_self θ, ?_⟩
  rw [max_eq_left]
  exact max_le (by linarith) (by linarith)

/-- **Claim** (Tirole, §2.3.1.1, p. 108). The condition is more likely to be satisfied the higher
the
fraction of informed customers: `θα ≥ c₁ − (1 − α)c₀` iff `α ≥ (c₁ − c₀)/(θ − c₀)`, a threshold in
`(0, 1)`. -/
theorem claim_2_3_1_1_g {θ c₀ c₁ α : ℝ} (hc : c₀ < c₁) (hθ : c₁ < θ) :
    (c₁ - (1 - α) * c₀ ≤ θ * α ↔ (c₁ - c₀) / (θ - c₀) ≤ α) ∧
      0 < (c₁ - c₀) / (θ - c₀) ∧ (c₁ - c₀) / (θ - c₀) < 1 := by
  have hd : 0 < θ - c₀ := by linarith
  refine ⟨?_, div_pos (by linarith) hd, (div_lt_one hd).2 (by linarith)⟩
  rw [div_le_iff₀ hd]
  constructor <;> intro h <;> linarith

/-- **Exercise 2.4** (Tirole, p. 108; Answers, p. 127). If `αp < c₁ − (1 − α)c₀` at a price
`c₁ < p < θ`, the continuation equilibrium is unique: only a fraction
`γ = α(p − c₁)/((1 − α)(c₁ − c₀)) ∈ (0, 1)` of the uninformed customers purchase, and the monopolist
randomises, providing the high quality with probability `β = p/θ ∈ (0, 1)`. The monopolist is
indifferent: `αp = c₁ − (1 − α)[(1 − γ)c₁ + γc₀]`. -/
theorem exercise_2_4 {θ c₀ c₁ α p β γ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hc₁ : 0 < c₁)
    (hc : c₀ < c₁) (hp : c₁ < p) (hpθ : p < θ) (hcond : α * p < c₁ - (1 - α) * c₀) :
    (IsContEq θ c₀ c₁ α p β γ ↔
      β = p / θ ∧ γ = α * (p - c₁) / ((1 - α) * (c₁ - c₀))) ∧
      0 < α * (p - c₁) / ((1 - α) * (c₁ - c₀)) ∧ α * (p - c₁) / ((1 - α) * (c₁ - c₀)) < 1 ∧
      0 < p / θ ∧ p / θ < 1 ∧
      α * p = c₁ - (1 - α) * ((1 - α * (p - c₁) / ((1 - α) * (c₁ - c₀))) * c₁ +
        α * (p - c₁) / ((1 - α) * (c₁ - c₀)) * c₀) := by
  have hd : 0 < (1 - α) * (c₁ - c₀) := mul_pos (by linarith) (by linarith)
  have hp0 : 0 < p := by linarith
  have h1α : 1 - α ≠ 0 := by linarith
  have hcc : c₁ - c₀ ≠ 0 := by linarith
  have hθ0 : 0 < θ := hp0.trans hpθ
  have hγ0 : 0 < α * (p - c₁) / ((1 - α) * (c₁ - c₀)) := div_pos (mul_pos hα (by linarith)) hd
  have hγ1 : α * (p - c₁) / ((1 - α) * (c₁ - c₀)) < 1 := by rw [div_lt_one hd]; nlinarith
  have hp0' : ¬ p ≤ 0 := not_le.2 hp0
  -- the two profits as functions of `γ`
  have hH : ∀ g, highProfit θ c₁ α p g = (α + (1 - α) * g) * (p - c₁) := by
    intro g; simp [highProfit, hpθ.le]
  have hL : ∀ g, lowProfit c₀ α p g = (1 - α) * g * (p - c₀) := by
    intro g; simp [lowProfit, hp0']
  refine ⟨⟨fun h => ?_, fun ⟨hb, hg⟩ => ?_⟩, hγ0, hγ1, div_pos hp0 hθ0,
    (div_lt_one hθ0).2 hpθ, by field_simp; ring⟩
  · have hγpos := claim_2_3_1_1_d hα hc₁ hp hpθ h
    -- `γ < 1`: otherwise the high quality is not chosen and the uninformed would not buy
    have hγlt : γ < 1 := by
      by_contra h1
      have hg1 : γ = 1 := le_antisymm h.γ_mem.2 (not_lt.1 h1)
      have hb0 : β = 0 := by
        by_contra hb
        have := h.high (lt_of_le_of_ne h.β_mem.1 (Ne.symm hb))
        rw [hH, hL, hg1] at this
        nlinarith
      have := h.buy hγpos
      rw [hb0] at this
      linarith
    -- the uninformed are indifferent: `θβ = p`
    have hβ : β = p / θ := by
      rw [eq_div_iff hθ0.ne']
      linarith [h.buy hγpos, h.stay hγlt]
    have hβpos : 0 < β := by rw [hβ]; exact div_pos hp0 hθ0
    have hβlt : β < 1 := by rw [hβ]; exact (div_lt_one hθ0).2 hpθ
    -- the monopolist is indifferent, which pins down `γ`
    have heq := le_antisymm (h.low hβlt) (h.high hβpos)
    rw [hH, hL] at heq
    refine ⟨hβ, ?_⟩
    rw [eq_div_iff hd.ne']
    nlinarith
  · have heq : highProfit θ c₁ α p γ = lowProfit c₀ α p γ := by
      rw [hH, hL, hg]
      field_simp
      ring
    rw [hb, hg]
    refine ⟨⟨(div_pos hp0 hθ0).le, ((div_lt_one hθ0).2 hpθ).le⟩, ⟨hγ0.le, hγ1.le⟩,
      fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
    · rw [← hg]; exact heq.ge
    · rw [← hg]; exact heq.le
    · rw [mul_div_cancel₀ _ hθ0.ne']
    · rw [mul_div_cancel₀ _ hθ0.ne']

/-- **Answers to Exercise 2.4** (Tirole, p. 127): "`γ` grows with `α`". -/
theorem exercise_2_4_mono {c₀ c₁ p : ℝ} (hc : c₀ < c₁) (hp : c₁ < p) :
    StrictMonoOn (fun α : ℝ => α * (p - c₁) / ((1 - α) * (c₁ - c₀))) (Set.Ioo 0 1) := by
  intro a ha b hb hab
  simp only
  have hda : 0 < (1 - a) * (c₁ - c₀) := mul_pos (by linarith [ha.2]) (by linarith)
  have hdb : 0 < (1 - b) * (c₁ - c₀) := mul_pos (by linarith [hb.2]) (by linarith)
  rw [div_lt_div_iff₀ hda hdb]
  have : 0 < (p - c₁) * (c₁ - c₀) := mul_pos (by linarith) (by linarith)
  nlinarith

/-- **Claim** (Tirole, §2.3.3.1, p. 113; §2.3.1.1, p. 108). Informed consumers exert a positive
externality: below the threshold `(c₁ − c₀)/(θ − c₀)` there is no continuation equilibrium at any
price `p ∈ (0, θ]` in which the high quality is supplied for sure and everybody buys (the efficient
outcome), while at or above it the efficient outcome is an equilibrium. A subsidy that raises `α`
past the threshold improves welfare. -/
theorem claim_2_3_3_1_a {θ c₀ c₁ α : ℝ} (hα : 0 < α) (hα1 : α < 1) (hc₀ : 0 ≤ c₀)
    (hc : c₀ < c₁) (hθ : c₁ < θ) :
    (α < (c₁ - c₀) / (θ - c₀) → ∀ p, 0 < p → p ≤ θ → ¬ IsContEq θ c₀ c₁ α p 1 1) ∧
      ((c₁ - c₀) / (θ - c₀) ≤ α →
        ∃ β γ : ℝ → ℝ, InfEquilibrium θ c₀ c₁ α θ β γ ∧ β θ = 1 ∧ γ θ = 1) := by
  refine ⟨fun hlt p hp hpθ h => ?_, fun hge => ?_⟩
  · have h1 := h.high one_pos
    rw [(claim_2_3_1_1_e hp hpθ).2.2] at h1
    have h2 : ¬ (c₁ - (1 - α) * c₀ ≤ θ * α) := by
      rw [(claim_2_3_1_1_g hc hθ).1]; exact not_le.2 hlt
    apply h2
    nlinarith
  · obtain ⟨β, γ, h, hb, hg, -⟩ :=
      claim_2_3_1_1_f hα hα1 hc₀ hc hθ ((claim_2_3_1_1_g hc hθ).1.2 hge)
    exact ⟨β, γ, h, hb, hg⟩

end TIO.ProductSelection
