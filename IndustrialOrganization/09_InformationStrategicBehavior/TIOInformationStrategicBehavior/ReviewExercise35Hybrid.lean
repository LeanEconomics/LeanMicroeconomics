/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOInformationStrategicBehavior.ReviewExercise35Support

/-!
# Review Exercise 35(ii): existence of hybrid equilibria

Tirole, Review Exercise 35(ii), p. 470. A hybrid (semi-separating) equilibrium is a symmetric
equilibrium (`IsRE35MixPBE`) with a price played by both types and a price played by one type
only (`IsRE35Hybrid`).

* **Exact characterisation** (`review_exercise_35_ii_hybrid_iff`, for `δ > 0`, `d ≠ 0`): a
  hybrid equilibrium exists iff `RE35HybCond` holds: there are a high-type distortion `x` and an
  interior reputation `c ∈ (c_L, c_H)` such that both types prefer the shared price (with
  reputation `c`) to their one-period best responses with the worst reputation, and either
  `c > c̄` and the low type is indifferent with its revealed best response (`re35HybEL`), or
  `c < c̄` and a revealed high-type price exists that the high type finds as good and the low
  type does not mimic (`re35HybHO`), or `c = c̄` and both. Necessity (no condition on `δ`, `d`)
  uses the support structure and the martingale property of posteriors
  (`re35Hybrid_necessary`); sufficiency builds a three-price equilibrium
  (`re35_hyb3_pbe`, `re35Hybrid_sufficient`); the mean price is never an obstruction because
  the fixed point `m = BR_H(m) + offset` always has a solution.
* **Nonexistence.** If `2δ (ΔG_L + ΔG_H) < b ((c_H − c_L)/2)²` no equilibrium has a shared price
  (`review_exercise_35_ii_no_shared`), so there is no hybrid and no pooling equilibrium; instance
  `review_exercise_35_ii_no_hybrid_instance`. Existence instance:
  `review_exercise_35_ii_hybrid_exists_instance`.
-/

namespace TIO.InformationStrategicBehavior

open TIO.ShortRunPriceCompetition Finset

variable {a b d cL cH δ : ℝ}

/-- A hybrid (semi-separating) symmetric equilibrium: an equilibrium with a price played by both
types and a price played by only one type. -/
def IsRE35Hybrid (a b d cL cH δ : ℝ) (S : Finset ℝ) (σ : Bool → ℝ → ℝ) (μ : ℝ → ℝ) : Prop :=
  IsRE35MixPBE a b d cL cH δ S σ μ ∧ (∃ p ∈ S, 0 < σ true p ∧ 0 < σ false p) ∧
    ∃ p ∈ S, (0 < σ true p ∧ σ false p = 0) ∨ (σ true p = 0 ∧ 0 < σ false p)

/-- The low type's second-period payoff at reputation `c` (rival at the prior mean). -/
noncomputable def re35GL (a b d cL cH c : ℝ) : ℝ := re35G a b d cL c ((cL + cH) / 2)

/-- The high type's second-period payoff at reputation `c` (rival at the prior mean). -/
noncomputable def re35GH (a b d cL cH c : ℝ) : ℝ := re35G a b d cH c ((cL + cH) / 2)

/-- The low type is indifferent between the shared price (distortion `x` of the high type,
reputation `c`) and its revealed one-period best response. -/
def re35HybEL (a b d cL cH δ x c : ℝ) : Prop :=
  b * (x + (cH - cL) / 2) ^ 2 = δ * (re35GL a b d cL cH c - re35GL a b d cL cH cL)

/-- A revealed price of the high type (distortion `y`) that the high type finds as good as the
shared price and the low type does not mimic. -/
def re35HybHO (a b d cL cH δ x c : ℝ) : Prop :=
  ∃ y, b * y ^ 2 = b * x ^ 2 + δ * (re35GH a b d cL cH cH - re35GH a b d cL cH c) ∧
    b * (x + (cH - cL) / 2) ^ 2 + δ * (re35GL a b d cL cH cH - re35GL a b d cL cH c) ≤
      b * (y + (cH - cL) / 2) ^ 2

/-- **The existence condition for hybrid equilibria.** -/
def RE35HybCond (a b d cL cH δ : ℝ) : Prop :=
  ∃ x c, cL < c ∧ c < cH ∧
    b * x ^ 2 ≤ δ * (re35GH a b d cL cH c - re35GH a b d cL cH cL) ∧
    b * (x + (cH - cL) / 2) ^ 2 ≤ δ * (re35GL a b d cL cH c - re35GL a b d cL cH cL) ∧
    (((cL + cH) / 2 < c ∧ re35HybEL a b d cL cH δ x c) ∨
      (c < (cL + cH) / 2 ∧ re35HybHO a b d cL cH δ x c) ∨
      (c = (cL + cH) / 2 ∧ re35HybEL a b d cL cH δ x c ∧ re35HybHO a b d cL cH δ x c))

/-- The reduced payoffs in terms of the distance to the high type's best response `B`. -/
theorem re35R_offsets (hb : 0 < b) {m B : ℝ} (hB : saiBR a b d cH m = B) (q c : ℝ) :
    re35R a b d cL cH δ m true q c = (a + d * m - b * cL) ^ 2 / (4 * b) -
        b * (q - B + (cH - cL) / 2) ^ 2 + δ * re35GL a b d cL cH c ∧
      re35R a b d cL cH δ m false q c = (a + d * m - b * cH) ^ 2 / (4 * b) -
        b * (q - B) ^ 2 + δ * re35GH a b d cL cH c := by
  have hL : saiBR a b d cL m = B - (cH - cL) / 2 := by
    have := re35BR_sub (a := a) (d := d) (cL := cL) (cH := cH) hb m; linarith
  rw [re35R_sq' hb, re35R_sq' hb]
  simp only [saiCost, ↓reduceIte, Bool.false_eq_true, hL, hB, re35GL, re35GH]
  exact ⟨by ring, trivial⟩

/-- The second-period payoffs are strictly increasing in the reputation on `[c_L, c_H]` when
`d ≠ 0`. -/
theorem re35G_strict_mono (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hd0 : d ≠ 0) (hc : cL ≤ cH)
    (hm : 0 ≤ re35X a b d cL cH cL cH) (t : Bool) {c₁ c₂ : ℝ} (h1 : cL ≤ c₁) (h12 : c₁ < c₂) :
    re35G a b d (saiCost cL cH t) c₁ ((cL + cH) / 2) <
      re35G a b d (saiCost cL cH t) c₂ ((cL + cH) / 2) := by
  rw [re35G_eq_X hb, re35G_eq_X hb]
  have hX := re35X_nonneg hb hd hc hm h1 t
  have hs := re35X_sub (cL := cL) (cH := cH) (a := a) hd c₁ c₂ (saiCost cL cH t)
  have he := mul_pos (re35E_pos hb hd hd0) (sub_pos.2 h12)
  have hsq : re35X a b d cL cH c₁ (saiCost cL cH t) ^ 2 <
      re35X a b d cL cH c₂ (saiCost cL cH t) ^ 2 := by nlinarith
  exact div_lt_div_of_pos_right hsq (by linarith)

/-! ### Necessity -/

/-- In an equilibrium, a shared price gives the two worst-belief bounds of `RE35HybCond`. -/
theorem re35Hyb_shared_bounds (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hc : cL < cH)
    (hδ : 0 ≤ δ) (hm : 0 ≤ re35X a b d cL cH cL cH) {S : Finset ℝ} {σ : Bool → ℝ → ℝ}
    {μ : ℝ → ℝ} (hE : IsRE35MixPBE a b d cL cH δ S σ μ) {p : ℝ} (hp : p ∈ S)
    (hL : 0 < σ true p) (hH : 0 < σ false p) :
    cL < saiExpCost (μ p) cL cH ∧ saiExpCost (μ p) cL cH < cH ∧
      b * (p - saiBR a b d cH (re35MixMean S σ)) ^ 2 ≤
        δ * (re35GH a b d cL cH (saiExpCost (μ p) cL cH) - re35GH a b d cL cH cL) ∧
      b * (p - saiBR a b d cH (re35MixMean S σ) + (cH - cL) / 2) ^ 2 ≤
        δ * (re35GL a b d cL cH (saiExpCost (μ p) cL cH) - re35GL a b d cL cH cL) := by
  have hμ := re35Mix_shared_mu hE.1 hp hL hH
  have h1 := re35Mix_dev_bound (t := false) hb hd hc.le hδ hm hE hp hH
  have h2 := re35Mix_dev_bound (t := true) hb hd hc.le hδ hm hE hp hL
  have hBR := re35BR_sub (a := a) (d := d) (cL := cL) (cH := cH) hb (re35MixMean S σ)
  simp only [saiCost, ↓reduceIte, Bool.false_eq_true] at h1 h2
  refine ⟨by unfold saiExpCost; nlinarith, by unfold saiExpCost; nlinarith, h1, ?_⟩
  have e : p - saiBR a b d cH (re35MixMean S σ) + (cH - cL) / 2 =
      p - saiBR a b d cL (re35MixMean S σ) := by rw [hBR]; ring
  rw [e]
  exact h2

/-- If the low type has a revealed price, `re35HybEL` holds at every shared price. -/
theorem re35Hyb_EL_of (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hc : cL < cH) (hδ : 0 ≤ δ)
    (hm : 0 ≤ re35X a b d cL cH cL cH) {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ}
    (hE : IsRE35MixPBE a b d cL cH δ S σ μ) {p q : ℝ} (hp : p ∈ S) (hL : 0 < σ true p)
    (hq : q ∈ S) (hqL : 0 < σ true q) (hqH : σ false q = 0) :
    re35HybEL a b d cL cH δ (p - saiBR a b d cH (re35MixMean S σ)) (saiExpCost (μ p) cL cH) := by
  have hq' := review_exercise_35_ii_low_only hb hd hc.le hδ hm hE hq hqL hqH
  have hI := re35Mix_indiff hb hd hE hq hqL hp hL
  rw [re35Mix_low_only_mu hE.1 hq hqL hqH, re35ExpCost_one] at hI
  obtain ⟨o1, _⟩ := re35R_offsets (δ := δ) (cL := cL) (cH := cH) (a := a) (d := d) hb
    (m := re35MixMean S σ) rfl q cL
  obtain ⟨o2, _⟩ := re35R_offsets (δ := δ) (cL := cL) (cH := cH) (a := a) (d := d) hb
    (m := re35MixMean S σ) rfl p (saiExpCost (μ p) cL cH)
  have hBR := re35BR_sub (a := a) (d := d) (cL := cL) (cH := cH) hb (re35MixMean S σ)
  have e : q - saiBR a b d cH (re35MixMean S σ) + (cH - cL) / 2 = 0 := by rw [hq', hBR]; ring
  rw [e] at o1
  unfold re35HybEL
  nlinarith

/-- If the high type has a revealed price, `re35HybHO` holds at every shared price. -/
theorem re35Hyb_HO_of (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) {S : Finset ℝ}
    {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ} (hE : IsRE35MixPBE a b d cL cH δ S σ μ) {p q : ℝ}
    (hp : p ∈ S) (hL : 0 < σ true p) (hH : 0 < σ false p) (hq : q ∈ S)
    (hqL : σ true q = 0) (hqH : 0 < σ false q) :
    re35HybHO a b d cL cH δ (p - saiBR a b d cH (re35MixMean S σ)) (saiExpCost (μ p) cL cH) := by
  obtain ⟨_, hIC⟩ := (isRE35MixPBE_iff hb hd S σ μ).1 hE
  have hμq := re35Mix_high_only_mu hE.1 hq hqL hqH
  have hI := re35Mix_indiff hb hd hE hq hqH hp hH
  have hN := hIC true p hp hL q
  rw [hμq, re35ExpCost_zero] at hI hN
  obtain ⟨o1, o2⟩ := re35R_offsets (δ := δ) (cL := cL) (cH := cH) (a := a) (d := d) hb
    (m := re35MixMean S σ) rfl q cH
  obtain ⟨o3, o4⟩ := re35R_offsets (δ := δ) (cL := cL) (cH := cH) (a := a) (d := d) hb
    (m := re35MixMean S σ) rfl p (saiExpCost (μ p) cL cH)
  refine ⟨q - saiBR a b d cH (re35MixMean S σ), by linarith, by linarith⟩

/-- **Review Exercise 35(ii)**, necessity: every hybrid equilibrium satisfies `RE35HybCond`. If
only the low type has a revealed price, posteriors average to the prior so some shared price
has reputation above `c̄` (and symmetrically for the high type). -/
theorem re35Hybrid_necessary (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b) (hc : cL < cH)
    (hδ : 0 ≤ δ) (hm : 0 ≤ re35X a b d cL cH cL cH) {S : Finset ℝ} {σ : Bool → ℝ → ℝ}
    {μ : ℝ → ℝ} (hH : IsRE35Hybrid a b d cL cH δ S σ μ) : RE35HybCond a b d cL cH δ := by
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  obtain ⟨hE, ⟨ps, hps, hLs, hHs⟩, ⟨p0, hp0, hcase⟩⟩ := hH
  have h := hE.1
  set m := re35MixMean S σ
  have hpos : ∀ t p, σ t p ≠ 0 → 0 < σ t p := fun t p hne =>
    lt_of_le_of_ne (h.1 t p) (Ne.symm hne)
  -- the combined martingale sum
  have hmart : ∑ p ∈ S, (σ true p + σ false p) * (saiExpCost (μ p) cL cH - (cL + cH) / 2) = 0 := by
    have := re35Mix_martingale (cL := cL) (cH := cH) h
    rw [← Finset.sum_add_distrib] at this
    rw [← this]
    exact Finset.sum_congr rfl (fun p _ => by ring)
  -- the conclusion from a shared price with the right side of `c̄`
  have fin : ∀ p ∈ S, 0 < σ true p → 0 < σ false p →
      (((cL + cH) / 2 < saiExpCost (μ p) cL cH ∧
          re35HybEL a b d cL cH δ (p - saiBR a b d cH m) (saiExpCost (μ p) cL cH)) ∨
        (saiExpCost (μ p) cL cH < (cL + cH) / 2 ∧
          re35HybHO a b d cL cH δ (p - saiBR a b d cH m) (saiExpCost (μ p) cL cH)) ∨
        (saiExpCost (μ p) cL cH = (cL + cH) / 2 ∧
          re35HybEL a b d cL cH δ (p - saiBR a b d cH m) (saiExpCost (μ p) cL cH) ∧
          re35HybHO a b d cL cH δ (p - saiBR a b d cH m) (saiExpCost (μ p) cL cH))) →
      RE35HybCond a b d cL cH δ := by
    intro p hp hL hH' hor
    obtain ⟨b1, b2, b3, b4⟩ := re35Hyb_shared_bounds hb hd hc hδ hm hE hp hL hH'
    exact ⟨_, _, b1, b2, b3, b4, hor⟩
  by_cases hLo : ∃ q ∈ S, 0 < σ true q ∧ σ false q = 0
  · obtain ⟨q, hq, hqL, hqH⟩ := hLo
    by_cases hHo : ∃ q ∈ S, σ true q = 0 ∧ 0 < σ false q
    · obtain ⟨q', hq', hq'L, hq'H⟩ := hHo
      have eL := re35Hyb_EL_of hb hd hc hδ hm hE hps hLs hq hqL hqH
      have eH := re35Hyb_HO_of hb hd hE hps hLs hHs hq' hq'L hq'H
      refine fin ps hps hLs hHs ?_
      rcases lt_trichotomy ((cL + cH) / 2) (saiExpCost (μ ps) cL cH) with h1 | h1 | h1
      · exact Or.inl ⟨h1, eL⟩
      · exact Or.inr (Or.inr ⟨h1.symm, eL, eH⟩)
      · exact Or.inr (Or.inl ⟨h1, eH⟩)
    · push Not at hHo
      by_contra hno
      -- every shared price has reputation at most `c̄`
      have hle : ∀ p ∈ S, 0 < σ true p → 0 < σ false p → saiExpCost (μ p) cL cH ≤ (cL + cH) / 2 :=
        fun p hp hL hH' => by
          by_contra hgt
          push Not at hgt
          exact hno (fin p hp hL hH'
            (Or.inl ⟨hgt, re35Hyb_EL_of hb hd hc hδ hm hE hp hL hq hqL hqH⟩))
      have hlt : ∑ p ∈ S, (σ true p + σ false p) * (saiExpCost (μ p) cL cH - (cL + cH) / 2) <
          ∑ p ∈ S, (0 : ℝ) := by
        apply Finset.sum_lt_sum
        · intro p hp
          rcases (h.1 true p).lt_or_eq with hT | hT <;>
            rcases (h.1 false p).lt_or_eq with hF | hF
          · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hle p hp hT hF])
          · rw [re35Mix_low_only_mu h hp hT hF.symm, re35ExpCost_one]
            exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
          · exact absurd hF (not_lt.2 (hHo p hp hT.symm))
          · rw [← hT, ← hF]; simp
        · refine ⟨q, hq, ?_⟩
          rw [re35Mix_low_only_mu h hq hqL hqH, re35ExpCost_one, hqH]
          exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
      rw [hmart, Finset.sum_const_zero] at hlt
      exact lt_irrefl _ hlt
  · push Not at hLo
    rcases hcase with ⟨h0L, h0H⟩ | ⟨h0L, h0H⟩
    · exact absurd h0H (hLo p0 hp0 h0L)
    by_contra hno
    have hge : ∀ p ∈ S, 0 < σ true p → 0 < σ false p → (cL + cH) / 2 ≤ saiExpCost (μ p) cL cH :=
      fun p hp hL hH' => by
        by_contra hgt
        push Not at hgt
        exact hno (fin p hp hL hH'
          (Or.inr (Or.inl ⟨hgt, re35Hyb_HO_of hb hd hE hp hL hH' hp0 h0L h0H⟩)))
    have hlt : ∑ p ∈ S, (0 : ℝ) <
        ∑ p ∈ S, (σ true p + σ false p) * (saiExpCost (μ p) cL cH - (cL + cH) / 2) := by
      apply Finset.sum_lt_sum
      · intro p hp
        rcases (h.1 true p).lt_or_eq with hT | hT <;>
          rcases (h.1 false p).lt_or_eq with hF | hF
        · exact mul_nonneg (by linarith) (by linarith [hge p hp hT hF])
        · exact absurd hF.symm (hLo p hp hT)
        · rw [re35Mix_high_only_mu h hp hT.symm hF, re35ExpCost_zero]
          exact mul_nonneg (by linarith) (by linarith)
        · rw [← hT, ← hF]; simp
      · refine ⟨p0, hp0, ?_⟩
        rw [re35Mix_high_only_mu h hp0 h0L h0H, re35ExpCost_zero, h0L]
        exact mul_pos (by linarith) (by linarith)
    rw [hmart, Finset.sum_const_zero] at hlt
    exact lt_irrefl _ hlt

/-! ### Sufficiency -/

/-- The three-price hybrid strategies: the low type charges `q₀` with probability `α` and the
shared price `p` otherwise; the high type charges `q₁` with probability `β` and `p` otherwise. -/
noncomputable def re35Hyb3Sigma (α β q₀ p q₁ : ℝ) : Bool → ℝ → ℝ := fun t r =>
  if t then (if r = q₀ then α else if r = p then 1 - α else 0)
  else (if r = q₁ then β else if r = p then 1 - β else 0)

/-- The three-price hybrid beliefs: Bayes' rule `(1 − α)/(2 − α − β)` at `p`, high cost at `q₁`
if the high type plays it, low cost otherwise. -/
noncomputable def re35Hyb3Bel (α β p q₁ : ℝ) : ℝ → ℝ := fun r =>
  if r = p then (1 - α) / (2 - α - β) else if r = q₁ then (if β = 0 then 1 else 0) else 1

/-- **Sufficient conditions for a three-price hybrid equilibrium**, in the reduced problem at the
mean price `m`: both types prefer the shared price `p` (reputation `c`) to their best responses
with the worst reputation; if `α > 0`, `q₀` is the low type's best response and it is
indifferent; if `β > 0`, the high type is indifferent between `q₁` (revealed) and `p` and the low
type does not mimic `q₁`. -/
theorem re35_hyb3_pbe (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) {α β q₀ p q₁ m : ℝ}
    (h0p : q₀ ≠ p) (h01 : q₀ ≠ q₁) (hp1 : p ≠ q₁) (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hmean : m = (α * q₀ + (1 - α) * p + β * q₁ + (1 - β) * p) / 2)
    (hBL : re35R a b d cL cH δ m true (saiBR a b d cL m) cL ≤
      re35R a b d cL cH δ m true p (saiExpCost ((1 - α) / (2 - α - β)) cL cH))
    (hBH : re35R a b d cL cH δ m false (saiBR a b d cH m) cL ≤
      re35R a b d cL cH δ m false p (saiExpCost ((1 - α) / (2 - α - β)) cL cH))
    (hEL : 0 < α → q₀ = saiBR a b d cL m ∧ re35R a b d cL cH δ m true q₀ cL =
      re35R a b d cL cH δ m true p (saiExpCost ((1 - α) / (2 - α - β)) cL cH))
    (hHO : 0 < β → re35R a b d cL cH δ m false q₁ cH =
        re35R a b d cL cH δ m false p (saiExpCost ((1 - α) / (2 - α - β)) cL cH) ∧
      re35R a b d cL cH δ m true q₁ cH ≤
        re35R a b d cL cH δ m true p (saiExpCost ((1 - α) / (2 - α - β)) cL cH)) :
    IsRE35MixPBE a b d cL cH δ {q₀, p, q₁} (re35Hyb3Sigma α β q₀ p q₁)
      (re35Hyb3Bel α β p q₁) := by
  have hp0 : p ≠ q₀ := fun e => h0p e.symm
  have h10 : q₁ ≠ q₀ := fun e => h01 e.symm
  have h1p : q₁ ≠ p := fun e => hp1 e.symm
  have hden : 0 < 2 - α - β := by linarith
  have hnot : q₀ ∉ ({p, q₁} : Finset ℝ) := by simp [h0p, h01]
  have hsum : ∀ f : ℝ → ℝ, ∑ r ∈ ({q₀, p, q₁} : Finset ℝ), f r = f q₀ + f p + f q₁ := by
    intro f
    rw [Finset.sum_insert hnot, Finset.sum_pair hp1]
    ring
  set c := saiExpCost ((1 - α) / (2 - α - β)) cL cH
  have hprof : RE35MixProfile {q₀, p, q₁} (re35Hyb3Sigma α β q₀ p q₁)
      (re35Hyb3Bel α β p q₁) := by
    refine ⟨fun t r => ?_, fun t => ?_, fun r => ?_, fun r hr => ?_⟩
    · cases t <;> simp only [re35Hyb3Sigma, Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;>
        linarith
    · rw [hsum]
      cases t <;> simp [re35Hyb3Sigma, h0p, h01, hp1, hp0, h10, h1p]
    · simp only [re35Hyb3Bel]
      split_ifs
      · exact ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).2 (by linarith)⟩
      · norm_num
      · norm_num
      · norm_num
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · simp [re35Hyb3Bel, re35Hyb3Sigma, h0p, h01]
      · simp only [re35Hyb3Bel, re35Hyb3Sigma, hp0, hp1, ↓reduceIte, Bool.false_eq_true]
        field_simp
        ring
      · by_cases hβ : β = 0
        · simp [re35Hyb3Bel, re35Hyb3Sigma, h10, h1p, hβ]
        · simp [re35Hyb3Bel, re35Hyb3Sigma, h10, h1p, hβ]
  have hm : re35MixMean {q₀, p, q₁} (re35Hyb3Sigma α β q₀ p q₁) = m := by
    unfold re35MixMean
    rw [hsum, hsum, hmean]
    simp [re35Hyb3Sigma, h0p, h01, hp1, hp0, h10, h1p]
    ring
  refine (isRE35MixPBE_iff hb hd _ _ _).2 ⟨hprof, ?_⟩
  rw [hm]
  have hbp : saiExpCost (re35Hyb3Bel α β p q₁ p) cL cH = c := by
    simp only [re35Hyb3Bel, ↓reduceIte, c]
  have hb1 : saiExpCost (re35Hyb3Bel α β p q₁ q₁) cL cH = if β = 0 then cL else cH := by
    by_cases hβ : β = 0 <;> simp [re35Hyb3Bel, h1p, hβ, re35ExpCost_one, re35ExpCost_zero]
  have hbo : ∀ r, r ≠ p → r ≠ q₁ → saiExpCost (re35Hyb3Bel α β p q₁ r) cL cH = cL := by
    intro r h1 h2
    simp [re35Hyb3Bel, h1, h2, re35ExpCost_one]
  -- every deviation is bounded by the payoff at `p`
  have hall : ∀ t q, re35R a b d cL cH δ m t q (saiExpCost (re35Hyb3Bel α β p q₁ q) cL cH) ≤
      re35R a b d cL cH δ m t p c := by
    intro t q
    by_cases hqp : q = p
    · rw [hqp, hbp]
    by_cases hq1 : q = q₁
    · rw [hq1, hb1]
      by_cases hβ : β = 0
      · simp only [hβ, ↓reduceIte]
        cases t
        · exact (re35R_le_BR hb m false q₁ cL).trans hBH
        · exact (re35R_le_BR hb m true q₁ cL).trans hBL
      · simp only [hβ, ↓reduceIte]
        have hβp : 0 < β := lt_of_le_of_ne hβ0 (Ne.symm hβ)
        cases t
        · exact (hHO hβp).1.le
        · exact (hHO hβp).2
    · rw [hbo q hqp hq1]
      cases t
      · exact (re35R_le_BR hb m false q cL).trans hBH
      · exact (re35R_le_BR hb m true q cL).trans hBL
  intro t r hr hσ q
  refine (hall t q).trans (le_of_eq ?_)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl
  · cases t
    · simp [re35Hyb3Sigma, h01, h0p] at hσ
    · have hα : 0 < α := by simpa [re35Hyb3Sigma] using hσ
      rw [hbo r h0p h01]
      exact (hEL hα).2.symm
  · rw [hbp]
  · cases t
    · have hβ : 0 < β := by simpa [re35Hyb3Sigma] using hσ
      rw [hb1]
      simp only [hβ.ne', ↓reduceIte]
      exact (hHO hβ).1.symm
    · simp [re35Hyb3Sigma, h10, h1p] at hσ

/-- The three-price construction in offsets: shared price `B + x`, revealed prices `B + z`
(low type, weight `α`) and `B + y` (high type, weight `β`), with `B` chosen so that `B` is the
high type's best response to the resulting mean price. -/
theorem re35_hyb_build (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b) {α β x y z c : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hαβ : 0 < α ∨ 0 < β)
    (hratio : saiExpCost ((1 - α) / (2 - α - β)) cL cH = c) (hzx : z ≠ x) (hzy : z ≠ y)
    (hxy : x ≠ y)
    (hBH : b * x ^ 2 ≤ δ * (re35GH a b d cL cH c - re35GH a b d cL cH cL))
    (hBL : b * (x + (cH - cL) / 2) ^ 2 ≤ δ * (re35GL a b d cL cH c - re35GL a b d cL cH cL))
    (hELc : 0 < α → z = -((cH - cL) / 2) ∧
      b * (x + (cH - cL) / 2) ^ 2 = δ * (re35GL a b d cL cH c - re35GL a b d cL cH cL))
    (hHOc : 0 < β → b * y ^ 2 = b * x ^ 2 + δ * (re35GH a b d cL cH cH - re35GH a b d cL cH c) ∧
      b * (x + (cH - cL) / 2) ^ 2 + δ * (re35GL a b d cL cH cH - re35GL a b d cL cH c) ≤
        b * (y + (cH - cL) / 2) ^ 2) :
    ∃ S σ μ, IsRE35Hybrid a b d cL cH δ S σ μ := by
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  obtain ⟨o, ho⟩ : ∃ o, o = (α * z + (2 - α - β) * x + β * y) / 2 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = 2 * b - d := ⟨_, rfl⟩
  have hE0 : E ≠ 0 := by rw [hE]; linarith
  obtain ⟨B, hBd⟩ : ∃ B, B = (a + d * o + b * cH) / E := ⟨_, rfl⟩
  have hB : saiBR a b d cH (B + o) = B := by
    unfold saiBR
    rw [hBd]
    field_simp
    rw [hE]
    ring
  have hmean : B + o = (α * (B + z) + (1 - α) * (B + x) + β * (B + y) +
      (1 - β) * (B + x)) / 2 := by rw [ho]; ring
  have hBRL : saiBR a b d cL (B + o) = B - (cH - cL) / 2 := by
    have := re35BR_sub (a := a) (d := d) (cL := cL) (cH := cH) hb (B + o); linarith
  have off := fun q c' => re35R_offsets (δ := δ) (cL := cL) (cH := cH) (a := a) (d := d) hb
    hB q c'
  rw [mul_sub] at hBH hBL
  have c1 : re35R a b d cL cH δ (B + o) true (saiBR a b d cL (B + o)) cL ≤
      re35R a b d cL cH δ (B + o) true (B + x) (saiExpCost ((1 - α) / (2 - α - β)) cL cH) := by
    rw [hratio, (off _ _).1, (off _ _).1, hBRL]
    have e1 : B - (cH - cL) / 2 - B + (cH - cL) / 2 = 0 := by ring
    have e2 : B + x - B + (cH - cL) / 2 = x + (cH - cL) / 2 := by ring
    rw [e1, e2]
    linarith
  have c2 : re35R a b d cL cH δ (B + o) false (saiBR a b d cH (B + o)) cL ≤
      re35R a b d cL cH δ (B + o) false (B + x) (saiExpCost ((1 - α) / (2 - α - β)) cL cH) := by
    rw [hratio, (off _ _).2, (off _ _).2, hB]
    have e1 : B + x - B = x := by ring
    rw [e1, sub_self]
    linarith
  have c3 : 0 < α → B + z = saiBR a b d cL (B + o) ∧
      re35R a b d cL cH δ (B + o) true (B + z) cL =
        re35R a b d cL cH δ (B + o) true (B + x)
          (saiExpCost ((1 - α) / (2 - α - β)) cL cH) := by
    intro hα
    obtain ⟨hz, hel⟩ := hELc hα
    rw [mul_sub] at hel
    refine ⟨by rw [hBRL, hz]; ring, ?_⟩
    rw [hratio, (off _ _).1, (off _ _).1, hz]
    have e1 : B + -((cH - cL) / 2) - B + (cH - cL) / 2 = 0 := by ring
    have e2 : B + x - B + (cH - cL) / 2 = x + (cH - cL) / 2 := by ring
    rw [e1, e2]
    linarith
  have c4 : 0 < β → re35R a b d cL cH δ (B + o) false (B + y) cH =
        re35R a b d cL cH δ (B + o) false (B + x)
          (saiExpCost ((1 - α) / (2 - α - β)) cL cH) ∧
      re35R a b d cL cH δ (B + o) true (B + y) cH ≤
        re35R a b d cL cH δ (B + o) true (B + x)
          (saiExpCost ((1 - α) / (2 - α - β)) cL cH) := by
    intro hβ
    obtain ⟨h1, h2⟩ := hHOc hβ
    rw [mul_sub] at h1 h2
    rw [hratio, (off _ _).1, (off _ _).1, (off _ _).2, (off _ _).2]
    have e1 : B + y - B + (cH - cL) / 2 = y + (cH - cL) / 2 := by ring
    have e2 : B + x - B + (cH - cL) / 2 = x + (cH - cL) / 2 := by ring
    have e3 : B + y - B = y := by ring
    have e4 : B + x - B = x := by ring
    rw [e1, e2, e3, e4]
    exact ⟨by linarith, by linarith⟩
  have hzx' : B + z ≠ B + x := fun e => hzx (by linarith)
  have hzy' : B + z ≠ B + y := fun e => hzy (by linarith)
  have hxy' : B + x ≠ B + y := fun e => hxy (by linarith)
  have hPBE := re35_hyb3_pbe hb hd hzx' hzy' hxy' hα0 hα1 hβ0 hβ1 hmean c1 c2 c3 c4
  refine ⟨_, _, _, hPBE, ⟨B + x, by simp, ?_, ?_⟩, ?_⟩
  · simp [re35Hyb3Sigma, hzx'.symm]; linarith
  · simp [re35Hyb3Sigma, hxy']; linarith
  · rcases hαβ with hα | hβ
    · exact ⟨B + z, by simp, Or.inl ⟨by simpa [re35Hyb3Sigma] using hα,
        by simp [re35Hyb3Sigma, hzy', hzx']⟩⟩
    · exact ⟨B + y, by simp, Or.inr ⟨by simp [re35Hyb3Sigma, hzy'.symm, hxy'.symm],
        by simpa [re35Hyb3Sigma] using hβ⟩⟩

/-- **Review Exercise 35(ii)**, sufficiency: `RE35HybCond` gives a hybrid equilibrium
(`δ > 0`, `d ≠ 0`). -/
theorem re35Hybrid_sufficient (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b) (hc : cL < cH)
    (hδ : 0 < δ) (hd0 : d ≠ 0) (hm : 0 ≤ re35X a b d cL cH cL cH)
    (hC : RE35HybCond a b d cL cH δ) : ∃ S σ μ, IsRE35Hybrid a b d cL cH δ S σ μ := by
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  obtain ⟨x, c, hc1, hc2, hBH, hBL, hcase⟩ := hC
  have hh : 0 < (cH - cL) / 2 := by linarith
  have gL := re35G_strict_mono hb hd hd0 hc.le hm true le_rfl hc1
  have gL' := re35G_strict_mono hb hd hd0 hc.le hm true hc1.le hc2
  have gH' := re35G_strict_mono hb hd hd0 hc.le hm false hc1.le hc2
  simp only [saiCost, ↓reduceIte, Bool.false_eq_true] at gL gL' gH'
  change re35GL a b d cL cH cL < re35GL a b d cL cH c at gL
  change re35GL a b d cL cH c < re35GL a b d cL cH cH at gL'
  change re35GH a b d cL cH c < re35GH a b d cL cH cH at gH'
  have hxEL : re35HybEL a b d cL cH δ x c → x ≠ -((cH - cL) / 2) := by
    intro hE hx
    unfold re35HybEL at hE
    rw [hx] at hE
    have : 0 < δ * (re35GL a b d cL cH c - re35GL a b d cL cH cL) := mul_pos hδ (by linarith)
    nlinarith
  have hyHO : ∀ y, b * y ^ 2 = b * x ^ 2 + δ * (re35GH a b d cL cH cH - re35GH a b d cL cH c) →
      b * (x + (cH - cL) / 2) ^ 2 + δ * (re35GL a b d cL cH cH - re35GL a b d cL cH c) ≤
        b * (y + (cH - cL) / 2) ^ 2 →
      y ≠ x ∧ y ≠ -((cH - cL) / 2) := by
    intro y h1 h2
    have p1 : 0 < δ * (re35GH a b d cL cH cH - re35GH a b d cL cH c) := mul_pos hδ (by linarith)
    have p2 : 0 < δ * (re35GL a b d cL cH cH - re35GL a b d cL cH c) := mul_pos hδ (by linarith)
    constructor
    · intro e; rw [e] at h1; linarith
    · intro e; rw [e] at h2; nlinarith [sq_nonneg (x + (cH - cL) / 2)]
  set ν := (cH - c) / (cH - cL)
  have hcc : cH - cL ≠ 0 := by linarith
  have hν : saiExpCost ν cL cH = c := by
    simp only [ν, saiExpCost]; field_simp; ring
  have hcpos : 0 < cH - cL := by linarith
  have hν0 : 0 < ν := div_pos (by linarith) hcpos
  have hν1 : ν < 1 := (div_lt_one hcpos).2 (by linarith)
  have hνc : (ν < 1 / 2 ↔ (cL + cH) / 2 < c) ∧ (1 / 2 < ν ↔ c < (cL + cH) / 2) := by
    simp only [ν]
    constructor
    · rw [div_lt_iff₀ hcpos]; constructor <;> intro h' <;> linarith
    · rw [lt_div_iff₀ hcpos]; constructor <;> intro h' <;> linarith
  rcases hcase with ⟨hgt, hel⟩ | ⟨hlt, ⟨y, hy1, hy2⟩⟩ | ⟨heq, hel, ⟨y, hy1, hy2⟩⟩
  · -- the low type mixes
    have hνh : ν < 1 / 2 := hνc.1.2 hgt
    have hx := hxEL hel
    have h1ν : 1 - ν ≠ 0 := by linarith
    refine re35_hyb_build hb hd1 hd2 (α := (1 - 2 * ν) / (1 - ν)) (β := 0)
      (z := -((cH - cL) / 2)) (y := |x| + (cH - cL) / 2 + 1) (div_nonneg (by linarith)
      (by linarith)) ((div_lt_one (by linarith)).2 (by linarith)) le_rfl one_pos
      (Or.inl (div_pos (by linarith) (by linarith))) ?_ (Ne.symm hx) ?_ ?_ hBH hBL
      (fun _ => ⟨rfl, hel⟩) (fun h0 => absurd h0 (lt_irrefl 0))
    · rw [← hν]
      congr 1
      field_simp
      ring
    · intro e; linarith [abs_nonneg x]
    · intro e; linarith [le_abs_self x]
  · -- the high type mixes
    have hνh : 1 / 2 < ν := hνc.2.2 hlt
    obtain ⟨hyx, _⟩ := hyHO y hy1 hy2
    refine re35_hyb_build hb hd1 hd2 (α := 0) (β := (2 * ν - 1) / ν)
      (z := -(|x| + |y| + 1)) (y := y) le_rfl one_pos
      (div_nonneg (by linarith) (by linarith)) ((div_lt_one (by linarith)).2 (by linarith))
      (Or.inr (div_pos (by linarith) (by linarith))) ?_ ?_ ?_ (Ne.symm hyx) hBH hBL
      (fun h0 => absurd h0 (lt_irrefl 0)) (fun _ => ⟨hy1, hy2⟩)
    · rw [← hν]
      congr 1
      field_simp
      ring
    · intro e; linarith [abs_nonneg y, neg_abs_le x]
    · intro e; linarith [abs_nonneg x, neg_abs_le y]
  · -- both mix
    have hν2 : ν = 1 / 2 := by
      rcases lt_trichotomy ν (1 / 2) with h1 | h1 | h1
      · exact absurd (hνc.1.1 h1) (by rw [heq]; exact lt_irrefl _)
      · exact h1
      · exact absurd (hνc.2.1 h1) (by rw [heq]; exact lt_irrefl _)
    obtain ⟨hyx, hyh⟩ := hyHO y hy1 hy2
    have hx := hxEL hel
    refine re35_hyb_build hb hd1 hd2 (α := 1 / 2) (β := 1 / 2) (z := -((cH - cL) / 2)) (y := y)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))
      (by rw [← hν, hν2]; norm_num) (Ne.symm hx) (Ne.symm hyh) (Ne.symm hyx) hBH hBL
      (fun _ => ⟨rfl, hel⟩) (fun _ => ⟨hy1, hy2⟩)

/-- **Review Exercise 35(ii)**, hybrid equilibria: exact characterisation. With `δ > 0` and
`d ≠ 0`, a hybrid (semi-separating) symmetric equilibrium exists iff `RE35HybCond` holds. -/
theorem review_exercise_35_ii_hybrid_iff (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b)
    (hc : cL < cH) (hδ : 0 < δ) (hd0 : d ≠ 0) (hm : 0 ≤ re35X a b d cL cH cL cH) :
    (∃ S σ μ, IsRE35Hybrid a b d cL cH δ S σ μ) ↔ RE35HybCond a b d cL cH δ :=
  ⟨fun ⟨_, _, _, hH⟩ => re35Hybrid_necessary hb hd1 hd2 hc hδ.le hm hH,
    re35Hybrid_sufficient hb hd1 hd2 hc hδ hd0 hm⟩

/-- **Review Exercise 35(ii)**, nonexistence: if `2δ (ΔG_L + ΔG_H) < b ((c_H − c_L)/2)²`
(reputation gains from `c_L` to `c_H`), no symmetric equilibrium has a price played by both
types; in particular there is no hybrid and no pooling equilibrium. -/
theorem review_exercise_35_ii_no_shared (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b)
    (hc : cL < cH) (hδ : 0 ≤ δ) (hm : 0 ≤ re35X a b d cL cH cL cH)
    (hsmall : 2 * δ * ((re35GL a b d cL cH cH - re35GL a b d cL cH cL) +
      (re35GH a b d cL cH cH - re35GH a b d cL cH cL)) < b * ((cH - cL) / 2) ^ 2)
    {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ} (hE : IsRE35MixPBE a b d cL cH δ S σ μ)
    {p : ℝ} (hp : p ∈ S) (hL : 0 < σ true p) (hH : 0 < σ false p) : False := by
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  obtain ⟨b1, b2, b3, b4⟩ := re35Hyb_shared_bounds hb hd hc hδ hm hE hp hL hH
  have m1 := re35G_mono hb hd hc.le hm true b1.le b2.le
  have m2 := re35G_mono hb hd hc.le hm false b1.le b2.le
  simp only [saiCost, ↓reduceIte, Bool.false_eq_true] at m1 m2
  change re35GL a b d cL cH _ ≤ re35GL a b d cL cH cH at m1
  change re35GH a b d cL cH _ ≤ re35GH a b d cL cH cH at m2
  have k1 := mul_le_mul_of_nonneg_left m1 hδ
  have k2 := mul_le_mul_of_nonneg_left m2 hδ
  set x := p - saiBR a b d cH (re35MixMean S σ)
  have : b * ((cH - cL) / 2) ^ 2 ≤ 2 * (b * x ^ 2 + b * (x + (cH - cL) / 2) ^ 2) := by
    nlinarith [sq_nonneg (2 * x + (cH - cL) / 2), hb]
  nlinarith

/-- **Review Exercise 35(ii)**, an instance of existence: the semi-separating equilibrium of
`review_exercise_35_ii_hybrid_instance` is a hybrid equilibrium. -/
theorem review_exercise_35_ii_hybrid_exists_instance :
    ∃ S σ μ, IsRE35Hybrid 1 1 (1 / 2) 0 (1 / 10) (2025 / 2428) S σ μ :=
  ⟨_, _, _, review_exercise_35_ii_hybrid_instance.1,
    ⟨35 / 48, by simp, by norm_num [re35HybSigma], by norm_num [re35HybSigma]⟩,
    ⟨163 / 240, by simp, Or.inl ⟨by norm_num [re35HybSigma], by norm_num [re35HybSigma]⟩⟩⟩

/-- **Review Exercise 35(ii)**, an instance of nonexistence: with `a = b = 1`, `d = 1/2`,
`c_L = 0`, `c_H = 1/2`, `δ = 1/2` there is no hybrid equilibrium (and `RE35HybCond` fails). -/
theorem review_exercise_35_ii_no_hybrid_instance :
    (¬ ∃ S σ μ, IsRE35Hybrid 1 1 (1 / 2) 0 (1 / 2) (1 / 2) S σ μ) ∧
      ¬ RE35HybCond 1 1 (1 / 2) 0 (1 / 2) (1 / 2) := by
  have hno : ¬ ∃ S σ μ, IsRE35Hybrid 1 1 (1 / 2) 0 (1 / 2) (1 / 2) S σ μ := by
    rintro ⟨S, σ, μ, hE, ⟨p, hp, hL, hH⟩, -⟩
    exact review_exercise_35_ii_no_shared (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [re35X, re35P2])
      (by norm_num [re35GL, re35GH, re35G, saiProfit, saiBR, re35P2]) hE hp hL hH
  exact ⟨hno, fun hC => hno ((review_exercise_35_ii_hybrid_iff (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [re35X, re35P2])).2 hC)⟩

end TIO.InformationStrategicBehavior
