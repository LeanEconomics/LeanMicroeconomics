/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOInformationStrategicBehavior.ReviewExercise35Hybrid

/-!
# Review Exercise 35(ii): asymmetric equilibria

Tirole, Review Exercise 35(ii), p. 470, without the symmetry restriction: the two firms may use
different (finitely supported, possibly mixed) first-period strategies (`IsRE35AsymPBE`).

* The second-period continuation after arbitrary beliefs (`review_exercise_35_ii_stage2_beliefs`)
  was already proved for two different beliefs, so it carries over unchanged.
* **Reduction.** Each firm's incentives depend on the rival only through the rival's mean
  first-period price (posterior means of the rival average to the prior): a pair of profiles is
  an equilibrium iff each firm's profile solves the reduced problem `re35R` at the RIVAL's mean
  price (`RE35RedEq`, `isRE35AsymPBE_iff`); symmetric equilibria are the diagonal
  (`isRE35MixPBE_iff_asym`, `isRE35MixPBE_iff_redEq`).
* **Carry-over.** Everything proved for the reduced problem at a given mean price holds for each
  firm separately: indifference, the distortion bound, sorting, the revealed low-type price,
  the revealed high-type prices, at most two shared prices (`re35RedEq_indiff`,
  `re35RedEq_dev_bound`, `re35RedEq_sorting`, `re35RedEq_low_only`, `re35RedEq_high_only`,
  `re35RedEq_shared_le_two`), and the characterisations of pooling (`re35RedEq_pool_iff`) and of
  pure separation (`re35RedEq_sep_iff`).
* **Characterisation.** The reduced problem is translation invariant: shifting the mean price
  moves every reduced equilibrium by the change in the best responses (`re35RedEq_shift`), and for
  any offsets of the two firms the mean prices are uniquely determined (`re35_asym_means`). So
  the asymmetric equilibria are exactly the pairs of (translated) reduced equilibria, chosen
  independently for the two firms.
* **New outcomes.** Hence asymmetric equilibria with outcomes no symmetric equilibrium has exist
  whenever two different reduced equilibria exist: one firm separates while the other pools
  (`review_exercise_35_ii_asym_instance`).
-/

namespace TIO.InformationStrategicBehavior

open TIO.ShortRunPriceCompetition Finset

variable {a b d cL cH δ : ℝ}

/-- **Review Exercise 35(ii)**, the dynamic game without symmetry: firm `i` uses the profile
`(Sᵢ, σᵢ)` with beliefs `μᵢ` about it after its first-period price. Both profiles are consistent,
the continuation equilibrium of `review_exercise_35_ii_stage2_beliefs` is played after every
pair of prices, and no type of either firm gains by deviating, its payoff being evaluated against
the RIVAL's profile (`re35MixPay` with the rival's data and the firm's own belief). -/
def IsRE35AsymPBE (a b d cL cH δ : ℝ) (S₁ : Finset ℝ) (σ₁ : Bool → ℝ → ℝ) (μ₁ : ℝ → ℝ)
    (S₂ : Finset ℝ) (σ₂ : Bool → ℝ → ℝ) (μ₂ : ℝ → ℝ) : Prop :=
  RE35MixProfile S₁ σ₁ μ₁ ∧ RE35MixProfile S₂ σ₂ μ₂ ∧
    (∀ t, ∀ p ∈ S₁, 0 < σ₁ t p → ∀ q,
      re35MixPay a b d cL cH δ S₂ σ₂ μ₂ t q (μ₁ q) ≤ re35MixPay a b d cL cH δ S₂ σ₂ μ₂ t p (μ₁ p)) ∧
    ∀ t, ∀ p ∈ S₂, 0 < σ₂ t p → ∀ q,
      re35MixPay a b d cL cH δ S₁ σ₁ μ₁ t q (μ₂ q) ≤ re35MixPay a b d cL cH δ S₁ σ₁ μ₁ t p (μ₂ p)

/-- The symmetric equilibria are the asymmetric equilibria in which both firms use the same
profile. -/
theorem isRE35MixPBE_iff_asym (S : Finset ℝ) (σ : Bool → ℝ → ℝ) (μ : ℝ → ℝ) :
    IsRE35MixPBE a b d cL cH δ S σ μ ↔ IsRE35AsymPBE a b d cL cH δ S σ μ S σ μ :=
  ⟨fun ⟨h, hIC⟩ => ⟨h, h, hIC, hIC⟩, fun ⟨h, _, hIC, _⟩ => ⟨h, hIC⟩⟩

/-- A solution of the reduced first-period problem at an exogenous rival mean price `m`: a
consistent profile in which no type gains in `re35R` at `m`. -/
def RE35RedEq (a b d cL cH δ m : ℝ) (S : Finset ℝ) (σ : Bool → ℝ → ℝ) (μ : ℝ → ℝ) : Prop :=
  RE35MixProfile S σ μ ∧ ∀ t, ∀ p ∈ S, 0 < σ t p → ∀ q,
    re35R a b d cL cH δ m t q (saiExpCost (μ q) cL cH) ≤
      re35R a b d cL cH δ m t p (saiExpCost (μ p) cL cH)

/-- A symmetric equilibrium is a reduced equilibrium at its own mean price. -/
theorem isRE35MixPBE_iff_redEq (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (S : Finset ℝ)
    (σ : Bool → ℝ → ℝ) (μ : ℝ → ℝ) :
    IsRE35MixPBE a b d cL cH δ S σ μ ↔ RE35RedEq a b d cL cH δ (re35MixMean S σ) S σ μ :=
  isRE35MixPBE_iff hb hd S σ μ

/-- **Review Exercise 35(ii)**, asymmetric equilibria, reduction: a pair of profiles is an
equilibrium iff each firm's profile is a reduced equilibrium at the RIVAL's mean price. -/
theorem isRE35AsymPBE_iff (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (S₁ : Finset ℝ)
    (σ₁ : Bool → ℝ → ℝ) (μ₁ : ℝ → ℝ) (S₂ : Finset ℝ) (σ₂ : Bool → ℝ → ℝ) (μ₂ : ℝ → ℝ) :
    IsRE35AsymPBE a b d cL cH δ S₁ σ₁ μ₁ S₂ σ₂ μ₂ ↔
      RE35RedEq a b d cL cH δ (re35MixMean S₂ σ₂) S₁ σ₁ μ₁ ∧
        RE35RedEq a b d cL cH δ (re35MixMean S₁ σ₁) S₂ σ₂ μ₂ := by
  constructor
  · rintro ⟨h₁, h₂, hIC₁, hIC₂⟩
    refine ⟨⟨h₁, fun t p hp hσ q => ?_⟩, ⟨h₂, fun t p hp hσ q => ?_⟩⟩
    · have := hIC₁ t p hp hσ q
      rw [re35MixPay_eq hb hd h₂, re35MixPay_eq hb hd h₂] at this
      linarith
    · have := hIC₂ t p hp hσ q
      rw [re35MixPay_eq hb hd h₁, re35MixPay_eq hb hd h₁] at this
      linarith
  · rintro ⟨⟨h₁, hR₁⟩, ⟨h₂, hR₂⟩⟩
    refine ⟨h₁, h₂, fun t p hp hσ q => ?_, fun t p hp hσ q => ?_⟩
    · rw [re35MixPay_eq hb hd h₂, re35MixPay_eq hb hd h₂]
      linarith [hR₁ t p hp hσ q]
    · rw [re35MixPay_eq hb hd h₁, re35MixPay_eq hb hd h₁]
      linarith [hR₂ t p hp hσ q]

/-! ### Carry-over to every reduced equilibrium -/

/-- In a reduced equilibrium every type is indifferent among the prices it plays. -/
theorem re35RedEq_indiff {m : ℝ} {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ}
    (hE : RE35RedEq a b d cL cH δ m S σ μ) {t : Bool} {p p' : ℝ} (hp : p ∈ S)
    (hσ : 0 < σ t p) (hp' : p' ∈ S) (hσ' : 0 < σ t p') :
    re35R a b d cL cH δ m t p (saiExpCost (μ p) cL cH) =
      re35R a b d cL cH δ m t p' (saiExpCost (μ p') cL cH) :=
  le_antisymm (hE.2 t p' hp' hσ' p) (hE.2 t p hp hσ p')

/-- In a reduced equilibrium at `m`, `b (p − BR_t(m))² ≤ δ (G_t(c(p)) − G_t(c_L))`. -/
theorem re35RedEq_dev_bound (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hc : cL ≤ cH) (hδ : 0 ≤ δ)
    (hm : 0 ≤ re35X a b d cL cH cL cH) {m : ℝ} {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ}
    (hE : RE35RedEq a b d cL cH δ m S σ μ) {t : Bool} {p : ℝ} (hp : p ∈ S) (hσ : 0 < σ t p) :
    b * (p - saiBR a b d (saiCost cL cH t) m) ^ 2 ≤
      δ * (re35G a b d (saiCost cL cH t) (saiExpCost (μ p) cL cH) ((cL + cH) / 2) -
        re35G a b d (saiCost cL cH t) cL ((cL + cH) / 2)) := by
  set q := saiBR a b d (saiCost cL cH t) m
  have h1 := hE.2 t p hp hσ q
  have hq := re35ExpCost_mem hc (hE.1.2.2.1 q).1 (hE.1.2.2.1 q).2
  have h2 := re35R_mono (δ := δ) hb hd hc hδ hm m t q le_rfl hq.1
  rw [re35R_sq' hb, re35R_sq' hb] at h1 h2
  simp only [q, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, sub_zero] at h1 h2
  linarith

/-- Sorting in every reduced equilibrium (`review_exercise_35_ii_sorting` at an exogenous mean
price). -/
theorem re35RedEq_sorting (hb : 0 < b) (hc : cL < cH) {m : ℝ} {S : Finset ℝ}
    {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ} (hE : RE35RedEq a b d cL cH δ m S σ μ) {p p' : ℝ}
    (hp : p ∈ S) (hL : 0 < σ true p) (hp' : p' ∈ S) (hH : 0 < σ false p') :
    re35Psi a b d cL cH δ m p (saiExpCost (μ p) cL cH) ≤
      re35Psi a b d cL cH δ m p' (saiExpCost (μ p') cL cH) := by
  have h1 := hE.2 true p hp hL p'
  have h2 := hE.2 false p' hp' hH p
  have e1 := re35R_diff (δ := δ) (cL := cL) (cH := cH) (a := a) (d := d) hb m p
    (saiExpCost (μ p) cL cH)
  have e2 := re35R_diff (δ := δ) (cL := cL) (cH := cH) (a := a) (d := d) hb m p'
    (saiExpCost (μ p') cL cH)
  have : (cH - cL) * re35Psi a b d cL cH δ m p (saiExpCost (μ p) cL cH) ≤
      (cH - cL) * re35Psi a b d cL cH δ m p' (saiExpCost (μ p') cL cH) := by linarith
  exact le_of_mul_le_mul_left this (by linarith)

/-- A price played only by the low type in a reduced equilibrium at `m` is `BR_L(m)`. -/
theorem re35RedEq_low_only (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hc : cL ≤ cH) (hδ : 0 ≤ δ)
    (hm : 0 ≤ re35X a b d cL cH cL cH) {m : ℝ} {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ}
    (hE : RE35RedEq a b d cL cH δ m S σ μ) {p : ℝ} (hp : p ∈ S) (hL : 0 < σ true p)
    (hH : σ false p = 0) : p = saiBR a b d cL m := by
  have h := re35RedEq_dev_bound (t := true) hb hd hc hδ hm hE hp hL
  rw [re35Mix_low_only_mu hE.1 hp hL hH, re35ExpCost_one] at h
  simp only [saiCost, ↓reduceIte, sub_self, mul_zero] at h
  have : (p - saiBR a b d cL m) ^ 2 = 0 := by nlinarith [sq_nonneg (p - saiBR a b d cL m)]
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  linarith

/-- The prices played only by the high type in a reduced equilibrium at `m` are equidistant
from `BR_H(m)`. -/
theorem re35RedEq_high_only (hb : 0 < b) {m : ℝ} {S : Finset ℝ} {σ : Bool → ℝ → ℝ}
    {μ : ℝ → ℝ} (hE : RE35RedEq a b d cL cH δ m S σ μ) {p p' : ℝ} (hp : p ∈ S)
    (hL : σ true p = 0) (hH : 0 < σ false p) (hp' : p' ∈ S) (hL' : σ true p' = 0)
    (hH' : 0 < σ false p') :
    (p - saiBR a b d cH m) ^ 2 = (p' - saiBR a b d cH m) ^ 2 := by
  have h := re35RedEq_indiff hE hp hH hp' hH'
  rw [re35Mix_high_only_mu hE.1 hp hL hH, re35Mix_high_only_mu hE.1 hp' hL' hH',
    re35R_sq' hb, re35R_sq' hb] at h
  simp only [saiCost, Bool.false_eq_true, ↓reduceIte] at h
  nlinarith

/-- No reduced equilibrium has three distinct prices played by both types. -/
theorem re35RedEq_shared_le_two (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hc : cL < cH)
    (hδ : 0 ≤ δ) (hm : 0 ≤ re35X a b d cL cH cL cH) {m : ℝ} {S : Finset ℝ}
    {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ} (hE : RE35RedEq a b d cL cH δ m S σ μ)
    {p₁ p₂ p₃ : ℝ} (h1 : p₁ ∈ S) (h2 : p₂ ∈ S) (h3 : p₃ ∈ S)
    (hL1 : 0 < σ true p₁) (hL2 : 0 < σ true p₂) (hL3 : 0 < σ true p₃)
    (hH1 : 0 < σ false p₁) (hH2 : 0 < σ false p₂) (hH3 : 0 < σ false p₃)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) : False := by
  have hmem := re35ExpCost_mem hc.le (hE.1.2.2.1 (saiBR a b d cL m)).1
    (hE.1.2.2.1 (saiBR a b d cL m)).2
  have hB := (re35R_mono (δ := δ) hb hd hc.le hδ hm m true (saiBR a b d cL m) le_rfl
    hmem.1).trans (hE.2 true p₁ h1 hL1 (saiBR a b d cL m))
  exact re35_three_shared hb hc hm m h12 h13 h23
    (re35RedEq_indiff hE h2 hL2 h1 hL1) (re35RedEq_indiff hE h3 hL3 h1 hL1)
    (re35RedEq_indiff hE h2 hH2 h1 hH1) (re35RedEq_indiff hE h3 hH3 h1 hH1) hB

/-- Pooling at `p` against the rival mean price `m` is a reduced equilibrium for some beliefs
iff it is one for the pessimistic beliefs iff `b (p − BR_t(m))² ≤ δ (G_t(c̄) − G_t(c_L))` for
both types (`review_exercise_35_ii_pool_iff` with `m` exogenous). -/
theorem re35RedEq_pool_iff (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hc : cL ≤ cH) (hδ : 0 ≤ δ)
    (hm : 0 ≤ re35X a b d cL cH cL cH) (m p : ℝ) :
    ((∃ μ, RE35RedEq a b d cL cH δ m {p} (fun _ _ => 1) μ) ↔
      ∀ t, b * (p - saiBR a b d (saiCost cL cH t) m) ^ 2 ≤
        δ * (re35G a b d (saiCost cL cH t) ((cL + cH) / 2) ((cL + cH) / 2) -
          re35G a b d (saiCost cL cH t) cL ((cL + cH) / 2))) ∧
    (RE35RedEq a b d cL cH δ m {p} (fun _ _ => 1) (re35PoolBel p) ↔
      ∀ t, b * (p - saiBR a b d (saiCost cL cH t) m) ^ 2 ≤
        δ * (re35G a b d (saiCost cL cH t) ((cL + cH) / 2) ((cL + cH) / 2) -
          re35G a b d (saiCost cL cH t) cL ((cL + cH) / 2))) := by
  have nec : ∀ μ, RE35RedEq a b d cL cH δ m {p} (fun _ _ => 1) μ →
      ∀ t, b * (p - saiBR a b d (saiCost cL cH t) m) ^ 2 ≤
        δ * (re35G a b d (saiCost cL cH t) ((cL + cH) / 2) ((cL + cH) / 2) -
          re35G a b d (saiCost cL cH t) cL ((cL + cH) / 2)) := by
    intro μ hE t
    have h := re35RedEq_dev_bound (t := t) hb hd hc hδ hm hE (Finset.mem_singleton_self p)
      zero_lt_one
    rwa [re35Pool_mu hE.1, re35ExpCost_half] at h
  have suf : (∀ t, b * (p - saiBR a b d (saiCost cL cH t) m) ^ 2 ≤
        δ * (re35G a b d (saiCost cL cH t) ((cL + cH) / 2) ((cL + cH) / 2) -
          re35G a b d (saiCost cL cH t) cL ((cL + cH) / 2))) →
      RE35RedEq a b d cL cH δ m {p} (fun _ _ => 1) (re35PoolBel p) := by
    intro h
    have hp : re35PoolBel p p = 1 / 2 := by simp [re35PoolBel]
    refine ⟨⟨fun _ _ => zero_le_one, fun t => by simp, fun q => ?_, fun q hq => ?_⟩, ?_⟩
    · simp only [re35PoolBel]
      split_ifs <;> norm_num
    · rw [Finset.mem_singleton.1 hq, hp]
      norm_num
    · intro t p' hp' _ q
      rw [Finset.mem_singleton.1 hp', hp, re35ExpCost_half]
      by_cases hq : q = p
      · rw [hq, hp, re35ExpCost_half]
      · have h1 : re35PoolBel p q = 1 := by simp [re35PoolBel, hq]
        rw [h1, re35ExpCost_one, re35R_sq' hb, re35R_sq' hb]
        have := h t
        nlinarith [sq_nonneg (q - saiBR a b d (saiCost cL cH t) m)]
  exact ⟨⟨fun ⟨μ, hE⟩ => nec μ hE, fun h => ⟨_, suf h⟩⟩, ⟨nec _, suf⟩⟩

/-- The pure separating strategies: the low type charges `qL`, the high type `qH`. -/
noncomputable def re35SepSigma (qL qH : ℝ) : Bool → ℝ → ℝ := fun t p =>
  if t then (if p = qL then 1 else 0) else (if p = qH then 1 else 0)

/-- Pessimistic separating beliefs: high cost after `qH`, low cost otherwise. -/
noncomputable def re35SepBel (qH : ℝ) : ℝ → ℝ := fun p => if p = qH then 0 else 1

/-- Pure separation at `qL ≠ qH` against the rival mean price `m` is a reduced equilibrium for
some beliefs iff it is one for the pessimistic beliefs iff the low type is undistorted
(`qL = BR_L(m)`), does not mimic, and the high type prefers `qH` to its best response with the
worst reputation. -/
theorem re35RedEq_sep_iff (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hc : cL ≤ cH) (hδ : 0 ≤ δ)
    (hm : 0 ≤ re35X a b d cL cH cL cH) (m : ℝ) {qL qH : ℝ} (hne : qL ≠ qH) :
    ((∃ μ, RE35RedEq a b d cL cH δ m {qL, qH} (re35SepSigma qL qH) μ) ↔
      qL = saiBR a b d cL m ∧ re35R a b d cL cH δ m true qH cH ≤ re35R a b d cL cH δ m true qL cL ∧
        re35R a b d cL cH δ m false (saiBR a b d cH m) cL ≤ re35R a b d cL cH δ m false qH cH) ∧
    ((qL = saiBR a b d cL m ∧
        re35R a b d cL cH δ m true qH cH ≤ re35R a b d cL cH δ m true qL cL ∧
        re35R a b d cL cH δ m false (saiBR a b d cH m) cL ≤ re35R a b d cL cH δ m false qH cH) →
      RE35RedEq a b d cL cH δ m {qL, qH} (re35SepSigma qL qH) (re35SepBel qH)) := by
  have hne' : qH ≠ qL := fun e => hne e.symm
  have hσL : 0 < re35SepSigma qL qH true qL := by simp [re35SepSigma]
  have hσH : 0 < re35SepSigma qL qH false qH := by simp [re35SepSigma]
  have hHL : re35SepSigma qL qH false qL = 0 := by simp [re35SepSigma, hne]
  have hLH : re35SepSigma qL qH true qH = 0 := by simp [re35SepSigma, hne']
  have hqL : qL ∈ ({qL, qH} : Finset ℝ) := by simp
  have hqH : qH ∈ ({qL, qH} : Finset ℝ) := by simp
  have suf : (qL = saiBR a b d cL m ∧
        re35R a b d cL cH δ m true qH cH ≤ re35R a b d cL cH δ m true qL cL ∧
        re35R a b d cL cH δ m false (saiBR a b d cH m) cL ≤ re35R a b d cL cH δ m false qH cH) →
      RE35RedEq a b d cL cH δ m {qL, qH} (re35SepSigma qL qH) (re35SepBel qH) := by
    rintro ⟨h1, h2, h3⟩
    have hbel : ∀ q, q ≠ qH → saiExpCost (re35SepBel qH q) cL cH = cL := by
      intro q hq; simp [re35SepBel, hq, re35ExpCost_one]
    have hbelH : saiExpCost (re35SepBel qH qH) cL cH = cH := by
      simp [re35SepBel, re35ExpCost_zero]
    refine ⟨⟨fun t p => ?_, fun t => ?_, fun p => ?_, fun p hp => ?_⟩, fun t p hp hσ q => ?_⟩
    · cases t <;> simp only [re35SepSigma, Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;>
        norm_num
    · rw [Finset.sum_pair hne]
      cases t <;> simp [re35SepSigma, hne, hne']
    · simp only [re35SepBel]
      split_ifs <;> norm_num
    · rcases Finset.mem_insert.1 hp with rfl | hp
      · simp [re35SepBel, re35SepSigma, hne]
      · rw [Finset.mem_singleton.1 hp]
        simp [re35SepBel, re35SepSigma, hne']
    · cases t
      · have hp' : p = qH := by
          by_contra hpne
          simp [re35SepSigma, hpne] at hσ
        rw [hp', hbelH]
        by_cases hq : q = qH
        · rw [hq, hbelH]
        · rw [hbel q hq]
          exact (re35R_le_BR hb m false q cL).trans h3
      · have hp' : p = qL := by
          by_contra hpne
          simp [re35SepSigma, hpne] at hσ
        rw [hp', hbel qL hne]
        by_cases hq : q = qH
        · rw [hq, hbelH]; exact h2
        · rw [hbel q hq]
          have := re35R_le_BR (δ := δ) (cL := cL) (cH := cH) (a := a) (d := d) hb m true q cL
          simp only [saiCost, ↓reduceIte] at this
          rwa [← h1] at this
  refine ⟨⟨fun ⟨μ, hE⟩ => ?_, fun h => ⟨_, suf h⟩⟩, suf⟩
  have hμL := re35Mix_low_only_mu hE.1 hqL hσL hHL
  have hμH := re35Mix_high_only_mu hE.1 hqH hLH hσH
  refine ⟨re35RedEq_low_only hb hd hc hδ hm hE hqL hσL hHL, ?_, ?_⟩
  · have := hE.2 true qL hqL hσL qH
    rwa [hμL, hμH, re35ExpCost_one, re35ExpCost_zero] at this
  · have h1 := hE.2 false qH hqH hσH (saiBR a b d cH m)
    have hmem := re35ExpCost_mem hc (hE.1.2.2.1 (saiBR a b d cH m)).1
      (hE.1.2.2.1 (saiBR a b d cH m)).2
    have h2 := re35R_mono (δ := δ) hb hd hc hδ hm m false (saiBR a b d cH m) le_rfl hmem.1
    rw [hμH, re35ExpCost_zero] at h1
    exact h2.trans h1

/-! ### Translation invariance and the characterisation -/

/-- Shifting the rival's mean price from `m` to `m'` shifts every reduced equilibrium by
`k = BR_H(m') − BR_H(m)` (the same shift for both types' best responses). -/
theorem re35RedEq_shift (hb : 0 < b) {m m' : ℝ} {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ}
    (hE : RE35RedEq a b d cL cH δ m S σ μ) :
    RE35RedEq a b d cL cH δ m'
      (S.map (Equiv.addRight (saiBR a b d cH m' - saiBR a b d cH m)).toEmbedding)
      (fun t p => σ t (p - (saiBR a b d cH m' - saiBR a b d cH m)))
      (fun p => μ (p - (saiBR a b d cH m' - saiBR a b d cH m))) := by
  set k := saiBR a b d cH m' - saiBR a b d cH m with hk
  have hkL : saiBR a b d cL m' - saiBR a b d cL m = k := by
    have e1 := re35BR_sub (a := a) (d := d) (cL := cL) (cH := cH) hb m'
    have e2 := re35BR_sub (a := a) (d := d) (cL := cL) (cH := cH) hb m
    rw [hk]; linarith
  have hR : ∀ t q c, re35R a b d cL cH δ m' t (q + k) c =
      re35R a b d cL cH δ m t q c + ((a + d * m' - b * saiCost cL cH t) ^ 2 / (4 * b) -
        (a + d * m - b * saiCost cL cH t) ^ 2 / (4 * b)) := by
    intro t q c
    rw [re35R_sq' hb, re35R_sq' hb]
    have : saiBR a b d (saiCost cL cH t) m' = saiBR a b d (saiCost cL cH t) m + k := by
      cases t
      · simp only [saiCost, Bool.false_eq_true, ↓reduceIte]; rw [hk]; ring
      · simp only [saiCost, ↓reduceIte]; linarith
    rw [this]
    ring
  obtain ⟨⟨h1, h2, h3, h4⟩, hIC⟩ := hE
  refine ⟨⟨fun t p => h1 t _, fun t => ?_, fun p => h3 _, fun p hp => ?_⟩,
    fun t p hp hσ q => ?_⟩
  · rw [Finset.sum_map]
    simpa using h2 t
  · obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_map.1 hp
    simpa using h4 p₀ hp₀
  · obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_map.1 hp
    simp only [Equiv.coe_toEmbedding, Equiv.coe_addRight, add_sub_cancel_right] at hσ ⊢
    have := hIC t p₀ hp₀ hσ (q - k)
    have e1 := hR t (q - k) (saiExpCost (μ (q - k)) cL cH)
    have e2 := hR t p₀ (saiExpCost (μ p₀) cL cH)
    rw [sub_add_cancel] at e1
    linarith

/-- For any offsets `o₁ o₂` of the two firms' mean prices from their high types' best
responses, the mean prices are uniquely determined: `m₁ = BR_H(m₂) + o₁`,
`m₂ = BR_H(m₁) + o₂` has exactly one solution (`|d| ≤ b`). -/
theorem re35_asym_means (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b) (o₁ o₂ : ℝ) :
    ∃! mm : ℝ × ℝ, mm.1 = saiBR a b d cH mm.2 + o₁ ∧ mm.2 = saiBR a b d cH mm.1 + o₂ := by
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  obtain ⟨D, hD⟩ : ∃ D, D = 4 * b ^ 2 - d ^ 2 := ⟨_, rfl⟩
  have hD0 : D ≠ 0 := by rw [hD]; linarith
  set A := (a + b * cH) / (2 * b)
  have hBR : ∀ m, saiBR a b d cH m = A + d / (2 * b) * m := by
    intro m; unfold saiBR; simp only [A]; field_simp; ring
  set k := d / (2 * b)
  have hk : 1 - k ^ 2 ≠ 0 := by
    have : k ^ 2 < 1 := by
      simp only [k]; rw [div_pow, div_lt_one (by positivity)]; nlinarith
    linarith
  refine ⟨((A + o₁ + k * (A + o₂)) / (1 - k ^ 2), (A + o₂ + k * (A + o₁)) / (1 - k ^ 2)),
    ⟨?_, ?_⟩, ?_⟩
  · simp only [hBR]; field_simp; ring
  · simp only [hBR]; field_simp; ring
  · rintro ⟨x, y⟩ ⟨h1, h2⟩
    simp only [hBR] at h1 h2
    simp only [Prod.mk.injEq]
    constructor
    · rw [eq_div_iff hk]; linear_combination h1 + k * h2
    · rw [eq_div_iff hk]; linear_combination h2 + k * h1

/-! ### An asymmetric equilibrium with a new outcome -/

/-- **Review Exercise 35(ii)**, asymmetric equilibria with outcomes no symmetric equilibrium
has: `a = b = 1`, `d = 1/2`, `c_L = 0`, `c_H = 1/10`, `δ = 1`. Firm 1 SEPARATES (low type
`203/300`, high type `233/300`, mean `109/150`) while firm 2 POOLS at `53/75`; in a symmetric
equilibrium both firms would reveal the same information. -/
theorem review_exercise_35_ii_asym_instance :
    IsRE35AsymPBE 1 1 (1 / 2) 0 (1 / 10) 1 {203 / 300, 233 / 300}
        (re35SepSigma (203 / 300) (233 / 300)) (re35SepBel (233 / 300)) {53 / 75}
        (fun _ _ => 1) (re35PoolBel (53 / 75)) ∧ (203 / 300 : ℝ) ≠ 233 / 300 := by
  have hne : (203 / 300 : ℝ) ≠ 233 / 300 := by norm_num
  refine ⟨(isRE35AsymPBE_iff (by norm_num) (by norm_num) _ _ _ _ _ _).2 ⟨?_, ?_⟩, hne⟩
  · rw [re35Pool_mean]
    refine (re35RedEq_sep_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [re35X, re35P2]) _ hne).2 ⟨?_, ?_, ?_⟩
    · norm_num [saiBR]
    · norm_num [re35R, re35G, saiProfit, saiBR, re35P2, saiCost]
    · norm_num [re35R, re35G, saiProfit, saiBR, re35P2, saiCost]
  · have hm : re35MixMean {203 / 300, 233 / 300} (re35SepSigma (203 / 300) (233 / 300)) =
        109 / 150 := by
      unfold re35MixMean re35SepSigma
      rw [Finset.sum_pair hne, Finset.sum_pair hne]
      norm_num
    rw [hm]
    refine (re35RedEq_pool_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [re35X, re35P2]) _ _).2.2 (fun t => ?_)
    cases t <;> norm_num [re35G, saiProfit, saiBR, re35P2, saiCost]

end TIO.InformationStrategicBehavior
