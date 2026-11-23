/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Specific investment and the hold-up problem

Tirole, *The Theory of the Firm*, §1.3, pp. 24-26, with footnote 33.

* `claim_1_3_f`: the numerical example (`v = 3`, investment `I = 2` lowers cost from above `3` to
  `0`, Nash bargaining): the supplier does not invest although investing is socially desirable.
* `claim_1_3_g`: the Nash bargaining price `p(I) = [c(I) + v]/2` splits the gains evenly and the
  supplier's profit is `v/2 - c(I)/2 - I`.
* `claim_1_3_h`, `claim_1_3_i`: privately and socially optimal investments satisfy
  `-c'(I) = 2` and `-c'(I) = 1`; since `c` is convex, the privately optimal investment is
  strictly smaller ("the actual investment is suboptimal"). `holdUpExample` is an instance.
* Outside opportunities (p. 25): `claim_1_3_j` (the bargaining price and the supplier's payoff),
  `claim_1_3_k` (the first-order condition `-[c'(I) + λc'(λI)] = 2`; `λ = 1` gives `p = v` and
  the social optimum, `λ = 0` the no-outside-opportunity case), `claim_1_3_l` (outside
  opportunities raise the incentive to invest), `claim_1_3_m` (under a curvature condition the
  investment increases with `λ`; precise version of "as long as the curvature of the cost function
  is not too high"), with instance `claim_1_3_m_instance`.
* `claim_1_3_n`: a price fixed in advance ("no matter what") restores the social optimum.
* `claim_1_3_o`, `footnote_33`: when `v` and `c` are random but become common knowledge, the
  sequential authority mechanism in which the supplier chooses the price is efficient.
-/

namespace TIO.TheoryOfTheFirm

open MeasureTheory

/-- The Nash bargaining price (Tirole, p. 25): gains from trade `v - c` are split evenly. -/
noncomputable def nashPrice (v c : ℝ) : ℝ := (v + c) / 2

/-- **Claim** (Tirole, §1.3, pp. 24-25). The numerical hold-up example: `v = 3`; investing
`I = 2` gives cost `0`, not investing gives a cost `c_h > 3`. Under Nash bargaining the price is
`1.5` when `c = 0`, so investing yields the supplier `-2 + 1.5 < 0`, while not investing yields
`0` (no gains from trade, no trade); yet investment yields net social gains `3 - 2 > 0`. -/
theorem claim_1_3_f {ch : ℝ} (hch : 3 < ch) :
    nashPrice 3 0 = 3 / 2 ∧ nashPrice 3 0 - 0 - 2 < 0 ∧ 3 - ch < 0 ∧ 0 < (3 - 0) - 2 := by
  refine ⟨by norm_num [nashPrice], by norm_num [nashPrice], by linarith, by norm_num⟩

/-- **Claim** (Tirole, §1.3, p. 25). The Nash price `p(I) = [c(I) + v]/2` satisfies
`v - p(I) = p(I) - c(I)`, and the supplier's profit is `p(I) - c(I) - I = v/2 - c(I)/2 - I`. -/
theorem claim_1_3_g (v cI I : ℝ) :
    v - nashPrice v cI = nashPrice v cI - cI ∧
      nashPrice v cI - cI - I = v / 2 - cI / 2 - I := by
  unfold nashPrice; constructor <;> ring

/-- An interior maximizer on an open set satisfies the first-order condition. -/
theorem holdUp_foc {g : ℝ → ℝ} {g' : ℝ} {D : Set ℝ} (hD : IsOpen D) {I : ℝ} (hI : I ∈ D)
    (hg : HasDerivAt g g' I) (hmax : ∀ J ∈ D, g J ≤ g I) : g' = 0 := by
  have h : IsLocalMax g I := Filter.eventually_of_mem (hD.mem_nhds hI) hmax
  exact h.hasDerivAt_eq_zero hg

/-- **Claim** (Tirole, §1.3, p. 25). If the investment `I ∈ D` (an open set of investment levels)
maximizes the supplier's profit `v/2 - c(I)/2 - I` over `D`, then `-c'(I) = 2`; if it maximizes
the social surplus `v - c(I) - I`, then `-c'(I) = 1`. -/
theorem claim_1_3_h {c dc : ℝ → ℝ} {D : Set ℝ} (hD : IsOpen D)
    (hc : ∀ I ∈ D, HasDerivAt c (dc I) I) (v : ℝ) :
    (∀ I ∈ D, (∀ J ∈ D, v / 2 - c J / 2 - J ≤ v / 2 - c I / 2 - I) → -dc I = 2) ∧
      (∀ I ∈ D, (∀ J ∈ D, v - c J - J ≤ v - c I - I) → -dc I = 1) := by
  constructor
  · intro I hI hmax
    have hd : HasDerivAt (fun J => v / 2 - c J / 2 - J) (0 - dc I / 2 - 1) I :=
      (((hasDerivAt_const I (v / 2)).sub ((hc I hI).div_const 2)).sub (hasDerivAt_id I))
    have := holdUp_foc hD hI hd hmax
    linarith
  · intro I hI hmax
    have hd : HasDerivAt (fun J => v - c J - J) (0 - dc I - 1) I :=
      ((hasDerivAt_const I v).sub (hc I hI)).sub (hasDerivAt_id I)
    have := holdUp_foc hD hI hd hmax
    linarith

/-- **Claim** (Tirole, §1.3, p. 25). "Because `c` is convex (`-c'` is decreasing), the actual
(privately optimal) investment is suboptimal": if `c'` is strictly increasing on `D`, the private
and social optima `I_p`, `I_s ∈ D` satisfy `I_p < I_s`. -/
theorem claim_1_3_i {c dc : ℝ → ℝ} {D : Set ℝ} (hD : IsOpen D)
    (hc : ∀ I ∈ D, HasDerivAt c (dc I) I) (hconv : StrictMonoOn dc D) (v : ℝ) {Ip Is : ℝ}
    (hIp : Ip ∈ D) (hIs : Is ∈ D)
    (hp : ∀ J ∈ D, v / 2 - c J / 2 - J ≤ v / 2 - c Ip / 2 - Ip)
    (hs : ∀ J ∈ D, v - c J - J ≤ v - c Is - Is) : Ip < Is := by
  have h1 := (claim_1_3_h hD hc v).1 Ip hIp hp
  have h2 := (claim_1_3_h hD hc v).2 Is hIs hs
  by_contra h
  have := hconv.monotoneOn hIs hIp (not_lt.mp h)
  linarith

/-- **Instance** of the hold-up model (Tirole, §1.3, p. 25): `v = 4`, `c(I) = 4e^{-I}` (decreasing
and strictly convex, `v ≥ c(0)`). The private optimum is `log 2` and the social optimum is
`log 4`, so the hypotheses of `claim_1_3_i` are met and `log 2 < log 4`. -/
theorem holdUpExample :
    (∀ J, 4 / 2 - 4 * Real.exp (-J) / 2 - J ≤
        4 / 2 - 4 * Real.exp (-Real.log 2) / 2 - Real.log 2) ∧
      (∀ J, 4 - 4 * Real.exp (-J) - J ≤ 4 - 4 * Real.exp (-Real.log 4) - Real.log 4) ∧
      Real.log 2 < Real.log 4 := by
  have key : ∀ a J : ℝ, 0 < a → a * Real.exp (-J) ≥ 1 - J + Real.log a := by
    intro a J ha
    have h := Real.add_one_le_exp (Real.log a - J)
    rw [Real.exp_sub, Real.exp_log ha] at h
    rw [Real.exp_neg, ← div_eq_mul_inv]
    linarith
  have e2 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have e4 : Real.exp (-Real.log 4) = 1 / 4 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  refine ⟨fun J => ?_, fun J => ?_, Real.log_lt_log (by norm_num) (by norm_num)⟩
  · rw [e2]
    have := key 2 J (by norm_num)
    linarith
  · rw [e4]
    have := key 4 J (by norm_num)
    linarith

/-- The bargaining price with outside opportunities (Tirole, p. 25): the supplier's outside
payoff is `v - c(λI)`, and `v - p = [p - c(I)] - [v - c(λI)]`. -/
noncomputable def outsidePrice (v cI cLI : ℝ) : ℝ := v + (cI - cLI) / 2

/-- **Claim** (Tirole, §1.3, p. 25). The price `p = v + [c(I) - c(λI)]/2` is the unique solution of
`v - p = [p - c(I)] - [v - c(λI)]`, and the supplier's intertemporal payoff is
`p - c(I) - I = v - [c(I) + c(λI)]/2 - I`. -/
theorem claim_1_3_j (v cI cLI I : ℝ) :
    (∀ p, v - p = (p - cI) - (v - cLI) ↔ p = outsidePrice v cI cLI) ∧
      outsidePrice v cI cLI - cI - I = v - (cI + cLI) / 2 - I := by
  unfold outsidePrice
  refine ⟨fun p => ⟨fun h => by linarith, fun h => by rw [h]; ring⟩, by ring⟩

/-- **Claim** (Tirole, §1.3, p. 25). If `I ∈ D` maximizes the supplier's payoff
`v - [c(I) + c(λI)]/2 - I` over the open set `D` (with `c` differentiable at `I` and `λI`), then
`-[c'(I) + λc'(λI)] = 2`. With `λ = 1` the price is `v` and the condition is the social
`-c'(I) = 1`; with `λ = 0` it is the condition `-c'(I) = 2` without outside opportunities. -/
theorem claim_1_3_k {c dc : ℝ → ℝ} {D : Set ℝ} (hD : IsOpen D) {lam I v : ℝ} (hI : I ∈ D)
    (hcI : HasDerivAt c (dc I) I) (hcL : HasDerivAt c (dc (lam * I)) (lam * I))
    (hmax : ∀ J ∈ D, v - (c J + c (lam * J)) / 2 - J ≤ v - (c I + c (lam * I)) / 2 - I) :
    -(dc I + lam * dc (lam * I)) = 2 ∧
      (lam = 1 → outsidePrice v (c I) (c (lam * I)) = v ∧ -dc I = 1) ∧
      (lam = 0 → -dc I = 2) := by
  have hcomp : HasDerivAt (fun J => c (lam * J)) (dc (lam * I) * lam) I := by
    have hmul : HasDerivAt (fun x => lam * x) (lam * 1) I := (hasDerivAt_id' I).const_mul lam
    have := hcL.comp I hmul
    rw [mul_one] at this
    exact this
  have hd : HasDerivAt (fun J => v - (c J + c (lam * J)) / 2 - J)
      (0 - (dc I + dc (lam * I) * lam) / 2 - 1) I :=
    ((hasDerivAt_const I v).sub ((hcI.add hcomp).div_const 2)).sub (hasDerivAt_id I)
  have h0 := holdUp_foc hD hI hd hmax
  have hfoc : -(dc I + lam * dc (lam * I)) = 2 := by linarith
  refine ⟨hfoc, fun h1 => ?_, fun h0' => ?_⟩
  · subst h1
    refine ⟨by simp [outsidePrice], ?_⟩
    simp only [one_mul] at hfoc
    linarith
  · subst h0'
    simpa using hfoc

/-- **Claim** (Tirole, §1.3, p. 25). "The supplier has a higher incentive to invest than in the
absence of outside opportunities": with `c' < 0` and strictly increasing on `D`, if `I₀` solves
`-c'(I₀) = 2` and `I_λ` solves `-[c'(I_λ) + λc'(λI_λ)] = 2` with `λ > 0` (all points in `D`), then
`I₀ < I_λ`. -/
theorem claim_1_3_l {dc : ℝ → ℝ} {D : Set ℝ} (hneg : ∀ x ∈ D, dc x < 0)
    (hconv : StrictMonoOn dc D) {lam I₀ Il : ℝ} (hlam : 0 < lam) (h₀ : I₀ ∈ D) (hl : Il ∈ D)
    (hlI : lam * Il ∈ D) (hfoc₀ : -dc I₀ = 2) (hfocl : -(dc Il + lam * dc (lam * Il)) = 2) :
    I₀ < Il := by
  have : lam * dc (lam * Il) < 0 := mul_neg_of_pos_of_neg hlam (hneg _ hlI)
  by_contra h
  have := hconv.monotoneOn hl h₀ (not_lt.mp h)
  linarith

/-- **Claim** (Tirole, §1.3, p. 25), made precise. "For `λ` in `(0, 1)`, as long as the curvature
of the cost function is not too high, the investment increases with `λ`." Let `0 < λ₁ < λ₂`,
`c'` strictly increasing on `D`, and `Iᵢ` solve the first-order condition at `λᵢ`. If
`λ ↦ λc'(λI₁)` is lower at `λ₂` than at `λ₁` (the curvature condition: its derivative is
`c'(λI) + λI c''(λI) < 0`, i.e. `λI c''(λI) < -c'(λI)`), then `I₁ < I₂`. -/
theorem claim_1_3_m {dc : ℝ → ℝ} {D : Set ℝ} (hconv : StrictMonoOn dc D) {l₁ l₂ I₁ I₂ : ℝ}
    (hl₂ : 0 < l₂) (h₁ : I₁ ∈ D) (h₂ : I₂ ∈ D) (h₁' : l₂ * I₁ ∈ D) (h₂' : l₂ * I₂ ∈ D)
    (hfoc₁ : -(dc I₁ + l₁ * dc (l₁ * I₁)) = 2) (hfoc₂ : -(dc I₂ + l₂ * dc (l₂ * I₂)) = 2)
    (hcurv : l₂ * dc (l₂ * I₁) < l₁ * dc (l₁ * I₁)) : I₁ < I₂ := by
  by_contra h
  replace h := not_lt.mp h
  have a1 := hconv.monotoneOn h₂ h₁ h
  have a2 := hconv.monotoneOn h₂' h₁' (mul_le_mul_of_nonneg_left h hl₂.le)
  have a3 : l₂ * dc (l₂ * I₂) ≤ l₂ * dc (l₂ * I₁) := mul_le_mul_of_nonneg_left a2 hl₂.le
  linarith

/-- **Instance** of `claim_1_3_m` (Tirole, §1.3, p. 25): `c(I) = 4 - 4I + I²/2` on
`D = (0, 4)` (so `c' = I - 4 < 0`, `c'' = 1 > 0`), `λ₁ = 1/4`, `λ₂ = 1/2`. The first-order
conditions give `I₁ = 48/17 < I₂ = 16/5`, and the curvature condition holds. -/
theorem claim_1_3_m_instance :
    let dc : ℝ → ℝ := fun I => I - 4
    StrictMonoOn dc (Set.Ioo 0 4) ∧ (∀ x ∈ Set.Ioo (0 : ℝ) 4, dc x < 0) ∧
      -(dc (48 / 17) + 1 / 4 * dc (1 / 4 * (48 / 17))) = 2 ∧
      -(dc (16 / 5) + 1 / 2 * dc (1 / 2 * (16 / 5))) = 2 ∧
      1 / 2 * dc (1 / 2 * (48 / 17)) < 1 / 4 * dc (1 / 4 * (48 / 17)) ∧
      (48 / 17 : ℝ) ∈ Set.Ioo 0 4 ∧ (16 / 5 : ℝ) ∈ Set.Ioo 0 4 ∧
      (1 / 2 * (48 / 17) : ℝ) ∈ Set.Ioo 0 4 ∧ (1 / 2 * (16 / 5) : ℝ) ∈ Set.Ioo 0 4 ∧
      (48 / 17 : ℝ) < 16 / 5 := by
  intro dc
  refine ⟨fun x _ y _ hxy => by simp only [dc]; linarith, fun x hx => by
    simp only [dc]; linarith [hx.2], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [dc, Set.mem_Ioo]

/-- **Claim** (Tirole, §1.3, p. 26). With a price `p̄` fixed in advance and trade "no matter
what", the supplier's payoff `p̄ - c(I) - I` and the social surplus `v - c(I) - I` differ by a
constant, so they have the same maximizers: the dependence of `p` on `I` is eliminated and the
investment is socially optimal. -/
theorem claim_1_3_n (c : ℝ → ℝ) (v pbar I : ℝ) :
    (∀ J, pbar - c J - J ≤ pbar - c I - I) ↔ (∀ J, v - c J - J ≤ v - c I - I) :=
  ⟨fun h J => by linarith [h J], fun h J => by linarith [h J]⟩

/-- **Claim** (Tirole, §1.3, p. 26). Ex post, when `v` and `c` are common knowledge and the
supplier chooses the price (the buyer accepts iff `p ≤ v`), offering `p = v` is optimal and
yields the supplier `max(v - c, 0)`, all the gains from trade. -/
theorem claim_1_3_o (v c : ℝ) :
    (∀ p, (if p ≤ v then p - c else 0) ≤ max (v - c) 0) ∧
      (if v ≤ v then v - c else 0) = v - c := by
  refine ⟨fun p => ?_, by simp⟩
  split_ifs with h
  · exact le_max_of_le_left (by linarith)
  · exact le_max_right _ _

/-- **Footnote 33** (Tirole, p. 26). Let the distribution `P I` of `(v, c)` depend on the
supplier's investment `I`. Under the supplier-authority mechanism (`p(v, c) = v` whenever
`v ≥ c`), the supplier's program
`max_I ∫∫_{v ≥ c} [p(v, c) - c] dP_I - I` coincides with the social program
`max_I E_I[max(v - c, 0)] - I`; hence the supplier chooses the socially optimal investment. -/
theorem footnote_33 (P : ℝ → Measure (ℝ × ℝ)) (I : ℝ) :
    (∫ z, (if z.2 ≤ z.1 then z.1 - z.2 else 0) ∂(P I)) - I =
      (∫ z, max (z.1 - z.2) 0 ∂(P I)) - I := by
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only
  split_ifs with h
  · exact (max_eq_left (by linarith)).symm
  · exact (max_eq_right (by linarith [not_le.mp h])).symm

end TIO.TheoryOfTheFirm
