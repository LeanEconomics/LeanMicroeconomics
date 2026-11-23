/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import MWGAdverseSelection.Unraveling

/-!
# The lemons problem: Robinson Crusoe and Friday

Tirole, §2.3.1.2, pp. 108-109, with footnote 16.

Robinson owns a goat of quality `s` (daily milk), worth `θ₁s` to him and `θ₂s` to Friday,
`θ₂ > θ₁ > 0`; Friday knows only that `s` is uniform on `[0, s_max]`. Robinson sells at `p` iff
`p ≥ θ₁s`, which is MWG's acceptance set `Θ(w) = {θ : r(θ) ≤ w}` with `r(s) = θ₁s`; the average
quality offered is MWG's conditional mean `E[s | θ₁s ≤ p]` under the uniform distribution
(`MWG.AdverseSelection.condMean`, `unifMeas`, imported from MWG Chapter 13).

* `claim_2_3_1_2_a`: trading is Pareto optimal whatever `s`.
* `claim_2_3_1_2_b`: `sᵃ(p) = p/(2θ₁)` for `0 < p ≤ θ₁s_max`; `claim_2_3_1_2_c`: `sᵃ(p) ≤ s_max/2`
  (adverse selection biases the average quality downward).
* `claim_2_3_1_2_d`: Friday buys at such a price iff `θ₂ ≥ 2θ₁`; `footnote_2_16`: at
  `p ≥ θ₁s_max` the seller always sells, the average quality is `s_max/2`, and again `θ₂ < 2θ₁`
  rules out trade; `claim_2_3_1_2_e`: if `θ₂ < 2θ₁` the market breaks down at every positive price.
-/

namespace TIO.ProductSelection

open MeasureTheory MWG.AdverseSelection

/-- Robinson's reservation value `θ₁s`: he sells at `p` iff `θ₁s ≤ p` (Tirole, p. 109). -/
def robinsonValue (θ₁ : ℝ) : ℝ → ℝ := fun s => θ₁ * s

/-- The average quality `sᵃ(p)` of a goat offered for sale at `p` (Tirole, p. 109): the mean of
the uniform distribution on `[0, s_max]` conditional on `θ₁s ≤ p` (MWG's `condMean`). -/
noncomputable def avgOffered (θ₁ smax p : ℝ) : ℝ :=
  condMean (unifMeas 0 smax) 0 smax (acceptSet (robinsonValue θ₁) p)

/-- **Claim** (Tirole, §2.3.1.2, p. 109). Trading is Pareto optimal regardless of `s ≥ 0`:
`θ₂s ≥ θ₁s`. -/
theorem claim_2_3_1_2_a {θ₁ θ₂ s : ℝ} (hθ : θ₁ < θ₂) (hs : 0 ≤ s) : θ₁ * s ≤ θ₂ * s :=
  mul_le_mul_of_nonneg_right hθ.le hs

theorem acceptSet_robinson {θ₁ : ℝ} (hθ₁ : 0 < θ₁) (p : ℝ) :
    acceptSet (robinsonValue θ₁) p = Set.Iic (p / θ₁) := by
  ext s
  simp only [acceptSet, robinsonValue, Set.mem_ofPred_eq, Set.mem_Iic]
  rw [le_div_iff₀ hθ₁, mul_comm]

/-- **Claim** (Tirole, §2.3.1.2, p. 109). Robinson sells iff `s ∈ [0, p/θ₁]`; the average quality
given that the goat is offered for sale is `sᵃ(p) = p/(2θ₁)`, for `0 < p ≤ θ₁s_max`. -/
theorem claim_2_3_1_2_b {θ₁ smax p : ℝ} (hθ₁ : 0 < θ₁) (hsmax : 0 < smax) (hp : 0 < p)
    (hp' : p ≤ θ₁ * smax) : avgOffered θ₁ smax p = p / (2 * θ₁) := by
  have hc0 : 0 ≤ p / θ₁ := (div_pos hp hθ₁).le
  have hc1 : p / θ₁ ≤ smax := by rw [div_le_iff₀ hθ₁]; linarith
  have hμ := unifMeas_Iic (a := 0) (b := smax) hsmax hc0 hc1
  simp only [sub_zero] at hμ
  have hpos : 0 < unifMeas 0 smax (Set.Iic (p / θ₁)) := by
    rw [hμ]; exact ENNReal.ofReal_pos.2 (by positivity)
  unfold avgOffered
  rw [acceptSet_robinson hθ₁]
  simp only [condMean, hpos, ↓reduceIte]
  rw [unifMeas_setIntegral_Iic hsmax hc0 hc1, hμ, ENNReal.toReal_ofReal (by positivity)]
  simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  field_simp

/-- **Claim** (Tirole, §2.3.1.2, p. 109): the lemons problem. The average quality is biased
downward by the decision to put the goat on the market: `sᵃ(p) ≤ s_max/2` for
`0 < p ≤ θ₁s_max`. -/
theorem claim_2_3_1_2_c {θ₁ smax p : ℝ} (hθ₁ : 0 < θ₁) (hsmax : 0 < smax) (hp : 0 < p)
    (hp' : p ≤ θ₁ * smax) : avgOffered θ₁ smax p ≤ smax / 2 := by
  rw [claim_2_3_1_2_b hθ₁ hsmax hp hp', div_le_div_iff₀ (by positivity) two_pos]
  nlinarith

/-- **Claim** (Tirole, §2.3.1.2, p. 109). Friday, risk neutral, agrees to buy at `p` iff his
expected
surplus is nonnegative, `θ₂sᵃ(p) ≥ p`, i.e. iff `θ₂ ≥ 2θ₁` (for `0 < p ≤ θ₁s_max`). -/
theorem claim_2_3_1_2_d {θ₁ θ₂ smax p : ℝ} (hθ₁ : 0 < θ₁) (hsmax : 0 < smax) (hp : 0 < p)
    (hp' : p ≤ θ₁ * smax) : p ≤ θ₂ * avgOffered θ₁ smax p ↔ 2 * θ₁ ≤ θ₂ := by
  rw [claim_2_3_1_2_b hθ₁ hsmax hp hp', mul_div_assoc', le_div_iff₀ (by positivity)]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- **Footnote 16** (Tirole, p. 109). A price `p ≥ θ₁s_max` always induces the seller to sell; the
average quality is then `s_max/2`, and if `θ₂ < 2θ₁` the buyer does not buy. -/
theorem footnote_2_16 {θ₁ θ₂ smax p : ℝ} (hθ₁ : 0 < θ₁) (hsmax : 0 < smax)
    (hp : θ₁ * smax ≤ p) :
    Set.Icc 0 smax ⊆ acceptSet (robinsonValue θ₁) p ∧ avgOffered θ₁ smax p = smax / 2 ∧
      (θ₂ < 2 * θ₁ → θ₂ * avgOffered θ₁ smax p < p) := by
  have hsub : Set.Icc 0 smax ⊆ acceptSet (robinsonValue θ₁) p := by
    intro s hs
    simp only [acceptSet, robinsonValue, Set.mem_ofPred_eq]
    nlinarith [hs.2]
  have hc : smax ≤ p / θ₁ := by rw [le_div_iff₀ hθ₁]; linarith
  have hmean : avgOffered θ₁ smax p = smax / 2 := by
    have hμ := unifMeas_Iic (a := 0) (b := smax) hsmax hsmax.le le_rfl
    have hfull : unifMeas 0 smax (Set.Iic (p / θ₁)) = 1 := by
      have h1 : unifMeas 0 smax (Set.Iic smax) ≤ unifMeas 0 smax (Set.Iic (p / θ₁)) :=
        measure_mono (Set.Iic_subset_Iic.2 hc)
      rw [hμ, sub_zero, div_self hsmax.ne', ENNReal.ofReal_one] at h1
      have := unifMeas_isProb hsmax
      exact le_antisymm prob_le_one h1
    have hint : ∫ s in Set.Iic (p / θ₁), s ∂(unifMeas 0 smax) = smax / 2 := by
      have hm := unifMeas_mean hsmax
      rw [zero_add] at hm
      rw [← hm, meanType]
      refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
      have hs : ∀ᵐ s ∂(unifMeas 0 smax), s ∈ Set.Icc 0 smax :=
        measure_eq_zero_iff_ae_notMem.1 (unifMeas_compl hsmax) |>.mono fun _ hx => by simpa using hx
      filter_upwards [hs] with s hs' hsc
      exact absurd (Set.mem_Iic.2 (hs'.2.trans hc)) hsc
    unfold avgOffered
    rw [acceptSet_robinson hθ₁]
    simp only [condMean, hfull, zero_lt_one, ↓reduceIte, hint, ENNReal.toReal_one, div_one]
  refine ⟨hsub, hmean, fun hlt => ?_⟩
  rw [hmean]
  nlinarith

/-- **Claim** (Tirole, §2.3.1.2, p. 109). If tastes do not differ too much, `θ₂ < 2θ₁`, there is no
positive price at which Robinson is willing to sell and Friday is willing to buy: the market breaks
down completely, and a socially desirable transaction does not occur, whatever `s`. -/
theorem claim_2_3_1_2_e {θ₁ θ₂ smax : ℝ} (hθ₁ : 0 < θ₁) (hsmax : 0 < smax) (hlt : θ₂ < 2 * θ₁) :
    ∀ p, 0 < p → θ₂ * avgOffered θ₁ smax p < p := by
  intro p hp
  rcases le_or_gt p (θ₁ * smax) with h | h
  · by_contra hc
    exact absurd ((claim_2_3_1_2_d hθ₁ hsmax hp h).1 (not_lt.1 hc)) (not_le.2 hlt)
  · exact (footnote_2_16 hθ₁ hsmax h.le).2.2 hlt

end TIO.ProductSelection
