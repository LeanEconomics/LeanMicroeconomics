/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.StochasticOrderExamples
import KrishnaRevenueEquivalence.ThirdPriceEquilibrium

/-!
# Third-price auctions without log-concavity

Krishna, *Auction Theory*, p. 32. Proposition 3.2 assumes that `F` is log-concave. For the
distribution `F(x) = (x + x¹⁰) / 2` on `[0, 1]`, which is not log-concave:

* with three bidders the third-price auction has no strictly increasing symmetric equilibrium with
  nonnegative bids, so some condition on `F` is needed;
* with four or more bidders `β^III` is such an equilibrium, so log-concavity is not necessary.
-/

namespace Krishna.RevenueEquivalence

open MeasureTheory Krishna.Foundations Krishna.Foundations.ValueDist Krishna.PrivateValues

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `F(x) = (x + x¹⁰) / 2` on `[0, 1]`. -/
noncomputable def tenthPowerDist : ValueDist :=
  ofUnitCDF (fun x => (x + x ^ 10) / 2) (fun x => (1 + 10 * x ^ 9) / 2) (by fun_prop)
    (fun x => ((hasDerivAt_id x).add ((hasDerivAt_id x).pow 10)).div_const 2 |>.congr_deriv
      (by simp))
    (by fun_prop) (fun x hx => by have := pow_pos hx.1 9; positivity) (by norm_num) (by norm_num)

theorem tenthPowerDist_ratio {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    tenthPowerDist.F x / tenthPowerDist.f x = (x + x ^ 10) / (1 + 10 * x ^ 9) := by
  have h1 : tenthPowerDist.F x = (x + x ^ 10) / 2 := ofUnitCDF_F (Set.Ioo_subset_Icc_self hx)
  have h2 : tenthPowerDist.f x = (1 + 10 * x ^ 9) / 2 := ofUnitCDF_f hx
  rw [h1, h2, div_div_div_cancel_right₀ two_ne_zero]

theorem tenthPowerDist_openSupport : openSupport tenthPowerDist.ω = Set.Ioo 0 1 := by
  rw [show tenthPowerDist.ω = ((1 : ℝ) : EReal) from rfl, openSupport_coe]

/-- `2 x + F(x)/f(x)` is strictly increasing. -/
theorem tenthPowerDist_mono :
    StrictMonoOn (fun x : ℝ => 2 * x + (x + x ^ 10) / (1 + 10 * x ^ 9)) (Set.Ioo 0 1) := by
  have hd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt
      (fun x : ℝ => 2 * x + (x + x ^ 10) / (1 + 10 * x ^ 9))
      (2 + ((1 + 10 * x ^ 9) * (1 + 10 * x ^ 9) - (x + x ^ 10) * (90 * x ^ 8)) /
        (1 + 10 * x ^ 9) ^ 2) x := by
    intro x hx
    have h9 := pow_pos hx.1 9
    have h1 : HasDerivAt (fun x : ℝ => x + x ^ 10) (1 + 10 * x ^ 9) x :=
      ((hasDerivAt_id x).add ((hasDerivAt_id x).pow 10)).congr_deriv (by simp)
    have h2 : HasDerivAt (fun x : ℝ => 1 + 10 * x ^ 9) (90 * x ^ 8) x :=
      ((((hasDerivAt_id x).pow 9).const_mul 10).const_add 1).congr_deriv (by simp; ring)
    exact (((hasDerivAt_id x).const_mul 2).add (h1.div h2 (by positivity))).congr_deriv (by simp)
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioo] at hx
  have h9 := pow_pos hx.1 9
  have h3 : 0 < (1 + 10 * x ^ 9) ^ 2 := by positivity
  rw [(hd x hx).deriv, add_div' _ _ _ h3.ne']
  have h4 : (x + x ^ 10) * (90 * x ^ 8) = 90 * x ^ 9 * (1 + x ^ 9) := by ring
  rw [h4]
  refine div_pos ?_ h3
  nlinarith [sq_nonneg (x ^ 9 - 1 / 14)]

/-- **p. 32** (Krishna), the role of log-concavity in Proposition 3.2. The distribution
`F(x) = (x + x¹⁰) / 2` is not log-concave. With three bidders there is no strictly increasing
symmetric equilibrium of the third-price auction with nonnegative bids. With at least four bidders
`β^III` is one. -/
theorem proposition_3_2_logConcave_role :
    ¬ LogConcaveCDF tenthPowerDist ∧
      (Fintype.card ι = 3 → ¬ ∃ β, IsIncreasingEq (thirdPrice ι 0) tenthPowerDist β) ∧
      (4 ≤ Fintype.card ι → IsIncreasingEq (thirdPrice ι 0) tenthPowerDist
        (thirdPriceBid tenthPowerDist (Fintype.card ι))) := by
  have h7 : (7 / 10 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have h8 : (8 / 10 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have h78 : (7 / 10 : ℝ) < 8 / 10 := by norm_num
  have hb : ∀ N x, x ∈ Set.Ioo (0 : ℝ) 1 → thirdPriceBid tenthPowerDist N x =
      x + (x + x ^ 10) / (1 + 10 * x ^ 9) / ((N - 2 : ℕ) : ℝ) := fun N x hx => by
    rw [thirdPriceBid, mul_comm, ← div_div, tenthPowerDist_ratio hx]
  refine ⟨fun h => ?_, fun h3 h => ?_, fun h4 => ?_⟩
  · rw [logConcave_iff, tenthPowerDist_openSupport] at h
    have h1 := h h7 h8 h78.le
    simp only [tenthPowerDist_ratio h7, tenthPowerDist_ratio h8] at h1
    norm_num at h1
  · rw [proposition_3_2_iff h3.ge, tenthPowerDist_openSupport] at h
    have h1 := h h7 h8 h78
    rw [hb _ _ h7, hb _ _ h8, h3] at h1
    norm_num at h1
  · refine proposition_3_2_of_strictMono (by omega) _ ?_
    rw [tenthPowerDist_openSupport]
    intro x hx y hy hxy
    have h1 := tenthPowerDist_mono hx hy hxy
    have hN : (2 : ℝ) ≤ ((Fintype.card ι - 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ≤ Fintype.card ι - 2)
    have hN0 : (0 : ℝ) < ((Fintype.card ι - 2 : ℕ) : ℝ) := by linarith
    simp only at h1
    have h2 := mul_nonneg (sub_nonneg.2 hN) (sub_pos.2 hxy).le
    rw [hb _ _ hx, hb _ _ hy, ← sub_pos]
    have h5 : y + (y + y ^ 10) / (1 + 10 * y ^ 9) / ((Fintype.card ι - 2 : ℕ) : ℝ) -
        (x + (x + x ^ 10) / (1 + 10 * x ^ 9) / ((Fintype.card ι - 2 : ℕ) : ℝ)) =
        (((Fintype.card ι - 2 : ℕ) : ℝ) * (y - x) + ((y + y ^ 10) / (1 + 10 * y ^ 9) -
          (x + x ^ 10) / (1 + 10 * x ^ 9))) / ((Fintype.card ι - 2 : ℕ) : ℝ) := by
      field_simp
      ring
    rw [h5]
    exact div_pos (by linarith) hN0

end Krishna.RevenueEquivalence
