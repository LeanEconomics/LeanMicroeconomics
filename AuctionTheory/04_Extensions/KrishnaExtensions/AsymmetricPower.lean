/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaExtensions.AsymmetricVerification
import KrishnaExtensions.AsymmetricAggression
import KrishnaFoundations.DistributionExamples

/-!
# Linear equilibria with asymmetric power distributions

An explicit instance of the hypotheses of Krishna, *Auction Theory*, §4.3.1 (pp. 46-49), with
distributions that are not uniform. Let `a_1, a_2 > 0`, and let

`F_i(x) = (x/ω_i)^{a_i}` on `[0, ω_i]`, with `ω_i = 1 + 1/a_j`.

Then `β_i(x) = x/ω_i` is an equilibrium of the first-price auction (`power_isEq`), and the bids of
bidder `i` have the distribution function `b^{a_i}` on `[0, 1]`. For `a_1 > a_2` the distributions
satisfy (4.19) (`power_dominance`), so that all hypotheses of Proposition 4.4 hold together.
`power_common_support` is an instance of (4.19) with `ω_1 = ω_2`.
-/

namespace Krishna.Extensions

open Filter Topology Krishna.Foundations

/-- The distribution `F(x) = (x/w)^a` on `[0, w]`. -/
noncomputable def widePower (a w : ℝ) (ha : 0 < a) (hw : 0 < w) : ValueDist :=
  ValueDist.ofCDF (w : EReal) (by exact_mod_cast hw) (fun x => (x / w) ^ a)
    (fun x => a / w * (x / w) ^ (a - 1))
    (fun x hx => by
      refine (((hasDerivAt_id x).div_const w).rpow_const (p := a)
        (Or.inl (div_pos hx.1 hw).ne')).congr_deriv ?_
      simp only [id_eq]
      ring)
    (fun _ hx => mul_pos (div_pos ha hw) (Real.rpow_pos_of_pos (div_pos hx.1 hw) _))
    (continuousOn_const.mul ((continuousOn_id.div_const w).rpow_const fun _ hx =>
      Or.inl (div_pos hx.1 hw).ne'))
    (by
      have h := ((Real.continuous_rpow_const ha.le).comp (continuous_id.div_const w)).tendsto 0
      simp only [Function.comp_def, id_eq, zero_div, Real.zero_rpow ha.ne'] at h
      exact h.mono_left nhdsWithin_le_nhds)
    (by
      have h := ((Real.continuous_rpow_const ha.le).comp (continuous_id.div_const w)).tendsto w
      simp only [Function.comp_def, id_eq, div_self hw.ne', Real.one_rpow] at h
      rw [upperEnd_coe]
      exact h.mono_left nhdsWithin_le_nhds)

theorem widePower_ω {a w : ℝ} (ha : 0 < a) (hw : 0 < w) : (widePower a w ha hw).ω = (w : EReal) :=
  rfl

/-- `F/f = x/a` for the power distributions. -/
theorem widePower_ratio {a w : ℝ} (ha : 0 < a) (hw : 0 < w) {x : ℝ} (hx : x ∈ Set.Ioo 0 w) :
    (widePower a w ha hw).F x = (x / w) ^ a ∧
      (widePower a w ha hw).F x / (widePower a w ha hw).f x = x / a ∧
      (widePower a w ha hw).f x / (widePower a w ha hw).F x = a / x := by
  have hm : x ∈ openSupport (w : EReal) := by rwa [openSupport_coe]
  have h1 : (widePower a w ha hw).F x = (x / w) ^ a := ValueDist.ofCDF_F _ _ _ _ _ hm
  have h2 : (widePower a w ha hw).f x = a / w * (x / w) ^ (a - 1) :=
    ValueDist.ofCDF_f _ _ _ _ _ hm
  have hq : 0 < x / w := div_pos hx.1 hw
  have h3 := (Real.rpow_pos_of_pos hq a).ne'
  have hx0 := hx.1.ne'
  refine ⟨h1, ?_, ?_⟩ <;> rw [h1, h2, Real.rpow_sub_one hq.ne'] <;> field_simp

/-- The highest values `ω_i = 1 + 1/a_j`. -/
noncomputable def powerTop (a : Fin 2 → ℝ) (i : Fin 2) : ℝ := 1 + 1 / a (rival i)

theorem powerTop_gt {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i) (i : Fin 2) : 1 < powerTop a i := by
  have := one_div_pos.2 (ha (rival i))
  unfold powerTop; linarith

/-- The two value distributions. -/
noncomputable def powerPair (a : Fin 2 → ℝ) (ha : ∀ i, 0 < a i) (i : Fin 2) : ValueDist :=
  widePower (a i) (powerTop a i) (ha i) (zero_lt_one.trans (powerTop_gt ha i))

/-- **An equilibrium with power distributions**: for `F_i(x) = (x/ω_i)^{a_i}` and `ω_i = 1 + 1/a_j`
the strategies `β_i(x) = x/ω_i` solve (4.17) and are an equilibrium of the first-price auction. -/
theorem power_isEq {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i) :
    IsFirstPriceEq (powerPair a ha) fun i x => x / powerTop a i := by
  have hw : ∀ i, 0 < powerTop a i := fun i => zero_lt_one.trans (powerTop_gt ha i)
  refine (equation_4_18_sufficient (w := powerTop a) (B := 1) (φ := fun i b => powerTop a i * b)
    (fun i => rfl) one_pos (fun i => by fun_prop) (fun i => mul_zero _) (fun i => mul_one _)
    (fun i b hb => ⟨?_, ?_⟩) (fun i j hij b hb => ?_) (fun i b _ => ?_)).2
  · nlinarith [powerTop_gt ha i, hb.1]
  · nlinarith [hw i, hb.2]
  · have h1 : powerTop a j * b ∈ Set.Ioo 0 (powerTop a j) :=
      ⟨mul_pos (hw j) hb.1, by nlinarith [hw j, hb.2]⟩
    have h2 := (widePower_ratio (ha j) (hw j) h1).2.1
    have h3 : powerTop a i * b - b = b / a j := by
      rw [powerTop, show rival i = j from ((eq_or_eq_rival i j).resolve_left hij).symm]; ring
    refine ((hasDerivAt_id b).const_mul (powerTop a j)).congr_deriv ?_
    change _ = (widePower (a j) (powerTop a j) (ha j) (hw j)).F (powerTop a j * b) /
      (widePower (a j) (powerTop a j) (ha j) (hw j)).f (powerTop a j * b) *
        (1 / (powerTop a i * b - b))
    rw [h2, h3]
    have := hb.1.ne'
    have := (ha j).ne'
    field_simp
  · exact mul_div_cancel_left₀ b (hw i).ne'

/-- For `a_1 > a_2` the distribution of bidder 1 dominates in terms of the reverse hazard rate,
(4.19), with `ω_1 > ω_2`. -/
theorem power_dominance {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i) (h : a 1 < a 0) :
    StrictlyReverseHazardDominates (powerPair a ha 0) (powerPair a ha 1) (powerTop a 0)
      (powerTop a 1) := by
  have h1 : powerTop a 1 ≤ powerTop a 0 := by
    simp only [powerTop, rival_zero, rival_one]
    exact add_le_add_right (one_div_le_one_div_of_le (ha 1) h.le) 1
  refine ⟨h1, fun x hx => ?_⟩
  change (widePower (a 1) _ (ha 1) _).f x / (widePower (a 1) _ (ha 1) _).F x <
    (widePower (a 0) _ (ha 0) _).f x / (widePower (a 0) _ (ha 0) _).F x
  rw [(widePower_ratio (ha 1) _ hx).2.2,
    (widePower_ratio (ha 0) _ ⟨hx.1, hx.2.trans_le h1⟩).2.2]
  exact div_lt_div_of_pos_right h hx.1

/-- An instance of (4.19) with the common support `[0, 1]`: `F_1(x) = x²` and `F_2(x) = x`. -/
theorem power_common_support :
    StrictlyReverseHazardDominates (widePower 2 1 two_pos one_pos)
      (widePower 1 1 one_pos one_pos) 1 1 := by
  refine ⟨le_rfl, fun x hx => ?_⟩
  rw [(widePower_ratio one_pos one_pos hx).2.2, (widePower_ratio two_pos one_pos hx).2.2]
  exact div_lt_div_of_pos_right one_lt_two hx.1

end Krishna.Extensions
