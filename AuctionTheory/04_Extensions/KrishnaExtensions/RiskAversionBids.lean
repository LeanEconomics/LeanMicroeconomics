/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaExtensions.RiskAversion
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv

/-!
# Equilibrium bids and risk aversion

Krishna, *Auction Theory*, §4.1 (pp. 38-39) and Problem 4.2 (p. 58).

* Properties of every increasing symmetric equilibrium `γ` of the first-price auction with utility
  `u`: `γ(0) = 0`, `γ(x) < x` for `x > 0`, and `γ` is continuous (`utilityEq_zero`,
  `utilityEq_lt`, `utilityEq_continuousOn`).
* `equation_4_2`: `γ` is differentiable on `(0, ω)`, with the derivative (4.2). The book assumes
  differentiability; here it follows from the equilibrium conditions. The first-order condition
  that precedes (4.2) is `utilityEq_first_order`.
* `utilityEq_le`, `utilityEq_lt_of_strict`: if utility changes from `u` to `φ ∘ u` with `φ`
  increasing and concave, the equilibrium bids do not fall, and if `φ` is strictly concave
  they rise at every `x > 0`, including `x = ω`. This is `problem_4_2`, and Proposition 4.1 is the
  case `u(z) = z`.
* `utilityEq_unique`: there is at most one increasing symmetric equilibrium.
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues
  Krishna.RevenueEquivalence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Preliminaries from calculus -/

/-- A function between two functions that have the same value and the same derivative at `x` has
that derivative too. -/
theorem hasDerivAt_of_between {L f U : ℝ → ℝ} {d x : ℝ} (hL : HasDerivAt L d x)
    (hU : HasDerivAt U d x) (h1 : ∀ᶠ z in 𝓝 x, L z ≤ f z) (h2 : ∀ᶠ z in 𝓝 x, f z ≤ U z)
    (e1 : L x = f x) (e2 : U x = f x) : HasDerivAt f d x := by
  rw [hasDerivAt_iff_isLittleO] at hL hU ⊢
  refine (Asymptotics.IsBigO.of_bound 1 ?_).trans_isLittleO (hL.norm_left.add hU.norm_left)
  filter_upwards [h1, h2] with z hz1 hz2
  simp only [smul_eq_mul, one_mul, Real.norm_eq_abs]
  rw [e1, e2, abs_of_nonneg (add_nonneg (abs_nonneg (L z - f x - (z - x) * d))
    (abs_nonneg (U z - f x - (z - x) * d))), abs_le]
  have h3 := neg_abs_le (L z - f x - (z - x) * d)
  have h4 := le_abs_self (U z - f x - (z - x) * d)
  have h5 := abs_nonneg (L z - f x - (z - x) * d)
  have h6 := abs_nonneg (U z - f x - (z - x) * d)
  constructor <;> linarith

/-- A utility function has a local inverse at every positive profit, and it is continuous there. -/
theorem utility_inverse {u : ℝ → ℝ} (hu : IsUtility u) {y : ℝ} (hy : 0 < y) :
    (∀ᶠ s in 𝓝 (u y), u (Function.invFun u s) = s) ∧
      ContinuousAt (Function.invFun u) (u y) := by
  have hinv : ∀ t, Function.invFun u (u t) = t :=
    Function.leftInverse_invFun hu.strictMono.injective
  have hsub : Set.Icc (u (y / 2)) (u (y + 1)) ⊆ u '' Set.Icc (y / 2) (y + 1) :=
    intermediate_value_Icc (by linarith) (hu.cont.mono fun t ht => by
      have := ht.1; simp only [Set.mem_Ici]; linarith)
  have hnhds : Set.Icc (u (y / 2)) (u (y + 1)) ∈ 𝓝 (u y) :=
    Icc_mem_nhds (hu.strictMono (by linarith)) (hu.strictMono (by linarith))
  refine ⟨?_, ?_⟩
  · filter_upwards [hnhds] with s hs
    obtain ⟨t, -, rfl⟩ := hsub hs
    rw [hinv]
  · refine StrictMonoOn.continuousAt_of_image_mem_nhds (s := Set.Icc (u (y / 2)) (u (y + 1)))
      (fun a ha b hb hab => ?_) hnhds ?_
    · obtain ⟨t, -, rfl⟩ := hsub ha
      obtain ⟨t', -, rfl⟩ := hsub hb
      rw [hinv, hinv]
      exact hu.strictMono.lt_iff_lt.1 hab
    · rw [hinv]
      refine mem_of_superset (Icc_mem_nhds (show y / 2 < y by linarith)
        (show y < y + 1 by linarith)) fun t ht => ⟨u t, ⟨?_, ?_⟩, hinv t⟩
      · exact hu.strictMono.monotone ht.1
      · exact hu.strictMono.monotone ht.2

/-- Below the marginal utility: `u(b) - u(a) ≤ u'(a) (b - a)` for `0 < a`, `0 ≤ b`. -/
theorem utility_le_tangent {u u' : ℝ → ℝ} (hu : IsUtility u)
    (hd : ∀ z, 0 < z → HasDerivAt u (u' z) z) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    u b - u a ≤ u' a * (b - a) := by
  rcases lt_trichotomy a b with h | h | h
  · have := hu.concave.slope_le_of_hasDerivAt (Set.mem_Ici.2 ha.le) (Set.mem_Ici.2 hb) h (hd a ha)
    rwa [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at this
  · rw [h]; simp
  · have := hu.concave.le_slope_of_hasDerivAt (Set.mem_Ici.2 hb) (Set.mem_Ici.2 ha.le) h (hd a ha)
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at this
    linarith

/-- Marginal utility is nonincreasing. -/
theorem utility_deriv_anti {u u' : ℝ → ℝ} (hu : IsUtility u)
    (hd : ∀ z, 0 < z → HasDerivAt u (u' z) z) : AntitoneOn u' (Set.Ioi 0) := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with rfl | h
  · exact le_rfl
  · have h1 := utility_le_tangent hu hd ha (le_of_lt hb)
    have h2 := utility_le_tangent hu hd hb (le_of_lt ha)
    have : 0 ≤ (u' a - u' b) * (b - a) := by linarith
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_left this (sub_pos.2 h))

/-- The marginal utility of a differentiable utility function is continuous at positive profits. -/
theorem utility_deriv_continuousAt {u u' : ℝ → ℝ} (hu : IsUtility u)
    (hd : ∀ z, 0 < z → HasDerivAt u (u' z) z) {y : ℝ} (hy : 0 < y) : ContinuousAt u' y := by
  have hanti := utility_deriv_anti hu hd
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨t, ht, htb⟩ : ∃ t, y < t ∧ b < u' t := by
      by_contra hn
      push Not at hn
      have h1 := hn (y + 1) (by linarith)
      obtain ⟨m, hm1, hm2⟩ := exists_between hb
      obtain ⟨c, hc, hcm⟩ := exists_hasDerivWithinAt_eq_of_lt_of_gt (a := y) (b := y + 1)
        (by linarith) (fun x hx => (hd x (hy.trans_le hx.1)).hasDerivWithinAt) hm2
        (h1.trans_lt hm1)
      exact absurd (hn c hc.1) (not_le.2 (hcm ▸ hm1))
    filter_upwards [Ioo_mem_nhds hy ht] with s hs
    exact htb.trans_le (hanti hs.1 (hy.trans ht) hs.2.le)
  · obtain ⟨t, ht, hty, htb⟩ : ∃ t, 0 < t ∧ t < y ∧ u' t < b := by
      by_contra hn
      push Not at hn
      have h1 := hn (y / 2) (by linarith) (by linarith)
      obtain ⟨m, hm1, hm2⟩ := exists_between hb
      obtain ⟨c, hc, hcm⟩ := exists_hasDerivWithinAt_eq_of_lt_of_gt (a := y / 2) (b := y)
        (by linarith) (fun x hx => (hd x (by linarith [hx.1])).hasDerivWithinAt)
        (hm2.trans_le h1) hm1
      exact absurd (hn c (by linarith [hc.1]) hc.2) (not_le.2 (hcm ▸ hm2))
    filter_upwards [Ioi_mem_nhds hty] with s hs
    exact (hanti ht (ht.trans hs) (le_of_lt hs)).trans_lt htb

/-! ### First properties of an equilibrium -/

variable {u v : ℝ → ℝ} {D : ValueDist} {γ γ' : ℝ → ℝ}

theorem utilityEq_mem_zero (D : ValueDist) : (0 : ℝ) ∈ closedSupport D.ω :=
  ⟨le_rfl, by simpa using D.ω_pos.le⟩

theorem utilityEq_mem_of_le {x z : ℝ} (hx : x ∈ closedSupport D.ω) (hz : 0 ≤ z) (h : z ≤ x) :
    z ∈ closedSupport D.ω := ⟨hz, (EReal.coe_le_coe_iff.2 h).trans hx.2⟩

omit [DecidableEq ι] in
/-- If every value is its own best report in (4.1), no report leads to a bid above the value. -/
theorem condition_le_self [Nontrivial ι] (hu : IsUtility u)
    (hic : ∀ x ∈ closedSupport D.ω, ∀ z ∈ closedSupport D.ω,
      D.F z ^ (Fintype.card ι - 1) * u (x - γ z) ≤ D.F x ^ (Fintype.card ι - 1) * u (x - γ x))
    {x : ℝ} (hx : x ∈ closedSupport D.ω) (hx0 : 0 < x) : γ x ≤ x := by
  have hN : Fintype.card ι - 1 ≠ 0 := by have := Fintype.one_lt_card (α := ι); omega
  have h1 := hic x hx 0 (utilityEq_mem_zero D)
  rw [D.F_zero, zero_pow hN, zero_mul] at h1
  exact sub_nonneg.1 (hu.nonneg_iff.1 (nonneg_of_mul_nonneg_right h1 (pow_pos (D.F_pos hx0) _)))

omit [DecidableEq ι] in
/-- If every value is its own best report in (4.1), bids are below the values. -/
theorem condition_lt [Nontrivial ι] (hu : IsUtility u)
    (hic : ∀ x ∈ closedSupport D.ω, ∀ z ∈ closedSupport D.ω,
      D.F z ^ (Fintype.card ι - 1) * u (x - γ z) ≤ D.F x ^ (Fintype.card ι - 1) * u (x - γ x))
    {x : ℝ} (hx : x ∈ closedSupport D.ω) (hx0 : 0 < x) : γ x < x := by
  have hz : x / 2 ∈ closedSupport D.ω := utilityEq_mem_of_le hx (by linarith) (by linarith)
  have h1 := condition_le_self hu hic hz (by linarith)
  have h3 : 0 < D.F (x / 2) ^ (Fintype.card ι - 1) * u (x - γ (x / 2)) :=
    mul_pos (pow_pos (D.F_pos (by linarith)) _) (hu.pos (by linarith))
  exact sub_pos.1 (hu.pos_iff.1 (pos_of_mul_pos_right (h3.trans_le (hic x hx _ hz))
    (pow_nonneg (D.F_nonneg x) _)))

/-- In equilibrium nobody bids more than his value. -/
theorem utilityEq_le_self [Nontrivial ι] (hu : IsUtility u) (h : IsUtilityEq ι u D γ) {x : ℝ}
    (hx : x ∈ closedSupport D.ω) (hx0 : 0 < x) : γ x ≤ x :=
  condition_le_self hu (fun _ hx _ hz => (equation_4_1 hu h hx hz).2) hx hx0

/-- In equilibrium a bidder with a positive value bids less than his value. -/
theorem utilityEq_lt [Nontrivial ι] (hu : IsUtility u) (h : IsUtilityEq ι u D γ) {x : ℝ}
    (hx : x ∈ closedSupport D.ω) (hx0 : 0 < x) : γ x < x :=
  condition_lt hu (fun _ hx _ hz => (equation_4_1 hu h hx hz).2) hx hx0

/-- **(4.6)** for `γ` (Krishna, p. 39): `γ(0) = 0`. The book assumes this; it follows from the
optimality of the bids at small positive values. -/
theorem utilityEq_zero [Nontrivial ι] (hu : IsUtility u) (h : IsUtilityEq ι u D γ) : γ 0 = 0 := by
  have hz := utilityEq_mem_zero D
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (h.nonneg 0 hz)
  obtain ⟨c, hc⟩ := openSupport_nonempty D.ω_pos
  have hpos : 0 < min ε c := lt_min hε hc.1
  have hm : min ε c ∈ closedSupport D.ω :=
    utilityEq_mem_of_le (openSupport_subset_closedSupport _ hc) hpos.le (min_le_right _ _)
  have h1 := h.strictMono hz hm hpos
  have h2 := utilityEq_le_self hu h hm hpos
  linarith [min_le_left ε c]

theorem utilityEq_le_self' [Nontrivial ι] (hu : IsUtility u) (h : IsUtilityEq ι u D γ) {x : ℝ}
    (hx : x ∈ closedSupport D.ω) : γ x ≤ x := by
  rcases hx.1.eq_or_lt with h0 | h0
  · rw [← h0, utilityEq_zero hu h]
  · exact utilityEq_le_self hu h hx h0

/-- **p. 38** (Krishna): "bidder 1 will never bid more than `γ(ω)`", for a finite `ω`. -/
theorem claim_4_1_b_top {w : ℝ} (hw : D.ω = w) (hu : IsUtility u) (h : IsUtilityEq ι u D γ)
    (i : ι) (x : ℝ) {b : ℝ} (hb : γ w < b) :
    ∃ b' < b, (utilityGame (firstPrice ι 0) u (iidSignals ι D)).interim (fun _ => γ) i x b <
      (utilityGame (firstPrice ι 0) u (iidSignals ι D)).interim (fun _ => γ) i x b' := by
  have hw0 : (0 : ℝ) ≤ w := by have := D.ω_pos; rw [hw] at this; exact_mod_cast this.le
  have hwm : w ∈ closedSupport D.ω := ⟨hw0, hw ▸ le_rfl⟩
  refine claim_4_1_b hu h.strictMono i x (h.nonneg w hwm) (fun y hy => ?_) hb
  refine h.strictMono.monotoneOn (openSupport_subset_closedSupport _ hy) hwm ?_
  have := hy.2
  rw [hw] at this
  exact (EReal.coe_lt_coe_iff.1 this).le

/-! ### Bounds from the equilibrium conditions, and continuity -/

omit [DecidableEq ι] in
/-- The bound on `γ(z)` from the condition that a bidder with value `x` does not imitate `z`. -/
theorem utilityEq_lower_bound [Nontrivial ι] (hu : IsUtility u) {x c : ℝ} {η : ℝ → ℝ}
    {S : Set ℝ} (hx0 : 0 < x) (hc : c < x)
    (h : ∀ z ∈ S, D.F z ^ (Fintype.card ι - 1) * u (x - η z) ≤
      D.F x ^ (Fintype.card ι - 1) * u (x - c)) :
    ∀ᶠ z in 𝓝[S] x, x - Function.invFun u
      (D.F x ^ (Fintype.card ι - 1) / D.F z ^ (Fintype.card ι - 1) * u (x - c)) ≤ η z := by
  have hy : 0 < x - c := sub_pos.2 hc
  have hG : 0 < D.F x ^ (Fintype.card ι - 1) := pow_pos (D.F_pos hx0) _
  have hcont : ContinuousAt (fun z => D.F x ^ (Fintype.card ι - 1) /
      D.F z ^ (Fintype.card ι - 1) * u (x - c)) x :=
    (continuousAt_const.div (D.F_continuous.pow _).continuousAt hG.ne').mul continuousAt_const
  have hval : D.F x ^ (Fintype.card ι - 1) / D.F x ^ (Fintype.card ι - 1) * u (x - c) =
      u (x - c) := by rw [div_self hG.ne', one_mul]
  have hev := hcont.eventually (hval.symm ▸ (utility_inverse hu hy).1)
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Ioi_mem_nhds hx0)] with z hz hzS hz0
  have hGz : 0 < D.F z ^ (Fintype.card ι - 1) := pow_pos (D.F_pos hz0) _
  have h1 : u (x - η z) ≤ D.F x ^ (Fintype.card ι - 1) / D.F z ^ (Fintype.card ι - 1) *
      u (x - c) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hGz]
    linarith [h z hzS]
  rw [← hz] at h1
  linarith [hu.strictMono.le_iff_le.1 h1]

omit [DecidableEq ι] in
/-- The bound on `γ(z)` from the condition that a bidder with value `z` does not imitate `x`. -/
theorem utilityEq_upper_bound [Nontrivial ι] (hu : IsUtility u)
    (hic : ∀ x ∈ closedSupport D.ω, ∀ z ∈ closedSupport D.ω,
      D.F z ^ (Fintype.card ι - 1) * u (x - γ z) ≤ D.F x ^ (Fintype.card ι - 1) * u (x - γ x))
    {x : ℝ} (hx : x ∈ closedSupport D.ω) (hx0 : 0 < x) :
    ∀ᶠ z in 𝓝[closedSupport D.ω] x, γ z ≤ z - Function.invFun u
      (D.F x ^ (Fintype.card ι - 1) / D.F z ^ (Fintype.card ι - 1) * u (z - γ x)) := by
  have hy : 0 < x - γ x := sub_pos.2 (condition_lt hu hic hx hx0)
  have hG : 0 < D.F x ^ (Fintype.card ι - 1) := pow_pos (D.F_pos hx0) _
  have hucont : ContinuousAt u (x - γ x) := hu.cont.continuousAt (Ici_mem_nhds hy)
  have hcont : ContinuousAt (fun z => D.F x ^ (Fintype.card ι - 1) /
      D.F z ^ (Fintype.card ι - 1) * u (z - γ x)) x :=
    (continuousAt_const.div (D.F_continuous.pow _).continuousAt hG.ne').mul
      (ContinuousAt.comp (f := fun z => z - γ x) hucont (by fun_prop))
  have hval : D.F x ^ (Fintype.card ι - 1) / D.F x ^ (Fintype.card ι - 1) * u (x - γ x) =
      u (x - γ x) := by rw [div_self hG.ne', one_mul]
  have hev := hcont.eventually (hval.symm ▸ (utility_inverse hu hy).1)
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Ioi_mem_nhds hx0)] with z hz hzS hz0
  have hGz : 0 < D.F z ^ (Fintype.card ι - 1) := pow_pos (D.F_pos hz0) _
  have h1 : D.F x ^ (Fintype.card ι - 1) / D.F z ^ (Fintype.card ι - 1) * u (z - γ x) ≤
      u (z - γ z) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hGz]
    linarith [hic z hzS x hx]
  rw [← hz] at h1
  linarith [hu.strictMono.le_iff_le.1 h1]

omit [DecidableEq ι] in
/-- A nonnegative solution of (4.1) with `γ(0) = 0` is continuous. -/
theorem condition_continuousOn [Nontrivial ι] (hu : IsUtility u)
    (hic : ∀ x ∈ closedSupport D.ω, ∀ z ∈ closedSupport D.ω,
      D.F z ^ (Fintype.card ι - 1) * u (x - γ z) ≤ D.F x ^ (Fintype.card ι - 1) * u (x - γ x))
    (hnn : ∀ x ∈ closedSupport D.ω, 0 ≤ γ x) (hzero : γ 0 = 0) :
    ContinuousOn γ (closedSupport D.ω) := by
  have hself : ∀ x ∈ closedSupport D.ω, γ x ≤ x := fun x hx => by
    rcases hx.1.eq_or_lt with h0 | h0
    · rw [← h0, hzero]
    · exact condition_le_self hu hic hx h0
  intro x hx
  rcases hx.1.eq_or_lt with h0 | hx0
  · rw [ContinuousWithinAt, ← h0, hzero]
    refine squeeze_zero' (g := fun z => z) ?_ ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with z hz using hnn z hz
    · filter_upwards [self_mem_nhdsWithin] with z hz using hself z hz
  have hlt := condition_lt hu hic hx hx0
  have hy : 0 < x - γ x := sub_pos.2 hlt
  have hG : 0 < D.F x ^ (Fintype.card ι - 1) := pow_pos (D.F_pos hx0) _
  have hinv : Function.invFun u (u (x - γ x)) = x - γ x :=
    Function.leftInverse_invFun hu.strictMono.injective _
  have hw := (utility_inverse hu hy).2
  have hucont : ContinuousAt u (x - γ x) := hu.cont.continuousAt (Ici_mem_nhds hy)
  have hratio : Tendsto (fun z => D.F x ^ (Fintype.card ι - 1) / D.F z ^ (Fintype.card ι - 1))
      (𝓝 x) (𝓝 1) := by
    have : ContinuousAt (fun z => D.F x ^ (Fintype.card ι - 1) / D.F z ^ (Fintype.card ι - 1)) x :=
      continuousAt_const.div (D.F_continuous.pow _).continuousAt hG.ne'
    rw [ContinuousAt, div_self hG.ne'] at this
    exact this
  have h1 : Tendsto (fun z => D.F x ^ (Fintype.card ι - 1) / D.F z ^ (Fintype.card ι - 1) *
      u (x - γ x)) (𝓝 x) (𝓝 (u (x - γ x))) := by
    simpa using hratio.mul_const (u (x - γ x))
  have h2 : Tendsto (fun z => D.F x ^ (Fintype.card ι - 1) / D.F z ^ (Fintype.card ι - 1) *
      u (z - γ x)) (𝓝 x) (𝓝 (u (x - γ x))) := by
    have : ContinuousAt (fun z => u (z - γ x)) x :=
      ContinuousAt.comp (f := fun z => z - γ x) hucont (by fun_prop)
    simpa using hratio.mul this.tendsto
  have l1 := (hw.tendsto.comp h1).const_sub x
  have l2 := tendsto_id.sub (hw.tendsto.comp h2)
  rw [hinv, sub_sub_cancel] at l1
  rw [hinv, sub_sub_cancel] at l2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (l1.mono_left nhdsWithin_le_nhds)
    (l2.mono_left nhdsWithin_le_nhds)
    (utilityEq_lower_bound hu hx0 hlt fun z hz => hic x hx z hz)
    (utilityEq_upper_bound hu hic hx hx0)

/-- **An increasing symmetric equilibrium is continuous** on `[0, ω]`. No differentiability of the
utility function is needed. -/
theorem utilityEq_continuousOn [Nontrivial ι] (hu : IsUtility u) (h : IsUtilityEq ι u D γ) :
    ContinuousOn γ (closedSupport D.ω) :=
  condition_continuousOn hu (fun _ hx _ hz => (equation_4_1 hu h hx hz).2) h.nonneg
    (utilityEq_zero hu h)

/-! ### The differential equation (4.2) -/

omit [DecidableEq ι] in
/-- The derivative at `x` of the bound of `utilityEq_lower_bound`. -/
theorem utilityEq_lower_deriv [Nontrivial ι] (hu : IsUtility u) {x c d : ℝ}
    (hx : x ∈ openSupport D.ω) (hc : c < x) (hd : HasDerivAt u d (x - c)) (hpos : 0 < d) :
    HasDerivAt (fun z => x - Function.invFun u
      (D.F x ^ (Fintype.card ι - 1) / D.F z ^ (Fintype.card ι - 1) * u (x - c)))
      (u (x - c) / d * (highestPDF D (Fintype.card ι - 1) x / D.F x ^ (Fintype.card ι - 1))) x := by
  have hy : 0 < x - c := sub_pos.2 hc
  have hG : 0 < D.F x ^ (Fintype.card ι - 1) := pow_pos (D.F_pos hx.1) _
  have hinv : Function.invFun u (u (x - c)) = x - c :=
    Function.leftInverse_invFun hu.strictMono.injective _
  have hw := utility_inverse hu hy
  have hwd : HasDerivAt (Function.invFun u) d⁻¹
      (D.F x ^ (Fintype.card ι - 1) / D.F x ^ (Fintype.card ι - 1) * u (x - c)) := by
    rw [div_self hG.ne', one_mul]
    exact HasDerivAt.of_local_left_inverse hw.2 (by rwa [hinv]) hpos.ne' hw.1
  have h1 := (((hasDerivAt_const x (D.F x ^ (Fintype.card ι - 1))).div
    (hasDerivAt_F_pow D (Fintype.card ι - 1) hx) hG.ne').mul_const (u (x - c)))
  refine ((hwd.comp x h1).const_sub x).congr_deriv ?_
  field_simp
  ring

/-- **(4.2)** (Krishna, p. 39). Let `γ` be an increasing symmetric equilibrium of the first-price
auction with utility `u`, and `x ∈ (0, ω)`. If `u` is differentiable at the equilibrium profit
`x - γ(x)`, with a positive derivative, then `γ` is differentiable at `x`, and

`γ'(x) = u(x - γ(x)) / u'(x - γ(x)) × g(x) / G(x)`.

The book assumes that `γ` is differentiable. -/
theorem equation_4_2 [Nontrivial ι] (hu : IsUtility u) (h : IsUtilityEq ι u D γ) {x d : ℝ}
    (hx : x ∈ openSupport D.ω) (hd : HasDerivAt u d (x - γ x)) (hpos : 0 < d) :
    HasDerivAt γ (u (x - γ x) / d *
      (highestPDF D (Fintype.card ι - 1) x / D.F x ^ (Fintype.card ι - 1))) x := by
  have hx' := openSupport_subset_closedSupport _ hx
  have hlt := utilityEq_lt hu h hx' hx.1
  have hy : 0 < x - γ x := sub_pos.2 hlt
  have hG : 0 < D.F x ^ (Fintype.card ι - 1) := pow_pos (D.F_pos hx.1) _
  have hinv : Function.invFun u (u (x - γ x)) = x - γ x :=
    Function.leftInverse_invFun hu.strictMono.injective _
  have hnhds : 𝓝[closedSupport D.ω] x = 𝓝 x := nhdsWithin_eq_nhds.2
    (mem_of_superset ((isOpen_openSupport D.ω).mem_nhds hx) (openSupport_subset_closedSupport _))
  have hw := utility_inverse hu hy
  have hU : HasDerivAt (fun z => z - Function.invFun u
      (D.F x ^ (Fintype.card ι - 1) / D.F z ^ (Fintype.card ι - 1) * u (z - γ x)))
      (u (x - γ x) / d *
        (highestPDF D (Fintype.card ι - 1) x / D.F x ^ (Fintype.card ι - 1))) x := by
    have hwd : HasDerivAt (Function.invFun u) d⁻¹
        (D.F x ^ (Fintype.card ι - 1) / D.F x ^ (Fintype.card ι - 1) * u (x - γ x)) := by
      rw [div_self hG.ne', one_mul]
      exact HasDerivAt.of_local_left_inverse hw.2 (by rwa [hinv]) hpos.ne' hw.1
    have h0 : HasDerivAt (fun z => u (z - γ x)) d x := by
      exact (HasDerivAt.comp (h := fun z => z - γ x) x hd
        ((hasDerivAt_id x).sub_const (γ x))).congr_deriv (mul_one d)
    have h1 := (((hasDerivAt_const x (D.F x ^ (Fintype.card ι - 1))).div
      (hasDerivAt_F_pow D (Fintype.card ι - 1) hx) hG.ne').mul h0)
    refine ((hasDerivAt_id x).sub (hwd.comp x h1)).congr_deriv ?_
    simp only [Pi.div_apply]
    field_simp
    ring
  have h1 := utilityEq_lower_bound (ι := ι) (D := D) hu hx.1 hlt
    fun z hz => (equation_4_1 hu h hx' hz).2
  have h2 := utilityEq_upper_bound hu (fun _ hx _ hz => (equation_4_1 hu h hx hz).2) hx' hx.1
  rw [hnhds] at h1 h2
  refine hasDerivAt_of_between (utilityEq_lower_deriv hu hx hlt hd hpos) hU h1 h2 ?_ ?_ <;>
  · rw [div_self hG.ne', one_mul, hinv, sub_sub_cancel]

/-- **p. 38** (Krishna), the first-order condition of (4.1) and its form at `z = x`. The derivative
of the objective `G(z) u(x - γ(z))` at `z ∈ (0, ω)` is `g(z) u(x - γ(z)) - G(z) γ'(z) u'(x - γ(z))`
if `u` is differentiable at the profits involved, and it is zero at `z = x`. -/
theorem utilityEq_first_order [Nontrivial ι] (hu : IsUtility u) (h : IsUtilityEq ι u D γ)
    {u' : ℝ → ℝ} (hd : ∀ z, 0 < z → HasDerivAt u (u' z) z) (hpos : ∀ z, 0 < z → 0 < u' z) :
    (∀ x, ∀ z ∈ openSupport D.ω, 0 < x - γ z →
        HasDerivAt (fun z => D.F z ^ (Fintype.card ι - 1) * u (x - γ z))
          (highestPDF D (Fintype.card ι - 1) z * u (x - γ z) -
            D.F z ^ (Fintype.card ι - 1) * deriv γ z * u' (x - γ z)) z) ∧
      ∀ x ∈ openSupport D.ω, highestPDF D (Fintype.card ι - 1) x * u (x - γ x) -
        D.F x ^ (Fintype.card ι - 1) * deriv γ x * u' (x - γ x) = 0 := by
  have key : ∀ z ∈ openSupport D.ω, HasDerivAt γ (u (z - γ z) / u' (z - γ z) *
      (highestPDF D (Fintype.card ι - 1) z / D.F z ^ (Fintype.card ι - 1))) z := fun z hz => by
    have hy := sub_pos.2 (utilityEq_lt hu h (openSupport_subset_closedSupport _ hz) hz.1)
    exact equation_4_2 hu h hz (hd _ hy) (hpos _ hy)
  refine ⟨fun x z hz hy => ?_, fun x hx => ?_⟩
  · have h1 := (key z hz).differentiableAt.hasDerivAt
    have h2 : HasDerivAt (fun z => u (x - γ z)) (u' (x - γ z) * -deriv γ z) z :=
      HasDerivAt.comp z (hd _ hy) (h1.const_sub x)
    refine ((hasDerivAt_F_pow D (Fintype.card ι - 1) hz).mul h2).congr_deriv ?_
    ring
  · have hy := sub_pos.2 (utilityEq_lt hu h (openSupport_subset_closedSupport _ hx) hx.1)
    have h3 := (hpos _ hy).ne'
    have hG : D.F x ^ (Fintype.card ι - 1) ≠ 0 := (pow_pos (D.F_pos hx.1) _).ne'
    rw [(key x hx).deriv]
    field_simp
    ring

/-! ### The comparison of two utility functions -/

/-- Concavity and `φ(0) = 0`: `b φ(a) ≤ a φ(b)` for `0 < b ≤ a`. -/
theorem concave_ratio {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ (Set.Ici 0) φ) (h0 : φ 0 = 0) {a b : ℝ}
    (hb : 0 < b) (hab : b ≤ a) : b * φ a ≤ a * φ b := by
  have ha := hb.trans_le hab
  have h := hφ.2 (Set.mem_Ici.2 ha.le) (Set.mem_Ici.2 le_rfl)
    (show 0 ≤ b / a by positivity) (show 0 ≤ 1 - b / a from sub_nonneg.2 ((div_le_one ha).2 hab))
    (by ring)
  simp only [smul_eq_mul, h0, mul_zero, add_zero] at h
  rw [div_mul_cancel₀ _ ha.ne', div_mul_eq_mul_div, div_le_iff₀ ha] at h
  linarith

/-- **p. 39** (Krishna): if `u` is strictly concave with `u(0) = 0`, then `u(y) / u'(y) > y` for
all `y > 0`. -/
theorem claim_4_1_c (hu : IsRiskAverse u) {y d : ℝ} (hy : 0 < y) (hd : HasDerivAt u d y)
    (hpos : 0 < d) : y < u y / d := by
  have := hu.strictConcave.lt_slope_of_hasDerivAt (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy.le) hy hd
  rw [slope_def_field, hu.isUtility.zero, sub_zero, sub_zero, lt_div_iff₀ hy] at this
  rw [lt_div_iff₀ hpos]
  linarith

/-- An equilibrium with utility `φ ∘ u`, `φ` concave, satisfies the condition that a bidder with
value `z` does not imitate a higher value `x` also for the utility `u`. -/
theorem utilityEq_upward [Nontrivial ι] {φ : ℝ → ℝ} (hu : IsUtility u) (hv : IsUtility v)
    (hφ : ConcaveOn ℝ (Set.Ici 0) φ) (h0 : φ 0 = 0) (hvu : ∀ z, 0 ≤ z → v z = φ (u z))
    (h' : IsUtilityEq ι v D γ') {x z : ℝ} (hx : x ∈ closedSupport D.ω)
    (hz : z ∈ closedSupport D.ω) (hzx : z ≤ x) :
    D.F x ^ (Fintype.card ι - 1) * u (z - γ' x) ≤
      D.F z ^ (Fintype.card ι - 1) * u (z - γ' z) := by
  have hGx := pow_nonneg (D.F_nonneg x) (Fintype.card ι - 1)
  have hGz := pow_nonneg (D.F_nonneg z) (Fintype.card ι - 1)
  have ha : 0 ≤ z - γ' z := sub_nonneg.2 (utilityEq_le_self' hv h' hz)
  have hba : z - γ' x ≤ z - γ' z := by linarith [h'.strictMono.monotoneOn hz hx hzx]
  rcases le_or_gt (z - γ' x) 0 with hb | hb
  · refine (mul_nonpos_of_nonneg_of_nonpos hGx ?_).trans (mul_nonneg hGz (hu.nonneg ha))
    rw [← hu.zero]
    exact hu.strictMono.monotone hb
  · have h1 := (equation_4_1 hv h' hz hx).2
    have hva := hv.pos (hb.trans_le hba)
    have h2 := concave_ratio hφ h0 (hu.pos hb) (hu.strictMono.monotone hba)
    rw [← hvu _ ha, ← hvu _ hb.le] at h2
    refine le_of_mul_le_mul_right ?_ hva
    calc D.F x ^ (Fintype.card ι - 1) * u (z - γ' x) * v (z - γ' z)
        ≤ D.F x ^ (Fintype.card ι - 1) * (u (z - γ' z) * v (z - γ' x)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hGx
      _ = u (z - γ' z) * (D.F x ^ (Fintype.card ι - 1) * v (z - γ' x)) := by ring
      _ ≤ u (z - γ' z) * (D.F z ^ (Fintype.card ι - 1) * v (z - γ' z)) :=
          mul_le_mul_of_nonneg_left h1 (hu.nonneg ha)
      _ = _ := by ring

/-- **Problem 4.2** (Krishna, p. 58), weak form. Let `γ` be an equilibrium with the utility `u` and
`γ'` one with `φ ∘ u`, where `φ` is concave with `φ(0) = 0`. Then `γ ≤ γ'` on `[0, ω]`. The utility
`u` is differentiable with `u' > 0` at positive profits; `φ` need not be differentiable. -/
theorem utilityEq_le [Nontrivial ι] {φ u' : ℝ → ℝ} (hu : IsUtility u) (hv : IsUtility v)
    (hd : ∀ z, 0 < z → HasDerivAt u (u' z) z) (hpos : ∀ z, 0 < z → 0 < u' z)
    (hφ : ConcaveOn ℝ (Set.Ici 0) φ) (h0 : φ 0 = 0) (hvu : ∀ z, 0 ≤ z → v z = φ (u z))
    (h : IsUtilityEq ι u D γ) (h' : IsUtilityEq ι v D γ') {x : ℝ} (hx : x ∈ closedSupport D.ω) :
    γ x ≤ γ' x := by
  by_contra hlt
  push Not at hlt
  have hsub : Set.Icc 0 x ⊆ closedSupport D.ω := fun t ht => utilityEq_mem_of_le hx ht.1 ht.2
  have hc : ContinuousOn (fun t => γ t - γ' t) (Set.Icc 0 x) :=
    ((utilityEq_continuousOn hu h).sub (utilityEq_continuousOn hv h')).mono hsub
  -- the last point before `x` at which `γ ≤ γ'`
  set P : Set ℝ := Set.Icc 0 x ∩ (fun t => γ t - γ' t) ⁻¹' Set.Iic 0 with hP
  have hPc : IsCompact P :=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      Set.inter_subset_left
  have hP0 : (0 : ℝ) ∈ P := ⟨⟨le_rfl, hx.1⟩, by
    simp only [Set.mem_preimage, utilityEq_zero hu h, utilityEq_zero hv h', sub_self, Set.mem_Iic,
      le_rfl]⟩
  obtain ⟨⟨ha0, hax⟩, hda⟩ := hPc.sSup_mem ⟨0, hP0⟩
  have hmax : ∀ t ∈ P, t ≤ sSup P := fun t ht => le_csSup hPc.bddAbove ht
  set a := sSup P
  have hda' : γ a - γ' a ≤ 0 := hda
  have hax' : a < x := lt_of_le_of_ne hax fun e => by rw [e] at hda'; linarith
  have hgt : ∀ t, a < t → t ≤ x → 0 < γ t - γ' t := fun t hat htx => by
    by_contra hn
    exact absurd (hmax t ⟨⟨ha0.trans hat.le, htx⟩, not_lt.1 hn⟩) (not_le.2 hat)
  -- `γ - γ'` is nonincreasing on `(a, x]`
  have hdecr : ∀ b, a < b → b < x → γ x - γ' x ≤ γ b - γ' b := by
    intro b hab hbx
    have hopen : ∀ t ∈ Set.Ico b x, t ∈ openSupport D.ω := fun t ht =>
      ⟨ha0.trans_lt (hab.trans_le ht.1), (EReal.coe_lt_coe_iff.2 ht.2).trans_le hx.2⟩
    refine image_le_of_liminf_slope_right_lt_deriv_boundary' (f := fun t => γ t - γ' t)
      (f' := fun t => u (t - γ t) / u' (t - γ t) *
          (highestPDF D (Fintype.card ι - 1) t / D.F t ^ (Fintype.card ι - 1)) -
        u (t - γ' t) / u' (t - γ' t) *
          (highestPDF D (Fintype.card ι - 1) t / D.F t ^ (Fintype.card ι - 1)))
      (B := fun _ => γ b - γ' b) (B' := fun _ => 0)
      (hc.mono (Set.Icc_subset_Icc_left (ha0.trans hab.le))) ?_ le_rfl continuousOn_const
      (fun t _ => hasDerivWithinAt_const _ _ _) ?_ (Set.right_mem_Icc.2 hbx.le)
    · intro t ht r hr
      have ht' := hopen t ht
      have htc := openSupport_subset_closedSupport _ ht'
      have hy := sub_pos.2 (utilityEq_lt hu h htc ht'.1)
      have hlt' := utilityEq_lt hv h' htc ht'.1
      have hy' := sub_pos.2 hlt'
      have hG : 0 < D.F t ^ (Fintype.card ι - 1) := pow_pos (D.F_pos ht'.1) _
      have hlow := utilityEq_lower_deriv (ι := ι) hu ht' hlt' (hd _ hy') (hpos _ hy')
      -- a lower bound for `γ'` to the right of `t`
      have hbd : ∀ᶠ z in 𝓝[>] t, t - Function.invFun u
          (D.F t ^ (Fintype.card ι - 1) / D.F z ^ (Fintype.card ι - 1) * u (t - γ' t)) ≤ γ' z := by
        have := utilityEq_lower_bound (ι := ι) (D := D) (S := Set.Ioi t ∩ closedSupport D.ω)
          (η := γ') hu ht'.1 hlt' fun z hz =>
            utilityEq_upward hu hv hφ h0 hvu h' hz.2 htc (le_of_lt hz.1)
        rwa [Set.inter_comm, nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds
          (mem_of_superset ((isOpen_openSupport D.ω).mem_nhds ht')
            (openSupport_subset_closedSupport _)))] at this
      have hder := (equation_4_2 hu h ht' (hd _ hy) (hpos _ hy)).sub hlow
      have hslope := (hasDerivAt_iff_tendsto_slope.1 hder).mono_left
        (nhdsWithin_mono t (show Set.Ioi t ⊆ {t}ᶜ from fun z hz => ne_of_gt hz))
      refine ((hslope.eventually (gt_mem_nhds hr)).and
        (hbd.and self_mem_nhdsWithin)).frequently.mono ?_
      rintro z ⟨h1, h2, h3⟩
      refine lt_of_le_of_lt ?_ h1
      have hinv : Function.invFun u (u (t - γ' t)) = t - γ' t :=
        Function.leftInverse_invFun hu.strictMono.injective _
      rw [slope_def_field, slope_def_field]
      refine div_le_div_of_nonneg_right ?_ (sub_pos.2 h3).le
      simp only [Pi.sub_apply, div_self hG.ne', one_mul, hinv]
      linarith
    · intro t ht _
      have ht' := hopen t ht
      have htc := openSupport_subset_closedSupport _ ht'
      have hy := sub_pos.2 (utilityEq_lt hu h htc ht'.1)
      have hy' := sub_pos.2 (utilityEq_lt hv h' htc ht'.1)
      have hlt'' := hgt t (hab.trans_le ht.1) ht.2.le
      have hg : 0 < highestPDF D (Fintype.card ι - 1) t / D.F t ^ (Fintype.card ι - 1) := by
        have hN : 0 < Fintype.card ι - 1 := by have := Fintype.one_lt_card (α := ι); omega
        exact div_pos (mul_pos (mul_pos (by exact_mod_cast hN) (pow_pos (D.F_pos ht'.1) _))
          (D.f_pos_of_mem ht')) (pow_pos (D.F_pos ht'.1) _)
      refine sub_neg.2 (mul_lt_mul_of_pos_right ?_ hg)
      rw [div_lt_div_iff₀ (hpos _ hy) (hpos _ hy')]
      have h1 : u (t - γ t) < u (t - γ' t) := hu.strictMono (by linarith)
      have h2 : u' (t - γ' t) ≤ u' (t - γ t) := utility_deriv_anti hu hd hy hy' (by linarith)
      calc u (t - γ t) * u' (t - γ' t) ≤ u (t - γ t) * u' (t - γ t) :=
            mul_le_mul_of_nonneg_left h2 (hu.nonneg hy.le)
        _ < _ := mul_lt_mul_of_pos_right h1 (hpos _ hy)
  -- let `b` tend to `a`
  have hlim : Tendsto (fun t => γ t - γ' t) (𝓝[>] a) (𝓝 (γ a - γ' a)) := by
    have := (hc a ⟨ha0, hax⟩).mono (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left ha0))
    rwa [ContinuousWithinAt, nhdsWithin_Ioc_eq_nhdsGT hax'] at this
  have := ge_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsGT hax')
    fun b hb => hdecr b hb.1 hb.2)
  linarith

/-- **Problem 4.2** (Krishna, p. 58), strict form. If `φ` is strictly concave, the change from `u`
to `φ ∘ u` raises the equilibrium bid at every `x ∈ (0, ω]`. -/
theorem utilityEq_lt_of_strict [Nontrivial ι] {φ u' : ℝ → ℝ} (hu : IsUtility u) (hv : IsUtility v)
    (hd : ∀ z, 0 < z → HasDerivAt u (u' z) z) (hpos : ∀ z, 0 < z → 0 < u' z)
    (hφ : StrictConcaveOn ℝ (Set.Ici 0) φ) (h0 : φ 0 = 0) (hvu : ∀ z, 0 ≤ z → v z = φ (u z))
    (h : IsUtilityEq ι u D γ) (h' : IsUtilityEq ι v D γ') {x : ℝ} (hx : x ∈ closedSupport D.ω)
    (hx0 : 0 < x) : γ x < γ' x := by
  refine lt_of_le_of_ne (utilityEq_le hu hv hd hpos hφ.concaveOn h0 hvu h h' hx) fun heq => ?_
  have hsub : Set.Icc 0 x ⊆ closedSupport D.ω := fun t ht => utilityEq_mem_of_le hx ht.1 ht.2
  have hN : Fintype.card ι - 1 ≠ 0 := by have := Fintype.one_lt_card (α := ι); omega
  have hy : 0 < x - γ x := sub_pos.2 (utilityEq_lt hu h hx hx0)
  set A₀ := u (x - γ x) with hA₀
  have hA : 0 < A₀ := hu.pos hy
  have hM : 0 < A₀ / 2 := half_pos hA
  have hG : 0 < D.F x ^ (Fintype.card ι - 1) := pow_pos (D.F_pos hx0) _
  have hu0 := hpos _ hy
  -- limits as `z` rises to `x`
  have hle : 𝓝[<] x ≤ 𝓝[Set.Icc 0 x] x := by
    rw [← nhdsWithin_Ico_eq_nhdsLT hx0]
    exact nhdsWithin_mono _ Set.Ico_subset_Icc_self
  have hid : Tendsto (fun z : ℝ => z) (𝓝[<] x) (𝓝 x) := tendsto_id.mono_left nhdsWithin_le_nhds
  have lγ : Tendsto γ (𝓝[<] x) (𝓝 (γ x)) :=
    ((utilityEq_continuousOn hu h x hx).mono hsub).mono_left hle
  have lγ' : Tendsto γ' (𝓝[<] x) (𝓝 (γ x)) := by
    rw [heq]
    exact ((utilityEq_continuousOn hv h' x hx).mono hsub).mono_left hle
  have hucont : ContinuousAt u (x - γ x) := hu.cont.continuousAt (Ici_mem_nhds hy)
  have hvcont : ContinuousAt v (x - γ x) := hv.cont.continuousAt (Ici_mem_nhds hy)
  have hu'cont := utility_deriv_continuousAt hu hd hy
  have lG : Tendsto (fun z => D.F z ^ (Fintype.card ι - 1)) (𝓝[<] x)
      (𝓝 (D.F x ^ (Fintype.card ι - 1))) :=
    ((D.F_continuous.pow _).tendsto x).mono_left nhdsWithin_le_nhds
  have lA : Tendsto (fun z => u (z - γ' z)) (𝓝[<] x) (𝓝 A₀) :=
    hucont.tendsto.comp (hid.sub lγ')
  have lB : Tendsto (fun z => u (z - γ' x)) (𝓝[<] x) (𝓝 A₀) := by
    rw [← heq]; exact hucont.tendsto.comp (hid.sub_const _)
  have lφ : Tendsto (fun z => v (z - γ' z)) (𝓝[<] x) (𝓝 (φ A₀)) := by
    rw [hA₀, ← hvu _ hy.le]; exact hvcont.tendsto.comp (hid.sub lγ')
  have l1 : Tendsto (fun z => u' (x - γ z)) (𝓝[<] x) (𝓝 (u' (x - γ x))) :=
    hu'cont.tendsto.comp (lγ.const_sub x)
  have l2 : Tendsto (fun z => u' (z - γ x)) (𝓝[<] x) (𝓝 (u' (x - γ x))) :=
    hu'cont.tendsto.comp (hid.sub_const _)
  -- the slope of `φ` between `A₀ / 2` and `A`
  have lS : Tendsto (fun z => (v (z - γ' z) - φ (A₀ / 2)) / (u (z - γ' z) - A₀ / 2)) (𝓝[<] x)
      (𝓝 ((φ A₀ - φ (A₀ / 2)) / (A₀ - A₀ / 2))) :=
    (lφ.sub_const _).div (lA.sub_const _) (by linarith)
  have hslope : (φ A₀ - φ (A₀ / 2)) / (A₀ - A₀ / 2) * A₀ < φ A₀ := by
    have h1 := hφ.slope_anti_adjacent (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hA.le) hM
      (half_lt_self hA)
    rw [h0, sub_zero, sub_zero, div_lt_div_iff₀ (by linarith) hM] at h1
    have h2 : A₀ - A₀ / 2 = A₀ / 2 := by ring
    rw [h2, div_mul_eq_mul_div, div_lt_iff₀ hM]
    rw [h2] at h1
    nlinarith
  have key : ∀ᶠ z in 𝓝[<] x, v (z - γ' z) * (D.F z ^ (Fintype.card ι - 1) * u' (x - γ z)) ≤
      D.F x ^ (Fintype.card ι - 1) *
        ((v (z - γ' z) - φ (A₀ / 2)) / (u (z - γ' z) - A₀ / 2)) * u' (z - γ x) * A₀ := by
    filter_upwards [Ioo_mem_nhdsLT hx0, lA.eventually (lt_mem_nhds (half_lt_self hA)),
      lB.eventually (lt_mem_nhds (half_lt_self hA))] with z hz hzA hzB
    have hzc := hsub ⟨hz.1.le, hz.2.le⟩
    have hGz : 0 < D.F z ^ (Fintype.card ι - 1) := pow_pos (D.F_pos hz.1) _
    have hGlt : D.F z ^ (Fintype.card ι - 1) < D.F x ^ (Fintype.card ι - 1) :=
      pow_lt_pow_left₀ (D.F_strictMonoOn hzc hx hz.2) (D.F_nonneg z) hN
    have hpA : 0 < z - γ' z := hu.pos_iff.1 (hM.trans hzA)
    have hpB : 0 < z - γ' x := hu.pos_iff.1 (hM.trans hzB)
    have hpB' : 0 < z - γ x := by rwa [heq]
    have hBA : u (z - γ' x) < u (z - γ' z) :=
      hu.strictMono (by linarith [h'.strictMono hzc hx hz.2])
    have hvA := hv.pos hpA
    set s := (v (z - γ' z) - φ (A₀ / 2)) / (u (z - γ' z) - A₀ / 2) with hs
    -- a bidder with value `z` does not imitate `x` in the second equilibrium
    have i1 := (equation_4_1 hv h' hzc hx).2
    -- a bidder with value `x` does not imitate `z` in the first equilibrium
    have i2 := (equation_4_1 hu h hx hzc).2
    have c1 : v (z - γ' z) - v (z - γ' x) ≤ s * (u (z - γ' z) - u (z - γ' x)) := by
      have h1 := hφ.concaveOn.slope_anti_adjacent (Set.mem_Ici.2 hM.le)
        (Set.mem_Ici.2 (hu.pos hpA).le) hzB hBA
      rw [← hvu _ hpA.le, ← hvu _ hpB.le, div_le_div_iff₀ (sub_pos.2 hBA) (sub_pos.2 hzB)] at h1
      rw [hs, div_mul_eq_mul_div, le_div_iff₀ (sub_pos.2 hzA)]
      nlinarith
    have hs0 : 0 ≤ s := by
      by_contra hn
      have h1 := mul_neg_of_neg_of_pos (not_le.1 hn) (sub_pos.2 hBA)
      have h2 := hv.strictMono (show z - γ' x < z - γ' z by
        linarith [h'.strictMono hzc hx hz.2])
      linarith
    have c2 : u (z - γ' z) - u (z - γ' x) ≤ u' (z - γ x) * (γ x - γ z) := by
      have h1 := utility_le_tangent hu hd hpB' (b := z - γ z)
        (sub_nonneg.2 (utilityEq_le_self' hu h hzc))
      have h2 := utilityEq_le hu hv hd hpos hφ.concaveOn h0 hvu h h' hzc
      have h3 : u (z - γ' z) ≤ u (z - γ z) := hu.strictMono.monotone (by linarith)
      rw [← heq]
      calc u (z - γ' z) - u (z - γ x) ≤ u (z - γ z) - u (z - γ x) := by linarith
        _ ≤ u' (z - γ x) * (z - γ z - (z - γ x)) := h1
        _ = _ := by ring
    have hγlt := h.strictMono hzc hx hz.2
    have hpz : 0 < x - γ z := by linarith
    have c3 : u' (x - γ z) * (γ x - γ z) ≤ u (x - γ z) - A₀ := by
      have h1 := utility_le_tangent hu hd hpz hy.le
      rw [← hA₀] at h1
      linarith
    set g₀ := D.F x ^ (Fintype.card ι - 1)
    set g₁ := D.F z ^ (Fintype.card ι - 1)
    have hu1 := hpos _ hpz
    have hu2 := hpos _ hpB'
    have e1 : (g₀ - g₁) * v (z - γ' z) ≤ g₀ * (s * (u' (z - γ x) * (γ x - γ z))) := by
      have h1 := mul_le_mul_of_nonneg_left (c1.trans (mul_le_mul_of_nonneg_left c2 hs0)) hG.le
      linarith
    have e2 : g₁ * (u' (x - γ z) * (γ x - γ z)) ≤ (g₀ - g₁) * A₀ := by
      have h1 := mul_le_mul_of_nonneg_left c3 hGz.le
      linarith
    refine le_of_mul_le_mul_left ?_ (sub_pos.2 hGlt)
    calc (g₀ - g₁) * (v (z - γ' z) * (g₁ * u' (x - γ z)))
        = (g₀ - g₁) * v (z - γ' z) * (g₁ * u' (x - γ z)) := by ring
      _ ≤ g₀ * (s * (u' (z - γ x) * (γ x - γ z))) * (g₁ * u' (x - γ z)) :=
          mul_le_mul_of_nonneg_right e1 (mul_nonneg hGz.le hu1.le)
      _ = g₀ * s * u' (z - γ x) * (g₁ * (u' (x - γ z) * (γ x - γ z))) := by ring
      _ ≤ g₀ * s * u' (z - γ x) * ((g₀ - g₁) * A₀) :=
          mul_le_mul_of_nonneg_left e2 (mul_nonneg (mul_nonneg hG.le hs0) hu2.le)
      _ = _ := by ring
  have hlim := le_of_tendsto_of_tendsto (lφ.mul (lG.mul l1))
    (((lS.const_mul (D.F x ^ (Fintype.card ι - 1))).mul l2).mul_const A₀) key
  have hP := mul_pos hG hu0
  have := mul_lt_mul_of_pos_right hslope hP
  linarith

/-- **There is at most one increasing symmetric equilibrium** of the first-price auction for a
utility function that is differentiable at positive profits. The book speaks of "the" equilibrium
strategy `γ`. -/
theorem utilityEq_unique [Nontrivial ι] {u' : ℝ → ℝ} (hu : IsUtility u)
    (hd : ∀ z, 0 < z → HasDerivAt u (u' z) z) (hpos : ∀ z, 0 < z → 0 < u' z)
    (h : IsUtilityEq ι u D γ) (h' : IsUtilityEq ι u D γ') : Set.EqOn γ γ' (closedSupport D.ω) :=
  fun _ hx => le_antisymm
    (utilityEq_le hu hu hd hpos (concaveOn_id (convex_Ici 0)) rfl (fun _ _ => rfl) h h' hx)
    (utilityEq_le hu hu hd hpos (concaveOn_id (convex_Ici 0)) rfl (fun _ _ => rfl) h' h hx)

/-- The composition of a utility function with an increasing concave `φ`, `φ(0) = 0`, is a utility
function, and it is strictly concave if `φ` is. -/
theorem isUtility_comp {φ : ℝ → ℝ} (hu : IsUtility u) (h0 : φ 0 = 0) (hm : StrictMono φ)
    (hφ : ConcaveOn ℝ (Set.Ici 0) φ) (hc : ContinuousOn φ (Set.Ici 0)) :
    IsUtility (fun z => φ (u z)) ∧
      (StrictConcaveOn ℝ (Set.Ici 0) φ → IsRiskAverse fun z => φ (u z)) := by
  have hmaps : Set.MapsTo u (Set.Ici 0) (Set.Ici 0) := fun z hz => hu.nonneg hz
  have h1 : IsUtility fun z => φ (u z) := by
    refine ⟨by rw [hu.zero, h0], hm.comp hu.strictMono, ⟨convex_Ici 0, ?_⟩, hc.comp hu.cont hmaps⟩
    intro a ha b hb s t hs ht hst
    refine (hφ.2 (hmaps ha) (hmaps hb) hs ht hst).trans (hm.monotone ?_)
    exact hu.concave.2 ha hb hs ht hst
  refine ⟨h1, fun hs => ⟨h1, convex_Ici 0, ?_⟩⟩
  intro a ha b hb hab s t hs' ht hst
  refine (hs.2 (hmaps ha) (hmaps hb) (hu.strictMono.injective.ne hab) hs' ht hst).trans_le
    (hm.monotone ?_)
  exact hu.concave.2 ha hb hs'.le ht.le hst

/-- **Problem 4.2** (Krishna, p. 58). All bidders are risk averse with a utility function `u` that
satisfies `u(0) = 0` and `u' > 0`, and `γ` is the symmetric equilibrium of the first-price auction.
If the utility function changes to `φ(u(z))`, where `φ` is increasing and concave with `φ(0) = 0`,
the equilibrium strategy becomes higher. The bids do not fall at any `x ∈ [0, ω]`, and if `φ` is
strictly concave they are strictly higher at every `x ∈ (0, ω]`. (For a linear `φ` the strategy does
not change.) The number of bidders is arbitrary, and `ω` may be infinite. -/
theorem problem_4_2 [Nontrivial ι] {φ u' : ℝ → ℝ} (hu : IsUtility u)
    (hd : ∀ z, 0 < z → HasDerivAt u (u' z) z) (hpos : ∀ z, 0 < z → 0 < u' z)
    (h0 : φ 0 = 0) (hm : StrictMono φ) (hφ : ConcaveOn ℝ (Set.Ici 0) φ)
    (hc : ContinuousOn φ (Set.Ici 0)) (h : IsUtilityEq ι u D γ)
    (h' : IsUtilityEq ι (fun z => φ (u z)) D γ') :
    (∀ x ∈ closedSupport D.ω, γ x ≤ γ' x) ∧
      (StrictConcaveOn ℝ (Set.Ici 0) φ → ∀ x ∈ closedSupport D.ω, 0 < x → γ x < γ' x) :=
  ⟨fun _ hx => utilityEq_le hu (isUtility_comp hu h0 hm hφ hc).1 hd hpos hφ h0 (fun _ _ => rfl)
      h h' hx,
    fun hs _ hx hx0 => utilityEq_lt_of_strict hu (isUtility_comp hu h0 hm hφ hc).1 hd hpos hs h0
      (fun _ _ => rfl) h h' hx hx0⟩

/-- **Problem 4.2** (Krishna, p. 58): `φ` must be strictly concave for higher bids. The function
`φ(y) = 2y` is increasing and concave with `φ(0) = 0`, and the change from `u` to `φ ∘ u` leaves
every equilibrium strategy unchanged. -/
theorem problem_4_2_linear (hu : IsUtility u) (h : IsUtilityEq ι u D γ) :
    IsUtilityEq ι (fun z => 2 * u z) D γ := by
  have h2 : IsUtility fun z => 2 * u z :=
    ⟨by simp only [hu.zero, mul_zero], fun a b hab => by linarith [hu.strictMono hab],
      hu.concave.smul (by norm_num : (0 : ℝ) ≤ 2), hu.cont.const_mul 2⟩
  refine ⟨fun i x hx b => ?_, h.strictMono, h.nonneg⟩
  have h1 := h.isEq i x hx b
  rw [utilityGame_interim hu h.strictMono.monotoneOn,
    utilityGame_interim hu h.strictMono.monotoneOn] at h1
  rw [utilityGame_interim h2 h.strictMono.monotoneOn,
    utilityGame_interim h2 h.strictMono.monotoneOn]
  linarith

/-! ### Comparison with risk-neutral bidders -/

/-- **p. 39** (Krishna), the conclusion from (4.5) and (4.6): with risk-averse bidders every
increasing symmetric equilibrium `γ` of the first-price auction is above the risk-neutral strategy
`β^I`, at every `x ∈ (0, ω]`. Neither `u` nor `γ` is assumed to be differentiable. -/
theorem riskAverse_bid_gt [Nontrivial ι] (hu : IsRiskAverse u) (h : IsUtilityEq ι u D γ) {x : ℝ}
    (hx : x ∈ closedSupport D.ω) (hx0 : 0 < x) : firstPriceBid D (Fintype.card ι) x < γ x :=
  utilityEq_lt_of_strict (u' := fun _ => 1) isUtility_id hu.isUtility
    (fun z _ => hasDerivAt_id z) (fun _ _ => one_pos) hu.strictConcave hu.isUtility.zero
    (fun _ _ => rfl) (isUtilityEq_id D) h hx hx0

end Krishna.Extensions
