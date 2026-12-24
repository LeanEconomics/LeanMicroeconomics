/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaExtensions.AsymmetricInverseBids

/-!
# Payments that are the same as in an efficient second-price auction

The analytic core of Krishna, *Auction Theory*, §4.4 (pp. 55-57), without the resale stage. In an
efficient equilibrium the profit `U_i` of bidder `i` satisfies

`U_i(z) ≥ U_i(x) + (z - x) F_j(x)`,

because a bidder can behave as if his value were `x`. If moreover a bidder with value `x` simply
wins against all lower values, so that `U_i(x) = F_j(x) (x - β_i(x))`, then his bid is
`β_i(x) = E[X_j | X_j < x]` (`efficient_bid_eq`). Two bidders whose bids are ordered as their values
then have the same distribution of values (`efficient_bids_F_eq`), whether or not the expected
values are different.

All conditions are needed for almost every value only.
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

variable {E : ValueDist} {w : ℝ}

/-- A property of almost every value holds at some value in every interval `(a, b)`, together with a
second one. -/
theorem exists_good (hw : E.ω = (w : EReal)) {G : Set ℝ} (hG : ∀ᵐ x ∂E.law, x ∈ G) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ w) : ∃ x ∈ G, a < x ∧ x < b := by
  obtain ⟨x, hx, hxG⟩ := exists_mem_Ioo_of_ae hw hG ha hab hb
  exact ⟨x, hxG, hx.1, hx.2⟩

/-- If increments of `V` between nearby points of a dense set `G` are at most `ε` times the
distance, then so are all increments between points of `G`. -/
theorem increments_chain (hw : E.ω = (w : EReal)) {G : Set ℝ} (hG : ∀ᵐ x ∂E.law, x ∈ G)
    (hG0 : ∀ x ∈ G, x ∈ Set.Ioo 0 w) {V : ℝ → ℝ} {ε δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x ∈ G, ∀ z ∈ G, x < z → z - x < δ → |V z - V x| ≤ ε * (z - x)) (n : ℕ) :
    ∀ x ∈ G, ∀ z ∈ G, x < z → z - x < (n : ℝ) * (δ / 2) → |V z - V x| ≤ ε * (z - x) := by
  induction n with
  | zero =>
    intro x _ z _ hxz hlt
    simp only [Nat.cast_zero, zero_mul] at hlt
    linarith
  | succ n ih =>
    intro x hx z hz hxz hlt
    rcases lt_or_ge (z - x) δ with h1 | h1
    · exact h x hx z hz hxz h1
    · obtain ⟨y, hy, hy1, hy2⟩ := exists_good hw hG (a := z - δ) (b := z - δ / 2)
        (by linarith [(hG0 x hx).1]) (by linarith) (by linarith [(hG0 z hz).2])
      push_cast at hlt
      have h2 := ih x hx y hy (by linarith) (by linarith)
      have h3 := h y hy z hz (by linarith) (by linarith)
      have h4 := abs_sub_le (V z) (V y) (V x)
      linarith

/-- **The payments in an efficient equilibrium** (Krishna, (4.30), p. 56). If `U` satisfies the
incentive constraints with the winning probability `F`, and the profit is `F(x) (x - b(x))` with
`b(x) ≥ 0`, both for almost every value, then `F(x) b(x) = x F(x) - ∫₀ˣ F`, which is
`∫₀ˣ t f(t) dt`.
-/
theorem efficient_bid_eq (hw : E.ω = (w : EReal)) {F U b : ℝ → ℝ} (hF : Continuous F)
    (hF0 : ∀ x, 0 ≤ F x) (hF1 : ∀ x, F x ≤ 1) (hFm : Monotone F) {G : Set ℝ}
    (hG : ∀ᵐ x ∂E.law, x ∈ G) (hG0 : ∀ x ∈ G, x ∈ Set.Ioo 0 w)
    (hU : ∀ x ∈ G, ∀ z ∈ G, U x + (z - x) * F x ≤ U z)
    (hU0 : ∀ x ∈ G, 0 ≤ U x) (hUb : ∀ x ∈ G, U x = F x * (x - b x)) (hb : ∀ x ∈ G, 0 ≤ b x) :
    ∀ x ∈ G, F x * b x = x * F x - ∫ t in (0 : ℝ)..x, F t := by
  have hw0 : 0 < w := by have := E.ω_pos; rw [hw] at this; exact_mod_cast this
  set V : ℝ → ℝ := fun x => U x - ∫ t in (0 : ℝ)..x, F t with hV
  have hint : ∀ a b, IntervalIntegrable F volume a b := fun a b => hF.intervalIntegrable a b
  have hVV : ∀ x ∈ G, ∀ z ∈ G, x < z → |V z - V x| ≤ (F z - F x) * (z - x) := by
    intro x hx z hz hxz
    have h1 := hU x hx z hz
    have h2 := hU z hz x hx
    have h3 := intervalIntegral.integral_mono_on hxz.le
      (intervalIntegrable_const (μ := volume) (c := F x)) (hint x z) fun t ht => hFm ht.1
    have h4 := intervalIntegral.integral_mono_on hxz.le (hint x z)
      (intervalIntegrable_const (μ := volume) (c := F z)) fun t ht => hFm ht.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at h3 h4
    have h5 := intervalIntegral.integral_add_adjacent_intervals (hint 0 x) (hint x z)
    simp only [hV]
    rw [abs_le]
    constructor <;> nlinarith
  -- `V` is constant on `G`
  have hconst : ∀ x ∈ G, ∀ z ∈ G, x < z → V z = V x := by
    intro x hx z hz hxz
    have hle : ∀ ε, 0 < ε → |V z - V x| ≤ ε * (z - x) := by
      intro ε hε
      have huc := (isCompact_Icc (a := (0 : ℝ)) (b := w)).uniformContinuousOn_of_continuous
        hF.continuousOn
      obtain ⟨δ, hδ, hδF⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
      obtain ⟨n, hn⟩ := exists_nat_gt ((z - x) / (δ / 2))
      refine increments_chain hw hG hG0 hδ (fun x hx z hz hxz hd => ?_) n x hx z hz hxz
        ((div_lt_iff₀ (half_pos hδ)).1 hn)
      refine (hVV x hx z hz hxz).trans (mul_le_mul_of_nonneg_right ?_ (sub_pos.2 hxz).le)
      have h1 := hδF z ⟨(hG0 z hz).1.le, (hG0 z hz).2.le⟩ x ⟨(hG0 x hx).1.le, (hG0 x hx).2.le⟩
        (by rw [Real.dist_eq, abs_of_pos (sub_pos.2 hxz)]; exact hd)
      rw [Real.dist_eq] at h1
      exact ((le_abs_self _).trans_lt h1).le
    have h0 : |V z - V x| ≤ 0 := by
      refine le_of_forall_pos_le_add fun η hη => ?_
      have := hle (η / (z - x)) (div_pos hη (sub_pos.2 hxz))
      rwa [div_mul_cancel₀ _ (sub_pos.2 hxz).ne', ← zero_add η] at this
    exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h0 (abs_nonneg _)))
  -- and it vanishes at `0`
  have hsmall : ∀ x ∈ G, |V x| ≤ x := by
    intro x hx
    have hx0 := (hG0 x hx).1
    have h1 := intervalIntegral.integral_mono_on hx0.le (hint 0 x)
      (intervalIntegrable_const (μ := volume) (c := (1 : ℝ))) fun t _ => hF1 t
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at h1
    have h2 := intervalIntegral.integral_nonneg (μ := volume) hx0.le fun t _ => hF0 t
    have h3 : U x ≤ x := by
      rw [hUb x hx]
      have := hb x hx
      have := hF0 x
      have := hF1 x
      have h4 : F x * (x - b x) ≤ F x * x := mul_le_mul_of_nonneg_left (by linarith) (hF0 x)
      nlinarith
    simp only [hV]
    rw [abs_le]
    constructor <;> linarith [hU0 x hx]
  have hzero : ∀ x ∈ G, V x = 0 := by
    intro x hx
    refine abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun η hη => ?_) (abs_nonneg _))
    obtain ⟨y, hy, hy0, hy1⟩ := exists_good hw hG le_rfl (lt_min hη (hG0 x hx).1)
      ((min_le_right _ _).trans (hG0 x hx).2.le)
    rw [hconst y hy x hx (hy1.trans_le (min_le_right _ _)), zero_add]
    exact (hsmall y hy).trans (hy1.le.trans (min_le_left _ _))
  intro x hx
  have h1 := hzero x hx
  simp only [hV] at h1
  rw [hUb x hx] at h1
  linarith

/-- `∫₀ˣ F > 0` for `x > 0`. -/
theorem integral_F_pos (E : ValueDist) {x : ℝ} (hx : 0 < x) : 0 < ∫ t in (0 : ℝ)..x, E.F t :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (E.F_continuous.intervalIntegrable _ _)
    (fun _ ht => E.F_pos ht.1) hx

/-- If `∫₀ˣ F / F(x)` is the same for two distributions on `[0, w]`, then the distributions are the
same. -/
theorem F_eq_of_integral_ratio {E₀ E₁ : ValueDist} (h0 : E₀.ω = (w : EReal))
    (h1 : E₁.ω = (w : EReal))
    (h : ∀ x ∈ Set.Ioo 0 w, (∫ t in (0 : ℝ)..x, E₀.F t) * E₁.F x =
      (∫ t in (0 : ℝ)..x, E₁.F t) * E₀.F x) : E₀.F = E₁.F := by
  have hw0 : 0 < w := by have := E₀.ω_pos; rw [h0] at this; exact_mod_cast this
  set g : ℝ → ℝ := fun x => (∫ t in (0 : ℝ)..x, E₀.F t) / ∫ t in (0 : ℝ)..x, E₁.F t with hg
  have hd : ∀ (E : ValueDist) x, HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, E.F t) (E.F x) x :=
    fun E x => intervalIntegral.integral_hasDerivAt_right (E.F_continuous.intervalIntegrable _ _)
      E.F_continuous.stronglyMeasurable.stronglyMeasurableAtFilter E.F_continuous.continuousAt
  have hgd : ∀ x ∈ Set.Ioo 0 w, HasDerivAt g 0 x := fun x hx => by
    refine ((hd E₀ x).div (hd E₁ x) (integral_F_pos E₁ hx.1).ne').congr_deriv ?_
    rw [div_eq_zero_iff]
    exact Or.inl (by linarith [h x hx])
  -- hence `g` is constant
  have hgconst : ∀ x ∈ Set.Ioo 0 w, ∀ y ∈ Set.Ioo 0 w, x ≤ y → g x = g y := by
    intro x hx y hy hxy
    have hsub : ∀ t ∈ Set.Icc x y, t ∈ Set.Ioo 0 w := fun t ht =>
      ⟨hx.1.trans_le ht.1, ht.2.trans_lt hy.2⟩
    have hc : ContinuousOn g (Set.Icc x y) := fun t ht =>
      (hgd t (hsub t ht)).continuousAt.continuousWithinAt
    have hdd : DifferentiableOn ℝ g (interior (Set.Icc x y)) := fun t ht =>
      (hgd t (hsub t (interior_subset ht))).differentiableAt.differentiableWithinAt
    exact le_antisymm
      (monotoneOn_of_deriv_nonneg (convex_Icc x y) hc hdd
        (fun t ht => (hgd t (hsub t (interior_subset ht))).deriv.ge)
        ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy)
      (antitoneOn_of_deriv_nonpos (convex_Icc x y) hc hdd
        (fun t ht => (hgd t (hsub t (interior_subset ht))).deriv.le)
        ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy)
  have hm : w / 2 ∈ Set.Ioo 0 w := ⟨half_pos hw0, half_lt_self hw0⟩
  set k := g (w / 2) with hk
  have hkF : ∀ x ∈ Set.Ioo 0 w, E₀.F x = k * E₁.F x := fun x hx => by
    have h2 : g x = k := by
      rcases le_total x (w / 2) with h3 | h3
      · exact hgconst x hx _ hm h3
      · exact (hgconst _ hm x hx h3).symm
    have h4 := integral_F_pos E₁ hx.1
    have h5 := h x hx
    rw [hg] at h2
    simp only at h2
    rw [div_eq_iff h4.ne'] at h2
    rw [h2] at h5
    have : (∫ t in (0 : ℝ)..x, E₁.F t) * (k * E₁.F x) = (∫ t in (0 : ℝ)..x, E₁.F t) * E₀.F x := by
      linarith
    exact (mul_left_cancel₀ h4.ne' this).symm
  have hk1 : k = 1 := by
    have hl : ∀ E : ValueDist, Tendsto E.F (𝓝[<] w) (𝓝 (E.F w)) := fun E =>
      (E.F_continuous.tendsto w).mono_left nhdsWithin_le_nhds
    have h2 : E₀.F w = k * E₁.F w := tendsto_nhds_unique (hl E₀)
      (((hl E₁).const_mul k).congr' (by
        filter_upwards [Ioo_mem_nhdsLT hw0] with x hx using (hkF x hx).symm))
    rw [E₀.F_eq_one (by rw [h0]), E₁.F_eq_one (by rw [h1]), mul_one] at h2
    exact h2.symm
  funext x
  rcases le_or_gt x 0 with hx | hx
  · rw [E₀.F_eq_zero hx, E₁.F_eq_zero hx]
  rcases lt_or_ge x w with hx2 | hx2
  · rw [hkF x ⟨hx, hx2⟩, hk1, one_mul]
  · rw [E₀.F_eq_one (by rw [h0]; exact_mod_cast hx2), E₁.F_eq_one (by rw [h1]; exact_mod_cast hx2)]

/-- **Efficient bids force equal distributions.** Suppose that for almost every value `x` the bid of
bidder `i` is `β_i(x) = x - ∫₀ˣ F_j / F_j(x)`, that is `E[X_j | X_j < x]`, and that the bids of the
two bidders are ordered in the same way as their values. Then `F_1 = F_2`. -/
theorem efficient_bids_F_eq {D : Fin 2 → ValueDist} (hw : ∀ i, (D i).ω = (w : EReal))
    {β : Fin 2 → ℝ → ℝ} {G : Fin 2 → Set ℝ} (hG : ∀ i, ∀ᵐ x ∂(D i).law, x ∈ G i)
    (hG0 : ∀ i, ∀ x ∈ G i, x ∈ Set.Ioo 0 w)
    (hord : ∀ i j, j ≠ i → ∀ t, 0 < t → ∀ x, t < x → x < w → β j t < β i x)
    (hbid : ∀ i j, j ≠ i → ∀ x ∈ G i,
      (D j).F x * β i x = x * (D j).F x - ∫ t in (0 : ℝ)..x, (D j).F t) :
    (D 0).F = (D 1).F := by
  set A : Fin 2 → ℝ → ℝ := fun j x => x - (∫ t in (0 : ℝ)..x, (D j).F t) / (D j).F x with hA
  have hAc : ∀ j, ∀ x ∈ Set.Ioo 0 w, ContinuousAt (A j) x := fun j x hx =>
    continuousAt_id.sub ((intervalIntegral.continuous_primitive
      (fun a b => (D j).F_continuous.intervalIntegrable a b) 0).continuousAt.div
        (D j).F_continuous.continuousAt ((D j).F_pos hx.1).ne')
  have hβA : ∀ i j, j ≠ i → ∀ x ∈ G i, β i x = A j x := fun i j hij x hx => by
    have h1 := (D j).F_pos (hG0 i x hx).1
    have h2 := hbid i j hij x hx
    simp only [hA]
    field_simp
    linarith
  have hle : ∀ i j, j ≠ i → ∀ x ∈ Set.Ioo 0 w, A i x ≤ A j x := by
    intro i j hij x hx
    by_contra! hn
    obtain ⟨m, hm1, hm2⟩ := exists_between hn
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
      (((hAc i x hx).eventually (lt_mem_nhds hm2)).and
        ((hAc j x hx).eventually (gt_mem_nhds hm1)))
    obtain ⟨t, ht, ht1, ht2⟩ := exists_good (hw j) (hG j) (a := max 0 (x - ε)) (b := x)
      (le_max_left _ _) (max_lt hx.1 (by linarith)) hx.2.le
    obtain ⟨y, hy, hy1, hy2⟩ := exists_good (hw i) (hG i) (a := x) (b := min w (x + ε))
      hx.1.le (lt_min hx.2 (by linarith)) (min_le_left _ _)
    have ht3 := (max_lt_iff.1 ht1).2
    have hy3 := (lt_min_iff.1 hy2).2
    have h1 := (hball (y := t) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)).1
    have h2 := (hball (y := y) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)).2
    have h3 := hord i j hij t (hG0 j t ht).1 y (ht2.trans hy1) (hG0 i y hy).2
    rw [hβA j i hij.symm t ht, hβA i j hij y hy] at h3
    linarith
  refine F_eq_of_integral_ratio (hw 0) (hw 1) fun x hx => ?_
  have h1 := le_antisymm (hle 0 1 (by decide) x hx) (hle 1 0 (by decide) x hx)
  have f0 := (D 0).F_pos hx.1
  have f1 := (D 1).F_pos hx.1
  simp only [hA] at h1
  have h2 : (∫ t in (0 : ℝ)..x, (D 0).F t) / (D 0).F x =
      (∫ t in (0 : ℝ)..x, (D 1).F t) / (D 1).F x := by linarith
  rwa [div_eq_div_iff f0.ne' f1.ne'] at h2

end Krishna.Extensions
