/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import StrzaleckiStochasticRisk.StochasticDominance

/-!
# Constant absolute and constant relative risk aversion

Strzalecki, *Stochastic Choice Theory*, Section 4.1.5 (p. 51): the two parametric families of
Bernoulli utilities, their invariance (CARA under adding wealth, CRRA under scaling), and the claim
that a higher parameter `θ` means more risk aversion, in the sense of Definition 4.9. CRRA utilities
are used for positive payoffs only.

For a mean-preserving spread `p` of `q` the comparison depends only on the sign of `θ`:
`E_p u_θ ≥ E_q u_θ` iff `θ ≤ 0` (`cara_spread_iff`, `crra_spread_iff`).
-/

namespace Strzalecki.StochasticRisk

variable {S : Set ℝ}

/-- The **CARA** utility with parameter `θ` (Strzalecki, p. 51): `-exp(-θ z)/θ` for `θ ≠ 0` and `z`
for `θ = 0`. -/
noncomputable def cara (θ z : ℝ) : ℝ := if θ = 0 then z else -(Real.exp (-θ * z) / θ)

/-- The **CRRA** utility with parameter `θ` (Strzalecki, p. 51): `(z^(1-θ) - 1)/(1 - θ)` for `θ ≠ 1`
and `ln z` for `θ = 1`. -/
noncomputable def crra (θ z : ℝ) : ℝ :=
  if θ = 1 then Real.log z else (z ^ (1 - θ) - 1) / (1 - θ)

theorem hasDerivAt_cara (θ z : ℝ) : HasDerivAt (cara θ) (Real.exp (-θ * z)) z := by
  by_cases h : θ = 0
  · subst h
    have e : cara 0 = fun z => z := funext fun z => ite_eq_left rfl
    rw [e]
    refine (hasDerivAt_id z).congr_deriv ?_
    simp
  · have e : cara θ = fun z => -(Real.exp (-θ * z) / θ) := funext fun z => ite_eq_right h
    rw [e]
    have h1 := (((hasDerivAt_id z).const_mul (-θ)).exp.div_const θ).neg
    refine h1.congr_deriv ?_
    simp only [id]
    field_simp

theorem hasDerivAt_crra (θ : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (crra θ) (z ^ (-θ)) z := by
  by_cases h : θ = 1
  · subst h
    have e : crra 1 = Real.log := funext fun z => ite_eq_left rfl
    rw [e, Real.rpow_neg_one]
    exact Real.hasDerivAt_log hz.ne'
  · have e : crra θ = fun z => (z ^ (1 - θ) - 1) / (1 - θ) := funext fun z => ite_eq_right h
    rw [e]
    have h0 : 1 - θ ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    have h1 := ((Real.hasDerivAt_rpow_const (p := 1 - θ) (Or.inl hz.ne')).sub_const 1).div_const
      (1 - θ)
    refine h1.congr_deriv ?_
    rw [mul_div_cancel_left₀ _ h0]
    congr 1
    ring

theorem strictMono_cara (θ : ℝ) : StrictMono (cara θ) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_cara θ) fun _ => Real.exp_pos _

/-! ### Comparing slopes with derivatives -/

/-- For two increasing functions the ratios of the slopes over two adjacent intervals are ordered in
the same way as the ratios of the derivatives. -/
theorem slope_le_of_deriv_ratio {I : Set ℝ} (hI : I.OrdConnected) {u v u' v' : ℝ → ℝ}
    (hu : ∀ z ∈ I, HasDerivAt u (u' z) z) (hv : ∀ z ∈ I, HasDerivAt v (v' z) z)
    (hpos : ∀ z ∈ I, 0 < v' z) {x m y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (h1 : x < m) (h2 : m < y) :
    0 < v m - v x ∧ 0 < v y - v m ∧ ∃ s ∈ Set.Ioo x m, ∃ t ∈ Set.Ioo m y,
      u m - u x = u' s / v' s * (v m - v x) ∧ u y - u m = u' t / v' t * (v y - v m) := by
  have hsub1 : Set.Icc x m ⊆ I := fun z hz => hI.out hx hy ⟨hz.1, hz.2.trans h2.le⟩
  have hsub2 : Set.Icc m y ⊆ I := fun z hz => hI.out hx hy ⟨h1.le.trans hz.1, hz.2⟩
  have key : ∀ a b : ℝ, a < b → Set.Icc a b ⊆ I → 0 < v b - v a ∧
      ∃ s ∈ Set.Ioo a b, u b - u a = u' s / v' s * (v b - v a) := by
    intro a b hab hsub
    have hs : Set.Ioo a b ⊆ I := Set.Ioo_subset_Icc_self.trans hsub
    obtain ⟨r, hr, e1⟩ := exists_hasDerivAt_eq_slope v v' hab
      (fun z hz => (hv z (hsub hz)).continuousAt.continuousWithinAt) fun z hz => hv z (hs hz)
    have h3 : 0 < v b - v a := by
      have h4 := hpos r (hs hr)
      rw [e1] at h4
      exact (div_pos_iff_of_pos_right (sub_pos.2 hab)).1 h4
    obtain ⟨s, hs', e2⟩ := exists_ratio_hasDerivAt_eq_ratio_slope u u' hab
      (fun z hz => (hu z (hsub hz)).continuousAt.continuousWithinAt) (fun z hz => hu z (hs hz)) v v'
      (fun z hz => (hv z (hsub hz)).continuousAt.continuousWithinAt) fun z hz => hv z (hs hz)
    refine ⟨h3, s, hs', ?_⟩
    have h5 := (hpos s (hs hs')).ne'
    field_simp
    linarith
  obtain ⟨p1, s, hs, e1⟩ := key x m h1 hsub1
  obtain ⟨p2, t, ht, e2⟩ := key m y h2 hsub2
  exact ⟨p1, p2, s, hs, t, ht, e1, e2⟩

/-- **More risk averse by marginal utilities** (used for p. 51): if `u'/v'` is decreasing on an
interval that contains all prizes, then the expected utility preference with `u` is more risk averse
than the one with `v`. -/
theorem moreRiskAverse_of_deriv {I : Set ℝ} (hI : I.OrdConnected) (hS : S ⊆ I) {u v u' v' : ℝ → ℝ}
    (hu : ∀ z ∈ I, HasDerivAt u (u' z) z) (hv : ∀ z ∈ I, HasDerivAt v (v' z) z)
    (hu0 : ∀ z ∈ I, 0 < u' z) (hv0 : ∀ z ∈ I, 0 < v' z)
    (hr : ∀ s ∈ I, ∀ t ∈ I, s < t → u' t / v' t ≤ u' s / v' s) :
    MoreRiskAverse (fun p q : Lottery S => EU (fun z : S => u z) q ≤ EU (fun z : S => u z) p)
      (fun p q : Lottery S => EU (fun z : S => v z) q ≤ EU (fun z : S => v z) p) := by
  have hmono : ∀ f f' : ℝ → ℝ, (∀ z ∈ I, HasDerivAt f (f' z) z) → (∀ z ∈ I, 0 < f' z) →
      ∀ x y : S, (x : ℝ) < y → f x < f y := by
    intro f f' hf hf' x y hxy
    have hsub : Set.Icc (x : ℝ) y ⊆ I := hI.out (hS x.2) (hS y.2)
    obtain ⟨r, hr, e⟩ := exists_hasDerivAt_eq_slope f f' hxy
      (fun z hz => (hf z (hsub hz)).continuousAt.continuousWithinAt)
      fun z hz => hf z (hsub (Set.Ioo_subset_Icc_self hz))
    have h4 := hf' r (hsub (Set.Ioo_subset_Icc_self hr))
    rw [e] at h4
    exact sub_pos.1 ((div_pos_iff_of_pos_right (sub_pos.2 hxy)).1 h4)
  have hinj : ∀ x y : S, v x < v y → (x : ℝ) < y := by
    intro x y h
    by_contra h1
    rcases (not_lt.1 h1).lt_or_eq with h2 | h2
    · exact absurd (hmono v v' hv hv0 y x h2) (not_lt.2 h.le)
    · rw [h2] at h
      exact h.false
  have hch : ∀ z : S, Classical.choose (⟨z, rfl⟩ : v z ∈ Set.range fun z : S => v z) = z := by
    intro z
    have h := Classical.choose_spec (⟨z, rfl⟩ : v z ∈ Set.range fun z : S => v z)
    dsimp only at h
    by_contra hne
    rcases lt_or_gt_of_ne fun h' => hne (Subtype.ext h') with h1 | h1
    · exact (hmono v v' hv hv0 _ _ h1).ne h
    · exact (hmono v v' hv hv0 _ _ h1).ne' h
  refine (proposition_4_10 (u₁ := fun z : S => u z) (u₂ := fun z : S => v z) (fun _ _ => Iff.rfl)
    fun _ _ => Iff.rfl).2 ⟨fun t => u (Classical.choose t.2 : S), ?_, ?_, fun z => ?_⟩
  · rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ hxy
    dsimp only
    rw [hch, hch]
    exact hmono u u' hu hu0 x y (hinj x y hxy)
  · refine concaveOnPrizes_of_slope ?_
    rintro ⟨_, x, rfl⟩ ⟨_, m, rfl⟩ ⟨_, y, rfl⟩ h1 h2
    dsimp only at h1 h2 ⊢
    rw [hch, hch, hch]
    have h3 := hinj x m h1
    have h4 := hinj m y h2
    obtain ⟨p1, p2, s, hs, t, ht, e1, e2⟩ :=
      slope_le_of_deriv_ratio hI hu hv hv0 (hS x.2) (hS y.2) h3 h4
    have h5 := hr s (hI.out (hS x.2) (hS y.2) ⟨hs.1.le, hs.2.le.trans h4.le⟩) t
      (hI.out (hS x.2) (hS y.2) ⟨h3.le.trans ht.1.le, ht.2.le⟩) (hs.2.trans ht.1)
    rw [e1, e2]
    have h6 := mul_le_mul_of_nonneg_right h5 (mul_pos p1 p2).le
    linarith
  · dsimp only
    rw [hch]

/-- Strict concavity by strictly decreasing derivative. -/
theorem strictConcaveOnPrizes_of_deriv {I : Set ℝ} (hI : I.OrdConnected) (hS : S ⊆ I)
    {u u' : ℝ → ℝ} (hu : ∀ z ∈ I, HasDerivAt u (u' z) z)
    (hr : ∀ s ∈ I, ∀ t ∈ I, s < t → u' t < u' s) :
    StrictConcaveOnPrizes fun z : S => u z := by
  intro x m y h1 h2
  obtain ⟨p1, p2, s, hs, t, ht, e1, e2⟩ := slope_le_of_deriv_ratio hI (v := fun z => z)
    (v' := fun _ => 1) hu (fun z _ => hasDerivAt_id z) (fun _ _ => one_pos) (hS x.2) (hS y.2) h1 h2
  have h5 := hr s (hI.out (hS x.2) (hS y.2) ⟨hs.1.le, hs.2.le.trans h2.le⟩) t
    (hI.out (hS x.2) (hS y.2) ⟨h1.le.trans ht.1.le, ht.2.le⟩) (hs.2.trans ht.1)
  dsimp only at p1 p2 e1 e2 ⊢
  rw [e1, e2, div_one, div_one]
  have h6 := mul_lt_mul_of_pos_right h5 (mul_pos p1 p2)
  linarith

/-! ### Higher `θ` means more risk aversion -/

/-- **A higher CARA parameter means more risk aversion** (Strzalecki, p. 51), for any set of
monetary prizes. -/
theorem claim_4_1_cara_more_risk_averse {θ θ' : ℝ} (h : θ ≤ θ') :
    MoreRiskAverse
      (fun p q : Lottery S => EU (fun z : S => cara θ' z) q ≤ EU (fun z : S => cara θ' z) p)
      (fun p q : Lottery S => EU (fun z : S => cara θ z) q ≤ EU (fun z : S => cara θ z) p) := by
  refine moreRiskAverse_of_deriv Set.ordConnected_univ (Set.subset_univ S)
    (fun z _ => hasDerivAt_cara θ' z) (fun z _ => hasDerivAt_cara θ z) (fun _ _ => Real.exp_pos _)
    (fun _ _ => Real.exp_pos _) fun s _ t _ hst => ?_
  rw [← Real.exp_sub, ← Real.exp_sub]
  refine Real.exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_left hst.le (sub_nonneg.2 h)
  linarith

/-- **A higher CRRA parameter means more risk aversion** (Strzalecki, p. 51), for any set of
positive prizes. -/
theorem claim_4_1_crra_more_risk_averse (hS : S ⊆ Set.Ioi 0) {θ θ' : ℝ} (h : θ ≤ θ') :
    MoreRiskAverse
      (fun p q : Lottery S => EU (fun z : S => crra θ' z) q ≤ EU (fun z : S => crra θ' z) p)
      (fun p q : Lottery S => EU (fun z : S => crra θ z) q ≤ EU (fun z : S => crra θ z) p) := by
  refine moreRiskAverse_of_deriv Set.ordConnected_Ioi hS (fun z hz => hasDerivAt_crra θ' hz)
    (fun z hz => hasDerivAt_crra θ hz) (fun z hz => Real.rpow_pos_of_pos hz _)
    (fun z hz => Real.rpow_pos_of_pos hz _) fun s hs t ht hst => ?_
  have hs' : 0 < s := hs
  have ht' : 0 < t := ht
  rw [← Real.rpow_sub ht', ← Real.rpow_sub hs']
  exact Real.rpow_le_rpow_of_nonpos hs' hst.le (by linarith)

theorem strictMonoOn_crra (hS : S ⊆ Set.Ioi 0) (θ : ℝ) : StrictMono fun z : S => crra θ z := by
  intro x y hxy
  have hxy' : (x : ℝ) < y := hxy
  have hsub : Set.Icc (x : ℝ) y ⊆ Set.Ioi 0 := fun z hz => lt_of_lt_of_le (hS x.2) hz.1
  obtain ⟨r, hr, e⟩ := exists_hasDerivAt_eq_slope (crra θ) (fun z => z ^ (-θ)) hxy'
    (fun z hz => (hasDerivAt_crra θ (hsub hz)).continuousAt.continuousWithinAt)
    fun z hz => hasDerivAt_crra θ (hsub (Set.Ioo_subset_Icc_self hz))
  have h4 : 0 < r ^ (-θ) := Real.rpow_pos_of_pos (hsub (Set.Ioo_subset_Icc_self hr)) _
  rw [e] at h4
  exact sub_pos.1 ((div_pos_iff_of_pos_right (sub_pos.2 hxy')).1 h4)

/-! ### Invariance -/

theorem EU_map {Z W : Type*} (u : W → ℝ) (f : Z → W) (p : Lottery Z) :
    EU u (p.map f) = EU (fun z => u (f z)) p := by
  change (p.weights.mapDomain f).sum (fun x a => a * u x) = _
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; ring)]
  rfl

/-- **CARA is shift-invariant** (Strzalecki, p. 51): adding the same wealth `w` to all prizes does
not change the ranking of lotteries. -/
theorem claim_4_1_cara_shift (θ w : ℝ) (p q : Lottery ℝ) :
    EU (cara θ) (q.map fun z => z + w) ≤ EU (cara θ) (p.map fun z => z + w) ↔
      EU (cara θ) q ≤ EU (cara θ) p := by
  have h : ∃ c d : ℝ, 0 < c ∧ ∀ z, cara θ (z + w) = c * cara θ z + d := by
    by_cases h : θ = 0
    · exact ⟨1, w, one_pos, fun z => by simp [cara, h]⟩
    · refine ⟨Real.exp (-θ * w), 0, Real.exp_pos _, fun z => ?_⟩
      simp only [cara, h, ↓reduceIte]
      rw [mul_add, Real.exp_add]
      ring
  obtain ⟨c, d, hc, h⟩ := h
  rw [EU_map, EU_map]
  simp only [h]
  rw [EU_affine, EU_affine, add_le_add_iff_right]
  exact mul_le_mul_iff_right₀ hc

/-- **CRRA is scale-invariant** (Strzalecki, p. 51): multiplying all prizes by the same positive
number `k` does not change the ranking of lotteries over positive prizes. -/
theorem claim_4_1_crra_scale (θ : ℝ) {k : ℝ} (hk : 0 < k) (p q : Lottery (Set.Ioi (0 : ℝ))) :
    EU (fun z : Set.Ioi (0 : ℝ) => crra θ z)
        (q.map fun z : Set.Ioi (0 : ℝ) => (⟨k * z, mul_pos hk z.2⟩ : Set.Ioi (0 : ℝ))) ≤
      EU (fun z : Set.Ioi (0 : ℝ) => crra θ z)
        (p.map fun z : Set.Ioi (0 : ℝ) => (⟨k * z, mul_pos hk z.2⟩ : Set.Ioi (0 : ℝ))) ↔
      EU (fun z : Set.Ioi (0 : ℝ) => crra θ z) q ≤ EU (fun z : Set.Ioi (0 : ℝ) => crra θ z) p := by
  have h : ∀ z : Set.Ioi (0 : ℝ), crra θ (k * z) = k ^ (1 - θ) * crra θ z + crra θ k := by
    intro z
    have hz : (0 : ℝ) < z := z.2
    by_cases h : θ = 1
    · simp only [crra, h, ↓reduceIte, sub_self, Real.rpow_zero, one_mul]
      rw [Real.log_mul hk.ne' hz.ne', add_comm]
    · have h0 : 1 - θ ≠ 0 := sub_ne_zero.2 (Ne.symm h)
      simp only [crra, h, ↓reduceIte]
      rw [Real.mul_rpow hk.le hz.le]
      field_simp
      ring
  rw [EU_map, EU_map]
  simp only [h]
  rw [EU_affine, EU_affine, add_le_add_iff_right]
  exact mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hk _)

/-! ### Mean-preserving spreads -/

/-- The comparison of a lottery with a mean-preserving spread, for a utility `f` that is strictly
concave, affine or strictly convex. -/
theorem spread_iff_of_shape {f : S → ℝ} {θ : ℝ} (h1 : 0 < θ → StrictConcaveOnPrizes f)
    (h2 : θ < 0 → StrictConcaveOnPrizes fun z => (-1) * f z + 0)
    (h0 : θ = 0 → ∃ d : ℝ, ∀ z : S, f z = 1 * (z : ℝ) + d) {p q : Lottery S}
    (h : ConcaveOrder q p) (hpq : p ≠ q) : EU f q ≤ EU f p ↔ θ ≤ 0 := by
  constructor
  · intro h3
    by_contra h4
    exact absurd h3 (not_le.2 (h.EU_lt hpq.symm (h1 (not_le.1 h4))))
  · intro h3
    rcases h3.lt_or_eq with h4 | h4
    · have h5 := h.EU_lt hpq.symm (h2 h4)
      rw [EU_affine, EU_affine] at h5
      linarith
    · obtain ⟨d, hd⟩ := h0 h4
      have h5 : ∀ r : Lottery S, EU f r = 1 * mean r + d := fun r => by
        rw [mean, ← EU_affine]
        exact EU_congr fun z _ => hd z
      rw [h5, h5, claim_4_1_concave_order_mean h]

/-- For a mean-preserving spread `p` of `q`, an agent with CARA utility weakly prefers `p` iff
`θ ≤ 0`. -/
theorem cara_spread_iff {p q : Lottery S} (h : ConcaveOrder q p) (hpq : p ≠ q) (θ : ℝ) :
    EU (fun z : S => cara θ z) q ≤ EU (fun z : S => cara θ z) p ↔ θ ≤ 0 := by
  refine spread_iff_of_shape (fun hθ => ?_) (fun hθ => ?_) (fun hθ => ⟨0, fun z => ?_⟩) h hpq
  · refine strictConcaveOnPrizes_of_deriv Set.ordConnected_univ (Set.subset_univ S)
      (fun z _ => hasDerivAt_cara θ z) fun s _ t _ hst => Real.exp_lt_exp.2 ?_
    have := mul_lt_mul_of_pos_left hst hθ
    linarith
  · refine strictConcaveOnPrizes_of_deriv Set.ordConnected_univ (Set.subset_univ S)
      (u := fun z => (-1) * cara θ z + 0)
      (fun z _ => ((hasDerivAt_cara θ z).const_mul (-1)).add_const 0) fun s _ t _ hst => ?_
    have h1 : Real.exp (-θ * s) < Real.exp (-θ * t) :=
      Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left hst (neg_pos.2 hθ))
    linarith
  · simp [cara, hθ]

/-- For a mean-preserving spread `p` of `q` with positive prizes, an agent with CRRA utility weakly
prefers `p` iff `θ ≤ 0`. -/
theorem crra_spread_iff (hS : S ⊆ Set.Ioi 0) {p q : Lottery S} (h : ConcaveOrder q p)
    (hpq : p ≠ q) (θ : ℝ) :
    EU (fun z : S => crra θ z) q ≤ EU (fun z : S => crra θ z) p ↔ θ ≤ 0 := by
  refine spread_iff_of_shape (fun hθ => ?_) (fun hθ => ?_) (fun hθ => ⟨-1, fun z => ?_⟩) h hpq
  · exact strictConcaveOnPrizes_of_deriv Set.ordConnected_Ioi hS
      (fun z hz => hasDerivAt_crra θ hz) fun s hs t _ hst =>
        Real.rpow_lt_rpow_of_neg hs hst (neg_neg_of_pos hθ)
  · refine strictConcaveOnPrizes_of_deriv Set.ordConnected_Ioi hS
      (u := fun z => (-1) * crra θ z + 0)
      (fun z hz => ((hasDerivAt_crra θ hz).const_mul (-1)).add_const 0) fun s hs t _ hst => ?_
    have hs' : 0 < s := hs
    have h1 : s ^ (-θ) < t ^ (-θ) := Real.rpow_lt_rpow hs'.le hst (neg_pos.2 hθ)
    linarith
  · simp only [crra, hθ, zero_ne_one, ↓reduceIte, sub_zero, Real.rpow_one, div_one, one_mul]
    ring

/-- The CARA utility is a measurable function of the parameter. -/
theorem measurable_cara (z : ℝ) : Measurable fun θ => cara θ z := by
  unfold cara
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

/-- The CRRA utility is a measurable function of the parameter. -/
theorem measurable_crra (z : ℝ) : Measurable fun θ => crra θ z := by
  unfold crra
  exact Measurable.ite (measurableSet_singleton 1) measurable_const (by fun_prop)

end Strzalecki.StochasticRisk
