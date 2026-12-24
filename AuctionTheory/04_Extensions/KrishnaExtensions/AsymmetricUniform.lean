/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaExtensions.AsymmetricVerification
import KrishnaFoundations.DistributionExamples

/-!
# Asymmetric uniform distributions

Krishna, *Auction Theory*, §4.3.1 (pp. 49-51). The value of bidder `i` is uniformly distributed on
`[0, ω_i]`. No order of `ω_1` and `ω_2` is assumed.

* `equation_4_20` to `equation_4_25`: the steps of the book, as necessary conditions for the inverse
  bidding strategies `φ_1, φ_2` of an arbitrary measurable equilibrium.
* `equation_4_27_equilibrium`: the strategies (4.27) are an equilibrium against all deviations.
* `equation_4_27_unique` (footnote 2, p. 50): every equilibrium in measurable strategies agrees with
  (4.27) at all positive values. At the value `0` a bidder can also stay out.

Formula (4.27) is `0/0` if `ω_1 = ω_2`, and at `x = 0`. We use `x / (1 + √(1 - k_i x²))`
(`uniformBid`), which is the same for `k_i ≠ 0` and `x ≠ 0` (`equation_4_27`) and equals `x / 2` in
the symmetric case (`uniformBid_symmetric`).
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

/-- The constant `k_i = 1/ω_i² - 1/ω_j²` of (4.26). -/
noncomputable def uniformK (w : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  1 / w i ^ 2 - 1 / w (rival i) ^ 2

/-- The highest bid `ω₁ω₂ / (ω₁ + ω₂)` of (4.22). -/
noncomputable def uniformTop (w : Fin 2 → ℝ) : ℝ := w 0 * w 1 / (w 0 + w 1)

/-- The inverse bidding strategy `2b / (1 + k_i b²)` of (4.25). -/
noncomputable def uniformInverse (w : Fin 2 → ℝ) (i : Fin 2) (b : ℝ) : ℝ :=
  2 * b / (1 + uniformK w i * b ^ 2)

/-- The bidding strategy (4.27), written as `x / (1 + √(1 - k_i x²))`. -/
noncomputable def uniformBid (w : Fin 2 → ℝ) (i : Fin 2) (x : ℝ) : ℝ :=
  x / (1 + √(1 - uniformK w i * x ^ 2))

/-- The two uniform distributions. -/
noncomputable def uniformPair (w : Fin 2 → ℝ) (hw : ∀ i, 0 < w i) (i : Fin 2) : ValueDist :=
  ValueDist.uniformDist (w i) (hw i)

variable {w : Fin 2 → ℝ}

theorem uniformPair_ω (hw : ∀ i, 0 < w i) (i : Fin 2) :
    (uniformPair w hw i).ω = (w i : EReal) := rfl

theorem uniformK_rival (w : Fin 2 → ℝ) (i : Fin 2) : uniformK w (rival i) = -uniformK w i := by
  unfold uniformK; rw [rival_rival]; ring

theorem uniformTop_eq (w : Fin 2 → ℝ) (i : Fin 2) :
    uniformTop w = w i * w (rival i) / (w i + w (rival i)) := by
  rcases eq_or_eq_rival 0 i with h | h
  · rw [h]; rfl
  · rw [h, rival_rival, rival_zero, uniformTop, mul_comm, add_comm]

theorem uniformTop_pos (hw : ∀ i, 0 < w i) : 0 < uniformTop w :=
  div_pos (mul_pos (hw 0) (hw 1)) (add_pos (hw 0) (hw 1))

theorem uniformTop_lt (hw : ∀ i, 0 < w i) (i : Fin 2) : uniformTop w < w i := by
  have h1 := hw i
  have h2 := hw (rival i)
  rw [uniformTop_eq w i, div_lt_iff₀ (add_pos h1 h2)]
  nlinarith

/-- `k_i b² < 1` for the bids `b` in `[0, b̄]`. -/
theorem uniformK_mul_lt (hw : ∀ i, 0 < w i) (i : Fin 2) {b : ℝ}
    (hb : b ∈ Set.Icc 0 (uniformTop w)) : uniformK w i * b ^ 2 < 1 := by
  have h1 := hw i
  have h2 := hw (rival i)
  have h3 := hb.2.trans_lt (uniformTop_lt hw i)
  have h4 : uniformK w i ≤ 1 / w i ^ 2 := by
    unfold uniformK; linarith [one_div_pos.2 (pow_pos h2 2)]
  calc uniformK w i * b ^ 2 ≤ 1 / w i ^ 2 * b ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg b)
    _ < 1 := by
      rw [one_div, inv_mul_lt_iff₀ (pow_pos h1 2), mul_one]
      exact pow_lt_pow_left₀ h3 hb.1 (by norm_num)

theorem uniformK_add_pos (hw : ∀ i, 0 < w i) (i : Fin 2) {b : ℝ}
    (hb : b ∈ Set.Icc 0 (uniformTop w)) : 0 < 1 + uniformK w i * b ^ 2 := by
  have := uniformK_mul_lt hw (rival i) hb
  rw [uniformK_rival] at this
  linarith

/-- `k_i = 2/(b̄ ω_i) - 1/b̄²`. -/
theorem uniformK_eq (hw : ∀ i, 0 < w i) (i : Fin 2) :
    uniformK w i = 2 / (uniformTop w * w i) - 1 / uniformTop w ^ 2 := by
  have h1 := hw i
  have h2 := hw (rival i)
  rw [uniformTop_eq w i, uniformK]
  field_simp
  ring

/-- **Equation (4.25) at the highest bid**: `φ_i(b̄) = ω_i`. -/
theorem uniformInverse_top (hw : ∀ i, 0 < w i) (i : Fin 2) :
    uniformInverse w i (uniformTop w) = w i := by
  have h1 := hw i
  have h2 := uniformTop_pos hw
  have h3 : 1 + uniformK w i * uniformTop w ^ 2 = 2 * uniformTop w / w i := by
    rw [uniformK_eq hw i]; field_simp; ring
  rw [uniformInverse, h3]
  field_simp

theorem uniformInverse_zero (w : Fin 2 → ℝ) (i : Fin 2) : uniformInverse w i 0 = 0 := by
  simp [uniformInverse]

theorem uniformInverse_continuousOn (hw : ∀ i, 0 < w i) (i : Fin 2) :
    ContinuousOn (uniformInverse w i) (Set.Icc 0 (uniformTop w)) := by
  unfold uniformInverse
  exact (continuousOn_const.mul continuousOn_id).div
    (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.pow 2)))
    fun b hb => (uniformK_add_pos hw i hb).ne'

theorem uniformInverse_bounds (hw : ∀ i, 0 < w i) (i : Fin 2) {b : ℝ}
    (hb : b ∈ Set.Ioo 0 (uniformTop w)) :
    b < uniformInverse w i b ∧ uniformInverse w i b < w i := by
  have hbI : b ∈ Set.Icc 0 (uniformTop w) := ⟨hb.1.le, hb.2.le⟩
  have h1 := uniformK_mul_lt hw i hbI
  have h2 := uniformK_add_pos hw i hbI
  have hB := uniformTop_pos hw
  have hwi := hw i
  unfold uniformInverse
  constructor
  · rw [lt_div_iff₀ h2]; nlinarith [hb.1]
  · rw [div_lt_iff₀ h2]
    set B := uniformTop w
    have h3 : uniformK w i * (b * B) < 1 := by
      rcases le_or_gt (uniformK w i) 0 with h | h
      · nlinarith [mul_pos hb.1 hB]
      · have h4 := uniformK_mul_lt hw i (b := B) ⟨hB.le, le_rfl⟩
        have h5 : uniformK w i * (b * B) ≤ uniformK w i * B ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith [hb.2.le]) h.le
        linarith
    have h6 : w i * (1 + uniformK w i * b ^ 2) - 2 * b =
        (B - b) * (w i / B) * (1 - uniformK w i * (b * B)) := by
      have h7 := uniformK_eq hw i
      change uniformK w i = 2 / (B * w i) - 1 / B ^ 2 at h7
      rw [h7]
      field_simp
      ring
    have h8 := mul_pos (mul_pos (sub_pos.2 hb.2) (div_pos hwi hB)) (sub_pos.2 h3)
    linarith

theorem uniformBid_inverse (hw : ∀ i, 0 < w i) (i : Fin 2) {b : ℝ}
    (hb : b ∈ Set.Icc 0 (uniformTop w)) : uniformBid w i (uniformInverse w i b) = b := by
  have h1 := uniformK_mul_lt hw i hb
  have h2 := uniformK_add_pos hw i hb
  have h3 : 1 - uniformK w i * uniformInverse w i b ^ 2 =
      ((1 - uniformK w i * b ^ 2) / (1 + uniformK w i * b ^ 2)) ^ 2 := by
    unfold uniformInverse; field_simp; ring
  rw [uniformBid, h3, Real.sqrt_sq (div_nonneg (by linarith) h2.le)]
  have h4 : 1 + (1 - uniformK w i * b ^ 2) / (1 + uniformK w i * b ^ 2) =
      2 / (1 + uniformK w i * b ^ 2) := by field_simp; ring
  rw [h4, uniformInverse, div_div_div_cancel_right₀ h2.ne', mul_div_cancel_left₀ b two_ne_zero]

theorem uniformInverse_hasDerivAt (hw : ∀ i, 0 < w i) (i : Fin 2) {b : ℝ}
    (hb : b ∈ Set.Ioo 0 (uniformTop w)) :
    HasDerivAt (uniformInverse w i)
      (2 * (1 - uniformK w i * b ^ 2) / (1 + uniformK w i * b ^ 2) ^ 2) b := by
  have h2 := uniformK_add_pos hw i ⟨hb.1.le, hb.2.le⟩
  have h3 : HasDerivAt (fun b : ℝ => 2 * b) 2 b := by simpa using (hasDerivAt_id b).const_mul 2
  have h4 : HasDerivAt (fun b : ℝ => 1 + uniformK w i * b ^ 2) (uniformK w i * (2 * b)) b := by
    simpa using ((hasDerivAt_pow 2 b).const_mul (uniformK w i)).const_add 1
  refine (h3.div h4 h2.ne').congr_deriv ?_
  congr 1
  ring

/-- For uniform distributions `F_j(φ) / f_j(φ) = φ`. -/
theorem uniformPair_ratio (hw : ∀ i, 0 < w i) (j : Fin 2) {x : ℝ} (hx : x ∈ Set.Ioo 0 (w j)) :
    (uniformPair w hw j).F x / (uniformPair w hw j).f x = x := by
  have h1 := hw j
  rw [uniformPair, ValueDist.uniformDist_F _ ⟨hx.1.le, hx.2.le⟩, ValueDist.uniformDist_f _ hx]
  field_simp

/-- **Equation (4.27) is an equilibrium** (Krishna, p. 50), for all `ω_1, ω_2 > 0`: the strategies
are strictly increasing, and no bid gives a bidder more at any value. -/
theorem equation_4_27_equilibrium (hw : ∀ i, 0 < w i) :
    (∀ i, StrictMonoOn (uniformBid w i) (Set.Icc 0 (w i))) ∧
      IsFirstPriceEq (uniformPair w hw) (uniformBid w) := by
  refine equation_4_18_sufficient (uniformPair_ω hw) (uniformTop_pos hw)
    (uniformInverse_continuousOn hw) (uniformInverse_zero w) (uniformInverse_top hw)
    (fun i b hb => uniformInverse_bounds hw i hb) (fun i j hij b hb => ?_)
    fun i b hb => uniformBid_inverse hw i hb
  have hbI : b ∈ Set.Icc 0 (uniformTop w) := ⟨hb.1.le, hb.2.le⟩
  obtain ⟨h1, h2⟩ := uniformInverse_bounds hw j hb
  rw [uniformPair_ratio hw j ⟨hb.1.trans h1, h2⟩]
  refine (uniformInverse_hasDerivAt hw j hb).congr_deriv ?_
  have hi : i = rival j := (eq_or_eq_rival j i).resolve_left (Ne.symm hij)
  have h3 := uniformK_add_pos hw j hbI
  have h4 := uniformK_mul_lt hw j hbI
  have h5 : uniformInverse w i b - b =
      b * (1 + uniformK w j * b ^ 2) / (1 - uniformK w j * b ^ 2) := by
    have h6 : (1 : ℝ) + -uniformK w j * b ^ 2 ≠ 0 := by
      have : (1 : ℝ) + -uniformK w j * b ^ 2 = 1 - uniformK w j * b ^ 2 := by ring
      rw [this]; exact (sub_pos.2 h4).ne'
    have h7 := (sub_pos.2 h4).ne'
    rw [hi, uniformInverse, uniformK_rival, div_sub' h6, div_eq_div_iff h6 h7]
    ring
  rw [h5, uniformInverse]
  have h7 := (sub_pos.2 h4).ne'
  have h8 := hb.1.ne'
  field_simp

/-- The strategies (4.27) are nonnegative and the highest bid is `b̄`. -/
theorem uniformBid_top (hw : ∀ i, 0 < w i) (i : Fin 2) :
    uniformBid w i (w i) = uniformTop w := by
  have h := uniformBid_inverse hw i (b := uniformTop w) ⟨(uniformTop_pos hw).le, le_rfl⟩
  rwa [uniformInverse_top hw] at h

theorem uniformBid_nonneg (w : Fin 2 → ℝ) (i : Fin 2) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ uniformBid w i x :=
  div_nonneg hx (add_nonneg zero_le_one (Real.sqrt_nonneg _))

/-- **Equation (4.27)** (Krishna, p. 50) as printed, for `ω_1 ≠ ω_2`. -/
theorem equation_4_27 (hw : ∀ i, 0 < w i) (hne : w 0 ≠ w 1) (i : Fin 2) {x : ℝ}
    (hx : x ∈ Set.Ioc 0 (w i)) :
    uniformBid w i x = 1 / (uniformK w i * x) * (1 - √(1 - uniformK w i * x ^ 2)) := by
  have hne' : w i ≠ w (rival i) := by
    rcases eq_or_eq_rival 0 i with h | h
    · rw [h, rival_zero]; exact hne
    · rw [h, rival_rival, rival_zero]; exact hne.symm
  have h1 := hw i
  have h2 := hw (rival i)
  have hk : uniformK w i ≠ 0 := by
    intro h
    rw [uniformK, sub_eq_zero, one_div, one_div, inv_inj,
      pow_left_inj₀ h1.le h2.le (by norm_num)] at h
    exact hne' h
  have hkx : uniformK w i * x ^ 2 ≤ 1 := by
    have h4 : uniformK w i ≤ 1 / w i ^ 2 := by
      unfold uniformK; linarith [one_div_pos.2 (pow_pos h2 2)]
    refine (mul_le_mul_of_nonneg_right h4 (sq_nonneg x)).trans ?_
    rw [one_div, inv_mul_le_iff₀ (pow_pos h1 2), mul_one]
    exact pow_le_pow_left₀ hx.1.le hx.2 2
  set r := √(1 - uniformK w i * x ^ 2) with hr
  have hr2 : r ^ 2 = 1 - uniformK w i * x ^ 2 := Real.sq_sqrt (by linarith)
  have hr0 : (1 : ℝ) + r ≠ 0 := by have := Real.sqrt_nonneg (1 - uniformK w i * x ^ 2); positivity
  have hx0 := hx.1.ne'
  rw [uniformBid, ← hr]
  field_simp
  linear_combination hr2

/-- In the symmetric case the equilibrium strategy is `x / 2`; formula (4.27) is then `0/0`. -/
theorem uniformBid_symmetric (h : w 0 = w 1) (i : Fin 2) (x : ℝ) : uniformBid w i x = x / 2 := by
  have h1 : w i = w (rival i) := by
    rcases eq_or_eq_rival 0 i with h2 | h2
    · rw [h2, rival_zero]; exact h
    · rw [h2, rival_rival, rival_zero]; exact h.symm
  have h2 : uniformK w i = 0 := by rw [uniformK, ← h1, sub_self]
  rw [uniformBid, h2]
  norm_num

/-! ### The necessary conditions -/

variable {β φ : Fin 2 → ℝ → ℝ}

/-- **Equation (4.20)** (Krishna, p. 49), for every equilibrium in measurable strategies. -/
theorem equation_4_20 (hw : ∀ i, 0 < w i)
    (hβ : ∀ i, AEMeasurable (β i) (uniformPair w hw i).law)
    (h : IsFirstPriceEq (uniformPair w hw) β)
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x) (i : Fin 2) {b : ℝ}
    (hb : b ∈ Set.Ioo 0 (β i (w i))) :
    HasDerivAt (φ i) (φ i b / (φ (rival i) b - b)) b := by
  have hD := uniformPair_ω hw
  have htop := equation_4_16 hD hβ h (rival i) i
  have h1 := equation_4_18 hD hβ h hφ (i := rival i) (j := i) (rival_ne i).symm
    (b := b) (by rw [htop]; exact hb)
  have h2 := firstPriceEq_inverse_mem hD hβ h hφ i ⟨hb.1, hb.2.le⟩
  have h3 : φ i b < w i := by
    have := firstPriceEq_inverse_strictMonoOn hD hβ h hφ i ⟨hb.1, hb.2.le⟩
      ⟨hb.1.trans hb.2, le_rfl⟩ hb.2
    rwa [firstPriceEq_inverse_top hD hφ i] at this
  rw [uniformPair_ratio hw i ⟨h2.1.1, h3⟩] at h1
  simpa [div_eq_mul_inv] using h1

/-- **p. 49** (Krishna): adding the two equations (4.20), the derivative of
`(φ_1(b) - b)(φ_2(b) - b)` is `2b`. -/
theorem equation_4_20_sum (hw : ∀ i, 0 < w i)
    (hβ : ∀ i, AEMeasurable (β i) (uniformPair w hw i).law)
    (h : IsFirstPriceEq (uniformPair w hw) β)
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x) {b : ℝ}
    (hb : b ∈ Set.Ioo 0 (β 0 (w 0))) :
    HasDerivAt (fun b => (φ 0 b - b) * (φ 1 b - b)) (2 * b) b := by
  have hD := uniformPair_ω hw
  have htop := equation_4_16 hD hβ h 1 0
  have hb' : b ∈ Set.Ioo 0 (β 1 (w 1)) := by rw [htop]; exact hb
  have h0 := equation_4_20 hw hβ h hφ 0 hb
  have h1 := equation_4_20 hw hβ h hφ 1 hb'
  rw [rival_zero] at h0
  rw [rival_one] at h1
  have g0 := sub_pos.2 (firstPriceEq_lt_inverse hD hβ h hφ 0 ⟨hb.1, hb.2.le⟩)
  have g1 := sub_pos.2 (firstPriceEq_lt_inverse hD hβ h hφ 1 ⟨hb'.1, hb'.2.le⟩)
  refine ((h0.sub (hasDerivAt_id b)).mul (h1.sub (hasDerivAt_id b))).congr_deriv ?_
  simp only [Pi.sub_apply, id_eq]
  field_simp
  ring

/-- **Equation (4.21)** (Krishna, p. 49): `(φ_1(b) - b)(φ_2(b) - b) = b²`, at all bids up to and
including the highest one. -/
theorem equation_4_21 (hw : ∀ i, 0 < w i)
    (hβ : ∀ i, AEMeasurable (β i) (uniformPair w hw i).law)
    (h : IsFirstPriceEq (uniformPair w hw) β)
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x) :
    ∀ b ∈ Set.Ioc 0 (β 0 (w 0)), (φ 0 b - b) * (φ 1 b - b) = b ^ 2 := by
  have hD := uniformPair_ω hw
  have htop := equation_4_16 hD hβ h 1 0
  set B := β 0 (w 0) with hB
  set g : ℝ → ℝ := fun b => (φ 0 b - b) * (φ 1 b - b) - b ^ 2 with hg
  have hc0 := firstPriceEq_inverse_continuousOn hD hβ h hφ 0
  have hc1 := firstPriceEq_inverse_continuousOn hD hβ h hφ 1
  rw [htop] at hc1
  have hgc : ContinuousOn g (Set.Ioc 0 B) :=
    ((hc0.sub continuousOn_id).mul (hc1.sub continuousOn_id)).sub (continuousOn_id.pow 2)
  have hgd : ∀ b ∈ Set.Ioo 0 B, HasDerivAt g 0 b := fun b hb => by
    have h2 : HasDerivAt (fun b : ℝ => b ^ 2) (2 * b) b := by simpa using hasDerivAt_pow 2 b
    exact ((equation_4_20_sum hw hβ h hφ hb).sub h2).congr_deriv (sub_self _)
  have hconst : ∀ a ∈ Set.Ioc 0 B, ∀ b ∈ Set.Ioc 0 B, a ≤ b → g a = g b := by
    intro a ha b hb hab
    have hsub : ∀ t ∈ interior (Set.Icc a b), t ∈ Set.Ioo 0 B := fun t ht => by
      rw [interior_Icc] at ht
      exact ⟨ha.1.trans ht.1, ht.2.trans_le hb.2⟩
    have hc : ContinuousOn g (Set.Icc a b) :=
      hgc.mono fun t ht => ⟨ha.1.trans_le ht.1, ht.2.trans hb.2⟩
    have hdd : DifferentiableOn ℝ g (interior (Set.Icc a b)) := fun t ht =>
      (hgd t (hsub t ht)).differentiableAt.differentiableWithinAt
    exact le_antisymm
      (monotoneOn_of_deriv_nonneg (convex_Icc a b) hc hdd
        (fun t ht => (hgd t (hsub t ht)).deriv.ge) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
      (antitoneOn_of_deriv_nonpos (convex_Icc a b) hc hdd
        (fun t ht => (hgd t (hsub t ht)).deriv.le) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
  intro b hb
  have hid : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlim : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have h0 := firstPriceEq_inverse_tendsto_zero hD hβ h hφ 0
    have h1 := firstPriceEq_inverse_tendsto_zero hD hβ h hφ 1
    simpa using ((h0.sub hid).mul (h1.sub hid)).sub (hid.pow 2)
  have h2 : Tendsto g (𝓝[>] 0) (𝓝 (g b)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hb.1] with a ha
    exact (hconst a ⟨ha.1, ha.2.le.trans hb.2⟩ b hb ha.2.le).symm
  have h3 := tendsto_nhds_unique h2 hlim
  simp only [hg] at h3
  linarith

/-- **Equation (4.22)** (Krishna, p. 49): the highest bid is `b̄ = ω₁ω₂ / (ω₁ + ω₂)`. -/
theorem equation_4_22 (hw : ∀ i, 0 < w i)
    (hβ : ∀ i, AEMeasurable (β i) (uniformPair w hw i).law)
    (h : IsFirstPriceEq (uniformPair w hw) β) (i : Fin 2) : β i (w i) = uniformTop w := by
  have hD := uniformPair_ω hw
  obtain ⟨φ, hφ⟩ := firstPriceEq_exists_inverse hD hβ h
  rw [equation_4_16 hD hβ h i 0]
  have hpos := firstPriceEq_bid_pos hD hβ h 0 ⟨hw 0, le_rfl⟩
  have h1 := equation_4_21 hw hβ h hφ _ ⟨hpos, le_rfl⟩
  have h2 := firstPriceEq_inverse_top hD hφ 1
  rw [equation_4_16 hD hβ h 1 0] at h2
  rw [firstPriceEq_inverse_top hD hφ 0, h2] at h1
  rw [uniformTop, eq_div_iff (add_pos (hw 0) (hw 1)).ne']
  linarith

/-- **Equation (4.23)** (Krishna, p. 50): the equations for the two inverse strategies separate. -/
theorem equation_4_23 (hw : ∀ i, 0 < w i)
    (hβ : ∀ i, AEMeasurable (β i) (uniformPair w hw i).law)
    (h : IsFirstPriceEq (uniformPair w hw) β)
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x) (i : Fin 2) {b : ℝ}
    (hb : b ∈ Set.Ioo 0 (uniformTop w)) :
    HasDerivAt (φ i) (φ i b * (φ i b - b) / b ^ 2) b := by
  have hD := uniformPair_ω hw
  have hb' : b ∈ Set.Ioo 0 (β i (w i)) := by rwa [equation_4_22 hw hβ h i]
  have hbr : b ∈ Set.Ioc 0 (β (rival i) (w (rival i))) := by
    rw [equation_4_22 hw hβ h]; exact ⟨hb.1, hb.2.le⟩
  have h1 := equation_4_21 hw hβ h hφ b (by rw [equation_4_22 hw hβ h]; exact ⟨hb.1, hb.2.le⟩)
  have h2 : (φ i b - b) * (φ (rival i) b - b) = b ^ 2 := by
    rcases eq_or_eq_rival 0 i with h3 | h3
    · rw [h3, rival_zero]; exact h1
    · rw [h3, rival_rival, rival_zero, mul_comm]; exact h1
  have h4 := sub_pos.2 (firstPriceEq_lt_inverse hD hβ h hφ (rival i) hbr)
  refine (equation_4_20 hw hβ h hφ i hb').congr_deriv ?_
  rw [div_eq_div_iff h4.ne' (pow_pos hb.1 2).ne', ← h2]
  ring

/-- **Equations (4.25) and (4.26)** (Krishna, p. 50): in every equilibrium in measurable strategies
`φ_i(b) = 2b / (1 + k_i b²)` with `k_i = 1/ω_i² - 1/ω_j²`. -/
theorem equation_4_25 (hw : ∀ i, 0 < w i)
    (hβ : ∀ i, AEMeasurable (β i) (uniformPair w hw i).law)
    (h : IsFirstPriceEq (uniformPair w hw) β)
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x) (i : Fin 2) :
    ∀ b ∈ Set.Ioc 0 (uniformTop w), φ i b = 2 * b / (1 + uniformK w i * b ^ 2) := by
  have hD := uniformPair_ω hw
  have htop := equation_4_22 hw hβ h i
  set B := uniformTop w with hB
  have hB0 : 0 < B := uniformTop_pos hw
  have hmem : ∀ b ∈ Set.Ioc 0 B, 0 < φ i b := fun b hb =>
    (firstPriceEq_inverse_mem hD hβ h hφ i (by rw [htop]; exact hb)).1.1
  have hc := firstPriceEq_inverse_continuousOn hD hβ h hφ i
  rw [htop] at hc
  set T : ℝ → ℝ := fun b => 2 / (b * φ i b) - 1 / b ^ 2 with hT
  have hTc : ContinuousOn T (Set.Ioc 0 B) :=
    (continuousOn_const.div (continuousOn_id.mul hc)
      fun b hb => (mul_pos hb.1 (hmem b hb)).ne').sub
    (continuousOn_const.div (continuousOn_id.pow 2) fun b hb => (pow_pos hb.1 2).ne')
  have hTd : ∀ b ∈ Set.Ioo 0 B, HasDerivAt T 0 b := fun b hb => by
    have h1 := hmem b ⟨hb.1, hb.2.le⟩
    have h2 := equation_4_23 hw hβ h hφ i hb
    have hb0 := hb.1
    have h3 : HasDerivAt (fun b : ℝ => b ^ 2) (2 * b) b := by simpa using hasDerivAt_pow 2 b
    refine (((hasDerivAt_const b (2 : ℝ)).div ((hasDerivAt_id b).mul h2)
      (mul_pos hb0 h1).ne').sub ((hasDerivAt_const b (1 : ℝ)).div h3
        (pow_pos hb0 2).ne')).congr_deriv ?_
    simp only [Pi.mul_apply, id_eq]
    field_simp
    ring
  have hconst : ∀ b ∈ Set.Ioc 0 B, T b = T B := by
    intro b hb
    have hsub : ∀ t ∈ interior (Set.Icc b B), t ∈ Set.Ioo 0 B := fun t ht => by
      rw [interior_Icc] at ht
      exact ⟨hb.1.trans ht.1, ht.2⟩
    have hcc : ContinuousOn T (Set.Icc b B) := hTc.mono fun t ht => ⟨hb.1.trans_le ht.1, ht.2⟩
    have hdd : DifferentiableOn ℝ T (interior (Set.Icc b B)) := fun t ht =>
      (hTd t (hsub t ht)).differentiableAt.differentiableWithinAt
    exact le_antisymm
      (monotoneOn_of_deriv_nonneg (convex_Icc b B) hcc hdd
        (fun t ht => (hTd t (hsub t ht)).deriv.ge) ⟨le_rfl, hb.2⟩ ⟨hb.2, le_rfl⟩ hb.2)
      (antitoneOn_of_deriv_nonpos (convex_Icc b B) hcc hdd
        (fun t ht => (hTd t (hsub t ht)).deriv.le) ⟨le_rfl, hb.2⟩ ⟨hb.2, le_rfl⟩ hb.2)
  have hTB : T B = uniformK w i := by
    have h1 := firstPriceEq_inverse_top hD hφ i
    rw [htop] at h1
    simp only [hT]
    rw [h1, uniformK_eq hw i]
  intro b hb
  have h1 := hconst b hb
  have h2 := hmem b hb
  have hb0 := hb.1
  rw [hTB] at h1
  rw [← h1]
  simp only [hT]
  field_simp
  ring

/-- **Equation (4.24)** (Krishna, p. 50): the function `ξ_i(b) = φ_i(b)/b - 1` satisfies
`ξ' b = ξ² - 1`, and equals `(1 - k_i b²) / (1 + k_i b²)`. -/
theorem equation_4_24 (hw : ∀ i, 0 < w i)
    (hβ : ∀ i, AEMeasurable (β i) (uniformPair w hw i).law)
    (h : IsFirstPriceEq (uniformPair w hw) β)
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x) (i : Fin 2) {b : ℝ}
    (hb : b ∈ Set.Ioo 0 (uniformTop w)) :
    φ i b - b = (φ i b / b - 1) * b ∧
      HasDerivAt (fun b => φ i b / b - 1) (((φ i b / b - 1) ^ 2 - 1) / b) b ∧
      φ i b / b - 1 = (1 - uniformK w i * b ^ 2) / (1 + uniformK w i * b ^ 2) := by
  have hb0 := hb.1
  refine ⟨by field_simp, ?_, ?_⟩
  · refine (((equation_4_23 hw hβ h hφ i hb).div (hasDerivAt_id b) hb0.ne').sub_const
      1).congr_deriv ?_
    simp only [id_eq]
    field_simp
    ring
  · have h1 := uniformK_add_pos hw i ⟨hb.1.le, hb.2.le⟩
    have h2 := h1.ne'
    rw [equation_4_25 hw hβ h hφ i b ⟨hb.1, hb.2.le⟩, div_right_comm,
      mul_div_cancel_right₀ _ hb0.ne', div_sub_one h2]
    congr 1
    ring

/-- **Footnote 2** (Krishna, p. 50): the equilibrium is unique. Every equilibrium in measurable
strategies equals (4.27) at all positive values; at the value `0` a bidder does not make a positive
bid. -/
theorem equation_4_27_unique (hw : ∀ i, 0 < w i)
    (hβ : ∀ i, AEMeasurable (β i) (uniformPair w hw i).law)
    (h : IsFirstPriceEq (uniformPair w hw) β) (i : Fin 2) :
    (∀ x ∈ Set.Ioc 0 (w i), β i x = uniformBid w i x) ∧ β i 0 ≤ 0 := by
  have hD := uniformPair_ω hw
  refine ⟨fun x hx => ?_, firstPriceEq_zero hD hβ h i⟩
  obtain ⟨φ, hφ⟩ := firstPriceEq_exists_inverse hD hβ h
  have h1 : β i x ∈ Set.Ioc 0 (uniformTop w) := by
    refine ⟨firstPriceEq_bid_pos hD hβ h i hx, ?_⟩
    rw [← equation_4_22 hw hβ h i]
    exact firstPriceEq_monotoneOn hD hβ h i hx ⟨hw i, le_rfl⟩ hx.2
  have h2 := equation_4_25 hw hβ h hφ i _ h1
  rw [hφ i x hx] at h2
  have h3 := uniformBid_inverse hw i ⟨h1.1.le, h1.2⟩
  rw [uniformInverse, ← h2] at h3
  exact h3.symm

/-- **Figure 4.2** (Krishna, p. 51): for `ω_1 = 4/3` and `ω_2 = 4/5` the highest bid is `1/2`, and
the constants are `k_1 = -1` and `k_2 = 1`. The weak bidder 2 bids more at every value in `(0,
4/5]`. -/
theorem figure_4_2 : uniformTop ![4 / 3, 4 / 5] = 1 / 2 ∧ uniformK ![4 / 3, 4 / 5] 0 = -1 ∧
    uniformK ![4 / 3, 4 / 5] 1 = 1 ∧ ∀ x ∈ Set.Ioc (0 : ℝ) (4 / 5),
      uniformBid ![4 / 3, 4 / 5] 0 x < uniformBid ![4 / 3, 4 / 5] 1 x := by
  have h0 : uniformK ![4 / 3, 4 / 5] 0 = -1 := by
    simp only [uniformK, rival_zero, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have h1 : uniformK ![4 / 3, 4 / 5] 1 = 1 := by
    simp only [uniformK, rival_one, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  refine ⟨by simp only [uniformTop, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num,
    h0, h1, fun x hx => ?_⟩
  rw [uniformBid, uniformBid, h0, h1]
  have h2 : √(1 - 1 * x ^ 2) < √(1 - -1 * x ^ 2) := by
    have h3 := pow_pos hx.1 2
    exact Real.sqrt_lt_sqrt (by nlinarith [hx.1, hx.2]) (by linarith)
  have h4 := Real.sqrt_nonneg (1 - 1 * x ^ 2)
  exact div_lt_div_of_pos_left hx.1 (by linarith) (by linarith)

end Krishna.Extensions
