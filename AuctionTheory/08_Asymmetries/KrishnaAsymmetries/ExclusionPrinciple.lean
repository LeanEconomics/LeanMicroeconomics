/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaAsymmetries.UniformSignals
import KrishnaInterdependentValues.TwoBidderBeliefs
import KrishnaPrivateValues.SecondPrice

/-!
# Example 8.5: the exclusion principle fails with affiliated private values

Krishna, *Auction Theory*, pp. 122-124. Two bidders have private values with the joint density
`f(x₁, x₂) = (4/3) x₁ x₂ (max(x₁, x₂)⁻³ - 1)` on `(0, 1]²`.

* `exclusionDens`, `example_8_5_density`, `example_8_5_affiliated`: the density; it integrates to
  one, is symmetric and affiliated.
* `example_8_5_marginal`, `example_8_5_condCdf`: the marginal density `2 (1 - x)` and the
  conditional distribution function `G(y | x)`.
* `example_8_5_payment`, `example_8_5_exAnte`: the expected payment `m^II(x, r)`, and the ex ante
  expected payment `2/15 - r³/3 + r⁵/5` for `0 ≤ r ≤ 1`.
* `example_8_5_derivative`, `example_8_5_derivative_printed_false`: the derivative with respect to
  `r` is negative for `0 < r < 1`, but not for all `r > 0`.
* `example_8_5`: the reserve price `0` is optimal among all reserve prices.
-/

namespace Krishna.Asymmetries

open MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

/-! ### Integrals -/

/-- The integral of `e / x² + c₀ + … + c₄ x⁴` over an interval to the right of `0`. -/
theorem integral_inv_quartic {f : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (e c₀ c₁ c₂ c₃ c₄ : ℝ) (hf : ∀ x, a < x → x < b →
      f x = e / x ^ 2 + (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4)) :
    ∫ x in a..b, f x = e * (1 / a - 1 / b) + (c₀ * (b - a) + c₁ * (b ^ 2 - a ^ 2) / 2 +
      c₂ * (b ^ 3 - a ^ 3) / 3 + c₃ * (b ^ 4 - a ^ 4) / 4 + c₄ * (b ^ 5 - a ^ 5) / 5) := by
  have hpos : ∀ x ∈ Set.uIcc a b, 0 < x := fun x hx => by
    rw [Set.uIcc_of_le hab] at hx; exact ha.trans_le hx.1
  have h1 : ∫ x in a..b, e / x ^ 2 = e * (1 / a - 1 / b) := by
    have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ => -(e / x)) (e / x ^ 2) x := fun x hx => by
      have h := ((hasDerivAt_inv (hpos x hx).ne').const_mul e).neg
      refine h.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (ContinuousOn.intervalIntegrable
      (ContinuousOn.div continuousOn_const (by fun_prop) fun x hx =>
        (pow_pos (hpos x hx) 2).ne'))]
    ring
  have h2 : ∫ x in a..b, f x =
      ∫ x in a..b, (e / x ^ 2 + (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4)) := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx => hf x hx.1 hx.2
  rw [h2, intervalIntegral.integral_add, h1, integral_quartic]
  · exact ContinuousOn.intervalIntegrable (ContinuousOn.div continuousOn_const (by fun_prop)
      fun x hx => (pow_pos (hpos x hx) 2).ne')
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- An integrand that is switched off below `r`. -/
theorem integral_ite_le {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) (g : ℝ → ℝ) :
    ∫ t in (0 : ℝ)..1, (if r ≤ t then g t else 0) = ∫ t in r..1, g t := by
  have e : ∀ t, (if r ≤ t then g t else 0) = (Set.Ici r).indicator g t := fun t => by
    rw [Set.indicator_apply]; rfl
  simp only [e]
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator measurableSet_Ici,
    intervalIntegral.integral_of_le h1, ← integral_Icc_eq_integral_Ioc]
  congr 2
  ext t
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h0.trans_le h.1, h.2⟩, h.1⟩⟩

/-! ### The density -/

/-- The square `(0, 1]²`. -/
def halfOpenSquare : Set (ℝ × ℝ) := Set.Ioc 0 1 ×ˢ Set.Ioc 0 1

/-- **The density of Example 8.5** (Krishna, p. 123): `(4/3) x₁ x₂ (max(x₁, x₂)⁻³ - 1)` on the unit
square. It is unbounded near the origin. -/
noncomputable def exclusionDens (p : ℝ × ℝ) : ℝ :=
  halfOpenSquare.indicator (fun p => 4 / 3 * p.1 * p.2 * (1 / max p.1 p.2 ^ 3 - 1)) p

/-- The two cases in the text. -/
theorem example_8_5_density {x₁ x₂ : ℝ} (h1 : x₁ ∈ Set.Ioc (0 : ℝ) 1)
    (h2 : x₂ ∈ Set.Ioc (0 : ℝ) 1) :
    (x₂ ≤ x₁ → exclusionDens (x₁, x₂) = 4 / 3 * x₁ * x₂ * (1 / x₁ ^ 3 - 1)) ∧
      (x₁ < x₂ → exclusionDens (x₁, x₂) = 4 / 3 * x₁ * x₂ * (1 / x₂ ^ 3 - 1)) := by
  have hm : (x₁, x₂) ∈ halfOpenSquare := ⟨h1, h2⟩
  constructor <;> intro h
  · rw [exclusionDens, Set.indicator_of_mem hm, max_eq_left h]
  · rw [exclusionDens, Set.indicator_of_mem hm, max_eq_right h.le]

theorem exclusionDens_eq_zero {a b : ℝ} (h : a ∉ Set.Ioc (0 : ℝ) 1 ∨ b ∉ Set.Ioc (0 : ℝ) 1) :
    exclusionDens (a, b) = 0 :=
  Set.indicator_of_notMem (fun hc => h.elim (fun h => h hc.1) fun h => h hc.2) _

theorem one_le_inv_cube {m : ℝ} (h0 : 0 < m) (h1 : m ≤ 1) : 0 ≤ 1 / m ^ 3 - 1 := by
  rw [sub_nonneg, le_div_iff₀ (by positivity), one_mul]
  exact pow_le_one₀ h0.le h1

theorem exclusionDens_nonneg (p : ℝ × ℝ) : 0 ≤ exclusionDens p := by
  refine Set.indicator_nonneg (fun p hp => ?_) p
  have h1 := hp.1.1
  have h2 := hp.2.1
  exact mul_nonneg (by positivity)
    (one_le_inv_cube (h1.trans_le (le_max_left _ _)) (max_le hp.1.2 hp.2.2))

theorem measurable_exclusionDens : Measurable exclusionDens := by
  refine Measurable.indicator ?_ (measurableSet_Ioc.prod measurableSet_Ioc)
  fun_prop

/-- **Example 8.5: `X₁` and `X₂` are affiliated** (Krishna, p. 123). -/
theorem example_8_5_affiliated : Affiliated exclusionDens := by
  refine AffiliatedOn.indicator (fun x hx y hy => ?_) ⟨?_, ?_⟩ fun p hp => ?_
  · obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    obtain ⟨⟨a0, a1⟩, b0, b1⟩ := hx
    obtain ⟨⟨c0, c1⟩, d0, d1⟩ := hy
    simp only at a0 a1 b0 b1 c0 c1 d0 d1
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    set h : ℝ → ℝ := fun m => 1 / m ^ 3 - 1 with hh
    have hanti : ∀ m n, 0 < m → m ≤ n → h n ≤ h m := fun m n hm hmn => by
      simp only [hh]
      gcongr
    have e1 : (a ⊔ c) * (a ⊓ c) = a * c := max_mul_min a c
    have e2 : (b ⊔ d) * (b ⊓ d) = b * d := max_mul_min b d
    have e3 : max (a ⊔ c) (b ⊔ d) = max (max a b) (max c d) := max_max_max_comm a c b d
    have h4 : max (a ⊓ c) (b ⊓ d) ≤ min (max a b) (max c d) :=
      max_le (min_le_min (le_max_left _ _) (le_max_left _ _))
        (min_le_min (le_max_right _ _) (le_max_right _ _))
    have h5 : 0 < max (a ⊓ c) (b ⊓ d) := lt_max_of_lt_left (lt_min a0 c0)
    have h6 : h (max a b) * h (max c d) =
        h (max (max a b) (max c d)) * h (min (max a b) (max c d)) := by
      rcases le_total (max a b) (max c d) with h | h
      · rw [max_eq_right h, min_eq_left h, mul_comm]
      · rw [max_eq_left h, min_eq_right h]
    have h7 : 0 ≤ h (max (max a b) (max c d)) :=
      one_le_inv_cube (lt_max_of_lt_left (lt_max_of_lt_left a0))
        (max_le (max_le a1 b1) (max_le c1 d1))
    calc 4 / 3 * a * b * h (max a b) * (4 / 3 * c * d * h (max c d))
        = (4 / 3) ^ 2 * (a * c) * (b * d) * (h (max a b) * h (max c d)) := by ring
      _ ≤ (4 / 3) ^ 2 * (a * c) * (b * d) *
          (h (max (max a b) (max c d)) * h (max (a ⊓ c) (b ⊓ d))) := by
          rw [h6]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hanti _ _ h5 h4) h7)
            (by positivity)
      _ = 4 / 3 * (a ⊔ c) * (b ⊔ d) * h (max (a ⊔ c) (b ⊔ d)) *
          (4 / 3 * (a ⊓ c) * (b ⊓ d) * h (max (a ⊓ c) (b ⊓ d))) := by
          rw [e3, ← e1, ← e2]; ring
  · intro x hx y hy
    exact ⟨⟨lt_sup_of_lt_left hx.1.1, sup_le hx.1.2 hy.1.2⟩,
      lt_sup_of_lt_left hx.2.1, sup_le hx.2.2 hy.2.2⟩
  · intro x hx y hy
    exact ⟨⟨lt_min hx.1.1 hy.1.1, inf_le_of_left_le hx.1.2⟩,
      lt_min hx.2.1 hy.2.1, inf_le_of_left_le hx.2.2⟩
  · have h1 := hp.1.1
    have h2 := hp.2.1
    exact mul_nonneg (by positivity)
      (one_le_inv_cube (h1.trans_le (le_max_left _ _)) (max_le hp.1.2 hp.2.2))

/-! ### Integrals over the rival's value -/

/-- The factor of the density for given `t`: `f(t, s) = c(t) s` for `s ≤ t`. -/
noncomputable def lowFactor (t : ℝ) : ℝ := 4 / 3 * t * (1 / t ^ 3 - 1)

/-- An integral against `f(t, ·)` is an integral over `[0, 1]`. -/
theorem integral_exclusion_slice (t : ℝ) (g : ℝ → ℝ) :
    ∫ s, g s * exclusionDens (t, s) = ∫ s in (0 : ℝ)..1, g s * exclusionDens (t, s) := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (.of_forall fun s => ?_)
  by_cases hs : s ∈ Set.Ioc (0 : ℝ) 1
  · simp only [Set.indicator_of_mem hs]
  · simp only [Set.indicator_of_notMem hs, exclusionDens_eq_zero (Or.inr hs), mul_zero]

theorem exclusionDens_low {t s : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) (h0 : 0 < s) (hs : s < t) :
    exclusionDens (t, s) = lowFactor t * s := by
  rw [(example_8_5_density ht ⟨h0, hs.le.trans ht.2⟩).1 hs.le, lowFactor]; ring

theorem exclusionDens_high {t s : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hs : t < s) (h1 : s < 1) :
    exclusionDens (t, s) = 4 / 3 * t / s ^ 2 + (0 + -(4 / 3 * t) * s + 0 * s ^ 2 + 0 * s ^ 3 +
      0 * s ^ 4) := by
  have h0 := ht.1.trans hs
  rw [(example_8_5_density ht ⟨h0, h1.le⟩).2 hs]
  field_simp
  ring

theorem intervalIntegrable_exclusion {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    IntervalIntegrable (fun s => exclusionDens (t, s)) volume 0 t ∧
      IntervalIntegrable (fun s => exclusionDens (t, s)) volume t 1 := by
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le]
    refine IntegrableOn.congr_fun (f := fun s => lowFactor t * s) ?_
      (fun s hs => (exclusionDens_low ht hs.1 hs.2).symm) measurableSet_Ioo
    exact ((by fun_prop : Continuous fun s : ℝ => lowFactor t * s).integrableOn_Icc
      (a := 0) (b := t)).mono_set Set.Ioo_subset_Icc_self
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.2]
    refine IntegrableOn.congr_fun (f := fun s => 4 / 3 * t / s ^ 2 + (0 + -(4 / 3 * t) * s +
      0 * s ^ 2 + 0 * s ^ 3 + 0 * s ^ 4)) ?_ (fun s hs => (exclusionDens_high ht hs.1 hs.2).symm)
      measurableSet_Ioo
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioo_subset_Icc_self
    refine ContinuousOn.add (ContinuousOn.div continuousOn_const (by fun_prop) fun s hs => ?_)
      (by fun_prop)
    exact (pow_pos (ht.1.trans_le hs.1) 2).ne'

theorem integrable_exclusion_slice (t : ℝ) : Integrable fun s => exclusionDens (t, s) := by
  by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1
  · obtain ⟨h1, h2⟩ := intervalIntegrable_exclusion ht
    have h3 := h1.trans h2
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h3
    refine (integrableOn_iff_integrable_of_support_subset fun s hs => ?_).1 h3
    by_contra hc
    exact hs (exclusionDens_eq_zero (Or.inr hc))
  · simp [exclusionDens_eq_zero (Or.inl ht)]

/-- **The marginal density** (Krishna, p. 123): `∫ f(x, y) dy = 2 (1 - x)` for `0 < x ≤ 1`. -/
theorem example_8_5_marginal {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    ∫ s, exclusionDens (t, s) = 2 * (1 - t) := by
  have h := integral_exclusion_slice t fun _ => 1
  simp only [one_mul] at h
  obtain ⟨h1, h2⟩ := intervalIntegrable_exclusion ht
  have h0 := ht.1
  rw [h, ← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    integral_eq_quartic h0.le 0 (lowFactor t) 0 0 0 fun s hs0 hs => by
      rw [exclusionDens_low ht hs0 hs]; ring,
    integral_inv_quartic h0 ht.2 (4 / 3 * t) 0 (-(4 / 3 * t)) 0 0 0 fun s hs h1 =>
      exclusionDens_high ht hs h1, lowFactor]
  field_simp
  ring

theorem exclusion_marginal_eq (t : ℝ) : ∫ s, exclusionDens (t, s) =
    (Set.Ioc (0 : ℝ) 1).indicator (fun t => 2 * (1 - t)) t := by
  by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1
  · rw [Set.indicator_of_mem ht, example_8_5_marginal ht]
  · rw [Set.indicator_of_notMem ht]; simp [exclusionDens_eq_zero (Or.inl ht)]

theorem integrable_exclusionDens : Integrable exclusionDens := by
  rw [Measure.volume_eq_prod,
    integrable_prod_iff measurable_exclusionDens.aestronglyMeasurable]
  refine ⟨.of_forall integrable_exclusion_slice, ?_⟩
  simp only [Real.norm_of_nonneg (exclusionDens_nonneg _), exclusion_marginal_eq]
  refine IntegrableOn.integrable_indicator ?_ measurableSet_Ioc
  exact ((by fun_prop : Continuous fun t : ℝ => 2 * (1 - t)).integrableOn_Icc
    (a := 0) (b := 1)).mono_set Set.Ioc_subset_Icc_self

/-- The density is a symmetric joint density of two values. -/
theorem exclusionPair : PairDensity exclusionDens where
  meas := measurable_exclusionDens
  nonneg := exclusionDens_nonneg
  symm a b := by
    by_cases h : a ∈ Set.Ioc (0 : ℝ) 1 ∧ b ∈ Set.Ioc (0 : ℝ) 1
    · rw [exclusionDens, exclusionDens,
        Set.indicator_of_mem (show (a, b) ∈ halfOpenSquare from h),
        Set.indicator_of_mem (show (b, a) ∈ halfOpenSquare from ⟨h.2, h.1⟩), max_comm]
      ring
    · rw [not_and_or] at h
      rw [exclusionDens_eq_zero h, exclusionDens_eq_zero h.symm]
  one := by
    rw [Measure.volume_eq_prod, integral_prod _ integrable_exclusionDens]
    simp only [exclusion_marginal_eq]
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_eq_quartic zero_le_one 2 (-2) 0 0 0 fun s _ _ => by ring]
    norm_num

/-! ### The second-price auction with a reserve price -/

/-- The second-price auction of Example 8.5 with the reserve price `r`; values are private. -/
noncomputable def exclusionAuction (r : ℝ) :
    IncompleteGame (fun _ : Fin 2 => ℝ) (fun _ : Fin 2 => ℝ) :=
  pairAuction (secondPrice (Fin 2) r) exclusionPair fun p => p.1

/-- **Bidders bid their values** (Krishna, p. 123): this is optimal whatever the others do. -/
theorem example_8_5_truthful (r : ℝ) (i : Fin 2) :
    (exclusionAuction r).IsAlwaysOptimal i fun x => x :=
  fun x a b => secondPrice_payoff_le_self r a i (x i) b

theorem secondPrice_two_payment (r : ℝ) (y : Fin 2 → ℝ) (i : Fin 2) :
    (secondPrice (Fin 2) r).payment y i =
      winShare (y i - r) (y i.rev - r) * max r (y i.rev) := by
  rw [secondPrice_payment, winProb_eq_winShare, highestRival_fin_two]

/-- The payment of a bidder with value `t`, integrated against the density. -/
theorem integral_exclusion_payment {r t : ℝ} (hr : 0 ≤ r) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    ∫ s, winShare (t - r) (s - r) * max r s * exclusionDens (t, s) =
      if r ≤ t then lowFactor t * (r ^ 3 + 2 * t ^ 3) / 6 else 0 := by
  split_ifs with h
  · rw [integral_exclusion_slice t fun s => winShare (t - r) (s - r) * max r s,
      integral_cut (g := fun s => max r s * (lowFactor t * s)) ht.1.le ht.2
      (fun s h0 hs => ?_) fun s hs _ => ?_,
      integral_two_quartics hr h 0 (r * lowFactor t) 0 0 0 0 0 (lowFactor t) 0 0
        (fun s _ hs => by rw [max_eq_left hs.le]; ring)
        fun s hs _ => by rw [max_eq_right hs.le]; ring]
    · ring
    · rw [exclusionDens_low ht h0 hs, winShare_of_lt (by linarith) (by linarith), one_mul]
    · rw [winShare_of_gt (by linarith), zero_mul, zero_mul]
  · simp [winShare_of_neg (show t - r < 0 by linarith)]

/-- **The conditional distribution of the rival's value** (Krishna, p. 123). For `0 < x < 1` and
`0 < y ≤ 1` the probability that `Y₁ ≤ y` given `X₁ = x` is `y² (x² + x + 1) / (3 x²)` if `y ≤ x`,
and `(3 y - y³ x - 2 x) / (3 y (1 - x))` if `x < y`. -/
theorem example_8_5_condCdf (r : ℝ) (i : Fin 2) {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    ((exclusionAuction r).post i x).real {z | z i.rev ≤ y} =
      if y ≤ x then y ^ 2 * (x ^ 2 + x + 1) / (3 * x ^ 2)
        else (3 * y - y ^ 3 * x - 2 * x) / (3 * y * (1 - x)) := by
  have ht : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨hx.1, hx.2.le⟩
  have hx0 := hx.1
  have hy0 := hy.1
  have h1x : 0 < 1 - x := by linarith [hx.2]
  have hm := example_8_5_marginal ht
  have hne : i.rev ≠ i := by revert i; decide
  rw [← integral_indicator_one (measurableSet_le (measurable_pi_apply _) measurable_const),
    exclusionAuction, pairAuction_post _ exclusionPair _ i (by rw [hm]; linarith)]
  simp only [← mul_div_assoc]
  rw [integral_div, hm]
  have e : ∀ s, ({z : Fin 2 → ℝ | z i.rev ≤ y}.indicator 1 (Function.update (fun _ => s) i x) : ℝ) =
      if s ≤ y then 1 else 0 := fun s => by
    rw [Set.indicator_apply]
    simp only [Set.mem_ofPred_eq, Function.update_of_ne hne, Pi.one_apply]
  simp only [e]
  rw [integral_exclusion_slice x fun s => if s ≤ y then 1 else 0]
  obtain ⟨j1, j2⟩ := intervalIntegrable_exclusion ht
  split_ifs with hyx
  · rw [integral_cut (g := fun s => lowFactor x * s) hy.1.le hy.2 (fun s h0 hs => ?_)
      fun s hs _ => ?_, integral_eq_quartic hy.1.le 0 (lowFactor x) 0 0 0 fun s _ _ => by ring,
      lowFactor]
    · field_simp
      ring
    · simp only [hs.le, ↓reduceIte, one_mul]
      exact exclusionDens_low ht h0 (hs.trans_le hyx)
    · simp only [not_le.2 hs, ↓reduceIte, zero_mul]
  · rw [not_le] at hyx
    have j3 : IntervalIntegrable (fun s => exclusionDens (x, s)) volume x y :=
      j2.mono_set (by
        rw [Set.uIcc_of_le hyx.le, Set.uIcc_of_le hx.2.le]; exact Set.Icc_subset_Icc_right hy.2)
    rw [integral_cut (g := fun s => exclusionDens (x, s)) hy.1.le hy.2
      (fun s _ hs => by simp only [hs.le, ↓reduceIte, one_mul])
      fun s hs _ => by simp only [not_le.2 hs, ↓reduceIte, zero_mul],
      ← intervalIntegral.integral_add_adjacent_intervals j1 j3,
      integral_eq_quartic hx.1.le 0 (lowFactor x) 0 0 0 fun s hs0 hs => by
        rw [exclusionDens_low ht hs0 hs]; ring,
      integral_inv_quartic hx.1 hyx.le (4 / 3 * x) 0 (-(4 / 3 * x)) 0 0 0 fun s hs h1 =>
        exclusionDens_high ht hs (h1.trans_le hy.2), lowFactor]
    field_simp
    ring

/-- **The expected payment of a bidder with value `x`** (Krishna, p. 123):
`m^II(x, r) = (r³ + 2 x³) / (9 x²) (x² + x + 1)` for `0 ≤ r ≤ x < 1`, and `0` for `x < r`. -/
theorem example_8_5_payment (i : Fin 2) {r x : ℝ} (hr : 0 ≤ r) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ y, (secondPrice (Fin 2) r).payment y i ∂((exclusionAuction r).post i x) =
      if r ≤ x then (r ^ 3 + 2 * x ^ 3) / (9 * x ^ 2) * (x ^ 2 + x + 1) else 0 := by
  have ht : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨hx.1, hx.2.le⟩
  have hx0 := hx.1
  have h1x : 0 < 1 - x := by linarith [hx.2]
  have hm := example_8_5_marginal ht
  have hne : i.rev ≠ i := by revert i; decide
  rw [exclusionAuction, pairAuction_post _ exclusionPair _ i (by rw [hm]; linarith)]
  simp only [secondPrice_two_payment, Function.update_self, Function.update_of_ne hne,
    ← mul_div_assoc]
  rw [integral_div, hm, integral_exclusion_payment hr ht]
  split_ifs
  · rw [lowFactor]; field_simp; ring
  · simp

/-- **`m^II(x, r) = r G(r | x) + ∫_r^x y g(y | x) dy`** (Krishna, p. 123), where the density
`g(y | x)` is `2 y (x² + x + 1) / (3 x²)` for `y < x`: the first term comes from the event `Y₁ < r`,
and the second from the event `r < Y₁ < x`. -/
theorem example_8_5_payment_split {r x : ℝ} (hx : 0 < x) :
    r * (r ^ 2 * (x ^ 2 + x + 1) / (3 * x ^ 2)) +
        ∫ y in r..x, y * deriv (fun y => y ^ 2 * (x ^ 2 + x + 1) / (3 * x ^ 2)) y =
      (r ^ 3 + 2 * x ^ 3) / (9 * x ^ 2) * (x ^ 2 + x + 1) := by
  have hd : ∀ y, deriv (fun y : ℝ => y ^ 2 * (x ^ 2 + x + 1) / (3 * x ^ 2)) y =
      2 * y * (x ^ 2 + x + 1) / (3 * x ^ 2) := fun y => by
    refine (((hasDerivAt_pow 2 y).mul_const _).div_const _).deriv.trans ?_
    norm_num
  simp only [hd]
  have e : ∀ y : ℝ, y * (2 * y * (x ^ 2 + x + 1) / (3 * x ^ 2)) = 0 + 0 * y +
      2 * (x ^ 2 + x + 1) / (3 * x ^ 2) * y ^ 2 + 0 * y ^ 3 + 0 * y ^ 4 := fun y => by ring
  simp only [e]
  rw [integral_quartic]
  field_simp
  ring

/-! ### The ex ante expected payment -/

/-- The ex ante expected payment of bidder `i`, `E[m^II(X_i, r)]`. -/
noncomputable def exclusionPayment (r : ℝ) (i : Fin 2) : ℝ :=
  ∫ y, (secondPrice (Fin 2) r).payment y i ∂(exclusionAuction r).prior

/-- The payment of the first of two bidders, as a function of the pair of values. -/
theorem integrable_payment_dens (r : ℝ) : Integrable fun p : ℝ × ℝ =>
    (secondPrice (Fin 2) r).payment ![p.1, p.2] 0 * exclusionDens p := by
  have hb : Measurable fun p : ℝ × ℝ => (![p.1, p.2] : Fin 2 → ℝ) :=
    measurable_pi_iff.2 fun i => by
      rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
      · exact measurable_fst
      · exact measurable_snd
  have hm := ((secondPrice_isMeasurable (ι := Fin 2) r).payment 0).comp hb
  refine (integrable_exclusionDens.const_mul (|r| + 1)).mono'
    (hm.mul measurable_exclusionDens).aestronglyMeasurable (.of_forall fun p => ?_)
  rw [norm_mul, Real.norm_of_nonneg (exclusionDens_nonneg p)]
  by_cases hp : p ∈ halfOpenSquare
  · refine mul_le_mul_of_nonneg_right ?_ (exclusionDens_nonneg p)
    rw [secondPrice_two_payment, Real.norm_eq_abs, abs_mul]
    obtain ⟨h0, h1⟩ := winShare_mem ((![p.1, p.2] : Fin 2 → ℝ) 0 - r)
      ((![p.1, p.2] : Fin 2 → ℝ) (Fin.rev 0) - r)
    rw [abs_of_nonneg h0]
    refine (mul_le_of_le_one_left (abs_nonneg _) h1).trans ?_
    change |max r p.2| ≤ |r| + 1
    refine abs_le.2 ⟨?_, max_le ?_ ?_⟩
    · linarith [neg_abs_le r, le_max_left r p.2]
    · linarith [le_abs_self r]
    · linarith [abs_nonneg r, hp.2.2]
  · have h0 : exclusionDens p = 0 := Set.indicator_of_notMem hp _
    rw [h0, mul_zero, mul_zero]

theorem exclusionPayment_eq (r : ℝ) (i : Fin 2) : exclusionPayment r i =
    ∫ t in (0 : ℝ)..1, ∫ s, winShare (t - r) (s - r) * max r s * exclusionDens (t, s) := by
  have h0 : exclusionPayment r i =
      ∫ p, (secondPrice (Fin 2) r).payment ![p.1, p.2] 0 * exclusionDens p := by
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
    · rw [exclusionPayment, exclusionAuction, ← pairAuction_prior (secondPrice (Fin 2) r)
        exclusionPair (fun p => p.1) fun p => (secondPrice (Fin 2) r).payment ![p.1, p.2] 0]
      refine integral_congr_ae (.of_forall fun y => ?_)
      simp only [secondPrice_two_payment]
      rfl
    · have hs := integral_prod_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        fun p : ℝ × ℝ => (secondPrice (Fin 2) r).payment ![p.1, p.2] 0 * exclusionDens p
      rw [← Measure.volume_eq_prod] at hs
      rw [← hs]
      have h := pairAuction_prior (secondPrice (Fin 2) r) exclusionPair (fun p => p.1)
        fun p => (secondPrice (Fin 2) r).payment ![p.2, p.1] 0
      rw [exclusionPayment, exclusionAuction]
      refine Eq.trans ?_ (h.trans ?_)
      · refine integral_congr_ae (.of_forall fun y => ?_)
        simp only [secondPrice_two_payment]
        rfl
      · refine integral_congr_ae (.of_forall fun p => ?_)
        change _ * exclusionDens (p.1, p.2) = _ * exclusionDens (p.2, p.1)
        rw [exclusionPair.symm p.1 p.2]
        rfl
  have hint := integrable_payment_dens r
  rw [h0]
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [integral_prod _ hint, intervalIntegral.integral_of_le zero_le_one,
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (.of_forall fun t => ?_)
  by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1
  · simp only [Set.indicator_of_mem ht, secondPrice_two_payment]
    rfl
  · simp only [Set.indicator_of_notMem ht, exclusionDens_eq_zero (Or.inl ht), mul_zero,
      integral_zero]

/-- **The ex ante expected payment** (Krishna, p. 123). For `0 ≤ r ≤ 1` it is
`E[m^II(X₁, r)] = ∫_r^1 m^II(x, r) f(x) dx = 2/15 - r³/3 + r⁵/5`; for `r ≥ 1` it is `0`, because the
object is not sold. -/
theorem example_8_5_exAnte (i : Fin 2) :
    (∀ r ∈ Set.Icc (0 : ℝ) 1, exclusionPayment r i = 2 / 15 - 1 / 3 * r ^ 3 + 1 / 5 * r ^ 5 ∧
      exclusionPayment r i = ∫ x in r..1,
        (r ^ 3 + 2 * x ^ 3) / (9 * x ^ 2) * (x ^ 2 + x + 1) * (2 * (1 - x))) ∧
      (∀ r, 1 ≤ r → exclusionPayment r i = 0) ∧ ∀ r, r ≤ 0 → exclusionPayment r i = 2 / 15 := by
  have key : ∀ r, 0 ≤ r → exclusionPayment r i =
      ∫ t in (0 : ℝ)..1, if r ≤ t then lowFactor t * (r ^ 3 + 2 * t ^ 3) / 6 else 0 :=
    fun r hr => by
      rw [exclusionPayment_eq, intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht => integral_exclusion_payment hr ht
  have hmain : ∀ r ∈ Set.Icc (0 : ℝ) 1, exclusionPayment r i =
      2 / 15 - 1 / 3 * r ^ 3 + 1 / 5 * r ^ 5 ∧ exclusionPayment r i = ∫ x in r..1,
        (r ^ 3 + 2 * x ^ 3) / (9 * x ^ 2) * (x ^ 2 + x + 1) * (2 * (1 - x)) := fun r hr => by
    rw [key r hr.1]
    rcases hr.1.eq_or_lt with h | h
    · subst h
      rw [integral_eq_quartic zero_le_one 0 (4 / 9) 0 0 (-(4 / 9)) fun t h0 _ => ?_,
        integral_eq_quartic zero_le_one 0 (4 / 9) 0 0 (-(4 / 9)) fun t h0 _ => ?_]
      · constructor <;> norm_num
      · field_simp; ring
      · simp only [h0.le, ↓reduceIte, lowFactor]; field_simp; ring
    · have h1 := integral_ite_le h hr.2 fun t => lowFactor t * (r ^ 3 + 2 * t ^ 3) / 6
      rw [h1, integral_inv_quartic h hr.2 (2 / 9 * r ^ 3) 0 (4 / 9 - 2 / 9 * r ^ 3) 0 0 (-(4 / 9))
        fun t h0 _ => ?_, integral_inv_quartic h hr.2 (2 / 9 * r ^ 3) 0 (4 / 9 - 2 / 9 * r ^ 3) 0 0
        (-(4 / 9)) fun t h0 _ => ?_]
      · constructor
        · field_simp; ring
        · rfl
      · have := h.trans h0
        field_simp; ring
      · have := h.trans h0
        simp only [lowFactor]; field_simp; ring
  refine ⟨hmain, fun r hr => ?_, fun r hr => ?_⟩
  · rw [key r (by linarith), integral_eq_quartic zero_le_one 0 0 0 0 0 fun t _ h1 => by
      simp only [not_le.2 (h1.trans_le hr), ↓reduceIte]; ring]
    ring
  · have h1 : exclusionPayment r i = exclusionPayment 0 i := by
      rw [exclusionPayment_eq, exclusionPayment_eq, intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      refine integral_congr_ae (.of_forall fun s => ?_)
      simp only
      by_cases hs : s ∈ Set.Ioc (0 : ℝ) 1
      · have e : winShare (t - r) (s - r) = winShare (t - 0) (s - 0) := by
          have h0 := ht.1
          rcases lt_trichotomy s t with h | h | h
          · rw [winShare_of_lt (by linarith) (by linarith),
              winShare_of_lt (by linarith) (by linarith)]
          · rw [h, winShare_self (by linarith), winShare_self (by linarith)]
          · rw [winShare_of_gt (by linarith), winShare_of_gt (by linarith)]
        rw [e, max_eq_right (hr.trans hs.1.le), max_eq_right hs.1.le]
      · rw [exclusionDens_eq_zero (Or.inr hs), mul_zero, mul_zero]
    rw [h1, (hmain 0 ⟨le_rfl, zero_le_one⟩).1]
    norm_num

/-- **The derivative with respect to the reserve price** (Krishna, p. 123) is `-r² + r⁴ < 0` for
`0 < r < 1`. -/
theorem example_8_5_derivative (i : Fin 2) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun r => exclusionPayment r i) (-r ^ 2 + r ^ 4) r ∧ -r ^ 2 + r ^ 4 < 0 := by
  constructor
  · have h : HasDerivAt (fun r : ℝ => 2 / 15 - 1 / 3 * r ^ 3 + 1 / 5 * r ^ 5) (-r ^ 2 + r ^ 4)
        r := by
      refine (((hasDerivAt_pow 3 r).const_mul (1 / 3)).const_sub (2 / 15)).add
        ((hasDerivAt_pow 5 r).const_mul (1 / 5)) |>.congr_deriv ?_
      push_cast
      ring
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
    exact ((example_8_5_exAnte i).1 s ⟨hs.1.le, hs.2.le⟩).1
  · have h1 : 0 < r ^ 2 := pow_pos hr.1 2
    have h2 : r ^ 2 < 1 := pow_lt_one₀ hr.1.le hr.2 two_ne_zero
    nlinarith

/-- **The derivative is not negative for all `r > 0`**, as the text states (p. 123): the derivative
`-r² + r⁴` of the formula vanishes at `r = 1`, and for `r > 1` the formula does not apply; there the
expected payment is constant, `0`. -/
theorem example_8_5_derivative_printed_false (i : Fin 2) :
    -(1 : ℝ) ^ 2 + 1 ^ 4 = 0 ∧ HasDerivAt (fun r => exclusionPayment r i) 0 2 := by
  refine ⟨by norm_num, (hasDerivAt_const (2 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_⟩
  filter_upwards [Ioi_mem_nhds (show (1 : ℝ) < 2 by norm_num)] with s hs
  exact (example_8_5_exAnte i).2.1 s (le_of_lt hs)

/-- **Example 8.5** (Krishna, pp. 122-123): the exclusion principle does not hold with affiliated
signals. The seller's expected revenue is `4/15` without a reserve price, this is the maximum over
all reserve prices, and every reserve price `r > 0` gives strictly less. -/
theorem example_8_5 :
    (∀ r, ∫ y, (secondPrice (Fin 2) r).revenueAt y ∂(exclusionAuction r).prior =
        exclusionPayment r 0 + exclusionPayment r 1) ∧
      ∫ y, (secondPrice (Fin 2) 0).revenueAt y ∂(exclusionAuction 0).prior = 4 / 15 ∧
      (∀ r, ∫ y, (secondPrice (Fin 2) r).revenueAt y ∂(exclusionAuction r).prior ≤ 4 / 15) ∧
      ∀ r, 0 < r → ∫ y, (secondPrice (Fin 2) r).revenueAt y ∂(exclusionAuction r).prior <
        4 / 15 := by
  have hrev : ∀ r, ∫ y, (secondPrice (Fin 2) r).revenueAt y ∂(exclusionAuction r).prior =
      exclusionPayment r 0 + exclusionPayment r 1 := fun r => by
    have h1 : exclusionPayment r 1 =
        ∫ p, (secondPrice (Fin 2) r).payment ![p.2, p.1] 0 * exclusionDens p := by
      rw [← pairAuction_prior (secondPrice (Fin 2) r) exclusionPair (fun p => p.1)
        fun p => (secondPrice (Fin 2) r).payment ![p.2, p.1] 0]
      refine integral_congr_ae (.of_forall fun y => ?_)
      simp only [secondPrice_two_payment]
      rfl
    have h0 : exclusionPayment r 0 =
        ∫ p, (secondPrice (Fin 2) r).payment ![p.1, p.2] 0 * exclusionDens p := by
      rw [← pairAuction_prior (secondPrice (Fin 2) r) exclusionPair (fun p => p.1)
        fun p => (secondPrice (Fin 2) r).payment ![p.1, p.2] 0]
      refine integral_congr_ae (.of_forall fun y => ?_)
      simp only [secondPrice_two_payment]
      rfl
    have i0 := integrable_payment_dens r
    have i1 : Integrable fun p : ℝ × ℝ =>
        (secondPrice (Fin 2) r).payment ![p.2, p.1] 0 * exclusionDens p := by
      have h := i0
      rw [Measure.volume_eq_prod] at h ⊢
      refine h.swap.congr (.of_forall fun p => ?_)
      change _ * exclusionDens (p.2, p.1) = _ * exclusionDens (p.1, p.2)
      rw [exclusionPair.symm p.1 p.2]
      rfl
    rw [h0, h1, ← integral_add i0 i1]
    simp only [← add_mul]
    rw [← pairAuction_prior (secondPrice (Fin 2) r) exclusionPair (fun p => p.1)
      fun p => (secondPrice (Fin 2) r).payment ![p.1, p.2] 0 +
        (secondPrice (Fin 2) r).payment ![p.2, p.1] 0]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [Format.revenueAt, Fin.sum_univ_two, secondPrice_two_payment]
    rfl
  have hlow : ∀ r, r ≤ 0 → ∀ i, exclusionPayment r i = 2 / 15 := fun r hr i =>
    (example_8_5_exAnte i).2.2 r hr
  have hpos : ∀ r, 0 < r → ∀ i, exclusionPayment r i < 2 / 15 := fun r hr i => by
    rcases le_total r 1 with h | h
    · rw [((example_8_5_exAnte i).1 r ⟨hr.le, h⟩).1]
      have h1 : 0 < r ^ 3 := pow_pos hr 3
      have h2 : r ^ 5 ≤ r ^ 3 := pow_le_pow_of_le_one hr.le h (by norm_num)
      linarith
    · rw [(example_8_5_exAnte i).2.1 r h]; norm_num
  have hstrict : ∀ r, 0 < r → ∫ y, (secondPrice (Fin 2) r).revenueAt y
      ∂(exclusionAuction r).prior < 4 / 15 := fun r hr => by
    rw [hrev]
    linarith [hpos r hr 0, hpos r hr 1]
  refine ⟨hrev, by rw [hrev, hlow 0 le_rfl, hlow 0 le_rfl]; norm_num, fun r => ?_, hstrict⟩
  rcases le_or_gt r 0 with h | h
  · rw [hrev, hlow r h, hlow r h]; norm_num
  · exact (hstrict r h).le

end Krishna.Asymmetries
