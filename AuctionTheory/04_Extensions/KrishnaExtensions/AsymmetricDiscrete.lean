/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaExtensions.AsymmetricAtoms
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Problem 4.5: discrete values and mixed strategies

Krishna, *Auction Theory*, p. 58. Bidder 1 has the value `2`; the value of bidder 2 is `0` or `2`,
each with probability `1/2`. The equilibrium of the first-price auction is in mixed strategies
(`IsMixedEq`): a bidder draws his bid from a law that depends on his value.

* Bidder 1 draws his bid from the distribution function `1/(2 - b)` on `[0, 1]`, with an atom of
  size `1/2` at `0`.
* Bidder 2 with value `2` draws his bid from `b/(2 - b)` on `[0, 1]`. With value `0` he stays out.

`problem_4_5_a` shows that this is an equilibrium. `problem_4_5_b` compares the revenues: `1/2` in
the first-price auction, and `1` in the second-price auction.

It matters that bidder 2 stays out at the value `0`, by a bid below the reserve price `0`. If he
bids `0` instead, and ties are broken by a fair lottery, then the bid `0` of bidder 1 is no longer
optimal (`problem_4_5_a_tie`).
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

/-! ### Mixed strategies -/

/-- The bids `b` of bidder `i` and `c` of his rival. -/
noncomputable def bidPair (i : Fin 2) (b c : ℝ) : Fin 2 → ℝ := Function.update (fun _ => c) i b

/-- The expected payoff of bidder `i` with value `x` from the bid `b`, if the rival has a value with
law `m_j` and, at the value `t`, draws his bid from the law `K_j(t)`. -/
noncomputable def mixedPayoff (A : Format (Fin 2)) (m : Fin 2 → Measure ℝ)
    (K : Fin 2 → ℝ → Measure ℝ) (i : Fin 2) (x b : ℝ) : ℝ :=
  ∫ t, ∫ c, A.payoff (bidPair i b c) i x ∂(K (rival i) t) ∂(m (rival i))

/-- **Equilibrium in mixed strategies**: at every value `x ∈ T_i` the expected payoff from the
random bid is at least as high as from every bid `b`. -/
def IsMixedEq (A : Format (Fin 2)) (m : Fin 2 → Measure ℝ) (T : Fin 2 → Set ℝ)
    (K : Fin 2 → ℝ → Measure ℝ) : Prop :=
  ∀ i, ∀ x ∈ T i, ∀ b, mixedPayoff A m K i x b ≤ ∫ b', mixedPayoff A m K i x b' ∂(K i x)

/-- The expected revenue if the bids are drawn from mixed strategies. -/
noncomputable def mixedRevenue (A : Format (Fin 2)) (m : Fin 2 → Measure ℝ)
    (K : Fin 2 → ℝ → Measure ℝ) : ℝ :=
  ∫ x, ∫ t, ∫ b, ∫ c, A.revenueAt ![b, c] ∂(K 1 t) ∂(K 0 x) ∂(m 1) ∂(m 0)

theorem firstPrice_payoff_pair (r : ℝ) (i : Fin 2) (b c x : ℝ) :
    (firstPrice (Fin 2) r).payoff (bidPair i b c) i x = pairWin r b c * (x - b) := by
  rw [firstPrice_payoff, winProb_eq_pairWin, bidPair, Function.update_self,
    Function.update_of_ne (rival_ne i)]

/-- The probability of winning against a random bid with law `ν`. -/
theorem integral_pairWin {ν : Measure ℝ} [IsProbabilityMeasure ν] {b : ℝ} (hb : 0 ≤ b) :
    ∫ c, pairWin 0 b c ∂ν = ν.real {c | c < b} + 1 / 2 * ν.real {c | c = b} := by
  have h3 : (fun c => pairWin 0 b c) = fun c => (Set.Iio b).indicator (fun _ => (1 : ℝ)) c +
      ({b} : Set ℝ).indicator (fun _ => (1 / 2 : ℝ)) c := by
    funext c
    rcases lt_trichotomy c b with h | h | h
    · simp [pairWin_of_gt hb h, h, h.ne]
    · simp [h, pairWin_self hb]
    · simp [pairWin_of_lt h, not_lt.2 h.le, h.ne']
  rw [h3, integral_add ((integrable_const _).indicator measurableSet_Iio)
    ((integrable_const _).indicator (measurableSet_singleton b)),
    integral_indicator measurableSet_Iio, integral_indicator (measurableSet_singleton b),
    setIntegral_const, setIntegral_const]
  simp [mul_comm, Set.Iio]

/-- The size of the atom at the lower end of the support. -/
theorem HasCdfOn.atom {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b : ℝ} {F : ℝ → ℝ}
    (h : HasCdfOn μ a b F) (hab : a ≤ b) (hb : F b = 1) : μ.real {a} = F a := by
  rw [← h.eq ⟨le_rfl, hab⟩]
  refine measureReal_congr ?_
  filter_upwards [h.ae_mem hab hb] with t ht
  exact propext ⟨fun h1 => le_of_eq h1, fun h1 => le_antisymm h1 ht.1⟩

/-! ### The equilibrium -/

/-- The laws of the values: `X_1 = 2`, and `X_2` is `0` or `2` with equal probabilities. -/
noncomputable def discreteLaws : Fin 2 → Measure ℝ :=
  ![Measure.dirac 2, (1 / 2 : ENNReal) • Measure.dirac 0 + (1 / 2 : ENNReal) • Measure.dirac 2]

/-- The mixed strategies: bidder 1 draws his bid from `ν₁`, bidder 2 draws it from `ν₂` at the value
`2`, and bids `z` at the other values. -/
noncomputable def discreteStrategy (ν₁ ν₂ : Measure ℝ) (z : ℝ) : Fin 2 → ℝ → Measure ℝ :=
  ![fun _ => ν₁, fun x => if x = 2 then ν₂ else Measure.dirac z]

/-- The laws of the bids: `1/(2 - b)` and `b/(2 - b)` on `[0, 1]`. -/
def IsProblem45 (ν₁ ν₂ : Measure ℝ) : Prop :=
  HasCdfOn ν₁ 0 1 (fun b => 1 / (2 - b)) ∧ HasCdfOn ν₂ 0 1 fun b => b / (2 - b)

theorem discrete_continuousOn :
    ContinuousOn (fun b : ℝ => 1 / (2 - b)) (Set.Icc 0 1) ∧
      ContinuousOn (fun b : ℝ => b / (2 - b)) (Set.Icc 0 1) := by
  have h : ∀ b ∈ Set.Icc (0 : ℝ) 1, 2 - b ≠ 0 := fun b hb => by linarith [hb.2]
  exact ⟨continuousOn_const.div (by fun_prop) h, continuousOn_id.div (by fun_prop) h⟩

/-- Such laws exist. -/
theorem exists_isProblem45 : ∃ ν₁ ν₂ : Measure ℝ,
    IsProbabilityMeasure ν₁ ∧ IsProbabilityMeasure ν₂ ∧ IsProblem45 ν₁ ν₂ := by
  obtain ⟨ν₁, h1, h1'⟩ := exists_hasCdfOn zero_le_one discrete_continuousOn.1
    (fun x hx y hy hxy => one_div_le_one_div_of_le (by linarith [hy.2]) (by linarith))
    (by norm_num) (by norm_num)
  obtain ⟨ν₂, h2, h2'⟩ := exists_hasCdfOn zero_le_one discrete_continuousOn.2
    (fun x hx y hy hxy => div_le_div₀ hy.1 hxy (by linarith [hy.2]) (by linarith))
    (by norm_num) (by norm_num)
  exact ⟨ν₁, ν₂, h1, h2, h1', h2'⟩

theorem integral_discrete_one (g : ℝ → ℝ) : ∫ t, g t ∂(discreteLaws 0) = g 2 :=
  integral_dirac g 2

theorem integral_discrete_two (g : ℝ → ℝ) :
    ∫ t, g t ∂(discreteLaws 1) = 1 / 2 * g 0 + 1 / 2 * g 2 := by
  change ∫ t, g t ∂((1 / 2 : ENNReal) • Measure.dirac 0 + (1 / 2 : ENNReal) • Measure.dirac 2) = _
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
    ((integrable_dirac (by simp)).smul_measure (by simp)), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  simp

variable {ν₁ ν₂ : Measure ℝ} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]

omit [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] in
/-- The payoff of bidder 1 from a bid `b`. -/
theorem discrete_payoff_one (z b : ℝ) :
    mixedPayoff (firstPrice (Fin 2) 0) discreteLaws (discreteStrategy ν₁ ν₂ z) 0 2 b =
      (1 / 2 * pairWin 0 b z + 1 / 2 * ∫ c, pairWin 0 b c ∂ν₂) * (2 - b) := by
  simp only [mixedPayoff, firstPrice_payoff_pair, rival_zero]
  rw [integral_discrete_two fun t => ∫ c, pairWin 0 b c * (2 - b) ∂(discreteStrategy ν₁ ν₂ z 1 t)]
  have h1 : discreteStrategy ν₁ ν₂ z 1 0 = Measure.dirac z :=
    ite_eq_right (show ¬ (0 : ℝ) = 2 by norm_num)
  have h2 : discreteStrategy ν₁ ν₂ z 1 2 = ν₂ := ite_eq_left rfl
  rw [h1, h2, integral_dirac, integral_mul_const]
  ring

omit [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] in
/-- The payoff of bidder 2 with value `x` from a bid `b`. -/
theorem discrete_payoff_two (z x b : ℝ) :
    mixedPayoff (firstPrice (Fin 2) 0) discreteLaws (discreteStrategy ν₁ ν₂ z) 1 x b =
      (∫ c, pairWin 0 b c ∂ν₁) * (x - b) := by
  simp only [mixedPayoff, firstPrice_payoff_pair, rival_one]
  rw [integral_discrete_one fun t => ∫ c, pairWin 0 b c * (x - b) ∂(discreteStrategy ν₁ ν₂ z 0 t)]
  exact integral_mul_const _ _

omit [IsProbabilityMeasure ν₁] in
/-- Winning against the bids of bidder 2: `b/(2 - b)` for `b ∈ [0, 1]`. -/
theorem discrete_win_two (h : IsProblem45 ν₁ ν₂) {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ∫ c, pairWin 0 b c ∂ν₂ = b / (2 - b) := by
  have h1 : ν₂.real {c | c = b} = 0 := by
    change ν₂.real {b} = 0
    rcases hb.1.eq_or_lt with h2 | h2
    · rw [← h2, h.2.atom zero_le_one (by norm_num)]; norm_num
    · exact h.2.singleton discrete_continuousOn.2 h2 hb.2
  rw [integral_pairWin hb.1, (win_le_cdf (g := fun c => c) aemeasurable_id b).2 h1]
  exact h.2.eq hb

omit [IsProbabilityMeasure ν₂] in
/-- Winning against the bids of bidder 1: `1/(2 - b)` for `b ∈ (0, 1]`. -/
theorem discrete_win_one (h : IsProblem45 ν₁ ν₂) {b : ℝ} (hb : b ∈ Set.Ioc (0 : ℝ) 1) :
    ∫ c, pairWin 0 b c ∂ν₁ = 1 / (2 - b) := by
  have h1 : ν₁.real {c | c = b} = 0 := h.1.singleton discrete_continuousOn.1 hb.1 hb.2
  rw [integral_pairWin hb.1.le, (win_le_cdf (g := fun c => c) aemeasurable_id b).2 h1]
  exact h.1.eq ⟨hb.1.le, hb.2⟩

theorem integral_pairWin_mem (ν : Measure ℝ) [IsProbabilityMeasure ν] (b : ℝ) :
    ∫ c, pairWin 0 b c ∂ν ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg fun c => pairWin_nonneg _ _ _, ?_⟩
  have h1 : Integrable (fun c => pairWin 0 b c) ν := Integrable.of_bound
    ((measurable_pairWin 0).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
    (Eventually.of_forall fun c => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pairWin_nonneg _ _ _)]; exact pairWin_le_one _ _ _)
  simpa using integral_mono h1 (integrable_const 1) fun c => pairWin_le_one 0 b c

/-- Against the rival's strategy no bid of a bidder with value `2` yields more than `1`. -/
theorem discrete_payoff_le (h : IsProblem45 ν₁ ν₂) {z : ℝ} (b : ℝ) :
    mixedPayoff (firstPrice (Fin 2) 0) discreteLaws (discreteStrategy ν₁ ν₂ z) 0 2 b ≤ 1 ∧
      mixedPayoff (firstPrice (Fin 2) 0) discreteLaws (discreteStrategy ν₁ ν₂ z) 1 2 b ≤ 1 := by
  rw [discrete_payoff_one, discrete_payoff_two]
  have p1 := pairWin_le_one 0 b z
  have p0 := pairWin_nonneg 0 b z
  have q1 := integral_pairWin_mem ν₁ b
  have q2 := integral_pairWin_mem ν₂ b
  rcases lt_or_ge b 0 with hb | hb
  · simp [pairWin_of_lt_reserve hb]
  rcases le_or_gt b 1 with hb1 | hb1
  · have h2b : (0 : ℝ) < 2 - b := by linarith
    constructor
    · rw [discrete_win_two h ⟨hb, hb1⟩]
      have h3 : (1 / 2 * pairWin 0 b z + 1 / 2 * (b / (2 - b))) * (2 - b) ≤
          (1 / 2 * 1 + 1 / 2 * (b / (2 - b))) * (2 - b) :=
        mul_le_mul_of_nonneg_right (by linarith) h2b.le
      refine h3.trans (le_of_eq ?_)
      field_simp
      ring
    · rcases hb.eq_or_lt with h3 | h3
      · rw [← h3, integral_pairWin le_rfl]
        have h4 := (win_le_cdf (ν := ν₁) (g := fun c => c) aemeasurable_id 0).1
        have h5 : ν₁.real {c | c ≤ 0} = 1 / (2 - 0) := h.1.eq ⟨le_rfl, zero_le_one⟩
        rw [h5] at h4
        linarith
      · rw [discrete_win_one h ⟨h3, hb1⟩, one_div, inv_mul_cancel₀ h2b.ne']
  · rcases le_or_gt b 2 with hb2 | hb2
    · constructor <;> nlinarith [q1.1, q1.2, q2.1, q2.2]
    · constructor <;> nlinarith [q1.1, q1.2, q2.1, q2.2]

/-- **Problem 4.5 (a)** (Krishna, p. 58): the mixed strategies are an equilibrium of the first-price
auction. Bidder 2 stays out at the value `0`, that is, he makes a bid `z < 0`. -/
theorem problem_4_5_a (h : IsProblem45 ν₁ ν₂) {z : ℝ} (hz : z < 0) :
    IsMixedEq (firstPrice (Fin 2) 0) discreteLaws ![{2}, {0, 2}] (discreteStrategy ν₁ ν₂ z) := by
  have hcdf1 := h.1.ae_mem zero_le_one (by norm_num)
  have hcdf2 := h.2.ae_mem zero_le_one (by norm_num)
  intro i
  fin_cases i
  · intro x hx b
    change x ∈ ({2} : Set ℝ) at hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine (discrete_payoff_le h b).1.trans (le_of_eq ?_)
    change 1 = ∫ b', mixedPayoff (firstPrice (Fin 2) 0) discreteLaws
      (discreteStrategy ν₁ ν₂ z) 0 2 b' ∂ν₁
    have h1 : ∀ᵐ b' ∂ν₁, mixedPayoff (firstPrice (Fin 2) 0) discreteLaws
        (discreteStrategy ν₁ ν₂ z) 0 2 b' = 1 := by
      filter_upwards [hcdf1] with b' hb'
      have h2b : (2 : ℝ) - b' ≠ 0 := by linarith [hb'.2]
      rw [discrete_payoff_one, discrete_win_two h hb', pairWin_of_gt hb'.1 (hz.trans_le hb'.1)]
      field_simp
      ring
    rw [integral_congr_ae h1]; simp
  · intro x hx b
    change x ∈ ({0, 2} : Set ℝ) at hx
    rcases hx with hx | hx
    · subst hx
      have h1 : discreteStrategy ν₁ ν₂ z 1 0 = Measure.dirac z :=
        ite_eq_right (show ¬ (0 : ℝ) = 2 by norm_num)
      change mixedPayoff (firstPrice (Fin 2) 0) discreteLaws (discreteStrategy ν₁ ν₂ z) 1 0 b ≤
        ∫ b', mixedPayoff (firstPrice (Fin 2) 0) discreteLaws (discreteStrategy ν₁ ν₂ z) 1 0 b'
          ∂(discreteStrategy ν₁ ν₂ z 1 0)
      rw [h1, integral_dirac, discrete_payoff_two, discrete_payoff_two]
      simp only [pairWin_of_lt_reserve hz, integral_zero, zero_mul]
      rcases lt_or_ge b 0 with hb | hb
      · simp [pairWin_of_lt_reserve hb]
      · exact mul_nonpos_of_nonneg_of_nonpos (integral_pairWin_mem ν₁ b).1 (by linarith)
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      refine (discrete_payoff_le h b).2.trans (le_of_eq ?_)
      have h1 : discreteStrategy ν₁ ν₂ z 1 2 = ν₂ := ite_eq_left rfl
      change 1 = ∫ b', mixedPayoff (firstPrice (Fin 2) 0) discreteLaws
        (discreteStrategy ν₁ ν₂ z) 1 2 b' ∂(discreteStrategy ν₁ ν₂ z 1 2)
      rw [h1]
      have h0 : ∀ᵐ b' ∂ν₂, b' ≠ 0 := by
        have h2 := h.2.atom zero_le_one (by norm_num)
        rw [zero_div, measureReal_eq_zero_iff] at h2
        exact measure_eq_zero_iff_ae_notMem.1 h2
      have h2 : ∀ᵐ b' ∂ν₂, mixedPayoff (firstPrice (Fin 2) 0) discreteLaws
          (discreteStrategy ν₁ ν₂ z) 1 2 b' = 1 := by
        filter_upwards [hcdf2, h0] with b' hb' hb0
        have h2b : (2 : ℝ) - b' ≠ 0 := by linarith [hb'.2]
        rw [discrete_payoff_two, discrete_win_one h ⟨lt_of_le_of_ne hb'.1 (Ne.symm hb0), hb'.2⟩,
          one_div, inv_mul_cancel₀ h2b]
      rw [integral_congr_ae h2]; simp

/-- **The role of ties in Problem 4.5**: if bidder 2 bids `0` at the value `0`, and ties are broken
by a fair lottery, then the same strategies are not an equilibrium. -/
theorem problem_4_5_a_tie (h : IsProblem45 ν₁ ν₂) :
    ¬ IsMixedEq (firstPrice (Fin 2) 0) discreteLaws ![{2}, {0, 2}]
      (discreteStrategy ν₁ ν₂ 0) := by
  intro heq
  have h1 : mixedPayoff (firstPrice (Fin 2) 0) discreteLaws (discreteStrategy ν₁ ν₂ 0) 0 2 1 ≤
      ∫ b', mixedPayoff (firstPrice (Fin 2) 0) discreteLaws (discreteStrategy ν₁ ν₂ 0) 0 2 b'
        ∂ν₁ := heq 0 2 rfl 1
  rw [discrete_payoff_one, discrete_win_two h ⟨zero_le_one, le_rfl⟩,
    pairWin_of_gt zero_le_one zero_lt_one] at h1
  have h2 : ∀ᵐ b' ∂ν₁, mixedPayoff (firstPrice (Fin 2) 0) discreteLaws
      (discreteStrategy ν₁ ν₂ 0) 0 2 b' =
        1 - ({0} : Set ℝ).indicator (fun _ => (1 / 2 : ℝ)) b' := by
    filter_upwards [h.1.ae_mem zero_le_one (by norm_num)] with b' hb'
    have h2b : (2 : ℝ) - b' ≠ 0 := by linarith [hb'.2]
    rw [discrete_payoff_one, discrete_win_two h hb']
    rcases hb'.1.eq_or_lt with h3 | h3
    · rw [← h3, pairWin_self le_rfl, Set.indicator_of_mem (Set.mem_singleton (0 : ℝ))]; norm_num
    · rw [pairWin_of_gt hb'.1 h3, Set.indicator_of_notMem (show b' ∉ ({0} : Set ℝ) from h3.ne')]
      field_simp
      ring
  rw [integral_congr_ae h2, integral_sub (integrable_const _)
    ((integrable_const _).indicator (measurableSet_singleton 0)),
    integral_indicator (measurableSet_singleton 0), setIntegral_const,
    h.1.atom zero_le_one (by norm_num)] at h1
  norm_num at h1

/-! ### Revenue -/

omit [IsProbabilityMeasure ν₂] in
/-- The expected bid of bidder 1 is `1 - log 2`. -/
theorem discrete_mean_bid (h : IsProblem45 ν₁ ν₂) : ∫ b, b ∂ν₁ = 1 - Real.log 2 := by
  have h0 := h.1.ae_mem zero_le_one (by norm_num)
  rw [integral_eq_cdf (Y := fun b => b) aemeasurable_id zero_le_one (h0.mono fun t ht => ht.1)
    (h0.mono fun t ht => ht.2)]
  have h1 : ∫ t in (0 : ℝ)..1, (1 - ν₁.real {y | y ≤ t}) = ∫ t in (0 : ℝ)..1, (1 - 1 / (2 - t)) :=
    intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have : ν₁.real {y | y ≤ t} = 1 / (2 - t) := h.1.eq ht
      simp only [this]
  rw [h1]
  have h2 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => t + Real.log (2 - t))
      (1 - 1 / (2 - t)) t := fun t ht => by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have h3 : (2 : ℝ) - t ≠ 0 := by linarith [ht.2]
    refine ((hasDerivAt_id t).add (((hasDerivAt_id t).const_sub 2).log h3)).congr_deriv ?_
    simp only [id_eq]
    ring
  have h4 : ContinuousOn (fun t : ℝ => 1 - 1 / (2 - t)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]; exact continuousOn_const.sub discrete_continuousOn.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h2 h4.intervalIntegrable]
  norm_num

/-- If both bidders have the value `2`, the expected price is `log 2`. -/
theorem discrete_mean_max (h : IsProblem45 ν₁ ν₂) :
    ∫ b, ∫ c, max b c ∂ν₂ ∂ν₁ = Real.log 2 := by
  have h0 := h.1.ae_mem zero_le_one (by norm_num)
  have h0' := h.2.ae_mem zero_le_one (by norm_num)
  have a1 : ∀ᵐ z ∂(ν₁.prod ν₂), z.1 ∈ Set.Icc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae h0
  have a2 : ∀ᵐ z ∂(ν₁.prod ν₂), z.2 ∈ Set.Icc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae h0'
  have hm : Measurable fun z : ℝ × ℝ => max z.1 z.2 := measurable_fst.max measurable_snd
  have hint : Integrable (fun z : ℝ × ℝ => max z.1 z.2) (ν₁.prod ν₂) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (by
      filter_upwards [a1, a2] with z b1 b2
      rw [Real.norm_eq_abs, abs_of_nonneg (b1.1.trans (le_max_left _ _))]
      exact max_le b1.2 b2.2)
  rw [← integral_prod _ hint, integral_eq_cdf hm.aemeasurable zero_le_one
    (a1.mono fun z b => b.1.trans (le_max_left _ _))
    (by filter_upwards [a1, a2] with z b1 b2 using max_le b1.2 b2.2)]
  have h1 : ∫ t in (0 : ℝ)..1, (1 - (ν₁.prod ν₂).real {z | max z.1 z.2 ≤ t}) =
      ∫ t in (0 : ℝ)..1, (1 - t / (2 - t) ^ 2) :=
    intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have h2 : {z : ℝ × ℝ | max z.1 z.2 ≤ t} = Set.Iic t ×ˢ Set.Iic t := by
        ext z; simp [Prod.le_def]
      have h3 : (2 : ℝ) - t ≠ 0 := by linarith [ht.2]
      simp only [h2]
      rw [measureReal_prod_prod, h.1.eq ht, h.2.eq ht]
      field_simp
  rw [h1]
  have h2 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun t : ℝ => t - (2 / (2 - t) + Real.log (2 - t))) (1 - t / (2 - t) ^ 2) t := fun t ht => by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have h3 : (2 : ℝ) - t ≠ 0 := by linarith [ht.2]
    have h4 : HasDerivAt (fun t : ℝ => 2 - t) (-1) t := (hasDerivAt_id t).const_sub 2
    refine ((hasDerivAt_id t).sub (((hasDerivAt_const t (2 : ℝ)).div h4 h3).add
      (h4.log h3))).congr_deriv ?_
    field_simp
    ring
  have h4 : ContinuousOn (fun t : ℝ => 1 - t / (2 - t) ^ 2) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    refine continuousOn_const.sub (continuousOn_id.div (by fun_prop) fun t ht => ?_)
    exact pow_ne_zero 2 (by linarith [ht.2])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h2 h4.intervalIntegrable]
  norm_num

/-- **Problem 4.5 (b)**, first-price auction: the expected revenue in the mixed equilibrium is
`1/2`. -/
theorem problem_4_5_b_first (h : IsProblem45 ν₁ ν₂) {z : ℝ} (hz : z < 0) :
    mixedRevenue (firstPrice (Fin 2) 0) discreteLaws (discreteStrategy ν₁ ν₂ z) = 1 / 2 := by
  have h0 := h.1.ae_mem zero_le_one (by norm_num)
  have h0' := h.2.ae_mem zero_le_one (by norm_num)
  have h1 : discreteStrategy ν₁ ν₂ z 1 0 = Measure.dirac z :=
    ite_eq_right (show ¬ (0 : ℝ) = 2 by norm_num)
  have h2 : discreteStrategy ν₁ ν₂ z 1 2 = ν₂ := ite_eq_left rfl
  have h3 : ∀ x, discreteStrategy ν₁ ν₂ z 0 x = ν₁ := fun _ => rfl
  unfold mixedRevenue
  rw [integral_discrete_one, integral_discrete_two, h1, h2, h3]
  -- bidder 2 stays out
  have h4 : ∫ b, ∫ c, (firstPrice (Fin 2) 0).revenueAt ![b, c] ∂(Measure.dirac z) ∂ν₁ =
      ∫ b, b ∂ν₁ := by
    refine integral_congr_ae ?_
    filter_upwards [h0] with b hb
    rw [integral_dirac]
    simp only [Format.revenueAt, Fin.sum_univ_two, firstPrice_payment, winProb_eq_pairWin,
      rival_zero, rival_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [pairWin_of_gt hb.1 (hz.trans_le hb.1), pairWin_of_lt_reserve hz]
    ring
  have h5 : ∫ b, ∫ c, (firstPrice (Fin 2) 0).revenueAt ![b, c] ∂ν₂ ∂ν₁ =
      ∫ b, ∫ c, max b c ∂ν₂ ∂ν₁ := by
    refine integral_congr_ae ?_
    filter_upwards [h0] with b hb
    refine integral_congr_ae ?_
    filter_upwards [h0'] with c hc
    exact revenueAt_first (Fin.forall_fin_two.2 ⟨hb.1, hc.1⟩)
  rw [h4, h5, discrete_mean_bid h, discrete_mean_max h]
  ring

/-- **Problem 4.5 (b)**, second-price auction: with truthful bidding the expected revenue is `1`. -/
theorem problem_4_5_b_second :
    (secondPrice (Fin 2) 0).expRevenue discreteLaws (fun _ x => x) = 1 := by
  have hp1 : IsProbabilityMeasure (discreteLaws 1) := by
    refine ⟨?_⟩
    change ((1 / 2 : ENNReal) • Measure.dirac (0 : ℝ) +
      (1 / 2 : ENNReal) • Measure.dirac 2 : Measure ℝ) Set.univ = 1
    simp [ENNReal.inv_two_add_inv_two]
  have hp : ∀ i, IsProbabilityMeasure (discreteLaws i) := by
    intro i
    fin_cases i
    · exact Measure.dirac.isProbabilityMeasure
    · exact hp1
  have h1 : (secondPrice (Fin 2) 0).expRevenue discreteLaws (fun _ x => x) =
      ∫ z, min z.1 z.2 ∂((discreteLaws 0).prod (discreteLaws 1)) := by
    have h2 := integral_pair (μ := discreteLaws) 0 (g := fun z => min z.1 z.2)
      (measurable_fst.min measurable_snd).aestronglyMeasurable
    rw [rival_zero] at h2
    rw [← h2]
    have hae : ∀ i, ∀ᵐ t ∂(discreteLaws i), (0 : ℝ) ≤ t := by
      intro i
      fin_cases i
      · exact (ae_dirac_iff measurableSet_Ici).2 (by norm_num)
      · change ∀ᵐ t ∂((1 / 2 : ENNReal) • Measure.dirac (0 : ℝ) +
          (1 / 2 : ENNReal) • Measure.dirac 2), (0 : ℝ) ≤ t
        exact ae_add_measure_iff.2 ⟨Measure.ae_smul_measure
          ((ae_dirac_iff measurableSet_Ici).2 le_rfl) _, Measure.ae_smul_measure
          ((ae_dirac_iff measurableSet_Ici).2 (by norm_num)) _⟩
    refine integral_congr_ae ?_
    filter_upwards [ae_pi_bounds (p := fun _ t => 0 ≤ t) hae] with y hy
    exact revenueAt_second fun i => hy i
  have hprod : (discreteLaws 0).prod (discreteLaws 1) =
      (discreteLaws 1).map (Prod.mk 2) := Measure.dirac_prod 2
  rw [h1, hprod, integral_map measurable_prodMk_left.aemeasurable
    (measurable_fst.min measurable_snd).aestronglyMeasurable,
    integral_discrete_two fun t => min 2 t]
  norm_num

/-- **Problem 4.5 (b)** (Krishna, p. 58): the expected revenue is lower in the first-price auction,
`1/2` against `1`. -/
theorem problem_4_5_b (h : IsProblem45 ν₁ ν₂) {z : ℝ} (hz : z < 0) :
    mixedRevenue (firstPrice (Fin 2) 0) discreteLaws (discreteStrategy ν₁ ν₂ z) <
      (secondPrice (Fin 2) 0).expRevenue discreteLaws fun _ x => x := by
  rw [problem_4_5_b_first h hz, problem_4_5_b_second]; norm_num

end Krishna.Extensions
