/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaExtensions.AsymmetricRevenue
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Asymmetric bidders with different supports and an atom

A family of first-price auctions that contains Example 4.4 (`n = 1`) and Problem 4.3 (`n = 2`) of
Krishna, *Auction Theory* (pp. 52-53, 58):

`F_1(x) = ((x - 1)/n)ⁿ` on `[1, n + 1]`, `F_2(x) = exp(n x/(n + 1) - n)` on `[0, n + 1]`.

The second distribution has an atom of size `e⁻ⁿ` at `0`. The strategies `β_1(x) = x - 1` and
`β_2(x) = n x/(n + 1)` are optimal against all deviations at all values `x_1 > 1` and all `x_2`
(`atomFamily_isEq`). At the lowest value `x_1 = 1`, which has probability zero, the bid `0` ties
with the atom of the rival's bids, and a slightly higher bid is better. No bid is then optimal
(`atomFamily_no_best_reply`).
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

/-! ### Laws with a given distribution function on an interval -/

/-- The law `μ` lives on `[a, b]` and has the distribution function `F` there. An atom at `a` of
size `F(a)` is allowed. -/
def HasCdfOn (μ : Measure ℝ) (a b : ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ x, μ.real (Set.Iic x) = if x < a then 0 else if x ≤ b then F x else 1

/-- Every continuous nondecreasing `F` on `[a, b]` with `0 ≤ F(a)` and `F(b) = 1` is the
distribution function of a law. -/
theorem exists_hasCdfOn {a b : ℝ} (hab : a ≤ b) {F : ℝ → ℝ} (hc : ContinuousOn F (Set.Icc a b))
    (hm : MonotoneOn F (Set.Icc a b)) (ha : 0 ≤ F a) (hb : F b = 1) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ HasCdfOn μ a b F := by
  set g : ℝ → ℝ := fun x => if x < a then 0 else F (max a (min x b)) with hg
  have hmem : ∀ x, max a (min x b) ∈ Set.Icc a b := fun x =>
    ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hcont : Continuous fun x => F (max a (min x b)) :=
    hc.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hmem
  have hg0 : ∀ x, 0 ≤ F (max a (min x b)) := fun x =>
    ha.trans (hm ⟨le_rfl, hab⟩ (hmem x) (hmem x).1)
  have hmono : Monotone g := by
    intro x y hxy
    simp only [hg]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact hg0 y
    · linarith
    · exact hm (hmem x) (hmem y) (max_le_max le_rfl (min_le_min hxy le_rfl))
  have hright : ∀ x, ContinuousWithinAt g (Set.Ici x) x := by
    intro x
    rcases lt_or_ge x a with h | h
    · refine ContinuousAt.continuousWithinAt ((continuousAt_const (y := (0 : ℝ))).congr ?_)
      filter_upwards [Iio_mem_nhds h] with y hy
      simp only [hg, ite_eq_left (show y < a from hy)]
    · refine (hcont.continuousAt.continuousWithinAt).congr (fun y hy => ?_) ?_
      · simp only [hg, not_lt.2 (h.trans hy), ↓reduceIte]
      · simp only [hg, not_lt.2 h, ↓reduceIte]
  set f : StieltjesFunction ℝ := ⟨g, hmono, hright⟩ with hf
  have h0 : Tendsto f atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot a] with x hx
    change (0 : ℝ) = g x
    simp only [hg, hx, ↓reduceIte]
  have h1 : Tendsto f atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop b] with x hx
    change (1 : ℝ) = g x
    simp only [hg, not_lt.2 (hab.trans hx), ↓reduceIte]
    rw [min_eq_right hx, max_eq_right hab, hb]
  have hp : IsProbabilityMeasure f.measure := f.isProbabilityMeasure h0 h1
  refine ⟨f.measure, hp, fun x => ?_⟩
  rw [← ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_measure_stieltjesFunction f h0 h1]
  change g x = _
  simp only [hg]
  split_ifs with h2 h3
  · rfl
  · rw [min_eq_left h3, max_eq_right (not_lt.1 h2)]
  · rw [min_eq_right (not_le.1 h3).le, max_eq_right hab, hb]

theorem HasCdfOn.eq {μ : Measure ℝ} {a b : ℝ} {F : ℝ → ℝ} (h : HasCdfOn μ a b F) {x : ℝ}
    (hx : x ∈ Set.Icc a b) : μ.real (Set.Iic x) = F x := by
  rw [h x]; simp only [not_lt.2 hx.1, hx.2, ↓reduceIte]

theorem HasCdfOn.ae_mem {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b : ℝ} {F : ℝ → ℝ}
    (h : HasCdfOn μ a b F) (hab : a ≤ b) (hb : F b = 1) : ∀ᵐ t ∂μ, t ∈ Set.Icc a b := by
  have h1 : ∀ᵐ t ∂μ, a ≤ t := by
    have h2 : ∀ k : ℕ, ∀ᵐ t ∂μ, a - 1 / ((k : ℝ) + 1) < t := fun k => by
      have h3 := h (a - 1 / ((k : ℝ) + 1))
      have h4 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      rw [ite_eq_left (by linarith), measureReal_eq_zero_iff] at h3
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with t ht
      simpa using ht
    filter_upwards [ae_all_iff.2 h2] with t ht
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    linarith [ht k]
  have h2 : ∀ᵐ t ∂μ, t ≤ b := by
    have h3 : μ.real (Set.Iic b)ᶜ = 0 := by
      rw [probReal_compl_eq_one_sub measurableSet_Iic, h.eq ⟨hab, le_rfl⟩, hb, sub_self]
    rw [measureReal_eq_zero_iff] at h3
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with t ht
    simpa using ht
  filter_upwards [h1, h2] with t a b using ⟨a, b⟩

/-- There are no atoms above the lower end of the support. -/
theorem HasCdfOn.singleton {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b : ℝ} {F : ℝ → ℝ}
    (h : HasCdfOn μ a b F) (hc : ContinuousOn F (Set.Icc a b)) {c : ℝ} (hca : a < c)
    (hcb : c ≤ b) : μ.real {c} = 0 := by
  refine le_antisymm ?_ measureReal_nonneg
  have h1 : Tendsto (fun t => F c - F t) (𝓝[<] c) (𝓝 (F c - F c)) := by
    refine tendsto_const_nhds.sub ((hc c ⟨hca.le, hcb⟩).mono_left ?_)
    rw [nhdsWithin_le_iff]
    exact mem_of_superset (Ioo_mem_nhdsLT hca) fun t ht => ⟨ht.1.le, ht.2.le.trans hcb⟩
  rw [sub_self] at h1
  refine ge_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsLT hca] with t ht
  rw [← h.eq ⟨hca.le, hcb⟩, ← h.eq ⟨ht.1.le, ht.2.le.trans hcb⟩,
    ← measureReal_sdiff (Set.Iic_subset_Iic.2 ht.2.le) measurableSet_Iic]
  exact measureReal_mono fun y hy => by
    rw [Set.mem_singleton_iff] at hy
    rw [hy]
    exact ⟨le_refl c, not_le.2 ht.2⟩

/-! ### The family of examples -/

/-- The distribution function of the first value, on `[1, n + 1]`. -/
noncomputable def atomF₁ (n : ℕ) (x : ℝ) : ℝ := ((x - 1) / n) ^ n

/-- The distribution function of the second value, on `[0, n + 1]`, with the atom `e⁻ⁿ` at `0`. -/
noncomputable def atomF₂ (n : ℕ) (x : ℝ) : ℝ := Real.exp (n * x / (n + 1) - n)

/-- The equilibrium strategies `β_1(x) = x - 1` and `β_2(x) = n x / (n + 1)`. -/
noncomputable def atomBid (n : ℕ) : Fin 2 → ℝ → ℝ := ![fun x => x - 1, fun x => n * x / (n + 1)]

/-- The values are distributed as in the family. -/
def IsAtomFamily (n : ℕ) (μ : Fin 2 → Measure ℝ) : Prop :=
  HasCdfOn (μ 0) 1 (n + 1) (atomF₁ n) ∧ HasCdfOn (μ 1) 0 (n + 1) (atomF₂ n)

theorem atomF₁_continuous (n : ℕ) : Continuous (atomF₁ n) := by unfold atomF₁; fun_prop

theorem atomF₂_continuous (n : ℕ) : Continuous (atomF₂ n) := by unfold atomF₂; fun_prop

theorem atomF₁_top {n : ℕ} (hn : 0 < n) : atomF₁ n (n + 1) = 1 := by
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [atomF₁, add_sub_cancel_right, div_self this, one_pow]

theorem atomF₂_top (n : ℕ) : atomF₂ n (n + 1) = 1 := by
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [atomF₂, mul_div_cancel_right₀ _ this, sub_self, Real.exp_zero]

/-- Laws as in the family exist. -/
theorem exists_isAtomFamily {n : ℕ} (hn : 0 < n) :
    ∃ μ : Fin 2 → Measure ℝ, (∀ i, IsProbabilityMeasure (μ i)) ∧ IsAtomFamily n μ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨μ₁, h1, h1'⟩ := exists_hasCdfOn (a := 1) (b := (n : ℝ) + 1) (by linarith)
    (atomF₁_continuous n).continuousOn (fun x hx y hy hxy => by
      unfold atomF₁
      exact pow_le_pow_left₀ (div_nonneg (by linarith [hx.1]) hn'.le)
        (div_le_div_of_nonneg_right (by linarith) hn'.le) n)
    (by unfold atomF₁; simp) (atomF₁_top hn)
  obtain ⟨μ₂, h2, h2'⟩ := exists_hasCdfOn (a := 0) (b := (n : ℝ) + 1) (by linarith)
    (atomF₂_continuous n).continuousOn (fun x hx y hy hxy => by
      unfold atomF₂
      refine Real.exp_le_exp.2 (sub_le_sub_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hxy hn'.le) (by linarith)) _))
    (Real.exp_pos _).le (atomF₂_top n)
  refine ⟨![μ₁, μ₂], fun i => ?_, h1', h2'⟩
  fin_cases i
  · exact h1
  · exact h2

/-- `bⁿ (x - b)` is largest at `b = n x / (n + 1)`. -/
theorem pow_mul_sub_le {n : ℕ} (hn : 0 < n) {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) :
    b ^ n * (x - b) ≤ (n * x / (n + 1)) ^ n * (x - n * x / (n + 1)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set c := (n : ℝ) * x / (n + 1) with hc
  have hc0 : 0 ≤ c := by positivity
  have hxc : x - c = c / n := by rw [hc]; field_simp; ring
  rcases hb.eq_or_lt with h | h
  · rw [← h, zero_pow hn.ne', zero_mul, hxc]; positivity
  have h1 := one_add_mul_le_pow (a := c / b - 1) (by have := div_nonneg hc0 h.le; linarith) (n + 1)
  rw [add_sub_cancel, div_pow, le_div_iff₀ (pow_pos h _)] at h1
  have h2 : (1 + ((n + 1 : ℕ) : ℝ) * (c / b - 1)) * b ^ (n + 1) =
      n * (b ^ n * (x - b)) := by
    have h3 : ((n : ℝ) + 1) * c = n * x := by rw [hc]; field_simp
    push_cast
    rw [pow_succ]
    field_simp
    linear_combination h3
  rw [h2] at h1
  rw [hxc, ← mul_div_assoc, ← pow_succ, le_div_iff₀ hn']
  linarith

variable {n : ℕ} {μ : Fin 2 → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem atomBid_aemeasurable (n : ℕ) (i : Fin 2) : AEMeasurable (atomBid n i) (μ i) := by
  fin_cases i
  · exact (measurable_id.sub_const 1).aemeasurable
  · exact ((measurable_const.mul measurable_id).div_const _).aemeasurable

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- **The distribution of the bids of bidder 1**: `H_1(b) = (b/n)ⁿ` on `[0, n]`. -/
theorem atomFamily_bidCdf_one (h : IsAtomFamily n μ) {b : ℝ} (hb : b ∈ Set.Icc 0 (n : ℝ)) :
    (μ 0).real {t | atomBid n 0 t ≤ b} = (b / n) ^ n := by
  have h1 : {t | atomBid n 0 t ≤ b} = Set.Iic (b + 1) := by
    ext t; change t - 1 ≤ b ↔ t ≤ b + 1; exact sub_le_iff_le_add
  rw [h1, h.1.eq ⟨by linarith [hb.1], by linarith [hb.2]⟩, atomF₁, add_sub_cancel_right]

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- **The distribution of the bids of bidder 2**: `H_2(b) = e^{b - n}` on `[0, n]`. -/
theorem atomFamily_bidCdf_two (hn : 0 < n) (h : IsAtomFamily n μ) {b : ℝ}
    (hb : b ∈ Set.Icc 0 (n : ℝ)) : (μ 1).real {t | atomBid n 1 t ≤ b} = Real.exp (b - n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb1 := hb.1
  have h1 : {t | atomBid n 1 t ≤ b} = Set.Iic (b * (n + 1) / n) := by
    ext t
    change (n : ℝ) * t / (n + 1) ≤ b ↔ t ≤ b * (n + 1) / n
    rw [div_le_iff₀ (by positivity), le_div_iff₀ hn', mul_comm t]
  rw [h1, h.2.eq ⟨by positivity, by rw [div_le_iff₀ hn']; nlinarith [hb.2]⟩, atomF₂]
  congr 2
  field_simp

/-- A bid wins at most against the bids that are not higher. -/
theorem win_le_cdf {ν : Measure ℝ} [IsProbabilityMeasure ν] {g : ℝ → ℝ} (hg : AEMeasurable g ν)
    (b : ℝ) : ν.real {t | g t < b} + 1 / 2 * ν.real {t | g t = b} ≤ ν.real {t | g t ≤ b} ∧
      (ν.real {t | g t = b} = 0 →
        ν.real {t | g t < b} + 1 / 2 * ν.real {t | g t = b} = ν.real {t | g t ≤ b}) := by
  have h1 : ν.real {t | g t ≤ b} = ν.real {t | g t < b} + ν.real {t | g t = b} := by
    have h2 : NullMeasurableSet {t | g t = b} ν :=
      hg.nullMeasurableSet_preimage (measurableSet_singleton b)
    rw [← measureReal_union₀ h2 (Disjoint.aedisjoint (Set.disjoint_left.2 fun t a c => by
      exact absurd c (ne_of_lt a)))]
    congr 1
    ext t; exact le_iff_lt_or_eq (a := g t) (b := b)
  have h2 := measureReal_nonneg (μ := ν) (s := {t | g t = b})
  constructor
  · linarith
  · intro h3; rw [h1, h3]; ring

theorem atomFamily_win_one_le (hn : 0 < n) (h : IsAtomFamily n μ) {b : ℝ} (hb : 0 ≤ b) :
    (μ 0).real {t | atomBid n 0 t ≤ b} ≤ (b / n) ^ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases le_or_gt b n with h1 | h1
  · exact (atomFamily_bidCdf_one h ⟨hb, h1⟩).le
  · exact measureReal_le_one.trans (one_le_pow₀ ((one_le_div hn').2 h1.le))

theorem atomFamily_win_two_le (hn : 0 < n) (h : IsAtomFamily n μ) {b : ℝ} (hb : 0 ≤ b) :
    (μ 1).real {t | atomBid n 1 t ≤ b} ≤ Real.exp (b - n) := by
  rcases le_or_gt b n with h1 | h1
  · exact (atomFamily_bidCdf_two hn h ⟨hb, h1⟩).le
  · exact measureReal_le_one.trans (Real.one_le_exp (by linarith))

/-- The payoff of bidder 1 with value `x` from a bid `b ∈ (0, n]` is `e^{b - n} (x - b)`. -/
theorem atomFamily_payoff_one (hn : 0 < n) (h : IsAtomFamily n μ) (x : ℝ) {b : ℝ}
    (hb : b ∈ Set.Ioc 0 (n : ℝ)) :
    (firstPrice (Fin 2) 0).interimPayoff μ (atomBid n) 0 x b = Real.exp (b - n) * (x - b) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb1 := hb.1
  rw [firstPrice_interimPayoff_two (atomBid_aemeasurable n) 0 x hb1.le, rival_zero,
    (win_le_cdf (atomBid_aemeasurable n 1) b).2, atomFamily_bidCdf_two hn h ⟨hb1.le, hb.2⟩]
  have h1 : {t | atomBid n 1 t = b} = {b * (n + 1) / n} := by
    ext t
    change (n : ℝ) * t / (n + 1) = b ↔ t = b * (n + 1) / n
    rw [div_eq_iff (by positivity), eq_div_iff hn'.ne', mul_comm t]
  rw [h1]
  exact h.2.singleton (atomF₂_continuous n).continuousOn (by positivity)
    (by rw [div_le_iff₀ hn']; nlinarith [hb.2])

/-- The payoff of bidder 2 with value `x` from a bid `b ∈ (0, n]` is `(b/n)ⁿ (x - b)`. -/
theorem atomFamily_payoff_two (h : IsAtomFamily n μ) (x : ℝ) {b : ℝ}
    (hb : b ∈ Set.Ioc 0 (n : ℝ)) :
    (firstPrice (Fin 2) 0).interimPayoff μ (atomBid n) 1 x b = (b / n) ^ n * (x - b) := by
  rw [firstPrice_interimPayoff_two (atomBid_aemeasurable n) 1 x hb.1.le, rival_one,
    (win_le_cdf (atomBid_aemeasurable n 0) b).2, atomFamily_bidCdf_one h ⟨hb.1.le, hb.2⟩]
  have h1 : {t | atomBid n 0 t = b} = {b + 1} := by
    ext t; change t - 1 = b ↔ t = b + 1; exact sub_eq_iff_eq_add
  rw [h1]
  exact h.1.singleton (atomF₁_continuous n).continuousOn (by linarith [hb.1]) (by linarith [hb.2])

/-- **The strategies are an equilibrium**: no bid gives bidder 1 more at a value in `(1, n + 1]`,
and no bid gives bidder 2 more at a value in `[0, n + 1]`. -/
theorem atomFamily_isEq (hn : 0 < n) (h : IsAtomFamily n μ) :
    IsAsymmetricEq (firstPrice (Fin 2) 0) μ ![Set.Ioc 1 ((n : ℝ) + 1), Set.Icc 0 ((n : ℝ) + 1)]
      (atomBid n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [isAsymmetricEq_iff (firstPrice_isMeasurable 0) (atomBid_aemeasurable n)]
  intro i
  fin_cases i
  · intro x hx b
    change x ∈ Set.Ioc 1 ((n : ℝ) + 1) at hx
    change _ ≤ (firstPrice (Fin 2) 0).interimPayoff μ (atomBid n) 0 x (x - 1)
    rw [atomFamily_payoff_one hn h x ⟨by linarith [hx.1], by linarith [hx.2]⟩]
    have hV : 0 < Real.exp (x - 1 - n) * (x - (x - 1)) :=
      mul_pos (Real.exp_pos _) (by linarith)
    rcases lt_or_ge b 0 with hb | hb
    · change (firstPrice (Fin 2) 0).interimPayoff μ (atomBid n) 0 x b ≤ _
      rw [firstPrice_interimPayoff_out _ _ _ hb]; exact hV.le
    change (firstPrice (Fin 2) 0).interimPayoff μ (atomBid n) 0 x b ≤ _
    rw [firstPrice_interimPayoff_two (atomBid_aemeasurable n) 0 x hb, rival_zero]
    have h1 := (win_le_cdf (ν := μ 1) (atomBid_aemeasurable n 1) b).1
    rcases le_or_gt b x with hbx | hbx
    · refine (mul_le_mul_of_nonneg_right (h1.trans (atomFamily_win_two_le hn h hb))
        (sub_nonneg.2 hbx)).trans ?_
      have h2 := Real.add_one_le_exp (x - b - 1)
      calc Real.exp (b - n) * (x - b) ≤ Real.exp (b - n) * Real.exp (x - b - 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
        _ = Real.exp (x - 1 - n) * (x - (x - 1)) := by
            rw [← Real.exp_add, sub_sub_cancel, mul_one]; congr 1; ring
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)).trans hV.le
  · intro x hx b
    change x ∈ Set.Icc 0 ((n : ℝ) + 1) at hx
    have hx0 := hx.1
    change (firstPrice (Fin 2) 0).interimPayoff μ (atomBid n) 1 x b ≤
      (firstPrice (Fin 2) 0).interimPayoff μ (atomBid n) 1 x (n * x / (n + 1))
    have hval : (firstPrice (Fin 2) 0).interimPayoff μ (atomBid n) 1 x (n * x / (n + 1)) =
        (n * x / (n + 1) / n) ^ n * (x - n * x / (n + 1)) := by
      rcases hx0.eq_or_lt with h1 | h1
      · rw [← h1, firstPrice_interimPayoff_two (atomBid_aemeasurable n) 1 0 (by simp)]; simp
      · exact atomFamily_payoff_two h x ⟨by positivity, by
          rw [div_le_iff₀ (by positivity)]; exact mul_le_mul_of_nonneg_left hx.2 hn'.le⟩
    have hxc : 0 ≤ x - n * x / (n + 1) := by
      have : x - n * x / (n + 1) = x / (n + 1) := by field_simp; ring
      rw [this]; positivity
    have hV : 0 ≤ (n * x / (n + 1) / n) ^ n * (x - n * x / (n + 1)) :=
      mul_nonneg (by positivity) hxc
    rw [hval]
    rcases lt_or_ge b 0 with hb | hb
    · rw [firstPrice_interimPayoff_out _ _ _ hb]; exact hV
    rw [firstPrice_interimPayoff_two (atomBid_aemeasurable n) 1 x hb, rival_one]
    have h1 := (win_le_cdf (ν := μ 0) (atomBid_aemeasurable n 0) b).1
    rcases le_or_gt b x with hbx | hbx
    · refine (mul_le_mul_of_nonneg_right (h1.trans (atomFamily_win_one_le hn h hb))
        (sub_nonneg.2 hbx)).trans ?_
      rw [div_pow, div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (pow_mul_sub_le hn hx0 hb) (by positivity)
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)).trans hV

/-- The size of the atom of the second value at `0` is `e⁻ⁿ`, and all bids of bidder 2 below `0`
have probability zero. -/
theorem atomFamily_atom (h : IsAtomFamily n μ) :
    (μ 1).real {t | atomBid n 1 t < 0} = 0 ∧
      (μ 1).real {t | atomBid n 1 t = 0} = Real.exp (-n) := by
  have h1 : (μ 1).real {t | atomBid n 1 t < 0} = 0 := by
    rw [measureReal_eq_zero_iff, measure_eq_zero_iff_ae_notMem]
    filter_upwards [h.2.ae_mem (by positivity) (atomF₂_top n)] with t ht
    have ht0 := ht.1
    change ¬ ((n : ℝ) * t / (n + 1) < 0)
    exact not_lt.2 (by positivity)
  refine ⟨h1, ?_⟩
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h2 : {t | atomBid 0 1 t = 0} = Set.univ := by
      ext t; simp [atomBid]
    rw [h2]; simp
  have h2 := win_le_cdf (ν := μ 1) (atomBid_aemeasurable n 1) 0
  have h3 := atomFamily_bidCdf_two hn h (b := 0) ⟨le_rfl, by positivity⟩
  have h4 : (μ 1).real {t | atomBid n 1 t ≤ 0} =
      (μ 1).real {t | atomBid n 1 t < 0} + (μ 1).real {t | atomBid n 1 t = 0} := by
    have h5 : NullMeasurableSet {t | atomBid n 1 t = 0} (μ 1) :=
      (atomBid_aemeasurable n 1).nullMeasurableSet_preimage (measurableSet_singleton 0)
    rw [← measureReal_union₀ h5 (Disjoint.aedisjoint (Set.disjoint_left.2 fun t a c => by
      exact absurd c (ne_of_lt a)))]
    congr 1
    ext t; exact le_iff_lt_or_eq (a := atomBid n 1 t) (b := 0)
  rw [h3, h1, zero_add, zero_sub] at h4
  exact h4.symm

/-- **At the lowest value `x_1 = 1` bidder 1 has no optimal bid**: every bid yields less than `e⁻ⁿ`,
and small positive bids yield nearly that much. In particular the bid `β_1(1) = 0`, which ties with
the atom of the rival's bids, is not optimal. -/
theorem atomFamily_no_best_reply (hn : 0 < n) (h : IsAtomFamily n μ) (b : ℝ) :
    ∃ b', (firstPrice (Fin 2) 0).interimPayoff μ (atomBid n) 0 1 b <
      (firstPrice (Fin 2) 0).interimPayoff μ (atomBid n) 0 1 b' := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlt : (firstPrice (Fin 2) 0).interimPayoff μ (atomBid n) 0 1 b < Real.exp (-n) := by
    have hE := Real.exp_pos (-(n : ℝ))
    rcases lt_trichotomy b 0 with hb | hb | hb
    · rw [firstPrice_interimPayoff_out _ _ _ hb]; exact hE
    · obtain ⟨h1, h2⟩ := atomFamily_atom h
      rw [hb, firstPrice_interimPayoff_two (atomBid_aemeasurable n) 0 1 le_rfl, rival_zero, h1, h2]
      linarith
    · rw [firstPrice_interimPayoff_two (atomBid_aemeasurable n) 0 1 hb.le, rival_zero]
      have h1 := (win_le_cdf (ν := μ 1) (atomBid_aemeasurable n 1) b).1
      rcases le_or_gt b 1 with hb1 | hb1
      · refine (mul_le_mul_of_nonneg_right (h1.trans (atomFamily_win_two_le hn h hb.le))
          (sub_nonneg.2 hb1)).trans_lt ?_
        have h2 := Real.add_one_lt_exp (neg_ne_zero.2 hb.ne')
        calc Real.exp (b - n) * (1 - b) < Real.exp (b - n) * Real.exp (-b) :=
              mul_lt_mul_of_pos_left (by linarith) (Real.exp_pos _)
          _ = Real.exp (-n) := by rw [← Real.exp_add]; congr 1; ring
      · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)).trans_lt hE
  have hlim : Tendsto (fun c : ℝ => Real.exp (c - n) * (1 - c)) (𝓝[>] 0)
      (𝓝 (Real.exp (0 - n) * (1 - 0))) := by
    have hc : Continuous fun c : ℝ => Real.exp (c - n) * (1 - c) := by fun_prop
    exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [zero_sub, sub_zero, mul_one] at hlim
  obtain ⟨c, hc, hc1⟩ := ((hlim.eventually (lt_mem_nhds hlt)).and (Ioo_mem_nhdsGT hn')).exists
  exact ⟨c, by rwa [atomFamily_payoff_one hn h 1 ⟨hc1.1, hc1.2.le⟩]⟩

/-! ### Revenue -/

/-- The bids are in `[0, n]`. -/
theorem atomBid_ae_mem (hn : 0 < n) (h : IsAtomFamily n μ) (i : Fin 2) :
    ∀ᵐ t ∂(μ i), 0 ≤ atomBid n i t ∧ atomBid n i t ≤ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  fin_cases i
  · filter_upwards [h.1.ae_mem (by linarith) (atomF₁_top hn)] with t ht
    change 0 ≤ t - 1 ∧ t - 1 ≤ n
    constructor <;> linarith [ht.1, ht.2]
  · filter_upwards [h.2.ae_mem (by linarith) (atomF₂_top n)] with t ht
    have ht0 := ht.1
    change 0 ≤ (n : ℝ) * t / (n + 1) ∧ (n : ℝ) * t / (n + 1) ≤ n
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left ht.2 hn'.le

/-- The distribution of prices in the first-price auction: `L(p) = (p/n)ⁿ e^{p - n}` on `[0, n]`. -/
theorem atomFamily_first_cdf (hn : 0 < n) (h : IsAtomFamily n μ) {p : ℝ}
    (hp : p ∈ Set.Icc 0 (n : ℝ)) :
    (Measure.pi μ).real {y | max (atomBid n 0 (y 0)) (atomBid n 1 (y 1)) ≤ p} =
      (p / n) ^ n * Real.exp (p - n) := by
  rw [priceCdf_first, atomFamily_bidCdf_one h hp, atomFamily_bidCdf_two hn h hp]

/-- The distribution of prices in the second-price auction on `[0, n + 1]`. -/
theorem atomFamily_second_cdf (h : IsAtomFamily n μ) {p : ℝ}
    (hp : p ∈ Set.Icc 0 ((n : ℝ) + 1)) :
    (Measure.pi μ).real {y | min (y 0) (y 1) ≤ p} =
      if p < 1 then atomF₂ n p else atomF₁ n p + (1 - atomF₁ n p) * atomF₂ n p := by
  rw [priceCdf_second, h.2.eq hp]
  split_ifs with h1
  · rw [h.1 p, ite_eq_left h1]; ring
  · rw [h.1.eq ⟨not_lt.1 h1, hp.2⟩]; ring

/-- The expected revenue of the first-price auction. -/
theorem atomFamily_first_revenue (hn : 0 < n) (h : IsAtomFamily n μ) :
    (firstPrice (Fin 2) 0).expRevenue μ (atomBid n) =
      ∫ p in (0 : ℝ)..n, (1 - (p / n) ^ n * Real.exp (p - n)) := by
  have hn' : (0 : ℝ) ≤ n := by positivity
  rw [expRevenue_first (atomBid_aemeasurable n) hn' (atomBid_ae_mem hn h)]
  refine intervalIntegral.integral_congr fun p hp => ?_
  rw [Set.uIcc_of_le hn'] at hp
  simp only [atomFamily_bidCdf_one h hp, atomFamily_bidCdf_two hn h hp]

/-- The expected revenue of the second-price auction. -/
theorem atomFamily_second_revenue (hn : 0 < n) (h : IsAtomFamily n μ) :
    (secondPrice (Fin 2) 0).expRevenue μ (fun _ x => x) =
      (∫ p in (0 : ℝ)..1, (1 - atomF₂ n p)) +
        ∫ p in (1 : ℝ)..n + 1, (1 - atomF₁ n p) * (1 - atomF₂ n p) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 := h.1.ae_mem (by linarith) (atomF₁_top hn)
  have h1 := h.2.ae_mem (by linarith) (atomF₂_top n)
  have hae : ∀ i, ∀ᵐ t ∂(μ i), 0 ≤ t := fun i => by
    fin_cases i
    · exact h0.mono fun t ht => by linarith [ht.1]
    · exact h1.mono fun t ht => ht.1
  set g : ℝ → ℝ := fun p => 1 - ((μ 0).real (Set.Iic p) + (μ 1).real (Set.Iic p) -
    (μ 0).real (Set.Iic p) * (μ 1).real (Set.Iic p)) with hg
  have c1 : Continuous fun p => 1 - atomF₂ n p := continuous_const.sub (atomF₂_continuous n)
  have c2 : Continuous fun p => (1 - atomF₁ n p) * (1 - atomF₂ n p) :=
    (continuous_const.sub (atomF₁_continuous n)).mul c1
  have e1 : ∀ p ∈ Set.Ioo (0 : ℝ) 1, g p = 1 - atomF₂ n p := fun p hp => by
    simp only [hg]
    rw [h.1 p, ite_eq_left hp.2, h.2.eq ⟨hp.1.le, by linarith [hp.2]⟩]; ring
  have e2 : ∀ p ∈ Set.Ioo (1 : ℝ) (n + 1), g p = (1 - atomF₁ n p) * (1 - atomF₂ n p) :=
    fun p hp => by
    simp only [hg]
    rw [h.1.eq ⟨hp.1.le, hp.2.le⟩, h.2.eq ⟨by linarith [hp.1], hp.2.le⟩]; ring
  have i1 : IntervalIntegrable g volume 0 1 := by
    refine (c1.intervalIntegrable 0 1).congr_ae ?_
    rw [Set.uIoc_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp using (e1 p hp).symm
  have i2 : IntervalIntegrable g volume 1 (n + 1) := by
    refine (c2.intervalIntegrable 1 (n + 1)).congr_ae ?_
    rw [Set.uIoc_of_le (by linarith), ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp using (e2 p hp).symm
  rw [expRevenue_second (M := (n : ℝ) + 1) (by positivity) hae 1 (h1.mono fun t ht => ht.2)]
  change ∫ p in (0 : ℝ)..n + 1, g p = _
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    intervalIntegral.integral_congr_Ioo_of_le zero_le_one e1,
    intervalIntegral.integral_congr_Ioo_of_le (by linarith) e2]

end Krishna.Extensions
