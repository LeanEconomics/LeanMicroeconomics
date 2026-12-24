import KrishnaInterdependentValues.SealedBidGames
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import KrishnaInterdependentValues.TwoBidderBeliefs
import KrishnaPrivateValues.RevenueComparison
import KrishnaEnglishEfficiency.ValuationExamples
import KrishnaEnglishEfficiency.PrivateBidders
import Mathlib.Order.Hom.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import KrishnaPrivateValues.FirstPrice
import KrishnaPrivateValues.SecondPrice
import KrishnaFoundations.FourFunctions
import KrishnaPrivateValues.EntryFees
import KrishnaInterdependentValues.FirstPriceEquilibrium
import KrishnaInterdependentValues.IndependentSignals
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Signals uniform on the unit interval

Tools for the numerical examples of Krishna, *Auction Theory*, Chapter 8.

* `unitLaw`: the uniform distribution on `[0, 1]`; `unitSignals`: independent uniform signals.
* `integral_cube`, `integral_square`: expectations over three or two independent uniform signals as
  iterated integrals.
* `integral_of_cdf`: the expectation of a bounded variable from its distribution function.
* `integral_cut`, `integral_quartic`, `integral_max`: exact integrals of piecewise polynomials.
-/

namespace Krishna.Asymmetries

open MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

/-- The uniform distribution on `[0, 1]`. -/
noncomputable def unitLaw : Measure ℝ := volume.restrict (Set.Icc 0 1)

theorem isProbabilityMeasure_unitLaw : IsProbabilityMeasure unitLaw :=
  ⟨by rw [unitLaw, Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩

/-- Independent signals, uniform on `[0, 1]`. -/
noncomputable def unitSignals (n : ℕ) : SignalStructure fun _ : Fin n => ℝ :=
  have := isProbabilityMeasure_unitLaw
  SignalStructure.indep fun _ : Fin n => unitLaw

/-- The joint law of `n` independent uniform signals. -/
noncomputable def cubeLaw (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => unitLaw

theorem unitSignals_prior (n : ℕ) : (unitSignals n).prior = cubeLaw n := rfl

theorem isProbabilityMeasure_cubeLaw (n : ℕ) : IsProbabilityMeasure (cubeLaw n) := by
  have := isProbabilityMeasure_unitLaw
  exact inferInstanceAs (IsProbabilityMeasure (Measure.pi _))

theorem integral_unitLaw (g : ℝ → ℝ) : ∫ x, g x ∂unitLaw = ∫ x in (0 : ℝ)..1, g x := by
  rw [unitLaw, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]

/-- Each signal has the uniform distribution. -/
theorem ae_cubeLaw {n : ℕ} (j : Fin n) {p : ℝ → Prop} (h : ∀ᵐ t ∂unitLaw, p t) :
    ∀ᵐ x ∂(cubeLaw n), p (x j) := by
  have := isProbabilityMeasure_unitLaw
  exact ae_pi_of_ae (μ := fun _ : Fin n => unitLaw) h

theorem ae_unitLaw_mem : ∀ᵐ t ∂unitLaw, t ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc

theorem ae_unitLaw_ne (c : ℝ) : ∀ᵐ t ∂unitLaw, t ≠ c :=
  ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) c))

/-- With probability one all signals lie in `[0, 1]`. -/
theorem ae_cubeLaw_mem (n : ℕ) : ∀ᵐ x ∂(cubeLaw n), ∀ j, x j ∈ Set.Icc (0 : ℝ) 1 :=
  ae_all_iff.2 fun j => ae_cubeLaw j ae_unitLaw_mem

/-- With probability one a signal differs from a given number. -/
theorem ae_cubeLaw_ne {n : ℕ} (j : Fin n) (c : ℝ) : ∀ᵐ x ∂(cubeLaw n), x j ≠ c :=
  ae_cubeLaw j (ae_unitLaw_ne c)

/-- The joint law is Lebesgue measure on the unit cube. -/
theorem cubeLaw_eq_restrict (n : ℕ) : cubeLaw n = (volume : Measure (Fin n → ℝ)).restrict
    (Set.univ.pi fun _ => Set.Icc 0 1) := by
  rw [volume_pi, Measure.restrict_pi_pi]; rfl

/-- Every open set that contains an interior point of the cube has positive probability. -/
theorem cubeLaw_pos {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U) {x : Fin n → ℝ} (hx : x ∈ U)
    (h01 : ∀ j, x j ∈ Set.Ioo (0 : ℝ) 1) : 0 < cubeLaw n U := by
  have hV : IsOpen (Set.univ.pi fun _ : Fin n => Set.Ioo (0 : ℝ) 1) :=
    isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have h1 : 0 < (volume : Measure (Fin n → ℝ)) (U ∩ Set.univ.pi fun _ => Set.Ioo 0 1) :=
    (hU.inter hV).measure_pos volume ⟨x, hx, fun j _ => h01 j⟩
  rw [cubeLaw_eq_restrict, Measure.restrict_apply hU.measurableSet]
  refine h1.trans_le (measure_mono (Set.inter_subset_inter_right _ ?_))
  exact Set.pi_mono fun _ _ => Set.Ioo_subset_Icc_self

/-- With probability one a nontrivial linear combination of the signals is not zero. -/
theorem ae_cubeLaw_linear {n : ℕ} {c : Fin n → ℝ} (h : c ≠ 0) :
    ∀ᵐ x ∂(cubeLaw n), ∑ i, c i * x i ≠ 0 := by
  let ℓ : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => ∑ i, c i * x i
      map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a x => by simp [Finset.mul_sum, mul_left_comm] }
  have h0 : ℓ ≠ 0 := fun hc => h <| funext fun j => by
    have h1 : ∑ i, c i * (Pi.single j 1 : Fin n → ℝ) i = 0 :=
      LinearMap.congr_fun hc (Pi.single j 1)
    simpa [Pi.single_apply] using h1
  have h1 : (volume : Measure (Fin n → ℝ)) (LinearMap.ker ℓ) = 0 :=
    Measure.addHaar_submodule _ _ fun hc => h0 (LinearMap.ker_eq_top.1 hc)
  rw [cubeLaw_eq_restrict]
  refine ae_restrict_of_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with x hx h0
  exact hx h0

/-- A function that is bounded on the cube is integrable. -/
theorem integrable_cubeLaw {n : ℕ} {g : (Fin n → ℝ) → ℝ} (hm : Measurable g) {C : ℝ}
    (hC : ∀ x, (∀ j, x j ∈ Set.Icc (0 : ℝ) 1) → |g x| ≤ C) : Integrable g (cubeLaw n) := by
  have := isProbabilityMeasure_cubeLaw n
  exact (integrable_const C).mono' hm.aestronglyMeasurable
    ((ae_cubeLaw_mem n).mono fun x hx => hC x hx)

/-- Integrating over the first signal last. -/
theorem integral_cubeLaw_succ {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ}
    (hg : Integrable g (cubeLaw (n + 1))) :
    ∫ x, g x ∂(cubeLaw (n + 1)) = ∫ a in (0 : ℝ)..1, ∫ y, g (Fin.cons a y) ∂(cubeLaw n) ∧
      ∀ᵐ a ∂unitLaw, Integrable (fun y => g (Fin.cons a y)) (cubeLaw n) := by
  have := isProbabilityMeasure_unitLaw
  have := isProbabilityMeasure_cubeLaw n
  have mp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0)
      (cubeLaw (n + 1)) (unitLaw.prod (cubeLaw n)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => unitLaw) 0
  have e : ∀ x : Fin (n + 1) → ℝ,
      (fun p : ℝ × (Fin n → ℝ) => g (Fin.cons p.1 p.2))
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 x) = g x := fun x => by
    change g (Fin.cons (x 0) (Fin.tail x)) = g x
    rw [Fin.cons_self_tail]
  have hi : Integrable (fun p : ℝ × (Fin n → ℝ) => g (Fin.cons p.1 p.2))
      (unitLaw.prod (cubeLaw n)) := by
    refine (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).1 ?_
    exact hg.congr (.of_forall fun x => (e x).symm)
  refine ⟨?_, hi.prod_right_ae⟩
  rw [← integral_unitLaw, ← integral_prod _ hi,
    ← mp.integral_comp (MeasurableEquiv.measurableEmbedding _)]
  exact integral_congr_ae (.of_forall fun x => (e x).symm)

theorem integral_cubeLaw_one (g : (Fin 1 → ℝ) → ℝ) :
    ∫ x, g x ∂(cubeLaw 1) = ∫ a in (0 : ℝ)..1, g ![a] := by
  have := isProbabilityMeasure_unitLaw
  rw [← integral_unitLaw]
  have mp := measurePreserving_funUnique unitLaw (Fin 1)
  rw [← mp.integral_comp (MeasurableEquiv.measurableEmbedding _)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change g x = g ![x default]
  congr 1
  funext i
  rw [Subsingleton.elim i default]
  rfl

/-- **Expectations over two uniform signals** as iterated integrals. -/
theorem integral_square {g : (Fin 2 → ℝ) → ℝ} (hg : Integrable g (cubeLaw 2)) :
    ∫ x, g x ∂(cubeLaw 2) = ∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, g ![a, b] := by
  rw [(integral_cubeLaw_succ hg).1]
  refine intervalIntegral.integral_congr fun a _ => ?_
  exact integral_cubeLaw_one _

/-- **Expectations over three uniform signals** as iterated integrals. -/
theorem integral_cube {g : (Fin 3 → ℝ) → ℝ} (hg : Integrable g (cubeLaw 3)) :
    ∫ x, g x ∂(cubeLaw 3) =
      ∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, ∫ c in (0 : ℝ)..1, g ![a, b, c] := by
  obtain ⟨h1, h2⟩ := integral_cubeLaw_succ hg
  rw [h1, ← integral_unitLaw, ← integral_unitLaw]
  refine integral_congr_ae ?_
  filter_upwards [h2] with a ha
  exact integral_square ha

/-- **The expectation from the distribution function**: if `0 ≤ X ≤ M` almost surely and `L` is the
distribution function of `X` on `[0, M]`, then `E[X] = ∫₀ᴹ (1 - L)`. -/
theorem integral_of_cdf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hm : Measurable X) {M : ℝ} (hM : 0 ≤ M) (h : ∀ᵐ x ∂μ, X x ∈ Set.Icc 0 M)
    {L : ℝ → ℝ} (hL : ∀ p ∈ Set.Icc 0 M, μ.real {x | X x ≤ p} = L p) :
    ∫ x, X x ∂μ = ∫ p in (0 : ℝ)..M, (1 - L p) := by
  have hint : Integrable X μ := (integrable_const M).mono' hm.aestronglyMeasurable
    (h.mono fun x hx => by rw [Real.norm_of_nonneg hx.1]; exact hx.2)
  rw [hint.integral_eq_integral_meas_lt (h.mono fun x hx => hx.1),
    intervalIntegral.integral_of_le hM]
  have h1 : ∫ t in Set.Ioi (0 : ℝ), μ.real {a | t < X a} =
      ∫ t in Set.Ioc 0 M, μ.real {a | t < X a} := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Set.Ioc 0 M)
      measurableSet_Ioi (fun t (ht : t ∈ Set.Ioc 0 M) => ht.1) fun t ht => ?_
    have h2 : M < t := not_le.1 fun hc => ht.2 ⟨ht.1, hc⟩
    refine (measureReal_eq_zero_iff).2 (measure_eq_zero_iff_ae_notMem.2 ?_)
    exact h.mono fun x hx hc => absurd (hx.2.trans h2.le) (not_le.2 hc)
  rw [h1]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  rw [← hL t ⟨ht.1.le, ht.2⟩, ← probReal_compl_eq_one_sub (measurableSet_le hm measurable_const)]
  congr 1
  ext x
  simp

/-- The payoff after a deviation is a measurable function of the signals. -/
theorem measurable_deviation {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Format ι}
    (hA : A.IsMeasurable) {β : ι → ℝ → ℝ} (hβ : ∀ j, Measurable (β j)) {V : (ι → ℝ) → ℝ}
    (hV : Measurable V) (i : ι) (b : ℝ) :
    Measurable fun x : ι → ℝ =>
      A.payoff (Function.update (fun j => β j (x j)) i b) i (V x) := by
  have h1 : Measurable fun x : ι → ℝ => (fun j => β j (x j) : ι → ℝ) :=
    measurable_pi_iff.2 fun l => (hβ l).comp (measurable_pi_apply l)
  have h2 : Measurable fun x : ι → ℝ => Function.update (fun j => β j (x j)) i b :=
    measurable_update_left.comp h1
  have h3 := (hA.payoff i).comp (h2.prodMk hV)
  exact h3

/-! ### Piecewise polynomials -/

/-- The integral over `[0, 1]` of a function that vanishes above `A`. -/
theorem integral_cut {f g : ℝ → ℝ} {A : ℝ} (h0 : 0 ≤ A) (h1 : A ≤ 1)
    (hf : ∀ z, 0 < z → z < A → f z = g z) (hf0 : ∀ z, A < z → z < 1 → f z = 0) :
    ∫ z in (0 : ℝ)..1, f z = ∫ z in (0 : ℝ)..A, g z := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le h0,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
    ← Set.inter_eq_self_of_subset_right (Set.Ioo_subset_Ioo_right h1),
    ← setIntegral_indicator measurableSet_Ioo]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) A)] with z hne hz
  rcases lt_trichotomy z A with h | h | h
  · rw [Set.indicator_of_mem (show z ∈ Set.Ioo 0 A from ⟨hz.1, h⟩), hf z hz.1 h]
  · exact absurd h hne
  · rw [Set.indicator_of_notMem fun hc => lt_asymm h hc.2, hf0 z h hz.2]

/-- The integral of a polynomial of degree four. -/
theorem integral_quartic (c₀ c₁ c₂ c₃ c₄ a b : ℝ) :
    ∫ x in a..b, (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4) =
      c₀ * (b - a) + c₁ * (b ^ 2 - a ^ 2) / 2 + c₂ * (b ^ 3 - a ^ 3) / 3 +
        c₃ * (b ^ 4 - a ^ 4) / 4 + c₄ * (b ^ 5 - a ^ 5) / 5 := by
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ => c₀ * x + c₁ * x ^ 2 / 2 + c₂ * x ^ 3 / 3 +
      c₃ * x ^ 4 / 4 + c₄ * x ^ 5 / 5)
      (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4) x := fun x _ => by
    have h1 := (hasDerivAt_id x).const_mul c₀
    have h2 := ((hasDerivAt_pow 2 x).const_mul c₁).div_const 2
    have h3 := ((hasDerivAt_pow 3 x).const_mul c₂).div_const 3
    have h4 := ((hasDerivAt_pow 4 x).const_mul c₃).div_const 4
    have h5 := ((hasDerivAt_pow 5 x).const_mul c₄).div_const 5
    refine ((((h1.add h2).add h3).add h4).add h5).congr_deriv ?_
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- `integral_quartic` for a function that agrees with a polynomial on the interval. -/
theorem integral_eq_quartic {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (c₀ c₁ c₂ c₃ c₄ : ℝ)
    (hf : ∀ x, a < x → x < b → f x = c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4) :
    ∫ x in a..b, f x = c₀ * (b - a) + c₁ * (b ^ 2 - a ^ 2) / 2 + c₂ * (b ^ 3 - a ^ 3) / 3 +
      c₃ * (b ^ 4 - a ^ 4) / 4 + c₄ * (b ^ 5 - a ^ 5) / 5 := by
  rw [← integral_quartic, intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun x hx => hf x hx.1 hx.2

/-- A function on `[a, b]` that is given by two polynomials, one on each side of `m`. -/
theorem integral_two_quartics {f : ℝ → ℝ} {a m b : ℝ} (h1 : a ≤ m) (h2 : m ≤ b)
    (c₀ c₁ c₂ c₃ c₄ d₀ d₁ d₂ d₃ d₄ : ℝ)
    (hf : ∀ x, a < x → x < m → f x = c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4)
    (hf' : ∀ x, m < x → x < b → f x = d₀ + d₁ * x + d₂ * x ^ 2 + d₃ * x ^ 3 + d₄ * x ^ 4) :
    ∫ x in a..b, f x = (c₀ * (m - a) + c₁ * (m ^ 2 - a ^ 2) / 2 + c₂ * (m ^ 3 - a ^ 3) / 3 +
        c₃ * (m ^ 4 - a ^ 4) / 4 + c₄ * (m ^ 5 - a ^ 5) / 5) +
      (d₀ * (b - m) + d₁ * (b ^ 2 - m ^ 2) / 2 + d₂ * (b ^ 3 - m ^ 3) / 3 +
        d₃ * (b ^ 4 - m ^ 4) / 4 + d₄ * (b ^ 5 - m ^ 5) / 5) := by
  have key : ∀ (u v : ℝ) (e₀ e₁ e₂ e₃ e₄ : ℝ), u ≤ v →
      (∀ x, u < x → x < v → f x = e₀ + e₁ * x + e₂ * x ^ 2 + e₃ * x ^ 3 + e₄ * x ^ 4) →
      IntervalIntegrable f volume u v := fun u v e₀ e₁ e₂ e₃ e₄ huv h => by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le huv]
    refine IntegrableOn.congr_fun (f := fun x => e₀ + e₁ * x + e₂ * x ^ 2 + e₃ * x ^ 3 + e₄ * x ^ 4)
      ?_ (fun x hx => (h x hx.1 hx.2).symm) measurableSet_Ioo
    exact ((by fun_prop : Continuous fun x : ℝ => e₀ + e₁ * x + e₂ * x ^ 2 + e₃ * x ^ 3 +
      e₄ * x ^ 4).integrableOn_Icc (a := u) (b := v)).mono_set Set.Ioo_subset_Icc_self
  rw [← intervalIntegral.integral_add_adjacent_intervals (key a m _ _ _ _ _ h1 hf)
    (key m b _ _ _ _ _ h2 hf'), integral_eq_quartic h1 _ _ _ _ _ hf,
    integral_eq_quartic h2 _ _ _ _ _ hf']

/-- The integral of `max c z` over `[0, A]`. -/
theorem integral_max {c A : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ A) (V : ℝ) :
    ∫ z in (0 : ℝ)..A, (V - max c z) = V * A - (A ^ 2 + c ^ 2) / 2 := by
  rw [integral_two_quartics h0 h1 (V - c) 0 0 0 0 V (-1) 0 0 0
    (fun x _ hx => by rw [max_eq_left hx.le]; ring) fun x hx _ => by rw [max_eq_right hx.le]; ring]
  ring

end Krishna.Asymmetries

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The second-price auction with two bidders and interdependent values

Krishna, *Auction Theory*, §8.2, p. 118.

* `duel S v₁ v₂`: two bidders with signals `x` and `y` in `[0, ω]`, drawn from any joint
  distribution, and values `v₁(x, y)` and `v₂(x, y)`; the higher bid wins and pays the lower one.
  Ties are broken at random, and a negative bid means staying out.
* `duel_noRegret`: a test for ex post equilibria.
* `duel_undominated_iff`: a strategy with nonnegative bids is undominated, in the sense of
  Appendix F, if and only if at every signal the bid lies between the lowest and the highest value
  that the object can have given this signal.
* `claim_8_2_symmetric`: `β^II(x) = v₁(x, x)` is an ex post equilibrium of the symmetric auction.
* `claim_8_2_never_drops`, `claim_8_2_never_drops_dominated`: the equilibrium in which bidder 1
  never drops out, and why it uses a dominated strategy.
-/

namespace Krishna.Asymmetries

open MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

/-- The signals in `[0, ω]`. -/
abbrev Sig (ω : ℝ) : Type := Set.Icc (0 : ℝ) ω

/-- The lowest signal. -/
def sigLow {ω : ℝ} (hω : 0 ≤ ω) : Sig ω := ⟨0, le_rfl, hω⟩

/-- The highest signal. -/
def sigTop {ω : ℝ} (hω : 0 ≤ ω) : Sig ω := ⟨ω, hω, le_rfl⟩

theorem sigLow_le {ω : ℝ} (hω : 0 ≤ ω) (x : Sig ω) : sigLow hω ≤ x := x.2.1

theorem le_sigTop {ω : ℝ} (hω : 0 ≤ ω) (x : Sig ω) : x ≤ sigTop hω := x.2.2

/-- The profit in a second-price auction from the bid `b` against the bid `p`, if the object is
worth `V`. -/
noncomputable def duelProfit (b p V : ℝ) : ℝ := winShare b p * (V - max 0 p)

/-- **The second-price auction with two bidders** (Krishna, p. 118): bidder 1 has the signal `x`
and the value `v₁(x, y)`, and bidder 2 the signal `y` and the value `v₂(x, y)`. -/
noncomputable def duel {ω : ℝ} (S : SignalStructure fun _ : Fin 2 => Sig ω)
    (v₁ v₂ : Sig ω → Sig ω → ℝ) : IncompleteGame (fun _ : Fin 2 => ℝ) (fun _ : Fin 2 => Sig ω) where
  signals := S
  payoff i b x := (secondPrice (Fin 2) 0).payoff b i (![v₁ (x 0) (x 1), v₂ (x 0) (x 1)] i)

theorem secondPrice_two_payoff (b : Fin 2 → ℝ) (i : Fin 2) (V : ℝ) :
    (secondPrice (Fin 2) 0).payoff b i V = duelProfit (b i) (b i.rev) V := by
  rw [secondPrice_payoff, winProb_eq_winShare, highestRival_fin_two, sub_zero, sub_zero, duelProfit]

theorem duelProfit_neg {b : ℝ} (hb : b < 0) (p V : ℝ) : duelProfit b p V = 0 := by
  rw [duelProfit, winShare_of_neg hb, zero_mul]

theorem duelProfit_win {b p : ℝ} (hb : 0 ≤ b) (h : p < b) (V : ℝ) :
    duelProfit b p V = V - max 0 p := by rw [duelProfit, winShare_of_lt hb h, one_mul]

theorem duelProfit_lose {b p : ℝ} (h : b < p) (V : ℝ) : duelProfit b p V = 0 := by
  rw [duelProfit, winShare_of_gt h, zero_mul]

theorem duelProfit_tie {b : ℝ} (hb : 0 ≤ b) (V : ℝ) : duelProfit b b V = (V - b) / 2 := by
  rw [duelProfit, winShare_self hb, max_eq_right hb]; ring

/-- No bid yields more than the value less the price, or zero. -/
theorem duelProfit_le (b p V : ℝ) : duelProfit b p V ≤ max 0 (V - max 0 p) := by
  obtain ⟨h0, h1⟩ := winShare_mem b p
  rcases le_total 0 (V - max 0 p) with h | h
  · exact (mul_le_of_le_one_left h h1).trans (le_max_right _ _)
  · exact (mul_nonpos_of_nonneg_of_nonpos h0 h).trans (le_max_left _ _)

/-- The bid `V` is optimal when the object is worth `V ≥ 0`. -/
theorem duelProfit_value {p V : ℝ} (hV : 0 ≤ V) : duelProfit V p V = max 0 (V - max 0 p) := by
  rcases lt_trichotomy p V with h | rfl | h
  · rw [duelProfit_win hV h, max_eq_right (sub_nonneg.2 (max_le hV h.le))]
  · rw [duelProfit_tie hV, max_eq_right hV]; simp
  · rw [duelProfit_lose h, max_eq_left (sub_nonpos.2 (h.le.trans (le_max_right _ _)))]

variable {ω : ℝ} {S : SignalStructure fun _ : Fin 2 => Sig ω} {v₁ v₂ : Sig ω → Sig ω → ℝ}

theorem duel_payoff_one (b : Fin 2 → ℝ) (x : Fin 2 → Sig ω) :
    (duel S v₁ v₂).payoff 0 b x = duelProfit (b 0) (b 1) (v₁ (x 0) (x 1)) :=
  secondPrice_two_payoff b 0 _

theorem duel_payoff_two (b : Fin 2 → ℝ) (x : Fin 2 → Sig ω) :
    (duel S v₁ v₂).payoff 1 b x = duelProfit (b 1) (b 0) (v₂ (x 0) (x 1)) :=
  secondPrice_two_payoff b 1 _

/-- **A test for ex post equilibria**: with nonnegative bids nobody has regrets if at each pair of
signals the winner's value is at least the price, and the loser's value is at most the winner's
bid. In a tie both values have to equal the common bid. -/
theorem duel_noRegret {β₁ β₂ : Sig ω → ℝ} (h1 : ∀ x, 0 ≤ β₁ x) (h2 : ∀ y, 0 ≤ β₂ y)
    (hw : ∀ x y, β₂ y ≤ β₁ x → β₂ y ≤ v₁ x y ∧ v₂ x y ≤ β₁ x)
    (hl : ∀ x y, β₁ x ≤ β₂ y → β₁ x ≤ v₂ x y ∧ v₁ x y ≤ β₂ y) :
    (duel S v₁ v₂).NoRegret ![β₁, β₂] := by
  intro i x a
  have e0 : playAt (![β₁, β₂] : Fin 2 → Sig ω → ℝ) x 0 = β₁ (x 0) := rfl
  have e1 : playAt (![β₁, β₂] : Fin 2 → Sig ω → ℝ) x 1 = β₂ (x 1) := rfl
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
  · rw [duel_payoff_one, duel_payoff_one, Function.update_self,
      Function.update_of_ne (by decide), e0, e1]
    refine (duelProfit_le _ _ _).trans ?_
    rw [max_eq_right (h2 _)]
    rcases lt_trichotomy (β₂ (x 1)) (β₁ (x 0)) with h | h | h
    · rw [duelProfit_win (h1 _) h, max_eq_right (h2 _),
        max_eq_right (sub_nonneg.2 (hw _ _ h.le).1)]
    · have h3 := (hw _ _ h.le).1
      have h4 := (hl _ _ h.ge).2
      rw [h, duelProfit_tie (h1 _), le_antisymm h4 h3, h]; simp
    · rw [duelProfit_lose h, max_eq_left (sub_nonpos.2 (hl _ _ h.le).2)]
  · rw [duel_payoff_two, duel_payoff_two, Function.update_self,
      Function.update_of_ne (by decide), e0, e1]
    refine (duelProfit_le _ _ _).trans ?_
    rw [max_eq_right (h1 _)]
    rcases lt_trichotomy (β₁ (x 0)) (β₂ (x 1)) with h | h | h
    · rw [duelProfit_win (h2 _) h, max_eq_right (h1 _),
        max_eq_right (sub_nonneg.2 (hl _ _ h.le).1)]
    · have h3 := (hl _ _ h.le).1
      have h4 := (hw _ _ h.ge).2
      rw [h, duelProfit_tie (h2 _), le_antisymm h4 h3, h]; simp
    · rw [duelProfit_lose h, max_eq_left (sub_nonpos.2 (hw _ _ h.le).2)]

/-- Interim payoffs exist for bounded measurable values and measurable strategies. -/
theorem duel_interimIntegrable {C : ℝ} (hm1 : Measurable fun p : Sig ω × Sig ω => v₁ p.1 p.2)
    (hm2 : Measurable fun p : Sig ω × Sig ω => v₂ p.1 p.2) (hC1 : ∀ x y, |v₁ x y| ≤ C)
    (hC2 : ∀ x y, |v₂ x y| ≤ C) {β₁ β₂ : Sig ω → ℝ} (h1 : Measurable β₁) (h2 : Measurable β₂)
    {B : ℝ} (hB1 : ∀ x, |β₁ x| ≤ B) (hB2 : ∀ x, |β₂ x| ≤ B) :
    (duel S v₁ v₂).InterimIntegrable ![β₁, β₂] := by
  intro i t a
  have := ((duel S v₁ v₂).post_spec i).markov
  have hp : Measurable fun x : Fin 2 → Sig ω => (x 0, x 1) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hsh : Measurable fun q : ℝ × ℝ => winShare a q.1 * (q.2 - max 0 q.1) :=
    ((measurable_winShare a).comp measurable_fst).mul
      (measurable_snd.sub (measurable_const.max measurable_fst))
  have hbd : ∀ p V : ℝ, |p| ≤ B → |V| ≤ C → ‖duelProfit a p V‖ ≤ C + B := fun p V hp hV => by
    obtain ⟨h0, h3⟩ := winShare_mem a p
    rw [duelProfit, norm_mul, Real.norm_of_nonneg h0, Real.norm_eq_abs]
    have h5 : |max 0 p| ≤ |p| := by
      rcases le_total 0 p with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h, abs_zero]; exact abs_nonneg p
    have h6 : |V - max 0 p| ≤ C + B := (abs_sub _ _).trans (add_le_add hV (h5.trans hp))
    calc _ ≤ 1 * |V - max 0 p| := mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h6
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
  · have e : (duel S v₁ v₂).devPayoff ![β₁, β₂] 0 a =
        fun x => duelProfit a (β₂ (x 1)) (v₁ (x 0) (x 1)) := by
      funext x
      rw [IncompleteGame.devPayoff, duel_payoff_one, Function.update_self,
        Function.update_of_ne (by decide)]
      rfl
    rw [e]
    exact (integrable_const (C + B)).mono'
      (hsh.comp ((h2.comp (measurable_pi_apply 1)).prodMk (hm1.comp hp))).aestronglyMeasurable
      (.of_forall fun x => hbd _ _ (hB2 _) (hC1 _ _))
  · have e : (duel S v₁ v₂).devPayoff ![β₁, β₂] 1 a =
        fun x => duelProfit a (β₁ (x 0)) (v₂ (x 0) (x 1)) := by
      funext x
      rw [IncompleteGame.devPayoff, duel_payoff_two, Function.update_self,
        Function.update_of_ne (by decide)]
      rfl
    rw [e]
    exact (integrable_const (C + B)).mono'
      (hsh.comp ((h1.comp (measurable_pi_apply 0)).prodMk (hm2.comp hp))).aestronglyMeasurable
      (.of_forall fun x => hbd _ _ (hB1 _) (hC2 _ _))

/-! ### Dominated strategies -/

/-- If the object is never worth more than `h`, the bid `h` is at least as good as any higher bid,
and strictly better against bids in between. -/
theorem duelProfit_cap {h b p V : ℝ} (h0 : 0 ≤ h) (hb : h < b) (hV : V ≤ h) :
    duelProfit b p V ≤ duelProfit h p V ∧
      (h < p → p < b → duelProfit b p V < duelProfit h p V) := by
  have hb0 := h0.trans hb.le
  constructor
  · rcases lt_trichotomy p h with hp | rfl | hp
    · rw [duelProfit_win h0 hp, duelProfit_win hb0 (hp.trans hb)]
    · rw [duelProfit_win hb0 hb, duelProfit_tie h0, max_eq_right h0]; linarith
    · rw [duelProfit_lose hp]
      refine mul_nonpos_of_nonneg_of_nonpos (winShare_mem _ _).1 ?_
      have := le_max_right 0 p
      linarith
  · intro hp hpb
    rw [duelProfit_lose hp, duelProfit_win hb0 hpb, max_eq_right (h0.trans hp.le)]
    linarith

/-- If the object is always worth at least `l`, the bid `l` is at least as good as any lower bid,
and strictly better against bids in between. -/
theorem duelProfit_floor {l b p V : ℝ} (h0 : 0 ≤ b) (hb : b < l) (hV : l ≤ V) :
    duelProfit b p V ≤ duelProfit l p V ∧
      (b < p → p < l → duelProfit b p V < duelProfit l p V) := by
  have hl0 := h0.trans hb.le
  constructor
  · rcases lt_trichotomy p b with hp | rfl | hp
    · rw [duelProfit_win h0 hp, duelProfit_win hl0 (hp.trans hb)]
    · rw [duelProfit_win hl0 hb, duelProfit_tie h0, max_eq_right h0]; linarith
    · rw [duelProfit_lose hp]
      rcases lt_trichotomy p l with hp' | rfl | hp'
      · rw [duelProfit_win hl0 hp', max_eq_right (h0.trans hp.le)]; linarith
      · rw [duelProfit_tie hl0]; linarith
      · rw [duelProfit_lose hp']
  · intro hp hpl
    rw [duelProfit_lose hp, duelProfit_win hl0 hpl, max_eq_right (h0.trans hp.le)]
    linarith

/-- A bid between the lowest value `l` and the highest value `h` cannot be improved upon against
all rival bids, whatever the value turns out to be. -/
theorem duelProfit_between {l h b b' : ℝ} (hl : 0 ≤ l) (h1 : l ≤ b) (h2 : b ≤ h) (hne : b' ≠ b)
    (hall : ∀ p, duelProfit b p l ≤ duelProfit b' p l ∧ duelProfit b p h ≤ duelProfit b' p h) :
    ∀ p V, duelProfit b' p V ≤ duelProfit b p V ∨ V < 0 ∨ h < V := by
  have hb0 := hl.trans h1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rcases hb0.eq_or_lt with h0 | h0
    · -- the bid zero
      intro p V
      by_cases hV : V < 0
      · exact Or.inr (Or.inl hV)
      left
      rw [duelProfit_neg (by rw [h0]; exact hlt)]
      rw [← h0]
      rcases lt_trichotomy p 0 with hp | rfl | hp
      · rw [duelProfit_win le_rfl hp, max_eq_left hp.le]; linarith
      · rw [duelProfit_tie le_rfl]; linarith
      · rw [duelProfit_lose hp]
    · exfalso
      obtain ⟨p, hp1, hp2⟩ := exists_between (max_lt h0 hlt)
      have h3 := (hall p).2
      rw [duelProfit_win hb0 hp2, duelProfit_lose ((le_max_right _ _).trans_lt hp1),
        max_eq_right ((le_max_left _ _).trans hp1.le)] at h3
      linarith
  · exfalso
    obtain ⟨p, hp1, hp2⟩ := exists_between hgt
    have h3 := (hall p).1
    rw [duelProfit_lose hp1, duelProfit_win (hb0.trans hgt.le) hp2,
      max_eq_right (hb0.trans hp1.le)] at h3
    linarith

/-- **Undominated bids of bidder 1** (Krishna, pp. 118-119). A strategy with nonnegative bids is
undominated if and only if `v₁(x, 0) ≤ β₁(x) ≤ v₁(x, ω)` for all `x`. -/
theorem duel_undominated_iff (hω : 0 ≤ ω) (h0 : ∀ x y, 0 ≤ v₁ x y) (hm : ∀ x, Monotone (v₁ x))
    {β : Sig ω → ℝ} (hβ : ∀ x, 0 ≤ β x) :
    (duel S v₁ v₂).IsUndominated 0 β ↔
      ∀ x, v₁ x (sigLow hω) ≤ β x ∧ β x ≤ v₁ x (sigTop hω) := by
  classical
  have key : ∀ (a : Fin 2 → ℝ) (b : ℝ) (x : Fin 2 → Sig ω),
      (duel S v₁ v₂).payoff 0 (Function.update a 0 b) x =
        duelProfit b (a 1) (v₁ (x 0) (x 1)) := fun a b x => by
    rw [duel_payoff_one, Function.update_self, Function.update_of_ne (by decide)]
  constructor
  · intro h x
    by_contra hc
    refine h ?_
    have hcase : v₁ x (sigTop hω) < β x ∨ β x < v₁ x (sigLow hω) := by
      by_contra hc'
      push Not at hc'
      exact hc ⟨hc'.2, hc'.1⟩
    rcases hcase with hx | hx
    · refine ⟨Function.update β x (v₁ x (sigTop hω)), fun z a => ?_, ?_⟩
      · rw [key, key]
        by_cases hz : z 0 = x
        · rw [hz, Function.update_self]
          exact (duelProfit_cap (h0 _ _) hx (hm x (le_sigTop hω _))).1
        · rw [Function.update_of_ne hz]
      · obtain ⟨p, hp1, hp2⟩ := exists_between hx
        refine ⟨fun _ => x, fun _ => p, ?_⟩
        rw [key, key, Function.update_self]
        exact (duelProfit_cap (h0 _ _) hx (hm x (le_sigTop hω _))).2 hp1 hp2
    · refine ⟨Function.update β x (v₁ x (sigLow hω)), fun z a => ?_, ?_⟩
      · rw [key, key]
        by_cases hz : z 0 = x
        · rw [hz, Function.update_self]
          exact (duelProfit_floor (hβ _) hx (hm x (sigLow_le hω _))).1
        · rw [Function.update_of_ne hz]
      · obtain ⟨p, hp1, hp2⟩ := exists_between hx
        refine ⟨fun _ => x, fun _ => p, ?_⟩
        rw [key, key, Function.update_self]
        exact (duelProfit_floor (hβ _) hx (hm x (sigLow_le hω _))).2 hp1 hp2
  · rintro h ⟨α, h1, z, a, hlt⟩
    rw [key, key] at hlt
    have hne : α (z 0) ≠ β (z 0) := fun he => by rw [he] at hlt; exact lt_irrefl _ hlt
    have h3 := duelProfit_between (h0 _ _) (h (z 0)).1 (h (z 0)).2 hne (fun p => by
      have e1 := h1 ![z 0, sigLow hω] fun _ => p
      have e2 := h1 ![z 0, sigTop hω] fun _ => p
      rw [key, key] at e1 e2
      exact ⟨e1, e2⟩) (a 1) (v₁ (z 0) (z 1))
    rcases h3 with h3 | h3 | h3
    · exact absurd h3 (not_le.2 hlt)
    · exact absurd h3 (not_lt.2 (h0 _ _))
    · exact absurd h3 (not_lt.2 (hm _ (le_sigTop hω _)))

/-- **Undominated bids of bidder 2**: `v₂(0, y) ≤ β₂(y) ≤ v₂(ω, y)` for all `y`. -/
theorem duel_undominated_iff_two (hω : 0 ≤ ω) (h0 : ∀ x y, 0 ≤ v₂ x y)
    (hm : ∀ y, Monotone fun x => v₂ x y) {β : Sig ω → ℝ} (hβ : ∀ x, 0 ≤ β x) :
    (duel S v₁ v₂).IsUndominated 1 β ↔
      ∀ y, v₂ (sigLow hω) y ≤ β y ∧ β y ≤ v₂ (sigTop hω) y := by
  rw [← duel_undominated_iff (S := S) (v₁ := fun y x => v₂ x y) (v₂ := fun y x => v₂ x y) hω
    (fun x y => h0 y x) hm hβ]
  have key1 : ∀ (a : Fin 2 → ℝ) (b : ℝ) (x : Fin 2 → Sig ω),
      (duel S v₁ v₂).payoff 1 (Function.update a 1 b) x =
        duelProfit b (a 0) (v₂ (x 0) (x 1)) := fun a b x => by
    rw [duel_payoff_two, Function.update_self, Function.update_of_ne (by decide)]
  have key0 : ∀ (a : Fin 2 → ℝ) (b : ℝ) (x : Fin 2 → Sig ω),
      (duel S (fun y x => v₂ x y) fun y x => v₂ x y).payoff 0 (Function.update a 0 b) x =
        duelProfit b (a 1) (v₂ (x 1) (x 0)) := fun a b x => by
    rw [duel_payoff_one, Function.update_self, Function.update_of_ne (by decide)]
  refine not_congr (exists_congr fun α => ?_)
  unfold IncompleteGame.Dominates
  simp only [key0, key1]
  constructor
  · rintro ⟨h1, x, a, h2⟩
    exact ⟨fun x a => h1 ![x 1, x 0] ![a 1, a 0], ![x 1, x 0], ![a 1, a 0], h2⟩
  · rintro ⟨h1, x, a, h2⟩
    exact ⟨fun x a => h1 ![x 1, x 0] ![a 1, a 0], ![x 1, x 0], ![a 1, a 0], h2⟩

/-! ### The symmetric equilibrium, and the equilibrium in which one bidder never drops out -/

/-- **The symmetric equilibrium** (Krishna, p. 118). In a symmetric situation,
`v₂(x, y) = v₁(y, x)`, the bids `β^II(x) = v₁(x, x)` form an equilibrium without regret, for any
distribution of the signals, if values are nondecreasing in both signals. -/
theorem claim_8_2_symmetric {v : Sig ω → Sig ω → ℝ} (h0 : ∀ x y, 0 ≤ v x y)
    (hm : ∀ x x' y y', x ≤ x' → y ≤ y' → v x y ≤ v x' y')
    (hs : StrictMono fun x => v x x) :
    (duel S v fun x y => v y x).NoRegret ![fun x => v x x, fun y => v y y] := by
  refine duel_noRegret (fun x => h0 x x) (fun y => h0 y y) (fun x y h => ?_) fun x y h => ?_
  · have hyx := hs.le_iff_le.1 h
    exact ⟨hm _ _ _ _ hyx le_rfl, hm _ _ _ _ hyx le_rfl⟩
  · have hxy := hs.le_iff_le.1 h
    exact ⟨hm _ _ _ _ hxy le_rfl, hm _ _ _ _ hxy le_rfl⟩

/-- **An equilibrium in which bidder 1 never drops out** (Krishna, p. 118): if values lie in
`[0, 1]`, bidder 1 bids `1` whatever his signal, and bidder 2 bids `0`, then nobody has regrets,
whatever the distribution of the signals; and this is a Bayesian-Nash equilibrium. -/
theorem claim_8_2_never_drops (h1 : ∀ x y, v₁ x y ∈ Set.Icc (0 : ℝ) 1)
    (h2 : ∀ x y, v₂ x y ∈ Set.Icc (0 : ℝ) 1)
    (hm1 : Measurable fun p : Sig ω × Sig ω => v₁ p.1 p.2)
    (hm2 : Measurable fun p : Sig ω × Sig ω => v₂ p.1 p.2) :
    (duel S v₁ v₂).IsExPost ![fun _ => 1, fun _ => 0] := by
  have hC : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → |t| ≤ 1 := fun h => by
    rw [abs_of_nonneg h.1]; exact h.2
  refine (duel_noRegret (fun _ => zero_le_one) (fun _ => le_rfl)
    (fun x y _ => ⟨(h1 x y).1, (h2 x y).2⟩) fun x y h => absurd h (by norm_num)).isExPost
    (duel_interimIntegrable hm1 hm2 (fun x y => hC (h1 x y)) (fun x y => hC (h2 x y))
      measurable_const measurable_const (B := 1) (by simp) (by simp))

/-- **Staying in beyond `v₁(x, 1)` is dominated** (Krishna, p. 118). If the strategy `β` of
bidder 1 bids more than `v₁(x, ω)`, the highest possible value given `x`, at some signal `x`, then
it is dominated. This does not require that `x` is less than the highest signal. -/
theorem claim_8_2_dominated (hω : 0 ≤ ω) (h0 : ∀ x y, 0 ≤ v₁ x y) (hm : ∀ x, Monotone (v₁ x))
    {β : Sig ω → ℝ} (hβ : ∀ x, 0 ≤ β x) {x : Sig ω} (hx : v₁ x (sigTop hω) < β x) :
    ∃ α, (duel S v₁ v₂).Dominates 0 α β := by
  by_contra h
  exact absurd (((duel_undominated_iff hω h0 hm hβ).1 h) x).2 (not_le.2 hx)

/-- **The equilibrium in which bidder 1 never drops out uses a dominated strategy** (Krishna,
p. 118), if the object is worth less than `1` to him for some signal `x`, whatever the signal of
bidder 2. This holds for all `x < ω` if `v₁(ω, ω) = 1` and `v₁` is strictly increasing in `x`. -/
theorem claim_8_2_never_drops_dominated (hω : 0 < ω) (h0 : ∀ x y, 0 ≤ v₁ x y)
    (hm : ∀ x, Monotone (v₁ x)) (hs : StrictMono fun x => v₁ x (sigTop hω.le))
    (h1 : v₁ (sigTop hω.le) (sigTop hω.le) = 1) :
    (∀ x, x < sigTop hω.le → v₁ x (sigTop hω.le) < 1) ∧
      ∃ α, (duel S v₁ v₂).Dominates 0 α fun _ => 1 := by
  have h2 : ∀ x, x < sigTop hω.le → v₁ x (sigTop hω.le) < 1 := fun x hx => h1 ▸ hs hx
  exact ⟨h2, claim_8_2_dominated hω.le h0 hm (fun _ => zero_le_one) (h2 (sigLow hω.le) hω)⟩

end Krishna.Asymmetries

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Example 8.1: the second-price auction with three asymmetric bidders

Krishna, *Auction Theory*, pp. 113-114. Bidders 1 and 2 have the common value `x₁/2 + x₂/2` and
bidder 3 has the private value `x₃`; the signals are independent and uniform on `[0, 1]`. The
bidders are numbered `0, 1, 2` here.

* `threeValue`, `threeAuction`, `linearBids k`: the values, the second-price auction, and the
  strategies `k x₁`, `k x₂`, `x₃`.
* `example_8_1_dominant`: bidding her value is a weakly dominant strategy of bidder 3.
* `threeAuction_interim`, `example_8_1_payoff`: the expected payoff `Π₁(b, x₁)` from every bid.
* `example_8_1_best_reply`: for `7/8 ≤ k ≤ 1` the best reply to `k x₂` is a linear strategy too.
* `example_8_1_equilibrium`: `linearBids k` is an equilibrium if and only if `k = 7/8`.
* `example_8_1_price_law`, `example_8_1_revenue`: the distribution `L^II` of the price and the
  expected revenue `175/384`.
-/

namespace Krishna.Asymmetries

open MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

/-- The values in Example 8.1 (Krishna, p. 114). -/
noncomputable def threeValue (i : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  if i = 2 then x 2 else 1 / 2 * x 0 + 1 / 2 * x 1

/-- The second-price auction of Example 8.1. -/
noncomputable def threeAuction : IncompleteGame (fun _ : Fin 3 => ℝ) (fun _ : Fin 3 => ℝ) :=
  sealedBidGame (secondPrice (Fin 3) 0) (unitSignals 3) threeValue

/-- Bidders 1 and 2 bid `k` times their signals and bidder 3 bids her value. -/
noncomputable def linearBids (k : ℝ) (i : Fin 3) (t : ℝ) : ℝ := if i = 2 then t else k * t

theorem measurable_linearBids (k : ℝ) (i : Fin 3) : Measurable (linearBids k i) := by
  unfold linearBids; split_ifs <;> fun_prop

theorem measurable_threeValue (i : Fin 3) : Measurable (threeValue i) := by
  unfold threeValue; split_ifs <;> fun_prop

/-- **Example 8.1: bidder 3's strategy** (Krishna, p. 114). It is a weakly dominant strategy of
bidder 3 to bid her value: this is optimal whatever the signals and the bids of the others, and any
other strategy is dominated if at some value `z ≥ 0` it submits a bid `β(z) ≥ 0` other than `z`. -/
theorem example_8_1_dominant :
    threeAuction.IsAlwaysOptimal 2 (fun x => x) ∧
      ∀ β : ℝ → ℝ, (∃ z, 0 ≤ z ∧ 0 ≤ β z ∧ β z ≠ z) →
        threeAuction.Dominates 2 (fun x => x) β := by
  have hv : ∀ x : Fin 3 → ℝ, threeValue 2 x = x 2 := fun x => by simp [threeValue]
  have key : threeAuction.IsAlwaysOptimal 2 (fun x => x) := fun x a b => by
    change (secondPrice (Fin 3) 0).payoff _ _ (threeValue 2 x) ≤
      (secondPrice (Fin 3) 0).payoff _ _ (threeValue 2 x)
    rw [hv]
    exact secondPrice_payoff_le_self 0 a 2 (x 2) b
  refine ⟨key, fun β ⟨z, hz, hb, hne⟩ => ⟨fun x a => key x a _, fun _ => z, fun _ => (β z + z) / 2,
    ?_⟩⟩
  change (secondPrice (Fin 3) 0).payoff _ _ (threeValue 2 _) <
    (secondPrice (Fin 3) 0).payoff _ _ (threeValue 2 _)
  rw [hv]
  exact secondPrice_payoff_lt_self hz hb hne 2

/-! ### The expected payoff from a bid -/

/-- The profit of bidder 1 from the bid `b`, if bidder 2 has the signal `s` and bidder 3 the value
`c`, when nobody else bids exactly `b`. -/
noncomputable def threeProfit (k t b s c : ℝ) : ℝ :=
  if max (k * s) c < b then (t + s) / 2 - max (k * s) c else 0

theorem measurable_threeProfit (k t b : ℝ) :
    Measurable fun p : ℝ × ℝ => threeProfit k t b p.1 p.2 := by
  unfold threeProfit
  exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop)
    measurable_const

theorem secondPrice_three_payoff {b y z V : ℝ} (hb : 0 ≤ b) (hy : 0 ≤ y) (hyb : y ≠ b) (hzb : z ≠ b)
    {a : Fin 3 → ℝ} {i j : Fin 3} (hij : j ≠ i) (hi : i ≠ 2) (hj : j ≠ 2) (h1 : a i = b)
    (h2 : a j = y) (h3 : a 2 = z) :
    (secondPrice (Fin 3) 0).payoff a i V = if max y z < b then V - max y z else 0 := by
  have hall : ∀ l, l ≠ i → l = j ∨ l = 2 := by omega
  rw [secondPrice_payoff]
  split_ifs with h
  · have hh : highestRival a i = max y z := by
      refine le_antisymm ((highestRival_le_iff _ _ _).2 fun l hl => ?_) (max_le ?_ ?_)
      · rcases hall l hl with rfl | rfl
        · rw [h2]; exact le_max_left _ _
        · rw [h3]; exact le_max_right _ _
      · rw [← h2]; exact le_highestRival a hij
      · rw [← h3]; exact le_highestRival a hi.symm
    rw [winProb_of_forall_lt (h1 ▸ hb), hh, max_eq_right (hy.trans (le_max_left _ _)), one_mul]
    intro l hl
    rcases hall l hl with rfl | rfl
    · rw [h1, h2]; exact (le_max_left _ _).trans_lt h
    · rw [h1, h3]; exact (le_max_right _ _).trans_lt h
  · rcases le_max_iff.1 (not_lt.1 h) with h' | h'
    · rw [winProb_of_lt (j := j) (by rw [h1, h2]; exact lt_of_le_of_ne h' hyb.symm), zero_mul]
    · rw [winProb_of_lt (j := 2) (by rw [h1, h3]; exact lt_of_le_of_ne h' hzb.symm), zero_mul]

/-- The expected payoff of bidder 1 or 2 from a bid `b ≥ 0` as an iterated integral over the signals
of the other two bidders. -/
theorem threeAuction_interim_eq {k t b : ℝ} (hk : 0 < k) (hb : 0 ≤ b) {i : Fin 3} (hi : i ≠ 2) :
    threeAuction.interim (linearBids k) i t b =
      ∫ s in (0 : ℝ)..1, ∫ c in (0 : ℝ)..1, threeProfit k t b s c := by
  have := isProbabilityMeasure_unitLaw
  obtain ⟨j, hij, hj⟩ : ∃ j : Fin 3, j ≠ i ∧ j ≠ 2 := by revert i; decide
  have hm : Measurable fun x : Fin 3 → ℝ => (secondPrice (Fin 3) 0).payoff
      (Function.update (playAt (linearBids k) x) i b) i (threeValue i x) :=
    measurable_deviation (secondPrice_isMeasurable 0) (measurable_linearBids k)
      (measurable_threeValue i) i b
  refine (IncompleteGame.interim_indep (fun _ : Fin 3 => unitLaw)
    (fun i b x => (secondPrice (Fin 3) 0).payoff b i (threeValue i x)) (linearBids k) i t b
    hm).trans ?_
  have hint : Integrable (fun x : Fin 3 → ℝ => threeProfit k t b (x j) (x 2)) (cubeLaw 3) := by
    have hm' : Measurable fun x : Fin 3 → ℝ => threeProfit k t b (x j) (x 2) := by
      have h1 : Measurable fun x : Fin 3 → ℝ => (x j, x 2) :=
        (measurable_pi_apply j).prodMk (measurable_pi_apply 2)
      have h2 := (measurable_threeProfit k t b).comp h1
      exact h2
    refine integrable_cubeLaw hm' (C := (|t| + 1) / 2 + (k + 1)) fun x hx => ?_
    unfold threeProfit
    split_ifs
    · have h1 := hx j
      have h2 := hx 2
      have h3 : 0 ≤ max (k * x j) (x 2) := h2.1.trans (le_max_right _ _)
      have h4 : max (k * x j) (x 2) ≤ k + 1 := max_le (by nlinarith [h1.2]) (by linarith [h2.2])
      rw [abs_le]
      have := neg_abs_le t
      have := le_abs_self t
      constructor <;> linarith [h1.1, h1.2]
    · rw [abs_zero]; positivity
  have h1 : ∫ x, (secondPrice (Fin 3) 0).payoff (Function.update (playAt (linearBids k) x) i b) i
      (threeValue i (Function.update x i t)) ∂(cubeLaw 3) =
      ∫ x, threeProfit k t b (x j) (x 2) ∂(cubeLaw 3) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_cubeLaw_mem 3, ae_cubeLaw_ne j (b / k), ae_cubeLaw_ne 2 b] with x hx h1 h2
    have hv : threeValue i (Function.update x i t) = (t + x j) / 2 := by
      have : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [threeValue] <;> ring
    rw [hv]
    refine secondPrice_three_payoff hb (mul_nonneg hk.le (hx j).1)
      (fun h => h1 ((eq_div_iff hk.ne').2 (by rw [mul_comm]; exact h))) h2 hij hi hj
      (Function.update_self _ _ _) ?_ ?_
    · rw [Function.update_of_ne hij]; simp [playAt, linearBids, hj]
    · rw [Function.update_of_ne hi.symm]; simp [playAt, linearBids]
  refine h1.trans ((integral_cube hint).trans ?_)
  have : j = 0 ∨ j = 1 := by omega
  rcases this with rfl | rfl <;> simp

/-- The expected payoff of a bidder with signal `t` who wins against the signals `s < A` and `c < B`
of the others. -/
noncomputable def threePi (k t A B : ℝ) : ℝ :=
  t * B * A / 2 + B * A ^ 2 / 4 - B ^ 2 * A / 2 - k ^ 2 * A ^ 3 / 6

/-- **The expected payoff from every bid `b ≥ 0`** in the auction of Example 8.1, if bidder 2 bids
`k x₂` with `0 < k`. A bid above `k` wins against all signals of bidder 2, and a bid above `1` wins
against all values of bidder 3. -/
theorem threeAuction_interim {k t b : ℝ} (hk : 0 < k) (hb : 0 ≤ b) (hkb : k ≤ 1 ∨ b ≤ 1)
    {i : Fin 3} (hi : i ≠ 2) :
    threeAuction.interim (linearBids k) i t b = threePi k t (min (b / k) 1) (min b 1) := by
  rw [threeAuction_interim_eq hk hb hi]
  set A := min (b / k) 1
  set B := min b 1
  have hA0 : 0 ≤ A := le_min (div_nonneg hb hk.le) zero_le_one
  have hB0 : 0 ≤ B := le_min hb zero_le_one
  have hAB : ∀ s, s ≤ A → k * s ≤ B := fun s hs => by
    have h1 : k * s ≤ b := by
      have := (le_div_iff₀ hk).1 (hs.trans (min_le_left _ _)); linarith
    refine le_min h1 ?_
    rcases hkb with h | h
    · have := hs.trans (min_le_right _ _)
      nlinarith
    · exact h1.trans h
  have h1 : ∫ s in (0 : ℝ)..1, ∫ c in (0 : ℝ)..1, threeProfit k t b s c =
      ∫ s in (0 : ℝ)..A, ((t + s) / 2 * B - (B ^ 2 + (k * s) ^ 2) / 2) := by
    refine integral_cut hA0 (min_le_right _ _) (fun s h0 hs => ?_) fun s hs h1 => ?_
    · have h2 : k * s < b := by
        have := (lt_div_iff₀ hk).1 (hs.trans_le (min_le_left _ _)); linarith
      rw [← integral_max (mul_nonneg hk.le h0.le) (hAB s hs.le)]
      refine integral_cut hB0 (min_le_right _ _) (fun c _ hc => ?_) fun c hc hc1 => ?_
      · simp only [threeProfit, max_lt h2 (hc.trans_le (min_le_left _ _)), ↓reduceIte]
      · have h3 : b < c := by
          rcases min_lt_iff.1 hc with h | h
          · exact h
          · exact absurd h (lt_asymm hc1)
        simp only [threeProfit, not_lt.2 (h3.le.trans (le_max_right (k * s) c)), ↓reduceIte]
    · have h2 : b < k * s := by
        rcases min_lt_iff.1 hs with h | h
        · have := (div_lt_iff₀ hk).1 h; linarith
        · exact absurd h (lt_asymm h1)
      have h3 : ∀ c, threeProfit k t b s c = 0 := fun c => by
        simp only [threeProfit, not_lt.2 (h2.le.trans (le_max_left (k * s) c)), ↓reduceIte]
      simp [h3]
  rw [h1, integral_eq_quartic hA0 (t * B / 2 - B ^ 2 / 2) (B / 2) (-(k ^ 2 / 2)) 0 0
    fun s _ _ => by ring]
  unfold threePi
  ring

/-- **Example 8.1: the expected payoff** (Krishna, p. 114). For `0 ≤ b ≤ k ≤ 1` the expected payoff
of bidder 1 is the iterated integral in the text, and equals
`(6 x₁ b² k + 3 b³ - 8 b³ k) / (12 k²)`. -/
theorem example_8_1_payoff {k t b : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) (hb : 0 ≤ b) (hbk : b ≤ k)
    {i : Fin 3} (hi : i ≠ 2) :
    threeAuction.interim (linearBids k) i t b =
        ∫ x₂ in (0 : ℝ)..(b / k), ((∫ _x₃ in (0 : ℝ)..(k * x₂), ((t + x₂) / 2 - k * x₂)) +
          ∫ x₃ in (k * x₂)..b, ((t + x₂) / 2 - x₃)) ∧
      threeAuction.interim (linearBids k) i t b =
        1 / (12 * k ^ 2) * (6 * t * b ^ 2 * k + 3 * b ^ 3 - 8 * b ^ 3 * k) := by
  have e : threeAuction.interim (linearBids k) i t b =
      1 / (12 * k ^ 2) * (6 * t * b ^ 2 * k + 3 * b ^ 3 - 8 * b ^ 3 * k) := by
    rw [threeAuction_interim hk hb (Or.inl hk1) hi, min_eq_left ((div_le_one hk).2 hbk),
      min_eq_left (hbk.trans hk1), threePi]
    field_simp
    ring
  refine ⟨?_, e⟩
  rw [e, integral_eq_quartic (div_nonneg hb hk.le) (t * b / 2 - b ^ 2 / 2) (b / 2) (-(k ^ 2 / 2))
    0 0 fun s h0 hs => ?_]
  · field_simp
    ring
  · have h2 : k * s ≤ b := by have := (lt_div_iff₀ hk).1 hs; linarith
    rw [intervalIntegral.integral_const, integral_eq_quartic h2 ((t + s) / 2) (-1) 0 0 0
      fun x _ _ => by ring, smul_eq_mul]
    ring

theorem threeAuction_interim_neg {k t b : ℝ} (hb : b < 0) (i : Fin 3) :
    threeAuction.interim (linearBids k) i t b = 0 := by
  refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
  change (secondPrice (Fin 3) 0).payoff _ i _ = 0
  rw [secondPrice_payoff, winProb_of_lt_reserve (by rwa [Function.update_self]), zero_mul]

/-- **The best reply is linear** (Krishna, p. 114). If bidder 2 bids `k x₂` with `7/8 ≤ k ≤ 1` and
bidder 3 bids her value, then for bidder 1 with the signal `t` the bid `4 k t / (8 k - 3)` is
optimal among all bids. For `k < 7/8` this bid exceeds `k` when `t` is near `1`. -/
theorem example_8_1_best_reply {k t : ℝ} (hk : 7 / 8 ≤ k) (hk1 : k ≤ 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {i : Fin 3} (hi : i ≠ 2) (b : ℝ) :
    threeAuction.interim (linearBids k) i t b ≤
      threeAuction.interim (linearBids k) i t (4 * k * t / (8 * k - 3)) := by
  have hk0 : 0 < k := by linarith
  have hd : 0 < 8 * k - 3 := by linarith
  set y := 4 * k * t / (8 * k - 3) with hy
  have hyt : 4 * k * t = y * (8 * k - 3) := by rw [hy, div_mul_cancel₀ _ hd.ne']
  have hy0 : 0 ≤ y := div_nonneg (by nlinarith [ht.1]) hd.le
  have hyk : y ≤ k := by rw [hy, div_le_iff₀ hd]; nlinarith [ht.2]
  have hval : ∀ b, 0 ≤ b → b ≤ k → threeAuction.interim (linearBids k) i t b =
      1 / (12 * k ^ 2) * ((8 * k - 3) * (3 / 2 * y * b ^ 2 - b ^ 3)) := fun b h0 h1 => by
    rw [(example_8_1_payoff hk0 hk1 h0 h1 hi).2]
    congr 1
    linear_combination (3 / 2 * b ^ 2) * hyt
  have hc : 0 ≤ 1 / (12 * k ^ 2) := by positivity
  have hmain : ∀ b, 0 ≤ b → b ≤ k → threeAuction.interim (linearBids k) i t b ≤
      threeAuction.interim (linearBids k) i t y := fun b h0 h1 => by
    rw [hval b h0 h1, hval y hy0 hyk]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hd.le) hc
    have : 0 ≤ (b - y) ^ 2 * (2 * b + y) := by positivity
    nlinarith
  rcases lt_or_ge b 0 with h | h
  · rw [threeAuction_interim_neg h]
    refine le_trans (le_of_eq ?_) (hmain 0 le_rfl hk0.le)
    rw [hval 0 le_rfl hk0.le]; ring
  rcases le_total b k with h' | h'
  · exact hmain b h h'
  · refine le_trans ?_ (hmain k hk0.le le_rfl)
    rw [threeAuction_interim hk0 h (Or.inl hk1) hi, threeAuction_interim hk0 hk0.le (Or.inl hk1) hi,
      min_eq_right ((one_le_div hk0).2 h'), div_self hk0.ne', min_self, min_eq_left hk1]
    have hB : k ≤ min b 1 := le_min h' hk1
    unfold threePi
    nlinarith [mul_nonneg (sub_nonneg.2 hB) (by linarith [ht.2] :
      (0 : ℝ) ≤ min b 1 + k - t - 1 / 2)]

/-- **Example 8.1: equilibrium of the second-price auction** (Krishna, p. 114). For `k > 0` the
strategies `k x₁`, `k x₂`, `x₃` form an equilibrium if and only if `k = 7/8`. Every bid is optimal
against all other bids at every signal in `[0, 1]`. -/
theorem example_8_1_equilibrium {k : ℝ} (hk : 0 < k) :
    threeAuction.IsBNEOn (fun _ => Set.Icc 0 1) (linearBids k) ↔ k = 7 / 8 := by
  constructor
  · intro h
    set m := min k 1
    have hm : 0 < m := lt_min hk one_pos
    set t := m / (2 * k) with ht
    have ht0 : 0 < t := by positivity
    have ht1 : t ≤ 1 := by
      rw [ht, div_le_one (by positivity)]; linarith [min_le_left k 1]
    have hkt : k * t = m / 2 := by rw [ht]; field_simp
    have hopt := h 0 t ⟨ht0.le, ht1⟩
    have hval : ∀ b ∈ Set.Ioo 0 m, threeAuction.interim (linearBids k) 0 t b =
        1 / (12 * k ^ 2) * (6 * t * b ^ 2 * k + 3 * b ^ 3 - 8 * b ^ 3 * k) := fun b hb => by
      have h1 := hb.2.le.trans (min_le_left k 1)
      have h2 := hb.2.le.trans (min_le_right k 1)
      rw [threeAuction_interim hk hb.1.le (Or.inr h2) (by decide),
        min_eq_left ((div_le_one hk).2 h1), min_eq_left h2, threePi]
      field_simp
      ring
    have hmem : k * t ∈ Set.Ioo 0 m := by rw [hkt]; constructor <;> linarith
    have hmax : IsLocalMax (fun b : ℝ =>
        1 / (12 * k ^ 2) * (6 * t * b ^ 2 * k + 3 * b ^ 3 - 8 * b ^ 3 * k)) (k * t) := by
      filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with b hb
      rw [← hval b hb, ← hval _ hmem]
      have h3 := hopt b
      have h4 : linearBids k 0 t = k * t := by simp [linearBids]
      rwa [h4] at h3
    have hder : HasDerivAt (fun b : ℝ =>
        1 / (12 * k ^ 2) * (6 * t * b ^ 2 * k + 3 * b ^ 3 - 8 * b ^ 3 * k))
        (1 / (12 * k ^ 2) * (12 * t * (k * t) * k + 9 * (k * t) ^ 2 - 24 * (k * t) ^ 2 * k))
        (k * t) := by
      have h1 := ((hasDerivAt_pow 2 (k * t)).const_mul (6 * t)).mul_const k
      have h2 := (hasDerivAt_pow 3 (k * t)).const_mul 3
      have h3 := ((hasDerivAt_pow 3 (k * t)).const_mul 8).mul_const k
      refine (((h1.add h2).sub h3).const_mul (1 / (12 * k ^ 2))).congr_deriv ?_
      push_cast
      ring
    have h0 := hmax.hasDerivAt_eq_zero hder
    have h1 : 1 / (12 * k ^ 2) * (12 * t * (k * t) * k + 9 * (k * t) ^ 2 - 24 * (k * t) ^ 2 * k) =
        t ^ 2 * (21 - 24 * k) / 12 := by field_simp; ring
    rw [h1] at h0
    have h2 : 21 - 24 * k = 0 := by
      have h3 : t ^ 2 ≠ 0 := by positivity
      have h4 : t ^ 2 * (21 - 24 * k) = 0 := by linarith
      exact (mul_eq_zero.1 h4).resolve_left h3
    linarith
  · rintro rfl i t ht b
    by_cases hi : i = 2
    · subst hi
      have hm : ∀ j, Measurable (linearBids (7 / 8) j) :=
        measurable_linearBids _
      have hint := secondPrice_interimIntegrable 0 (unitSignals 3) hm 2 t
      have hb : linearBids (7 / 8) 2 t = t := by simp [linearBids]
      rw [hb]
      have own := ((unitSignals 3).post_spec 2).own t
      refine integral_mono_ae (hint b) (hint t) ?_
      filter_upwards [own] with x hx
      have hx' : x 2 = t := hx
      have := example_8_1_dominant.1 x (playAt (linearBids (7 / 8)) x) b
      rwa [hx'] at this
    · have h1 := example_8_1_best_reply (k := 7 / 8) le_rfl (by norm_num) ht hi b
      have h2 : 4 * (7 / 8) * t / (8 * (7 / 8) - 3) = linearBids (7 / 8) i t := by
        simp only [linearBids, hi, ↓reduceIte]; ring
      rwa [h2] at h1

/-! ### The price and the expected revenue -/

/-- The price in the second-price auction when bidders 1 and 2 bid `k` times their signals. -/
noncomputable def threePrice (k : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (secondPrice (Fin 3) 0).revenueAt (playAt (linearBids k) x)

theorem measurable_threePrice (k : ℝ) : Measurable (threePrice k) := by
  refine (secondPrice_isMeasurable 0).revenueAt.comp (measurable_pi_iff.2 fun l => ?_)
  exact (measurable_linearBids k l).comp (measurable_pi_apply l)

/-- The price is the second-highest of `k x₁`, `k x₂` and `x₃`: it is at most `p` if at least two of
the three bids are. -/
theorem threePrice_le_iff {k : ℝ} (hk : 0 < k) {x : Fin 3 → ℝ} (hx : ∀ j, 0 ≤ x j) (p : ℝ) :
    threePrice k x ≤ p ↔ (k * x 0 ≤ p ∧ k * x 1 ≤ p) ∨ (k * x 0 ≤ p ∧ x 2 ≤ p) ∨
      (k * x 1 ≤ p ∧ x 2 ≤ p) := by
  have h0 : ∀ j, 0 ≤ playAt (linearBids k) x j := fun j => by
    simp only [playAt, linearBids]
    split_ifs
    · exact hx j
    · exact mul_nonneg hk.le (hx j)
  rw [threePrice, secondPrice_revenueAt _ h0, orderStat_le_iff (by norm_num) (by simp)]
  have e : (Finset.univ.filter fun i => p < playAt (linearBids k) x i).card =
      (if p < k * x 0 then 1 else 0) + (if p < k * x 1 then 1 else 0) +
        (if p < x 2 then 1 else 0) := by
    rw [Finset.card_filter, Fin.sum_univ_three]
    simp [playAt, linearBids]
  rw [e]
  by_cases h1 : p < k * x 0 <;> by_cases h2 : p < k * x 1 <;> by_cases h3 : p < x 2 <;>
    simp only [h1, h2, h3, ↓reduceIte, not_le.2, not_lt.1, and_true, and_self, or_false,
      and_false, or_true, not_false_eq_true] <;> norm_num

/-- The distribution function `L^II(p) = (p² + 2 k p² - 2 p³) / k²` (Krishna, p. 114). -/
noncomputable def priceCdf (k p : ℝ) : ℝ := (p ^ 2 + 2 * k * p ^ 2 - 2 * p ^ 3) / k ^ 2

/-- **Example 8.1: the distribution of the price** (Krishna, p. 114). For `0 < k ≤ 1` and
`0 ≤ p ≤ k` the price is at most `p` with probability `(p² + 2 k p² - 2 p³) / k²`; and the price
never exceeds `k`. -/
theorem example_8_1_price_law {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) :
    (∀ p ∈ Set.Icc 0 k, (cubeLaw 3).real {x | threePrice k x ≤ p} = priceCdf k p) ∧
      ∀ᵐ x ∂(cubeLaw 3), threePrice k x ∈ Set.Icc 0 k := by
  have := isProbabilityMeasure_cubeLaw 3
  refine ⟨fun p hp => ?_, ?_⟩
  · have hms : MeasurableSet {x | threePrice k x ≤ p} :=
      measurableSet_le (measurable_threePrice k) measurable_const
    set A := p / k
    have hA0 : 0 ≤ A := div_nonneg hp.1 hk.le
    have hA1 : A ≤ 1 := (div_le_one hk).2 hp.2
    have hp1 : p ≤ 1 := hp.2.trans hk1
    have hlt : ∀ s, k * s ≤ p ↔ s ≤ A := fun s => by rw [le_div_iff₀ hk, mul_comm]
    rw [← integral_indicator_one hms, integral_cube]
    · have hone : ∀ d : ℝ, (∫ c in (0 : ℝ)..1, d) = d := fun d => by simp
      -- the innermost integral
      have hin : ∀ a b, 0 < a → a < 1 → 0 < b → b < 1 → a ≠ A → b ≠ A →
          ∫ c in (0 : ℝ)..1, ({x | threePrice k x ≤ p} : Set (Fin 3 → ℝ)).indicator
              (1 : (Fin 3 → ℝ) → ℝ) ![a, b, c] =
            if a < A then (if b < A then 1 else p) else (if b < A then p else 0) := by
        intro a b ha0 ha1 hb0 hb1 haA hbA
        have key : ∀ c, 0 < c → (![a, b, c] ∈ {x | threePrice k x ≤ p} ↔
            (a ≤ A ∧ b ≤ A) ∨ (a ≤ A ∧ c ≤ p) ∨ (b ≤ A ∧ c ≤ p)) := fun c hc => by
          have hx : ∀ j, 0 ≤ (![a, b, c] : Fin 3 → ℝ) j := by
            intro j; fin_cases j
            · exact ha0.le
            · exact hb0.le
            · exact hc.le
          have h1 := threePrice_le_iff hk hx p
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hlt] at h1
          exact h1
        have hcut : ∀ g : ℝ → ℝ, (∀ c, 0 < c → g c = if c ≤ p then 1 else 0) →
            ∫ c in (0 : ℝ)..1, g c = p := fun g hg => by
          rw [integral_cut hp.1 hp1 (g := fun _ => 1)
            (fun z h0 hz => by rw [hg z h0]; simp only [hz.le, ↓reduceIte])
            fun z hz h1 => by rw [hg z (hp.1.trans_lt hz)]; simp only [not_le.2 hz, ↓reduceIte]]
          simp
        have hcg : ∀ d : ℝ, (∀ c, 0 < c → ({x | threePrice k x ≤ p} : Set (Fin 3 → ℝ)).indicator
              (1 : (Fin 3 → ℝ) → ℝ) ![a, b, c] = d) →
            ∫ c in (0 : ℝ)..1, ({x | threePrice k x ≤ p} : Set (Fin 3 → ℝ)).indicator
              (1 : (Fin 3 → ℝ) → ℝ) ![a, b, c] = d := fun d hd => by
          rw [integral_eq_quartic zero_le_one d 0 0 0 0 fun c hc _ => by rw [hd c hc]; ring]
          ring
        have hind : ∀ c, 0 < c → ({x | threePrice k x ≤ p} : Set (Fin 3 → ℝ)).indicator
            (1 : (Fin 3 → ℝ) → ℝ) ![a, b, c] =
              if (a ≤ A ∧ b ≤ A) ∨ (a ≤ A ∧ c ≤ p) ∨ (b ≤ A ∧ c ≤ p) then 1 else 0 :=
          fun c hc => by
            rw [Set.indicator_apply]
            simp only [key c hc, Pi.one_apply]
        rcases lt_or_gt_of_ne haA with ha | ha <;> rcases lt_or_gt_of_ne hbA with hb | hb
        · simp only [ha, hb, ↓reduceIte]
          refine hcg 1 fun c hc => ?_
          rw [hind c hc]; simp [ha.le, hb.le]
        · simp only [ha, not_lt.2 hb.le, ↓reduceIte]
          refine hcut _ fun c hc => ?_
          rw [hind c hc]; simp [ha.le, not_le.2 hb]
        · simp only [hb, not_lt.2 ha.le, ↓reduceIte]
          refine hcut _ fun c hc => ?_
          rw [hind c hc]; simp [hb.le, not_le.2 ha]
        · simp only [not_lt.2 ha.le, not_lt.2 hb.le, ↓reduceIte]
          refine hcg 0 fun c hc => ?_
          rw [hind c hc]; simp [not_le.2 ha, not_le.2 hb]
      have hne : ∀ᵐ z : ℝ, z ≠ A := measure_eq_zero_iff_ae_notMem.1 (measure_singleton A)
      have hmid : ∀ a, 0 < a → a < 1 → a ≠ A →
          ∫ b in (0 : ℝ)..1, ∫ c in (0 : ℝ)..1, ({x | threePrice k x ≤ p} :
              Set (Fin 3 → ℝ)).indicator (1 : (Fin 3 → ℝ) → ℝ) ![a, b, c] =
            if a < A then A + p * (1 - A) else p * A := by
        intro a ha0 ha1 haA
        have h1 : ∫ b in (0 : ℝ)..1, ∫ c in (0 : ℝ)..1, ({x | threePrice k x ≤ p} :
              Set (Fin 3 → ℝ)).indicator (1 : (Fin 3 → ℝ) → ℝ) ![a, b, c] =
            ∫ b in (0 : ℝ)..1,
              if a < A then (if b < A then 1 else p) else (if b < A then p else 0) := by
          rw [intervalIntegral.integral_of_le zero_le_one,
            intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
            integral_Ioc_eq_integral_Ioo]
          refine setIntegral_congr_ae measurableSet_Ioo ?_
          filter_upwards [hne] with b hbA hb
          exact hin a b ha0 ha1 hb.1 hb.2 haA hbA
        rw [h1]
        by_cases ha : a < A
        · simp only [ha, ↓reduceIte]
          rw [integral_two_quartics hA0 hA1 1 0 0 0 0 p 0 0 0 0
            (fun x _ hx => by simp only [hx, ↓reduceIte]; ring)
            fun x hx _ => by simp only [not_lt.2 hx.le, ↓reduceIte]; ring]
          ring
        · simp only [ha, ↓reduceIte]
          rw [integral_two_quartics hA0 hA1 p 0 0 0 0 0 0 0 0 0
            (fun x _ hx => by simp only [hx, ↓reduceIte]; ring)
            fun x hx _ => by simp only [not_lt.2 hx.le, ↓reduceIte]; ring]
          ring
      have hout : ∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, ∫ c in (0 : ℝ)..1,
            ({x | threePrice k x ≤ p} : Set (Fin 3 → ℝ)).indicator (1 : (Fin 3 → ℝ) → ℝ)
              ![a, b, c] =
          ∫ a in (0 : ℝ)..1, if a < A then A + p * (1 - A) else p * A := by
        rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
          integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_ae measurableSet_Ioo ?_
        filter_upwards [hne] with a haA ha
        exact hmid a ha.1 ha.2 haA
      rw [hout, integral_two_quartics hA0 hA1 (A + p * (1 - A)) 0 0 0 0 (p * A) 0 0 0 0
        (fun x _ hx => by simp only [hx, ↓reduceIte]; ring)
        fun x hx _ => by simp only [not_lt.2 hx.le, ↓reduceIte]; ring]
      simp only [A, priceCdf]
      field_simp
      ring
    · exact (integrable_const (1 : ℝ)).indicator hms
  · filter_upwards [ae_cubeLaw_mem 3] with x hx
    refine ⟨?_, (threePrice_le_iff hk (fun j => (hx j).1) k).2 (Or.inl ⟨?_, ?_⟩)⟩
    · have h0 : ∀ i, 0 ≤ (secondPrice (Fin 3) 0).payment (playAt (linearBids k) x) i := fun i => by
        rw [secondPrice_payment]
        exact mul_nonneg (winProb_nonneg _ _ _) (le_max_left _ _)
      have h : 0 ≤ ∑ i, (secondPrice (Fin 3) 0).payment (playAt (linearBids k) x) i :=
        Finset.sum_nonneg fun i _ => h0 i
      exact h
    · nlinarith [(hx 0).2]
    · nlinarith [(hx 1).2]

/-- **Example 8.1: the expected revenue of the second-price auction** (Krishna, p. 114). It is
`∫₀ᵏ p dL^II(p) = 2 k / 3 - k² / 6`, which is `175/384` for `k = 7/8`. -/
theorem example_8_1_revenue {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) :
    ∫ x, threePrice k x ∂threeAuction.prior = 2 * k / 3 - k ^ 2 / 6 ∧
      ∫ p in (0 : ℝ)..k, p * deriv (priceCdf k) p = 2 * k / 3 - k ^ 2 / 6 ∧
      ∫ x, threePrice (7 / 8) x ∂threeAuction.prior = 175 / 384 := by
  have := isProbabilityMeasure_cubeLaw 3
  have main : ∀ k : ℝ, 0 < k → k ≤ 1 →
      ∫ x, threePrice k x ∂threeAuction.prior = 2 * k / 3 - k ^ 2 / 6 := fun k hk hk1 => by
    change ∫ x, threePrice k x ∂(cubeLaw 3) = _
    obtain ⟨h1, h2⟩ := example_8_1_price_law hk hk1
    rw [integral_of_cdf (measurable_threePrice k) hk.le h2 h1,
      integral_eq_quartic hk.le 1 0 (-((1 + 2 * k) / k ^ 2)) (2 / k ^ 2) 0
        fun p _ _ => by rw [priceCdf]; field_simp; ring]
    field_simp
    ring
  refine ⟨main k hk hk1, ?_, by rw [main _ (by norm_num) (by norm_num)]; norm_num⟩
  have hd : ∀ p, deriv (priceCdf k) p = (2 * p + 4 * k * p - 6 * p ^ 2) / k ^ 2 := fun p => by
    have h1 := (hasDerivAt_pow 2 p).add ((hasDerivAt_pow 2 p).const_mul (2 * k))
    have h2 := (hasDerivAt_pow 3 p).const_mul 2
    refine HasDerivAt.deriv (((h1.sub h2).div_const (k ^ 2)).congr_deriv ?_)
    push_cast
    ring
  rw [integral_eq_quartic hk.le 0 0 ((2 + 4 * k) / k ^ 2) (-(6 / k ^ 2)) 0
    fun p _ _ => by rw [hd]; field_simp; ring]
  field_simp
  ring

end Krishna.Asymmetries

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Example 8.1: the English auction with three asymmetric bidders

Krishna, *Auction Theory*, pp. 115-116. The values are those of the second-price auction in
`ThreeBiddersSecondPrice`. Bidders are numbered `0, 1, 2` here.

* `threeValuations`, `tablePlan`: the values and the strategies of the table on p. 115. A strategy
  gives the exit price for every set of active bidders and every history of exits.
* `example_8_1_english_equilibrium`: they form an ex post equilibrium: at no signals and against no
  other contingent plan does a bidder have regrets. `claim_8_1_break_even`: the exit prices are the
  break-even prices.
* `example_8_1_english_outcome`: who wins, and at what price (Figure 8.1).
* `example_8_1_english_payments`: the expected payments `11/96`, `11/96` and `5/24`, also as the
  iterated integrals in the text.
* `example_8_1`: the expected revenue is `7/16`, less than the `175/384` of the second-price
  auction.
-/

namespace Krishna.Asymmetries

open MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues
open Krishna.EnglishEfficiency (Valuations ExitPlan plansAt salePrice RegularPlans
  IsExPostEquilibrium stay_until_value_optimal winners_nonempty)

/-- The other bidder who shares the common value. -/
def partner : Fin 3 → Fin 3 := ![1, 0, 2]

/-- The values of Example 8.1 with signals in `[0, 1]`, in the form used for the English auction. -/
noncomputable def threeValuations : Valuations (Fin 3) :=
  Valuations.linear ![![1 / 2, 1 / 2, 0], ![1 / 2, 1 / 2, 0], ![0, 0, 1]] (fun _ => 1)
    (fun _ => one_pos) (fun i j => by fin_cases i <;> fin_cases j <;> simp)
    (fun i => by fin_cases i <;> simp)

theorem threeValuations_v (i : Fin 3) (x : Fin 3 → ℝ) :
    threeValuations.v i x = threeValue i x := by
  fin_cases i <;> simp [threeValuations, Valuations.linear, Fin.sum_univ_three, threeValue]

/-- **The strategies of the table on p. 115** (Krishna). Bidder 3 drops out at her value `x₃`.
Bidder 1 drops out at `x₁` while bidder 2 is active, and at `x₁/2 + p₂/2` if bidder 2 dropped out at
the price `p₂`, which is `x₂` in equilibrium. Bidder 2 does the same with the names exchanged. -/
noncomputable def tablePlan (i : Fin 3) (t : ℝ) : ExitPlan (Fin 3) := fun A q =>
  if i = 2 then t else if partner i ∈ A then t else 1 / 2 * t + 1 / 2 * q (partner i)

/-- **The entries of the table**: the exit prices for each set of active bidders. -/
theorem example_8_1_table (x₁ x₂ x₃ : ℝ) (q : Fin 3 → ℝ) :
    (tablePlan 0 x₁ {0, 1, 2} q = x₁ ∧ tablePlan 1 x₂ {0, 1, 2} q = x₂ ∧
      tablePlan 2 x₃ {0, 1, 2} q = x₃) ∧
    (tablePlan 0 x₁ {0, 1} q = x₁ ∧ tablePlan 1 x₂ {0, 1} q = x₂) ∧
    (tablePlan 0 x₁ {0, 2} q = 1 / 2 * x₁ + 1 / 2 * q 1 ∧ tablePlan 2 x₃ {0, 2} q = x₃) ∧
    (tablePlan 1 x₂ {1, 2} q = 1 / 2 * x₂ + 1 / 2 * q 0 ∧ tablePlan 2 x₃ {1, 2} q = x₃) := by
  simp [tablePlan, partner]

/-- **The exit prices are break-even prices** (Krishna, p. 115). While bidder 2 is active, `p = x₁`
is the only price at which bidder 1 breaks even if all others drop out at `p`, so that bidder 2 has
the signal `p`; after bidder 2 has left at `x₂`, the only such price is `x₁/2 + x₂/2`. -/
theorem claim_8_1_break_even (x₁ x₂ p : ℝ) :
    (threeValue 0 ![x₁, p, p] = p ↔ p = x₁) ∧
      (threeValue 0 ![x₁, x₂, p] = p ↔ p = 1 / 2 * x₁ + 1 / 2 * x₂) := by
  simp only [threeValue, Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  constructor <;> constructor <;> intro h <;> linarith

/-- The bidders in terms of one of the two who share the common value, and his partner. -/
theorem partner_cases {i : Fin 3} (hi : i ≠ 2) :
    partner i ≠ 2 ∧ partner i ≠ i ∧ partner (partner i) = i ∧
      ∀ k : Fin 3, k = i ∨ k = partner i ∨ k = 2 := by
  revert i; decide

theorem threeValue_partner {i : Fin 3} (hi : i ≠ 2) (x : Fin 3 → ℝ) :
    threeValue i x = 1 / 2 * x i + 1 / 2 * x (partner i) := by
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl
  · simp [threeValue, partner]
  · simp [threeValue, partner]; ring

/-- The price at which each bidder leaves on the equilibrium path, if he does leave. -/
noncomputable def pathExit (x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  if i = 2 then x 2 else if (x 2 < x 0 ∧ x 2 < x 1) ∨ x i ≤ x (partner i) then x i
    else 1 / 2 * x i + 1 / 2 * x (partner i)

/-- While bidder `i ≠ 2` stays, the exit prices of the others are their signals. -/
theorem tablePlan_regular_common {x : Fin 3 → ℝ} {i : Fin 3} (hi : i ≠ 2)
    {s : Fin 3 → ExitPlan (Fin 3)} (hs : ∀ k, k ≠ i → s k = tablePlan k (x k)) :
    RegularPlans {i} x s := by
  intro A q _ hJ _ _ _ t _ _ k hk
  have hk' : k ≠ i := by simpa using (Finset.mem_sdiff.1 hk).2
  have hiA : i ∈ A := hJ (Finset.mem_singleton_self i)
  obtain ⟨h1, h2, h3, h4⟩ := partner_cases hi
  have : s k A q = x k := by
    rw [hs k hk']
    rcases h4 k with h | h | h
    · exact absurd h hk'
    · subst h; simp [tablePlan, h1, h3, hiA]
    · subst h; simp [tablePlan]
  rw [this]
  exact ⟨id, id⟩

/-- While bidder 3 stays, the exit prices of the others are the lower signal and the average. -/
theorem tablePlan_regular_private {x : Fin 3 → ℝ} {s : Fin 3 → ExitPlan (Fin 3)}
    (hs : ∀ k, k ≠ 2 → s k = tablePlan k (x k)) :
    RegularPlans {2} (fun k => if x k ≤ x (partner k) then x k else
      1 / 2 * x k + 1 / 2 * x (partner k)) s := by
  intro A q _ hJ hq _ hord t hmin hex k hk
  obtain ⟨hkA, hk2⟩ := Finset.mem_sdiff.1 hk
  have hk' : k ≠ 2 := by simpa using hk2
  obtain ⟨h1, h2, h3, h4⟩ := partner_cases hk'
  rw [hs k hk']
  by_cases hp : partner k ∈ A
  · have e : tablePlan k (x k) A q = x k := by simp [tablePlan, hk', hp]
    have m1 := hmin k hk
    have m2 := hmin (partner k) (Finset.mem_sdiff.2 ⟨hp, by simpa using h1⟩)
    simp only [h3] at m2
    rw [e]
    obtain ⟨l, hl, hlt⟩ := hex
    have hlt' : t = (if x k ≤ x (partner k) then x k else 1 / 2 * x k + 1 / 2 * x (partner k)) ∨
        t = if x (partner k) ≤ x k then x (partner k) else
          1 / 2 * x (partner k) + 1 / 2 * x k := by
      rcases h4 l with h | h | h
      · left; rw [hlt, h]
      · right; rw [hlt, h]; simp only [h3]
      · exact absurd h (by simpa using (Finset.mem_sdiff.1 hl).2)
    simp only
    split_ifs at * with a b <;> constructor <;> intro h <;> rcases hlt' with h' | h' <;> linarith
  · have e : tablePlan k (x k) A q = 1 / 2 * x k + 1 / 2 * q (partner k) := by
      simp [tablePlan, hk', hp]
    have h5 := hord (partner k) hp k hk
    have h6 := hq (partner k) hp
    simp only [h3] at h5 h6
    rw [e, h6]
    simp only
    split_ifs at * with a b <;> constructor <;> intro h <;> linarith

/-- On the equilibrium path. -/
theorem tablePlan_regular (x : Fin 3 → ℝ) :
    RegularPlans ∅ (pathExit x) (plansAt tablePlan x) := by
  intro A q hc _ hq _ hord t hmin _ k hk
  have hkA := (Finset.mem_sdiff.1 hk).1
  by_cases hk2 : k = 2
  · subst hk2
    simp only [plansAt, tablePlan, pathExit, ↓reduceIte]
    exact ⟨id, id⟩
  obtain ⟨h1, h2, h3, h4⟩ := partner_cases hk2
  have hmem : ∀ l ∈ A, l ∈ A \ ∅ := fun l hl => by simpa using hl
  have ek : pathExit x k = if (x 2 < x 0 ∧ x 2 < x 1) ∨ x k ≤ x (partner k) then x k
      else 1 / 2 * x k + 1 / 2 * x (partner k) := by simp only [pathExit, hk2, ↓reduceIte]
  have ep : pathExit x (partner k) = if (x 2 < x 0 ∧ x 2 < x 1) ∨ x (partner k) ≤ x k then
      x (partner k) else 1 / 2 * x (partner k) + 1 / 2 * x k := by
    simp only [pathExit, h1, h3, ↓reduceIte]
  have e2 : pathExit x 2 = x 2 := by simp only [pathExit, ↓reduceIte]
  have hboth : x 2 < x 0 ∧ x 2 < x 1 → x 2 < x (partner k) := fun h => by
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · exact h.2
    · exact h.1
  by_cases hp : partner k ∈ A
  · have e : plansAt tablePlan x k A q = x k := by simp [plansAt, tablePlan, hk2, hp]
    have m2 := hmin _ (hmem _ hp)
    rw [e, ek]
    rw [ep] at m2
    split_ifs at * with a b
    · exact ⟨id, id⟩
    · exact ⟨id, id⟩
    · constructor <;> intro h <;> [skip; skip] <;> push Not at a <;> linarith [a.2]
    · exfalso
      grind
  · have e : plansAt tablePlan x k A q = 1 / 2 * x k + 1 / 2 * q (partner k) := by
      simp [plansAt, tablePlan, hk2, hp]
    have h5 := hord _ hp k hk
    have h2A : 2 ∈ A := by
      by_contra h2A
      have : A ⊆ {k} := fun l hl => by
        rcases h4 l with h | h | h
        · simp [h]
        · exact absurd (h ▸ hl) hp
        · exact absurd (h ▸ hl) h2A
      have := Finset.card_le_card this
      simp at this
      omega
    have h6 := hord _ hp 2 (hmem _ h2A)
    have hC : ¬ (x 2 < x 0 ∧ x 2 < x 1) := fun hC => by
      rw [ep, e2] at h6
      simp only [hC, and_self, true_or, ↓reduceIte] at h6
      exact lt_asymm h6 (hboth hC)
    rw [e, hq _ hp]
    rw [ek, ep] at h5
    rw [ek, ep]
    simp only [hC, false_or] at h5 ⊢
    split_ifs at * with a b <;> constructor <;> intro h <;> linarith

/-- **Who wins and what he pays** (Krishna, pp. 115-116, Figure 8.1), for the two bidders with a
common value `V`. Let `P` be the higher signal of the two rivals. If `V > P`, bidder `i` wins alone
and pays `P`; if `V < P` he does not win; and if he wins, then `V ≥ P`. -/
theorem english_outcome_common {x : Fin 3 → ℝ} (hx : ∀ k, 0 ≤ x k) {i : Fin 3} (hi : i ≠ 2) :
    (max (x (partner i)) (x 2) < threeValue i x →
        EnglishEfficiency.winners (plansAt tablePlan x) = {i} ∧
          salePrice (plansAt tablePlan x) = max (x (partner i)) (x 2)) ∧
      (i ∈ EnglishEfficiency.winners (plansAt tablePlan x) →
        max (x (partner i)) (x 2) ≤ threeValue i x) := by
  obtain ⟨h1, h2, h3, h4⟩ := partner_cases hi
  have hreg : RegularPlans {i} x (plansAt tablePlan x) :=
    tablePlan_regular_common hi fun k _ => rfl
  rw [threeValue_partner hi]
  constructor
  · intro h
    obtain ⟨ha, hb⟩ := max_lt_iff.1 h
    have hw : EnglishEfficiency.winners (plansAt tablePlan x) = {i} := by
      refine hreg.wins hx fun A q _ _ hq _ _ t hmin hex => ?_
      by_cases hp : partner i ∈ A
      · have : t ≤ x (partner i) := hmin _ (Finset.mem_sdiff.2 ⟨hp, by simpa using h2⟩)
        have e : plansAt tablePlan x i A q = x i := by simp [plansAt, tablePlan, hi, hp]
        rw [e]; linarith
      · obtain ⟨l, hl, rfl⟩ := hex
        have : l = 2 := by
          obtain ⟨hlA, hli⟩ := Finset.mem_sdiff.1 hl
          rcases h4 l with h | h | h
          · exact absurd h (by simpa using hli)
          · exact absurd (h ▸ hlA) hp
          · exact h
        subst this
        have e : plansAt tablePlan x i A q = 1 / 2 * x i + 1 / 2 * x (partner i) := by
          simp [plansAt, tablePlan, hi, hp, hq _ hp]
        rw [e]; exact hb
    refine ⟨hw, ?_⟩
    obtain ⟨p1, l, hl, p2⟩ := hreg.price hx (by simp) (by rw [hw]; simp)
    refine le_antisymm ?_ (max_le (p1 _ h2) (p1 _ hi.symm))
    rw [p2]
    rcases h4 l with h | h | h
    · exact absurd h hl
    · rw [h]; exact le_max_left _ _
    · rw [h]; exact le_max_right _ _
  · intro hw
    have hpos : ∀ k, 0 ≤ pathExit x k := fun k => by
      unfold pathExit
      split_ifs
      · exact hx _
      · exact hx _
      · linarith [hx k, hx (partner k)]
    have hm := ((tablePlan_regular x).winners hpos hw).1
    have m1 := hm (partner i)
    have m2 := hm 2
    have e2 : pathExit x 2 = x 2 := by simp only [pathExit, ↓reduceIte]
    simp only [e2] at m2
    simp only [pathExit, hi, h1, h3, ↓reduceIte] at m1 m2
    have hC : (x 2 < x 0 ∧ x 2 < x 1) ↔ (x 2 < x i ∧ x 2 < x (partner i)) := by
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · simp [partner]
      · simp [partner, and_comm]
    simp only [hC] at m1 m2
    refine max_le ?_ ?_
    · split_ifs at m1 with a b b <;> first | linarith | grind
    · split_ifs at m1 m2 with a b b <;> first | linarith | grind

/-- **Bidder 3 wins** if and only if her value exceeds the common value, and then she pays the
common value (Krishna, p. 116). -/
theorem english_outcome_private {x : Fin 3 → ℝ} (hx : ∀ k, 0 ≤ x k) :
    (1 / 2 * x 0 + 1 / 2 * x 1 < x 2 →
        EnglishEfficiency.winners (plansAt tablePlan x) = {2} ∧
          salePrice (plansAt tablePlan x) = 1 / 2 * x 0 + 1 / 2 * x 1) ∧
      (2 ∈ EnglishEfficiency.winners (plansAt tablePlan x) →
        1 / 2 * x 0 + 1 / 2 * x 1 ≤ x 2) := by
  have hpos : ∀ k, 0 ≤ pathExit x k := fun k => by
    unfold pathExit
    split_ifs
    · exact hx _
    · exact hx _
    · linarith [hx k, hx (partner k)]
  have e0 : pathExit x 0 = if (x 2 < x 0 ∧ x 2 < x 1) ∨ x 0 ≤ x 1 then x 0
      else 1 / 2 * x 0 + 1 / 2 * x 1 := by simp [pathExit, partner]
  have e1 : pathExit x 1 = if (x 2 < x 0 ∧ x 2 < x 1) ∨ x 1 ≤ x 0 then x 1
      else 1 / 2 * x 1 + 1 / 2 * x 0 := by simp [pathExit, partner]
  have e2 : pathExit x 2 = x 2 := by simp only [pathExit, ↓reduceIte]
  have hreg : RegularPlans {2} (fun k => if x k ≤ x (partner k) then x k else
      1 / 2 * x k + 1 / 2 * x (partner k)) (plansAt tablePlan x) :=
    tablePlan_regular_private fun k _ => rfl
  constructor
  · intro h
    have hC : ¬ (x 2 < x 0 ∧ x 2 < x 1) := fun hc => by linarith [hc.1, hc.2]
    simp only [hC, false_or] at e0 e1
    have hw : EnglishEfficiency.winners (plansAt tablePlan x) = {2} := by
      have hlt : ∀ k, k ≠ 2 → pathExit x k < pathExit x 2 := fun k hk => by
        have : k = 0 ∨ k = 1 := by omega
        rw [e2]
        rcases this with rfl | rfl
        · rw [e0]; split_ifs <;> linarith
        · rw [e1]; split_ifs <;> linarith
      obtain ⟨w, hw⟩ := winners_nonempty (plansAt tablePlan x)
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩
      · refine (tablePlan_regular x).mem_winners hpos fun k => ?_
        by_cases hk : k = 2
        · rw [hk]
        · exact (hlt k hk).le
      · intro k hk
        by_contra hk2
        exact absurd (((tablePlan_regular x).winners hpos hk).1 2) (not_le.2 (hlt k hk2))
    refine ⟨hw, ?_⟩
    have hpos' : ∀ k, 0 ≤ (if x k ≤ x (partner k) then x k else
        1 / 2 * x k + 1 / 2 * x (partner k)) := fun k => by
      split_ifs
      · exact hx _
      · linarith [hx k, hx (partner k)]
    obtain ⟨p1, l, hl, p2⟩ := hreg.price hpos' (by simp) (by rw [hw]; simp)
    have q0 := p1 0 (by decide)
    have q1 := p1 1 (by decide)
    have hl' : l = 0 ∨ l = 1 := by omega
    have r0 : partner 0 = 1 := rfl
    have r1 : partner 1 = 0 := rfl
    simp only [r0, r1] at q0 q1
    rcases hl' with rfl | rfl <;> simp only [r0, r1] at p2 <;> split_ifs at * <;> linarith
  · intro hw
    have hm := ((tablePlan_regular x).winners hpos hw).1
    have m0 := hm 0
    have m1 := hm 1
    rw [e0, e2] at m0
    rw [e1, e2] at m1
    split_ifs at m0 m1 <;> linarith

/-- **Example 8.1: equilibrium of the English auction** (Krishna, p. 115). The strategies of the
table form an ex post equilibrium: at every signal profile no bidder gains by any other contingent
plan, that is, by any other choice of exit prices after the possible histories. -/
theorem example_8_1_english_equilibrium : IsExPostEquilibrium threeValuations tablePlan := by
  intro x hx i d
  have hx0 : ∀ k, 0 ≤ x k := hx.1
  by_cases hi : i = 2
  · subst hi
    refine stay_until_value_optimal threeValuations (hx0 2) ?_ ?_ d
    · rw [threeValuations_v]; simp [threeValue]
    · funext A q; simp [plansAt, tablePlan]
  obtain ⟨h1, h2, h3, h4⟩ := partner_cases hi
  set P := max (x (partner i)) (x 2) with hP
  obtain ⟨o1, o2⟩ := english_outcome_common hx0 hi
  have hprice : ∀ d, i ∈ EnglishEfficiency.winners (Function.update (plansAt tablePlan x) i d) →
      P ≤ salePrice (Function.update (plansAt tablePlan x) i d) := fun d hw => by
    have hreg : RegularPlans {i} x (Function.update (plansAt tablePlan x) i d) :=
      tablePlan_regular_common hi fun k hk => Function.update_of_ne hk _ _
    obtain ⟨p1, -⟩ := hreg.price hx0 (by simp) hw
    exact max_le (p1 _ h2) (p1 _ (Ne.symm hi))
  have hup : EnglishEfficiency.englishPayoff threeValuations x
      (Function.update (plansAt tablePlan x) i d) i ≤
      max 0 (threeValue i x - P) := by
    unfold EnglishEfficiency.englishPayoff
    split_ifs with hw
    · have hc : (1 : ℝ) ≤ ((EnglishEfficiency.winners
          (Function.update (plansAt tablePlan x) i d)).card : ℝ) := by
        exact_mod_cast Finset.card_pos.2 ⟨i, hw⟩
      rw [threeValuations_v]
      have h5 := hprice d hw
      rw [div_le_iff₀ (by linarith)]
      have h6 := le_max_left 0 (threeValue i x - P)
      have h7 := le_max_right 0 (threeValue i x - P)
      nlinarith
    · exact le_max_left _ _
  refine hup.trans ?_
  rcases lt_or_ge P (threeValue i x) with h | h
  · obtain ⟨hw, hp⟩ := o1 h
    rw [max_eq_right (sub_nonneg.2 h.le)]
    unfold EnglishEfficiency.englishPayoff
    simp [hw, hp, threeValuations_v, hP]
  · rw [max_eq_left (sub_nonpos.2 h)]
    unfold EnglishEfficiency.englishPayoff
    split_ifs with hw
    · have h5 := o2 hw
      have hreg : RegularPlans {i} x (plansAt tablePlan x) :=
        tablePlan_regular_common hi fun k _ => rfl
      obtain ⟨-, l, hl, p2⟩ := hreg.price hx0 (by simp) hw
      have h6 : salePrice (plansAt tablePlan x) ≤ P := by
        rw [p2]
        rcases h4 l with h | h | h
        · exact absurd h hl
        · rw [h]; exact le_max_left _ _
        · rw [h]; exact le_max_right _ _
      rw [threeValuations_v]
      exact div_nonneg (by linarith) (Nat.cast_nonneg _)
    · exact le_rfl

/-- The equilibrium is an ex post equilibrium for every distribution of the signals. -/
theorem example_8_1_english_noRegret
    (S : SignalStructure fun i => Set.Icc (0 : ℝ) (threeValuations.ω i)) :
    (EnglishEfficiency.englishGame threeValuations S).NoRegret fun i t => tablePlan i t :=
  (EnglishEfficiency.isExPostEquilibrium_iff_noRegret _ _ S).1 example_8_1_english_equilibrium

/-! ### Expected payments -/

/-- What bidder `i` pays in the English auction, on average over a random draw. -/
noncomputable def englishPayment (s : Fin 3 → ExitPlan (Fin 3)) (i : Fin 3) : ℝ :=
  if i ∈ EnglishEfficiency.winners s then
    salePrice s / ((EnglishEfficiency.winners s).card : ℝ) else 0

/-- The payments add up to the price. -/
theorem sum_englishPayment (s : Fin 3 → ExitPlan (Fin 3)) :
    ∑ i, englishPayment s i = salePrice s := by
  have hc : ((EnglishEfficiency.winners s).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_pos.2 (winners_nonempty s)).ne'
  simp only [englishPayment]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- **Example 8.1: outcomes of the English auction** (Krishna, pp. 115-116, Figure 8.1). With
probability one: bidder 1 pays the higher of `x₂` and `x₃` if this is less than `x₁/2 + x₂/2`, and
nothing otherwise; the same holds for bidder 2 with the names exchanged; and bidder 3 pays
`x₁/2 + x₂/2` if this is less than `x₃`, and nothing otherwise. -/
theorem example_8_1_english_outcome : ∀ᵐ x ∂(cubeLaw 3),
    (∀ i, i ≠ 2 → englishPayment (plansAt tablePlan x) i =
      if max (x (partner i)) (x 2) < 1 / 2 * x 0 + 1 / 2 * x 1 then max (x (partner i)) (x 2)
        else 0) ∧
      englishPayment (plansAt tablePlan x) 2 =
        if 1 / 2 * x 0 + 1 / 2 * x 1 < x 2 then 1 / 2 * x 0 + 1 / 2 * x 1 else 0 := by
  have l1 : (![1, -1, 0] : Fin 3 → ℝ) ≠ 0 := fun h => by
    simpa using congrFun h 0
  have l2 : (![1, 1, -2] : Fin 3 → ℝ) ≠ 0 := fun h => by
    simpa using congrFun h 0
  filter_upwards [ae_cubeLaw_mem 3, ae_cubeLaw_linear l1, ae_cubeLaw_linear l2] with x hx h1 h2
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at h1 h2
  have h1' : x 0 - x 1 ≠ 0 := fun h => h1 (by linarith)
  have h2' : x 0 + x 1 - 2 * x 2 ≠ 0 := fun h => h2 (by linarith)
  have hx0 : ∀ k, 0 ≤ x k := fun k => (hx k).1
  constructor
  · intro i hi
    obtain ⟨o1, o2⟩ := english_outcome_common hx0 hi
    have hv : threeValue i x = 1 / 2 * x 0 + 1 / 2 * x 1 := by simp [threeValue, hi]
    rw [hv] at o1 o2
    unfold englishPayment
    by_cases h : max (x (partner i)) (x 2) < 1 / 2 * x 0 + 1 / 2 * x 1
    · obtain ⟨hw, hp⟩ := o1 h
      simp only [h, hw, hp, Finset.mem_singleton, ↓reduceIte, Finset.card_singleton, Nat.cast_one,
        div_one]
    · have hn : i ∉ EnglishEfficiency.winners (plansAt tablePlan x) := fun hw => by
        have he := le_antisymm (o2 hw) (not_lt.1 h)
        have : i = 0 ∨ i = 1 := by omega
        rcases max_choice (x (partner i)) (x 2) with hm | hm <;> rw [hm] at he
        · rcases this with rfl | rfl
          · exact h1' (by simp only [partner, Matrix.cons_val_zero] at he; linarith)
          · exact h1' (by simp only [partner, Matrix.cons_val_one, Matrix.cons_val_zero] at he
                          linarith)
        · exact h2' (by linarith)
      simp only [hn, h, ↓reduceIte]
  · obtain ⟨o1, o2⟩ := english_outcome_private hx0
    unfold englishPayment
    by_cases h : 1 / 2 * x 0 + 1 / 2 * x 1 < x 2
    · obtain ⟨hw, hp⟩ := o1 h
      simp only [h, hw, hp, Finset.mem_singleton, ↓reduceIte, Finset.card_singleton, Nat.cast_one,
        div_one]
    · have hn : 2 ∉ EnglishEfficiency.winners (plansAt tablePlan x) := fun hw =>
        h2' (by linarith [o2 hw, not_lt.1 h])
      simp only [hn, h, ↓reduceIte]

/-- The integral of the higher of `c` and a uniform signal. -/
theorem integral_max' {c A : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ A) :
    ∫ z in (0 : ℝ)..A, max c z = (A ^ 2 + c ^ 2) / 2 := by
  rw [integral_two_quartics h0 h1 c 0 0 0 0 0 1 0 0 0
    (fun x _ hx => by rw [max_eq_left hx.le]; ring) fun x hx _ => by rw [max_eq_right hx.le]; ring]
  ring

/-- The payment of bidder 1 for given signals of the bidders with the common value. -/
theorem integral_payment_common {a b : ℝ} (ha : a < 1) (hb0 : 0 < b) :
    ∫ c in (0 : ℝ)..1, (if max b c < 1 / 2 * a + 1 / 2 * b then max b c else 0) =
      if b < a then ((1 / 2 * a + 1 / 2 * b) ^ 2 + b ^ 2) / 2 else 0 := by
  by_cases h : b < a
  · simp only [h, ↓reduceIte]
    rw [← integral_max' hb0.le (A := 1 / 2 * a + 1 / 2 * b) (by linarith)]
    refine integral_cut (by linarith) (by linarith) (fun c _ hc => ?_) fun c hc _ => ?_
    · simp only [max_lt (show b < 1 / 2 * a + 1 / 2 * b by linarith) hc, ↓reduceIte]
    · simp only [not_lt.2 (hc.le.trans (le_max_right b c)), ↓reduceIte]
  · have h2 : ∀ c, ¬ max b c < 1 / 2 * a + 1 / 2 * b := fun c =>
      not_lt.2 ((by linarith : 1 / 2 * a + 1 / 2 * b ≤ b).trans (le_max_left _ _))
    simp only [h2, h, ↓reduceIte, intervalIntegral.integral_zero]

/-- The expectation of a payment that is given by a bounded formula. -/
theorem integral_payment {i : Fin 3} {g : (Fin 3 → ℝ) → ℝ} (hm : Measurable g)
    (hC : ∀ x, (∀ j, x j ∈ Set.Icc (0 : ℝ) 1) → |g x| ≤ 1)
    (h : ∀ᵐ x ∂(cubeLaw 3), englishPayment (plansAt tablePlan x) i = g x) :
    Integrable (fun x => englishPayment (plansAt tablePlan x) i) (cubeLaw 3) ∧
      ∫ x, englishPayment (plansAt tablePlan x) i ∂(cubeLaw 3) =
        ∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, ∫ c in (0 : ℝ)..1, g ![a, b, c] := by
  have hg := integrable_cubeLaw hm hC
  exact ⟨hg.congr (h.mono fun x hx => hx.symm), by rw [integral_congr_ae h, integral_cube hg]⟩

theorem abs_ite_le {p : Prop} [Decidable p] {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    |if p then t else 0| ≤ 1 := by
  split_ifs
  · rw [abs_of_nonneg h0]; exact h1
  · simp

/-- Two iterated integrals over the unit square agree if the integrands do in the interior. -/
theorem integral_square_congr {f g : ℝ → ℝ → ℝ}
    (h : ∀ a b, 0 < a → a < 1 → 0 < b → b < 1 → f a b = g a b) :
    ∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, f a b = ∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, g a b := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun a ha => ?_
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun b hb => h a b ha.1 ha.2 hb.1 hb.2

/-- **Example 8.1: expected payments in the English auction** (Krishna, p. 116): `11/96` for bidder
1, the same for bidder 2, and `5/24` for bidder 3. -/
theorem example_8_1_english_payments :
    ∫ x, englishPayment (plansAt tablePlan x) 0 ∂(cubeLaw 3) = 11 / 96 ∧
      ∫ x, englishPayment (plansAt tablePlan x) 1 ∂(cubeLaw 3) = 11 / 96 ∧
      ∫ x, englishPayment (plansAt tablePlan x) 2 ∂(cubeLaw 3) = 5 / 24 ∧
      ∀ i, Integrable (fun x => englishPayment (plansAt tablePlan x) i) (cubeLaw 3) := by
  have hp : ∀ i : Fin 3, i ≠ 2 → Measurable (fun x : Fin 3 → ℝ =>
      if max (x (partner i)) (x 2) < 1 / 2 * x 0 + 1 / 2 * x 1 then max (x (partner i)) (x 2)
        else 0) ∧ ∀ x : Fin 3 → ℝ, (∀ j, x j ∈ Set.Icc (0 : ℝ) 1) →
      |if max (x (partner i)) (x 2) < 1 / 2 * x 0 + 1 / 2 * x 1 then max (x (partner i)) (x 2)
        else 0| ≤ 1 := fun i _ =>
    ⟨Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const,
      fun x hx => abs_ite_le ((hx 2).1.trans (le_max_right _ _)) (max_le (hx _).2 (hx 2).2)⟩
  obtain ⟨i0, e0⟩ := integral_payment (hp 0 (by decide)).1 (hp 0 (by decide)).2
    (example_8_1_english_outcome.mono fun x hx => hx.1 0 (by decide))
  obtain ⟨i1, e1⟩ := integral_payment (hp 1 (by decide)).1 (hp 1 (by decide)).2
    (example_8_1_english_outcome.mono fun x hx => hx.1 1 (by decide))
  obtain ⟨i2, e2⟩ := integral_payment (i := 2)
    (g := fun x => if 1 / 2 * x 0 + 1 / 2 * x 1 < x 2 then 1 / 2 * x 0 + 1 / 2 * x 1 else 0)
    (Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const)
    (fun x hx => abs_ite_le (by linarith [(hx 0).1, (hx 1).1]) (by linarith [(hx 0).2, (hx 1).2]))
    (example_8_1_english_outcome.mono fun x hx => hx.2)
  refine ⟨?_, ?_, ?_, fun i => ?_⟩
  · rw [e0]
    refine (integral_square_congr (g := fun a b =>
      if b < a then ((1 / 2 * a + 1 / 2 * b) ^ 2 + b ^ 2) / 2 else 0)
      fun a b h1 h2 h3 h4 => integral_payment_common h2 h3).trans ?_
    rw [integral_eq_quartic zero_le_one 0 0 0 (11 / 24) 0 fun a h0 h1 => ?_]
    · norm_num
    · rw [integral_two_quartics h0.le h1.le (a ^ 2 / 8) (a / 4) (5 / 8) 0 0 0 0 0 0 0
        (fun b _ hb => by simp only [hb, ↓reduceIte]; ring)
        fun b hb _ => by simp only [not_lt.2 hb.le, ↓reduceIte]; ring]
      ring
  · rw [e1]
    refine (integral_square_congr (g := fun a b =>
      if a < b then ((1 / 2 * b + 1 / 2 * a) ^ 2 + a ^ 2) / 2 else 0)
      fun a b h1 h2 h3 h4 => ?_).trans ?_
    · rw [← integral_payment_common h4 h1, add_comm (1 / 2 * b)]
      rfl
    · rw [integral_eq_quartic zero_le_one (1 / 24) (1 / 8) (5 / 8) (-(19 / 24)) 0 fun a h0 h1 => ?_]
      · norm_num
      · rw [integral_two_quartics h0.le h1.le 0 0 0 0 0 (5 * a ^ 2 / 8) (a / 4) (1 / 8) 0 0
          (fun b _ hb => by simp only [not_lt.2 hb.le, ↓reduceIte]; ring)
          fun b hb _ => by simp only [hb, ↓reduceIte]; ring]
        ring
  · rw [e2]
    refine (integral_square_congr (g := fun a b =>
      (1 / 2 * a + 1 / 2 * b) * (1 - (1 / 2 * a + 1 / 2 * b))) fun a b h1 h2 h3 h4 => ?_).trans ?_
    · rw [integral_two_quartics (m := 1 / 2 * a + 1 / 2 * b) (by linarith) (by linarith)
        0 0 0 0 0 (1 / 2 * a + 1 / 2 * b) 0 0 0 0]
      · ring
      · intro c _ hc
        change (if 1 / 2 * a + 1 / 2 * b < c then 1 / 2 * a + 1 / 2 * b else 0) = _
        simp only [not_lt.2 hc.le, ↓reduceIte]; ring
      · intro c hc _
        change (if 1 / 2 * a + 1 / 2 * b < c then 1 / 2 * a + 1 / 2 * b else 0) = _
        simp only [hc, ↓reduceIte]; ring
    · rw [integral_eq_quartic zero_le_one (1 / 6) (1 / 4) (-(1 / 4)) 0 0 fun a h0 h1 => ?_]
      · norm_num
      · rw [integral_eq_quartic zero_le_one (a / 2 - a ^ 2 / 4) (1 / 2 - a / 2) (-(1 / 4)) 0 0
          fun b _ _ => by ring]
        ring
  · fin_cases i
    · exact i0
    · exact i1
    · exact i2

/-- **The iterated integrals on p. 116** (Krishna) have the values stated there. -/
theorem example_8_1_english_integrals :
    ∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..x₁, ((∫ _x₃ in (0 : ℝ)..x₂, x₂) +
        ∫ x₃ in x₂..(1 / 2 * x₁ + 1 / 2 * x₂), x₃) = 11 / 96 ∧
      2 * ∫ x₃ in (0 : ℝ)..1, ((∫ x₁ in (0 : ℝ)..x₃, ∫ x₂ in (0 : ℝ)..x₁,
          (1 / 2 * x₁ + 1 / 2 * x₂)) +
        ∫ x₁ in x₃..(min (2 * x₃) 1), ∫ x₂ in (0 : ℝ)..(2 * x₃ - x₁),
          (1 / 2 * x₁ + 1 / 2 * x₂)) = 5 / 24 := by
  constructor
  · rw [integral_eq_quartic zero_le_one 0 0 0 (11 / 24) 0 fun a h0 h1 => ?_]
    · norm_num
    · rw [integral_eq_quartic h0.le (a ^ 2 / 8) (a / 4) (5 / 8) 0 0 fun b hb0 hb => ?_]
      · ring
      · rw [intervalIntegral.integral_const, integral_id, smul_eq_mul]; ring
  · have h1 : ∀ z : ℝ, 0 < z → ∫ x₁ in (0 : ℝ)..z, ∫ x₂ in (0 : ℝ)..x₁,
        (1 / 2 * x₁ + 1 / 2 * x₂) = z ^ 3 / 4 := fun z hz => by
      rw [integral_eq_quartic hz.le 0 0 (3 / 4) 0 0 fun a h0 _ => ?_]
      · ring
      · rw [integral_eq_quartic h0.le (a / 2) (1 / 2) 0 0 0 fun b _ _ => by ring]; ring
    have h2 : ∀ z m : ℝ, z ≤ m → m ≤ 2 * z → ∫ x₁ in z..m, ∫ x₂ in (0 : ℝ)..(2 * z - x₁),
        (1 / 2 * x₁ + 1 / 2 * x₂) = z ^ 2 * (m - z) - (m ^ 3 - z ^ 3) / 12 := fun z m hzm hm => by
      rw [integral_eq_quartic hzm (z ^ 2) 0 (-(1 / 4)) 0 0 fun a _ ha => ?_]
      · ring
      · rw [integral_eq_quartic (by linarith) (a / 2) (1 / 2) 0 0 0 fun b _ _ => by ring]; ring
    rw [integral_two_quartics (m := 1 / 2) (by norm_num) (by norm_num) 0 0 0 (2 / 3) 0
      (-(1 / 12)) 0 1 (-(2 / 3)) 0 (fun z h0 hz => ?_) fun z hz h3 => ?_]
    · norm_num
    · rw [h1 z h0, min_eq_left (by linarith), h2 z _ (by linarith) le_rfl]; ring
    · rw [h1 z (by linarith), min_eq_right (by linarith), h2 z _ h3.le (by linarith)]; ring

/-- **Example 8.1** (Krishna, pp. 113-116). With asymmetric bidders the expected revenue of a
second-price auction may exceed that of an English auction: in the equilibria above the expected
revenue of the English auction is `7/16`, and that of the second-price auction is `175/384`. -/
theorem example_8_1 :
    ∫ x, salePrice (plansAt tablePlan x) ∂(cubeLaw 3) = 7 / 16 ∧
      ∫ x, threePrice (7 / 8) x ∂(cubeLaw 3) = 175 / 384 ∧
      ∫ x, salePrice (plansAt tablePlan x) ∂(cubeLaw 3) <
        ∫ x, threePrice (7 / 8) x ∂(cubeLaw 3) := by
  obtain ⟨m0, m1, m2, hi⟩ := example_8_1_english_payments
  have h1 : ∫ x, salePrice (plansAt tablePlan x) ∂(cubeLaw 3) = 7 / 16 := by
    simp only [← sum_englishPayment]
    rw [integral_finsetSum _ fun i _ => hi i, Fin.sum_univ_three, m0, m1, m2]
    norm_num
  have h2 : ∫ x, threePrice (7 / 8) x ∂(cubeLaw 3) = 175 / 384 :=
    (example_8_1_revenue (k := 7 / 8) (by norm_num) (by norm_num)).2.2
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

end Krishna.Asymmetries

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Example 8.2: public information may decrease revenue

Krishna, *Auction Theory*, pp. 116-118. Two bidders have the values `v₁ = x₁ + α (x₂ + s)` and
`v₂ = x₂`, where `x₁`, `x₂` and the public signal `s` are independent and uniform on `[0, 1]`.

* `hiddenAuction`, `openAuction`: the second-price auction if `S` is not disclosed, and if `S = s`
  is disclosed.
* `example_8_2_hidden`, `example_8_2_open`: the equilibria. They hold for all `0 ≤ α < 1`; the
  condition `α < 2/3` of the text says that `β₁(0) < 1` (`claim_8_2_two_thirds`).
* `example_8_2_regret_printed_false`: at `x₁ = x₂ = 1` bidder 1 does have regrets. The equilibria
  are Bayesian-Nash equilibria, because this happens with probability zero.
* `example_8_2_conditional`, `example_8_2_conditional_printed_false`: given `x₁` and `x₂`,
  disclosure does not raise the expected price, but lowers it strictly only for some of them.
* `example_8_2`: the expected revenue is strictly lower if `S` is disclosed.
-/

namespace Krishna.Asymmetries

open MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

/-- The values in Example 8.2 (Krishna, p. 117). -/
def publicValue (α s : ℝ) (i : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  if i = 0 then x 0 + α * (x 1 + s) else x 1

/-- The second-price auction after the public signal `s` has been disclosed. -/
noncomputable def openAuction (α s : ℝ) :
    IncompleteGame (fun _ : Fin 2 => ℝ) (fun _ : Fin 2 => ℝ) :=
  sealedBidGame (secondPrice (Fin 2) 0) (unitSignals 2) (publicValue α s)

/-- The second-price auction if the public signal is not disclosed: payoffs are averages over
`s`. -/
noncomputable def hiddenAuction (α : ℝ) :
    IncompleteGame (fun _ : Fin 2 => ℝ) (fun _ : Fin 2 => ℝ) where
  signals := unitSignals 2
  payoff i b x := ∫ s in (0 : ℝ)..1, (secondPrice (Fin 2) 0).payoff b i (publicValue α s i x)

/-- The strategies of Example 8.2 (Krishna, p. 117), where `c` is the disclosed value of `S`, or
`E[S] = 1/2` if it is not disclosed. -/
noncomputable def cappedBids (α c : ℝ) (i : Fin 2) (t : ℝ) : ℝ :=
  if i = 0 then min (1 / (1 - α) * t + α / (1 - α) * c) 1 else t

/-- Without disclosure the auction is the one in which `s` is replaced by `E[S] = 1/2`. -/
theorem hiddenAuction_eq (α : ℝ) : hiddenAuction α = openAuction α (1 / 2) := by
  have h : ∀ (i : Fin 2) (b x : Fin 2 → ℝ),
      ∫ s in (0 : ℝ)..1, (secondPrice (Fin 2) 0).payoff b i (publicValue α s i x) =
        (secondPrice (Fin 2) 0).payoff b i (publicValue α (1 / 2) i x) := fun i b x => by
    simp only [secondPrice_payoff, publicValue]
    set w := winProb 0 b i
    set p := max 0 (highestRival b i)
    split_ifs
    · rw [integral_eq_quartic zero_le_one (w * (x 0 + α * x 1 - p)) (w * α) 0 0 0
        fun s _ _ => by ring]
      ring
    · simp
  unfold hiddenAuction openAuction sealedBidGame
  congr 1
  funext i b x
  exact h i b x

theorem measurable_cappedBids (α c : ℝ) (i : Fin 2) : Measurable (cappedBids α c i) := by
  unfold cappedBids; split_ifs <;> fun_prop

theorem measurable_publicValue (α s : ℝ) (i : Fin 2) : Measurable (publicValue α s i) := by
  unfold publicValue; split_ifs <;> fun_prop

/-- The bid of bidder 1 exceeds a bid `y < 1` of bidder 2 if and only if his value does. -/
theorem lt_cappedBid_iff {α c x y : ℝ} (hα1 : α < 1) (hy : y < 1) :
    (y < cappedBids α c 0 x ↔ y < x + α * (y + c)) ∧
      (cappedBids α c 0 x < y ↔ x + α * (y + c) < y) := by
  have hd : 0 < 1 - α := by linarith
  have e : 1 / (1 - α) * x + α / (1 - α) * c = (x + α * c) / (1 - α) := by ring
  simp only [cappedBids, ↓reduceIte, e, lt_min_iff, min_lt_iff, hy, and_true, not_lt.2 hy.le,
    or_false]
  rw [lt_div_iff₀ hd, div_lt_iff₀ hd]
  constructor <;> constructor <;> intro h <;> linarith

/-- **Example 8.2: the equilibrium for a disclosed signal** (Krishna, p. 117). For every `s ≥ 0` the
strategies `β̂₁(x₁, s) = min(x₁/(1-α) + α s/(1-α), 1)` and `β̂₂(x₂, s) = x₂` form an equilibrium of
the second-price auction, for all `0 ≤ α < 1`. -/
theorem example_8_2_open {α s : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hs : 0 ≤ s) :
    (openAuction α s).IsBNEOn (fun _ => Set.Icc 0 1) (cappedBids α s) := by
  have := isProbabilityMeasure_unitLaw
  have := isProbabilityMeasure_cubeLaw 2
  intro i t ht b
  have hint : ∀ b, (openAuction α s).interim (cappedBids α s) i t b =
      ∫ x, (secondPrice (Fin 2) 0).payoff (Function.update (playAt (cappedBids α s) x) i b) i
        (publicValue α s i (Function.update x i t)) ∂(cubeLaw 2) := fun b =>
    IncompleteGame.interim_indep (fun _ : Fin 2 => unitLaw)
      (fun i b x => (secondPrice (Fin 2) 0).payoff b i (publicValue α s i x)) (cappedBids α s) i t b
      (measurable_deviation (secondPrice_isMeasurable 0) (measurable_cappedBids α s)
        (measurable_publicValue α s i) i b)
  have hV : Measurable fun x : Fin 2 → ℝ => publicValue α s i (Function.update x i t) :=
    (measurable_publicValue α s i).comp measurable_update_left
  have hI : ∀ b, Integrable (fun x : Fin 2 → ℝ => (secondPrice (Fin 2) 0).payoff
      (Function.update (playAt (cappedBids α s) x) i b) i
        (publicValue α s i (Function.update x i t))) (cubeLaw 2) := fun b => by
    refine integrable_cubeLaw (measurable_deviation (secondPrice_isMeasurable 0)
      (measurable_cappedBids α s) hV i b) (C := (1 + α * (1 + s)) + (|(0 : ℝ)| + |b|))
      fun x hx => ?_
    refine (abs_secondPrice_payoff_le _ _ _ _).trans ?_
    rw [Function.update_self]
    refine add_le_add ?_ le_rfl
    have hu : ∀ j, Function.update x i t j ∈ Set.Icc (0 : ℝ) 1 := fun j => by
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact ht
      · rw [Function.update_of_ne hj]; exact hx j
    have h0 := hu 0
    have h1 := hu 1
    unfold publicValue
    split_ifs
    · rw [abs_of_nonneg (by have := h0.1; have := h1.1; positivity)]
      have := mul_le_mul_of_nonneg_left (add_le_add_left h1.2 s) hα0
      linarith [h0.2]
    · rw [abs_of_nonneg h1.1]
      have : 0 ≤ α * (1 + s) := by positivity
      linarith [h1.2]
  rw [hint, hint]
  refine integral_mono_ae (hI b) (hI _) ?_
  filter_upwards [ae_cubeLaw_mem 2, ae_cubeLaw_ne 1 1] with x hx hne
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
  · have e : ∀ b, (secondPrice (Fin 2) 0).payoff
        (Function.update (playAt (cappedBids α s) x) 0 b) 0
        (publicValue α s 0 (Function.update x 0 t)) = duelProfit b (x 1) (t + α * (x 1 + s)) :=
      fun b => by
        rw [secondPrice_two_payoff, Function.update_self]
        congr 1
    rw [e, e]
    have hx1 := (hx 1).1
    have hlt : x 1 < 1 := lt_of_le_of_ne (hx 1).2 hne
    obtain ⟨c1, c2⟩ := lt_cappedBid_iff (c := s) (x := t) hα1 hlt
    have hβ : 0 ≤ cappedBids α s 0 t := by
      simp only [cappedBids, ↓reduceIte]
      have := ht.1
      have : 0 < 1 - α := by linarith
      exact le_min (by positivity) zero_le_one
    refine (duelProfit_le _ _ _).trans ?_
    rw [max_eq_right hx1]
    rcases lt_trichotomy (x 1) (cappedBids α s 0 t) with h | h | h
    · rw [duelProfit_win hβ h, max_eq_right hx1, max_eq_right (sub_nonneg.2 (c1.1 h).le)]
    · have h3 : x 1 = t + α * (x 1 + s) :=
        le_antisymm (not_lt.1 fun hc => absurd (c2.2 hc) (by rw [h]; exact lt_irrefl _))
          (not_lt.1 fun hc => absurd (c1.2 hc) (by rw [← h]; exact lt_irrefl _))
      rw [← h, duelProfit_tie hx1, ← h3]; simp
    · rw [duelProfit_lose h, max_eq_left (sub_nonpos.2 (c2.1 h).le)]
  · have e : publicValue α s 1 (Function.update x 1 t) = t := by simp [publicValue]
    have e2 : cappedBids α s 1 t = t := by simp [cappedBids]
    rw [e, e2]
    exact secondPrice_payoff_le_self 0 _ 1 t b

/-- **Example 8.2: the equilibrium without disclosure** (Krishna, p. 117):
`β₁(x₁) = min(x₁/(1-α) + α E[S]/(1-α), 1)` with `E[S] = 1/2`, and `β₂(x₂) = x₂`. -/
theorem example_8_2_hidden {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (hiddenAuction α).IsBNEOn (fun _ => Set.Icc 0 1) (cappedBids α (∫ s in (0 : ℝ)..1, s)) := by
  have h : ∫ s in (0 : ℝ)..1, s = 1 / 2 := by rw [integral_id]; norm_num
  rw [hiddenAuction_eq, h]
  exact example_8_2_open hα0 hα1 (by norm_num)

/-- **Why `α < 2/3`** (Krishna, p. 117). For `α < 1` this says that without disclosure the bid of
the signal `0` is below the cap `1`. For `2/3 ≤ α < 1` bidder 1 bids `1` whatever his signal, which
still is an equilibrium. -/
theorem claim_8_2_two_thirds {α : ℝ} (hα1 : α < 1) :
    cappedBids α (1 / 2) 0 0 < 1 ↔ α < 2 / 3 := by
  have hd : 0 < 1 - α := by linarith
  simp only [cappedBids, ↓reduceIte, min_lt_iff, lt_irrefl, or_false]
  rw [mul_zero, zero_add, div_mul_eq_mul_div, div_lt_one hd]
  constructor <;> intro h <;> linarith

/-- **Bidder 1 may have regrets** if `x₂ = 1`. The text (p. 117) states that `β₁(x₁) > β₂(x₂)` if
and only if `E[v₁(x₁, x₂, S)] > β₂(x₂)`, so that he never has regrets. This holds for `x₂ < 1`
(`lt_cappedBid_iff`). At `x₁ = x₂ = 1` his expected value `1 + 3α/2` exceeds the bid `1` of bidder
2, but the bids are equal; he wins with probability `1/2` only, and would gain by any higher
bid. -/
theorem example_8_2_regret_printed_false {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∫ s in (0 : ℝ)..1, publicValue α s 0 (fun _ => 1) > cappedBids α (1 / 2) 1 1 ∧
      cappedBids α (1 / 2) 0 1 = cappedBids α (1 / 2) 1 1) ∧
      ¬ (hiddenAuction α).NoRegret (cappedBids α (1 / 2)) := by
  have hd : 0 < 1 - α := by linarith
  have h1 : cappedBids α (1 / 2) 0 1 = 1 := by
    simp only [cappedBids, ↓reduceIte]
    refine min_eq_right ?_
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hd]
    linarith
  have h2 : cappedBids α (1 / 2) 1 1 = 1 := by simp [cappedBids]
  refine ⟨⟨?_, by rw [h1, h2]⟩, fun h => ?_⟩
  · rw [h2, integral_eq_quartic zero_le_one (1 + α) α 0 0 0 fun s _ _ => by
      simp only [publicValue, ↓reduceIte]; ring]
    linarith
  · have h3 := h 0 (fun _ => 1) 2
    rw [hiddenAuction_eq] at h3
    change (secondPrice (Fin 2) 0).payoff _ 0 (publicValue α (1 / 2) 0 _) ≤
      (secondPrice (Fin 2) 0).payoff _ 0 (publicValue α (1 / 2) 0 _) at h3
    rw [secondPrice_two_payoff, secondPrice_two_payoff, Function.update_self] at h3
    have e : Function.update (playAt (cappedBids α (1 / 2)) fun _ => 1) 0 2 (Fin.rev 0) = 1 := h2
    have e' : playAt (cappedBids α (1 / 2)) (fun _ => 1) (Fin.rev 0) = 1 := h2
    have e'' : playAt (cappedBids α (1 / 2)) (fun _ => 1) 0 = 1 := h1
    rw [e, e', e'', duelProfit_win (by norm_num) (by norm_num), duelProfit_tie zero_le_one] at h3
    simp only [publicValue, ↓reduceIte] at h3
    rw [max_eq_right zero_le_one] at h3
    linarith

/-! ### Revenue -/

/-- With two bidders the revenue is the lower bid. -/
theorem secondPrice_two_revenue {b : Fin 2 → ℝ} (hb : ∀ j, 0 ≤ b j) :
    (secondPrice (Fin 2) 0).revenueAt b = min (b 0) (b 1) := by
  rw [secondPrice_revenueAt b hb]
  refine eq_of_forall_ge_iff fun c => ?_
  rw [orderStat_le_iff (by norm_num) (by simp), Finset.card_filter, Fin.sum_univ_two, min_le_iff]
  by_cases h1 : c < b 0 <;> by_cases h2 : c < b 1 <;>
    simp [h1, h2, not_lt.1, not_le.2]

/-- **The equilibrium price** (Krishna, p. 117) for signals in `[0, 1]`:
`min(x₁/(1-α) + α c/(1-α), x₂)`, where `c` is `E[S]` or the disclosed `s`. -/
theorem example_8_2_price {α c : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hc : 0 ≤ c) {x : Fin 2 → ℝ}
    (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) :
    (secondPrice (Fin 2) 0).revenueAt (playAt (cappedBids α c) x) =
      min (1 / (1 - α) * x 0 + α / (1 - α) * c) (x 1) := by
  have hd : 0 < 1 - α := by linarith
  have h0 := (hx 0).1
  rw [secondPrice_two_revenue]
  · change min (min _ 1) (x 1) = _
    rw [min_assoc, min_eq_right (hx 1).2]
  · intro j
    simp only [playAt, cappedBids]
    split_ifs
    · subst j; exact le_min (by positivity) zero_le_one
    · have := (hx j).1; exact this

/-- The average of `min(A + B s, y)` over `s` in `[0, 1]`. -/
theorem integral_min_line {A B y : ℝ} (hB : 0 < B) :
    (y ≤ A → ∫ s in (0 : ℝ)..1, min (A + B * s) y = y) ∧
      (A + B ≤ y → ∫ s in (0 : ℝ)..1, min (A + B * s) y = A + B / 2) ∧
      (A < y → y < A + B → ∫ s in (0 : ℝ)..1, min (A + B * s) y = y - (y - A) ^ 2 / (2 * B)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h1 h2 => ?_⟩
  · rw [integral_eq_quartic zero_le_one y 0 0 0 0 fun s h0 _ => ?_]
    · ring
    · rw [min_eq_right (by nlinarith)]; ring
  · rw [integral_eq_quartic zero_le_one A B 0 0 0 fun s _ h1 => ?_]
    · ring
    · rw [min_eq_left (by nlinarith)]; ring
  · have hm0 : 0 ≤ (y - A) / B := div_nonneg (by linarith) hB.le
    have hm1 : (y - A) / B ≤ 1 := by rw [div_le_one hB]; linarith
    rw [integral_two_quartics hm0 hm1 A B 0 0 0 y 0 0 0 0 (fun s _ hs => ?_) fun s hs _ => ?_]
    · field_simp; ring
    · rw [lt_div_iff₀ hB] at hs
      rw [min_eq_left (by linarith)]; ring
    · rw [div_lt_iff₀ hB] at hs
      rw [min_eq_right (by linarith)]; ring

/-- **Example 8.2: the expected price given `x₁` and `x₂`** (Krishna, p. 117). The disclosure of `S`
does not raise it, since `min` is concave; and it lowers it strictly if and only if
`x₁/(1-α) < x₂ < x₁/(1-α) + α/(1-α)`, that is, if the public signal can be pivotal. -/
theorem example_8_2_conditional {α x₁ x₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∫ s in (0 : ℝ)..1, min (1 / (1 - α) * x₁ + α / (1 - α) * s) x₂ ≤
        min (1 / (1 - α) * x₁ + α / (1 - α) * (1 / 2)) x₂ ∧
      (∫ s in (0 : ℝ)..1, min (1 / (1 - α) * x₁ + α / (1 - α) * s) x₂ <
          min (1 / (1 - α) * x₁ + α / (1 - α) * (1 / 2)) x₂ ↔
        1 / (1 - α) * x₁ < x₂ ∧ x₂ < 1 / (1 - α) * x₁ + α / (1 - α)) := by
  have hB : 0 < α / (1 - α) := div_pos hα0 (by linarith)
  generalize 1 / (1 - α) * x₁ = A
  generalize α / (1 - α) = B at hB
  obtain ⟨c1, c2, c3⟩ := integral_min_line (A := A) (y := x₂) hB
  rcases le_or_gt x₂ A with h | h
  · rw [c1 h, min_eq_right (by linarith)]
    exact ⟨le_rfl, fun hc => absurd hc (lt_irrefl _), fun hc => absurd h (not_le.2 hc.1)⟩
  rcases le_or_gt (A + B) x₂ with h' | h'
  · rw [c2 h', min_eq_left (by linarith)]
    exact ⟨by linarith, fun hc => by linarith, fun hc => absurd h' (not_le.2 hc.2)⟩
  · have hlt : ∫ s in (0 : ℝ)..1, min (A + B * s) x₂ < min (A + B * (1 / 2)) x₂ := by
      rw [c3 h h', lt_min_iff]
      constructor
      · have h1 : A + B * (1 / 2) - (x₂ - (x₂ - A) ^ 2 / (2 * B)) =
            (A + B - x₂) ^ 2 / (2 * B) := by field_simp; ring
        have h2 : 0 < (A + B - x₂) ^ 2 / (2 * B) := by
          have : 0 < A + B - x₂ := by linarith
          positivity
        linarith
      · have : 0 < (x₂ - A) ^ 2 / (2 * B) := by
          have : 0 < x₂ - A := by linarith
          positivity
        linarith
    exact ⟨hlt.le, fun _ => ⟨h, h'⟩, fun _ => hlt⟩

/-- **The conditional inequality is not always strict.** The text (p. 117) states that disclosure
lowers the expected price strictly given any `x₁` and `x₂`. For `x₁ = 1/2` and `x₂ = 1/4` the price
is `x₂ = 1/4` in any case. -/
theorem example_8_2_conditional_printed_false {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∫ s in (0 : ℝ)..1, min (1 / (1 - α) * (1 / 2) + α / (1 - α) * s) (1 / 4) =
      min (1 / (1 - α) * (1 / 2) + α / (1 - α) * (1 / 2)) (1 / 4) := by
  have hd : 0 < 1 - α := by linarith
  have h1 : (1 : ℝ) / 4 ≤ 1 / (1 - α) * (1 / 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]; linarith
  have hB : 0 < α / (1 - α) := div_pos hα0 hd
  rw [(integral_min_line hB).1 h1, min_eq_right (by linarith)]

/-- The expected revenue without disclosure. -/
noncomputable def hiddenRevenue (α : ℝ) : ℝ :=
  ∫ x, (secondPrice (Fin 2) 0).revenueAt (playAt (cappedBids α (1 / 2)) x) ∂(cubeLaw 2)

/-- The expected revenue with disclosure. The third coordinate is the public signal. -/
noncomputable def openRevenue (α : ℝ) : ℝ :=
  ∫ y, (secondPrice (Fin 2) 0).revenueAt (playAt (cappedBids α (y 2)) ![y 0, y 1]) ∂(cubeLaw 3)

/-- **Example 8.2** (Krishna, pp. 116-118). With asymmetric bidders the release of public
information may lower the expected revenue of a second-price auction: here it does so strictly, for
all `0 < α < 1`. -/
theorem example_8_2 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : openRevenue α < hiddenRevenue α := by
  have := isProbabilityMeasure_cubeLaw 2
  have := isProbabilityMeasure_cubeLaw 3
  have hd : 0 < 1 - α := by linarith
  set f : (Fin 2 → ℝ) → ℝ → ℝ := fun x s => min (1 / (1 - α) * x 0 + α / (1 - α) * s) (x 1) with hf
  have hfc : Continuous (Function.uncurry f) := by
    simp only [hf, Function.uncurry_def]; fun_prop
  have hφc : Continuous fun x => ∫ s in (0 : ℝ)..1, f x s :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hfc 0 1
  have hf01 : ∀ x : Fin 2 → ℝ, (∀ j, x j ∈ Set.Icc (0 : ℝ) 1) → ∀ s, 0 ≤ s → |f x s| ≤ 1 :=
    fun x hx s hs => by
      have h0 := (hx 0).1
      rw [abs_of_nonneg (le_min (by positivity) (hx 1).1)]
      exact (min_le_right _ _).trans (hx 1).2
  have e1 : hiddenRevenue α = ∫ x, f x (1 / 2) ∂(cubeLaw 2) :=
    integral_congr_ae ((ae_cubeLaw_mem 2).mono fun x hx =>
      example_8_2_price hα0.le hα1 (by norm_num) hx)
  have hi1 : Integrable (fun x => f x (1 / 2)) (cubeLaw 2) :=
    integrable_cubeLaw (by fun_prop) fun x hx => hf01 x hx _ (by norm_num)
  have hi2 : Integrable (fun x => ∫ s in (0 : ℝ)..1, f x s) (cubeLaw 2) := by
    refine integrable_cubeLaw hφc.measurable (C := 1) fun x hx => ?_
    have := intervalIntegral.norm_integral_le_of_norm_le_const (f := f x) (a := 0) (b := 1) (C := 1)
      fun s hs => by
        rw [Set.uIoc_of_le zero_le_one] at hs
        exact hf01 x hx s hs.1.le
    simpa using this
  have e2 : openRevenue α = ∫ x, (∫ s in (0 : ℝ)..1, f x s) ∂(cubeLaw 2) := by
    have h1 : openRevenue α = ∫ y, f ![y 0, y 1] (y 2) ∂(cubeLaw 3) := by
      refine integral_congr_ae ((ae_cubeLaw_mem 3).mono fun y hy => ?_)
      refine example_8_2_price hα0.le hα1 (hy 2).1 fun j => ?_
      rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) j with rfl | rfl
      · exact hy 0
      · exact hy 1
    have h2 : Integrable (fun y : Fin 3 → ℝ => f ![y 0, y 1] (y 2)) (cubeLaw 3) := by
      refine integrable_cubeLaw ?_ (C := 1) fun y hy => hf01 _ (fun j => ?_) _ (hy 2).1
      · simp only [hf, Matrix.cons_val_zero, Matrix.cons_val_one]; fun_prop
      · rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) j with rfl | rfl
        · exact hy 0
        · exact hy 1
    rw [h1, integral_cube h2, integral_square hi2]
    rfl
  rw [e1, e2]
  rw [← sub_pos, ← integral_sub hi1 hi2]
  have hle : ∀ x, 0 ≤ f x (1 / 2) - ∫ s in (0 : ℝ)..1, f x s := fun x =>
    sub_nonneg.2 (example_8_2_conditional hα0 hα1).1
  rw [integral_pos_iff_support_of_nonneg hle (hi1.sub hi2)]
  set U : Set (Fin 2 → ℝ) := {x | 1 / (1 - α) * x 0 < x 1 ∧
    x 1 < 1 / (1 - α) * x 0 + α / (1 - α)} with hUdef
  have c0 : ∀ i, Continuous fun x : Fin 2 → ℝ => x i := fun i => continuous_apply i
  have c1 : Continuous fun x : Fin 2 → ℝ => 1 / (1 - α) * x 0 := (c0 0).const_mul _
  have o1 : IsOpen {x : Fin 2 → ℝ | 1 / (1 - α) * x 0 < x 1} := isOpen_lt c1 (c0 1)
  have o2 : IsOpen {x : Fin 2 → ℝ | x 1 < 1 / (1 - α) * x 0 + α / (1 - α)} :=
    isOpen_lt (c0 1) (c1.add_const _)
  have hU : IsOpen U := o1.inter o2
  have hB : 0 < α / (1 - α) := div_pos hα0 hd
  have hm : 0 < min (α / (1 - α)) (1 / 2) := lt_min hB (by norm_num)
  have hm1 := min_le_left (α / (1 - α)) (1 / 2)
  have hm2 := min_le_right (α / (1 - α)) (1 / 2)
  have hx : ![(1 - α) / 4, 1 / 4 + min (α / (1 - α)) (1 / 2) / 2] ∈ U := by
    have e : 1 / (1 - α) * ((1 - α) / 4) = 1 / 4 := by field_simp
    simp only [hUdef, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, e]
    constructor <;> linarith
  refine (cubeLaw_pos hU hx fun j => ?_).trans_le (measure_mono fun x hx => ?_)
  · rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) j with rfl | rfl
    · change (0 : ℝ) < (1 - α) / 4 ∧ (1 - α) / 4 < 1
      constructor <;> linarith
    · change (0 : ℝ) < 1 / 4 + min (α / (1 - α)) (1 / 2) / 2 ∧
        1 / 4 + min (α / (1 - α)) (1 / 2) / 2 < 1
      constructor <;> linarith
  · exact (sub_pos.2 ((example_8_2_conditional hα0 hα1).2.2 hx)).ne'

end Krishna.Asymmetries

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Example 8.3: asymmetric undominated equilibria with common values

Krishna, *Auction Theory*, pp. 118-119. The object has the same value `u(x, y)` for two bidders.
For every increasing function `φ` from `[0, ω]` onto itself, `β₁(x) = u(x, φ(x))` and
`β₂(y) = u(φ⁻¹(y), y)` form an ex post equilibrium in undominated strategies.

* `CommonValue`: the assumptions on `u`.
* `example_8_3`: the equilibrium, for every `φ` and every distribution of the signals.
* `example_8_3_asymmetric`: if `u` is symmetric, the two strategies coincide only if `φ` is the
  identity.
* `example_8_3_continuum`: different `φ` give different equilibria, and there is a continuum.
* `example_8_3_bounds`, `example_8_3_bounds_printed_false`: the inequalities
  `u(x, 0) < β₁(x) < u(x, ω)`. They are strict for `0 < x < ω` only. Weak inequalities are enough
  for undominated strategies.
-/

namespace Krishna.Asymmetries

open MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

/-- A common value `u(x, y)`: nonnegative, strictly increasing in both signals, and measurable. -/
structure CommonValue {ω : ℝ} (u : Sig ω → Sig ω → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ u x y
  left : ∀ y, StrictMono fun x => u x y
  right : ∀ x, StrictMono (u x)
  meas : Measurable fun p : Sig ω × Sig ω => u p.1 p.2

variable {ω : ℝ} {u : Sig ω → Sig ω → ℝ}

theorem CommonValue.mono (h : CommonValue u) {x x' y y' : Sig ω} (hx : x ≤ x') (hy : y ≤ y') :
    u x y ≤ u x' y' := ((h.left y).monotone hx).trans ((h.right x').monotone hy)

/-- The average of the signals is a common value in this sense. -/
theorem commonValue_average (ω : ℝ) :
    CommonValue fun x y : Sig ω => ((x : ℝ) + (y : ℝ)) / 2 where
  nonneg x y := by linarith [x.2.1, y.2.1]
  left y x x' h := by have : (x : ℝ) < x' := h; simp only; linarith
  right x y y' h := by have : (y : ℝ) < y' := h; simp only; linarith
  meas := ((measurable_subtype_coe.comp measurable_fst).add
    (measurable_subtype_coe.comp measurable_snd)).div_const 2

/-- The strategies of Example 8.3 (Krishna, p. 118). -/
def commonBids (u : Sig ω → Sig ω → ℝ) (φ : Sig ω ≃o Sig ω) : Fin 2 → Sig ω → ℝ :=
  ![fun x => u x (φ x), fun y => u (φ.symm y) y]

theorem commonBids_strictMono (h : CommonValue u) (φ : Sig ω ≃o Sig ω) (i : Fin 2) :
    StrictMono (commonBids u φ i) := by
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
  · exact fun x x' hx => (h.left _ hx).trans (h.right _ (φ.strictMono hx))
  · exact fun y y' hy => (h.left _ (φ.symm.strictMono hy)).trans (h.right _ hy)

/-- `β₁(φ⁻¹(y)) = β₂(y)` (Krishna, p. 119). -/
theorem commonBids_symm (u : Sig ω → Sig ω → ℝ) (φ : Sig ω ≃o Sig ω) (y : Sig ω) :
    commonBids u φ 0 (φ.symm y) = commonBids u φ 1 y := by simp [commonBids]

/-- An increasing function that is onto has an increasing inverse. -/
noncomputable def ontoIso (φ : Sig ω → Sig ω) (h1 : StrictMono φ) (h2 : Function.Surjective φ) :
    Sig ω ≃o Sig ω := h1.orderIsoOfSurjective φ h2

theorem commonBids_noRegret (h : CommonValue u) (φ : Sig ω ≃o Sig ω)
    (S : SignalStructure fun _ : Fin 2 => Sig ω) : (duel S u u).NoRegret (commonBids u φ) := by
  have hle : ∀ x y, commonBids u φ 1 y ≤ commonBids u φ 0 x ↔ φ.symm y ≤ x := fun x y => by
    rw [← commonBids_symm]; exact (commonBids_strictMono h φ 0).le_iff_le
  have hle' : ∀ x y, commonBids u φ 0 x ≤ commonBids u φ 1 y ↔ x ≤ φ.symm y := fun x y => by
    rw [← commonBids_symm]; exact (commonBids_strictMono h φ 0).le_iff_le
  refine duel_noRegret (fun x => h.nonneg _ _) (fun y => h.nonneg _ _) (fun x y hb => ?_)
    fun x y hb => ?_
  · have h1 := (hle x y).1 hb
    exact ⟨h.mono h1 le_rfl, h.mono le_rfl (φ.symm_apply_le.1 h1)⟩
  · have h1 := (hle' x y).1 hb
    exact ⟨h.mono le_rfl (φ.le_symm_apply.1 h1), h.mono h1 le_rfl⟩

/-- **The bounds of p. 119**: `u(x, 0) ≤ β₁(x) ≤ u(x, ω)` and `u(0, y) ≤ β₂(y) ≤ u(ω, y)`, with
strict inequalities if the signal is neither `0` nor `ω`. -/
theorem example_8_3_bounds (h : CommonValue u) (hω : 0 ≤ ω) (φ : Sig ω ≃o Sig ω) :
    (∀ x, u x (sigLow hω) ≤ commonBids u φ 0 x ∧ commonBids u φ 0 x ≤ u x (sigTop hω)) ∧
      (∀ y, u (sigLow hω) y ≤ commonBids u φ 1 y ∧ commonBids u φ 1 y ≤ u (sigTop hω) y) ∧
      ∀ x, sigLow hω < x → x < sigTop hω →
        (u x (sigLow hω) < commonBids u φ 0 x ∧ commonBids u φ 0 x < u x (sigTop hω)) ∧
          u (sigLow hω) x < commonBids u φ 1 x ∧ commonBids u φ 1 x < u (sigTop hω) x := by
  have hlow : ∀ ψ : Sig ω ≃o Sig ω, ∀ x, sigLow hω < x → sigLow hω < ψ x := fun ψ x hx =>
    (sigLow_le hω _).trans_lt (ψ.strictMono hx)
  have htop : ∀ ψ : Sig ω ≃o Sig ω, ∀ x, x < sigTop hω → ψ x < sigTop hω := fun ψ x hx =>
    (ψ.strictMono hx).trans_le (le_sigTop hω _)
  refine ⟨fun x => ⟨h.mono le_rfl (sigLow_le hω _), h.mono le_rfl (le_sigTop hω _)⟩,
    fun y => ⟨h.mono (sigLow_le hω _) le_rfl, h.mono (le_sigTop hω _) le_rfl⟩, fun x h0 h1 => ?_⟩
  exact ⟨⟨h.right x (hlow φ x h0), h.right x (htop φ x h1)⟩,
    h.left x (hlow φ.symm x h0), h.left x (htop φ.symm x h1)⟩

/-- **The strict bounds fail at the ends of the interval**: the text (p. 119) states
`u(x, 0) < β₁(x) < u(x, 1)` for all `x`; but `β₁(0) = u(0, 0)` and `β₁(ω) = u(ω, ω)`, whatever
`φ`. -/
theorem example_8_3_bounds_printed_false (hω : 0 ≤ ω) (u : Sig ω → Sig ω → ℝ)
    (φ : Sig ω ≃o Sig ω) :
    commonBids u φ 0 (sigLow hω) = u (sigLow hω) (sigLow hω) ∧
      commonBids u φ 0 (sigTop hω) = u (sigTop hω) (sigTop hω) := by
  have h0 : φ (sigLow hω) = sigLow hω := le_antisymm
    ((φ.monotone (sigLow_le hω (φ.symm (sigLow hω)))).trans_eq (φ.apply_symm_apply _))
    (sigLow_le hω _)
  have h1 : φ (sigTop hω) = sigTop hω := le_antisymm (le_sigTop hω _)
    ((φ.apply_symm_apply _).symm.le.trans (φ.monotone (le_sigTop hω (φ.symm (sigTop hω)))))
  simp [commonBids, h0, h1]

/-- **Example 8.3** (Krishna, pp. 118-119). With a common value `u(x, y)`, let `φ` be any increasing
function from `[0, ω]` onto itself. Then the strategies `β₁(x) = u(x, φ(x))` and
`β₂(y) = u(φ⁻¹(y), y)` form an ex post equilibrium of the second-price auction, for every
distribution of the signals, and neither is dominated. -/
theorem example_8_3 (h : CommonValue u) (hω : 0 ≤ ω) (φ : Sig ω ≃o Sig ω)
    (S : SignalStructure fun _ : Fin 2 => Sig ω) :
    (duel S u u).IsExPost (commonBids u φ) ∧
      ∀ i, (duel S u u).IsUndominated i (commonBids u φ i) := by
  have hC : ∀ x y, |u x y| ≤ u (sigTop hω) (sigTop hω) := fun x y => by
    rw [abs_of_nonneg (h.nonneg x y)]; exact h.mono (le_sigTop hω x) (le_sigTop hω y)
  have hb := example_8_3_bounds h hω φ
  refine ⟨(commonBids_noRegret h φ S).isExPost ?_, fun i => ?_⟩
  · exact duel_interimIntegrable h.meas h.meas hC hC
      (commonBids_strictMono h φ 0).monotone.measurable
      (commonBids_strictMono h φ 1).monotone.measurable (fun x => hC _ _) fun y => hC _ _
  · rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
    · exact (duel_undominated_iff hω h.nonneg (fun x => (h.right x).monotone)
        fun x => h.nonneg _ _).2 hb.1
    · exact (duel_undominated_iff_two hω h.nonneg (fun y => (h.left y).monotone)
        fun x => h.nonneg _ _).2 hb.2.1

/-- **The equilibria are asymmetric** (Krishna, p. 118): if the common value is a symmetric
function, the two bidders use the same strategy only if `φ` is the identity, and then it is
`β^II(x) = u(x, x)`. -/
theorem example_8_3_asymmetric (h : CommonValue u) (hs : ∀ x y, u x y = u y x)
    (φ : Sig ω ≃o Sig ω) : commonBids u φ 0 = commonBids u φ 1 ↔ ∀ x, φ x = x := by
  constructor
  · intro he x
    have h1 : u x (φ x) = u x (φ.symm x) := (congrFun he x).trans (hs _ _)
    have h2 : φ x = φ.symm x := (h.right x).injective h1
    rcases lt_trichotomy (φ x) x with hx | hx | hx
    · have h3 := φ.strictMono hx
      rw [h2, φ.apply_symm_apply, ← h2] at h3
      exact absurd h3 (lt_asymm hx)
    · exact hx
    · have h3 := φ.strictMono hx
      rw [h2, φ.apply_symm_apply, ← h2] at h3
      exact absurd h3 (lt_asymm hx)
  · intro he
    have h1 : ∀ x, φ.symm x = x := fun x => by rw [φ.symm_apply_eq, he]
    funext x
    simp [commonBids, he, h1]

/-- The functions `φ_a(x) = x ^ a` on `[0, 1]`, for `a > 0`. -/
noncomputable def powerIso (a : Set.Ioi (0 : ℝ)) : Sig 1 ≃o Sig 1 :=
  ontoIso (fun x => ⟨(x : ℝ) ^ (a : ℝ), Real.rpow_nonneg x.2.1 _,
      Real.rpow_le_one x.2.1 x.2.2 (le_of_lt a.2)⟩)
    (fun x _ h => Real.rpow_lt_rpow x.2.1 h a.2)
    fun y => ⟨⟨(y : ℝ) ^ (a : ℝ)⁻¹, Real.rpow_nonneg y.2.1 _,
      Real.rpow_le_one y.2.1 y.2.2 (inv_nonneg.2 (le_of_lt a.2))⟩, Subtype.ext <| by
        change ((y : ℝ) ^ (a : ℝ)⁻¹) ^ (a : ℝ) = y
        exact Real.rpow_inv_rpow y.2.1 (ne_of_gt a.2)⟩

theorem powerIso_apply (a : Set.Ioi (0 : ℝ)) (x : Sig 1) :
    ((powerIso a x : Sig 1) : ℝ) = (x : ℝ) ^ (a : ℝ) := rfl

/-- **There is a continuum of such equilibria** (Krishna, p. 119). Different functions `φ` give
different equilibria; and for signals in `[0, 1]` the functions `φ(x) = x ^ a`, one for each real
number `a > 0`, give pairwise different undominated ex post equilibria. -/
theorem example_8_3_continuum {u : Sig 1 → Sig 1 → ℝ} (h : CommonValue u)
    (S : SignalStructure fun _ : Fin 2 => Sig 1) :
    (∀ φ ψ : Sig 1 ≃o Sig 1, commonBids u φ 0 = commonBids u ψ 0 → φ = ψ) ∧
      ∃ B : Set.Ioi (0 : ℝ) → Fin 2 → Sig 1 → ℝ, Function.Injective B ∧
        ∀ a, (duel S u u).IsExPost (B a) ∧ ∀ i, (duel S u u).IsUndominated i (B a i) := by
  have hinj : ∀ φ ψ : Sig 1 ≃o Sig 1, commonBids u φ 0 = commonBids u ψ 0 → φ = ψ :=
    fun φ ψ he => OrderIso.ext (funext fun x => (h.right x).injective (congrFun he x))
  refine ⟨hinj, fun a => commonBids u (powerIso a), fun a b he => ?_,
    fun a => example_8_3 h zero_le_one _ S⟩
  have h1 := hinj _ _ (congrFun he 0)
  have h2 : ((1 / 2 : ℝ)) ^ (a : ℝ) = (1 / 2 : ℝ) ^ (b : ℝ) := by
    have h3 := congrArg (fun φ : Sig 1 ≃o Sig 1 =>
      ((φ ⟨1 / 2, by norm_num, by norm_num⟩ : Sig 1) : ℝ)) h1
    exact h3
  exact Subtype.ext ((Real.rpow_right_inj (by norm_num) (by norm_num)).1 h2)

end Krishna.Asymmetries

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Example 8.4: discontinuous and inefficient equilibria

Krishna, *Auction Theory*, pp. 119-120. Two symmetric bidders with signals in `[0, 1]` have the
values `v₁(x, y) = v(x, y)` and `v₂(x, y) = v(y, x)`. For `0 < z' < z'' < 1` the strategies
`gapBids v z' z''` differ from `β^II(x) = v(x, x)` on `[z', z'']`, where bidder 1 bids
`v₂(x, z'')` and bidder 2 bids `v₁(z', y)`.

* `SymmetricValues`: the assumptions on `v`, among them single crossing: the bidder with the higher
  signal has the higher value.
* `example_8_4`: the strategies are an ex post equilibrium, at all pairs of signals.
* `example_8_4_discontinuous`, `example_8_4_inefficient`.
* `example_8_4_undominated`: they are undominated if `z''` is close enough to `z'`; for the values
  in Figure 8.2 this is not true for all `z' < z''` (`example_8_4_dominated`).
* `example_8_4_continuum`: a continuum of undominated ex post equilibria.
* `example_8_4_bounds_printed_false`: the strict bounds on p. 120 fail at the signals `0` and `1`.
-/

namespace Krishna.Asymmetries

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

/-- Symmetric values `v₁(x, y) = v(x, y)`, `v₂(x, y) = v(y, x)`: continuous, nonnegative, strictly
increasing in both signals, and the bidder with the higher signal has the higher value. -/
structure SymmetricValues (v : Sig 1 → Sig 1 → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ v x y
  own : ∀ y, StrictMono fun x => v x y
  other : ∀ x, StrictMono (v x)
  cont : Continuous fun p : Sig 1 × Sig 1 => v p.1 p.2
  crossing : ∀ x y, y < x → v y x < v x y

/-- The values of Figure 8.2 (Krishna, p. 119): `v₁(x, y) = 2x/3 + y/3`. -/
noncomputable def figureValue (x y : Sig 1) : ℝ := 2 / 3 * (x : ℝ) + 1 / 3 * (y : ℝ)

theorem figureValue_symmetricValues : SymmetricValues figureValue where
  nonneg x y := by unfold figureValue; linarith [x.2.1, y.2.1]
  own y x x' h := by have : (x : ℝ) < x' := h; simp only [figureValue]; linarith
  other x y y' h := by have : (y : ℝ) < y' := h; simp only [figureValue]; linarith
  cont := by unfold figureValue; fun_prop
  crossing x y h := by have : (y : ℝ) < x := h; simp only [figureValue]; linarith

open Classical in
/-- The strategies of Example 8.4 (Krishna, p. 119). -/
noncomputable def gapBids (v : Sig 1 → Sig 1 → ℝ) (z' z'' : Sig 1) : Fin 2 → Sig 1 → ℝ :=
  ![fun x => if x ∈ Set.Icc z' z'' then v z'' x else v x x,
    fun y => if y ∈ Set.Icc z' z'' then v z' y else v y y]

variable {v : Sig 1 → Sig 1 → ℝ} {z' z'' : Sig 1}

theorem gapBids_one_in {x : Sig 1} (h : x ∈ Set.Icc z' z'') : gapBids v z' z'' 0 x = v z'' x := by
  change (if x ∈ Set.Icc z' z'' then v z'' x else v x x) = _
  simp only [h, ↓reduceIte]

theorem gapBids_one_out {x : Sig 1} (h : x ∉ Set.Icc z' z'') : gapBids v z' z'' 0 x = v x x := by
  change (if x ∈ Set.Icc z' z'' then v z'' x else v x x) = _
  simp only [h, ↓reduceIte]

theorem gapBids_two_in {y : Sig 1} (h : y ∈ Set.Icc z' z'') : gapBids v z' z'' 1 y = v z' y := by
  change (if y ∈ Set.Icc z' z'' then v z' y else v y y) = _
  simp only [h, ↓reduceIte]

theorem gapBids_two_out {y : Sig 1} (h : y ∉ Set.Icc z' z'') : gapBids v z' z'' 1 y = v y y := by
  change (if y ∈ Set.Icc z' z'' then v z' y else v y y) = _
  simp only [h, ↓reduceIte]

theorem SymmetricValues.mono (h : SymmetricValues v) {x x' y y' : Sig 1} (hx : x ≤ x')
    (hy : y ≤ y') : v x y ≤ v x' y' := ((h.own y).monotone hx).trans ((h.other x').monotone hy)

theorem not_mem_gap {x : Sig 1} (h : x ∉ Set.Icc z' z'') : x < z' ∨ z'' < x := by
  by_contra hc
  push Not at hc
  exact h ⟨hc.1, hc.2⟩

/-- **Inside the interval bidder 1 always wins** (Krishna, p. 119): `β₂(y) ≤ v₁(z', z'') <
v₂(z', z'') ≤ β₁(x)` for `x` and `y` in `[z', z'']`. -/
theorem gapBids_inside (h : SymmetricValues v) (hz : z' < z'') {x y : Sig 1}
    (hx : x ∈ Set.Icc z' z'') (hy : y ∈ Set.Icc z' z'') :
    gapBids v z' z'' 1 y < gapBids v z' z'' 0 x := by
  rw [gapBids_one_in hx, gapBids_two_in hy]
  calc v z' y ≤ v z' z'' := h.mono le_rfl hy.2
    _ < v z'' z' := h.crossing _ _ hz
    _ ≤ v z'' x := h.mono le_rfl hx.1

/-- The higher bidder does not regret winning and the lower one does not regret losing, at every
pair of signals. -/
theorem gapBids_test (h : SymmetricValues v) (hz : z' < z'') (x y : Sig 1) :
    (gapBids v z' z'' 1 y ≤ gapBids v z' z'' 0 x →
        gapBids v z' z'' 1 y ≤ v x y ∧ v y x ≤ gapBids v z' z'' 0 x) ∧
      (gapBids v z' z'' 0 x ≤ gapBids v z' z'' 1 y →
        gapBids v z' z'' 0 x ≤ v y x ∧ v x y ≤ gapBids v z' z'' 1 y) := by
  have hd : ∀ {a b : Sig 1}, a < b → v a a < v b b := fun hab =>
    (h.own _ hab).trans (h.other _ hab)
  by_cases hx : x ∈ Set.Icc z' z'' <;> by_cases hy : y ∈ Set.Icc z' z''
  · have h1 := gapBids_inside h hz hx hy
    refine ⟨fun _ => ?_, fun hc => absurd hc (not_le.2 h1)⟩
    rw [gapBids_one_in hx, gapBids_two_in hy]
    exact ⟨h.mono hx.1 le_rfl, h.mono hy.2 le_rfl⟩
  · rw [gapBids_one_in hx, gapBids_two_out hy]
    rcases not_mem_gap hy with h1 | h1
    · have hyx := h1.trans_le hx.1
      refine ⟨fun _ => ⟨h.mono hyx.le le_rfl, h.mono (h1.trans hz).le le_rfl⟩, fun hc => ?_⟩
      exact absurd hc (not_le.2 ((h.own _ (h1.trans hz)).trans (h.other _ hyx)))
    · have hxy := hx.2.trans_lt h1
      refine ⟨fun hc => ?_, fun _ => ⟨h.mono h1.le le_rfl, h.mono hxy.le le_rfl⟩⟩
      exact absurd hc (not_le.2 ((h.other _ hxy).trans (h.own _ h1)))
  · rw [gapBids_one_out hx, gapBids_two_in hy]
    rcases not_mem_gap hx with h1 | h1
    · have hxy := h1.trans_le hy.1
      refine ⟨fun hc => ?_, fun _ => ⟨h.mono hxy.le le_rfl, h.mono h1.le le_rfl⟩⟩
      exact absurd hc (not_le.2 ((h.own _ h1).trans (h.other _ hxy)))
    · have hyx := hy.2.trans_lt h1
      refine ⟨fun _ => ⟨h.mono (hz.trans h1).le le_rfl, h.mono hyx.le le_rfl⟩, fun hc => ?_⟩
      exact absurd hc (not_le.2 ((h.other _ hyx).trans (h.own _ (hz.trans h1))))
  · rw [gapBids_one_out hx, gapBids_two_out hy]
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · have hyx : y ≤ x := not_lt.1 fun h1 => absurd hc (not_le.2 (hd h1))
      exact ⟨h.mono hyx le_rfl, h.mono hyx le_rfl⟩
    · have hxy : x ≤ y := not_lt.1 fun h1 => absurd hc (not_le.2 (hd h1))
      exact ⟨h.mono hxy le_rfl, h.mono hxy le_rfl⟩

theorem gapBids_nonneg (h : SymmetricValues v) (i : Fin 2) (x : Sig 1) :
    0 ≤ gapBids v z' z'' i x := by
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
  · by_cases hx : x ∈ Set.Icc z' z''
    · rw [gapBids_one_in hx]; exact h.nonneg _ _
    · rw [gapBids_one_out hx]; exact h.nonneg _ _
  · by_cases hx : x ∈ Set.Icc z' z''
    · rw [gapBids_two_in hx]; exact h.nonneg _ _
    · rw [gapBids_two_out hx]; exact h.nonneg _ _

/-- **Example 8.4: equilibrium** (Krishna, pp. 119-120). For all `z' < z''` the strategies form an
ex post equilibrium, for every distribution of the signals. Nobody has regrets at any pair of
signals, including the points `z'` and `z''` and ties. -/
theorem example_8_4 (h : SymmetricValues v) (hz : z' < z'')
    (S : SignalStructure fun _ : Fin 2 => Sig 1) :
    (duel S v fun x y => v y x).IsExPost (gapBids v z' z'') := by
  have hC : ∀ x y, |v x y| ≤ v (sigTop zero_le_one) (sigTop zero_le_one) := fun x y => by
    rw [abs_of_nonneg (h.nonneg x y)]; exact h.mono (le_sigTop _ x) (le_sigTop _ y)
  have hdiag : Measurable fun x : Sig 1 => v x x :=
    (h.cont.comp (continuous_id.prodMk continuous_id)).measurable
  have hr : ∀ a, Measurable (v a) := fun a =>
    (h.cont.comp (continuous_const.prodMk continuous_id)).measurable
  refine IncompleteGame.NoRegret.isExPost (duel_noRegret (fun x => gapBids_nonneg h 0 x)
    (fun y => gapBids_nonneg h 1 y) (fun x y => (gapBids_test h hz x y).1)
      fun x y => (gapBids_test h hz x y).2) ?_
  refine duel_interimIntegrable (B := v (sigTop zero_le_one) (sigTop zero_le_one)) h.cont.measurable
    (h.cont.comp continuous_swap).measurable hC (fun x y => hC y x)
    (Measurable.ite measurableSet_Icc (hr z'') hdiag)
    (Measurable.ite measurableSet_Icc (hr z') hdiag) (fun x => ?_) fun y => ?_
  · split_ifs <;> exact hC _ _
  · split_ifs <;> exact hC _ _

theorem sig_neBot_left {z : Sig 1} (h : sigLow zero_le_one < z) :
    (nhdsWithin z (Set.Iio z)).NeBot :=
  nhdsLT_neBot_of_exists_lt ⟨_, h⟩

theorem sig_neBot_right {z : Sig 1} (h : z < sigTop zero_le_one) :
    (nhdsWithin z (Set.Ioi z)).NeBot := nhdsGT_neBot_of_exists_gt ⟨_, h⟩

/-- **Example 8.4: both strategies are discontinuous** (Krishna, p. 119): `β₁` jumps up at `z'` and
`β₂` at `z''`. -/
theorem example_8_4_discontinuous (h : SymmetricValues v) (h0 : sigLow zero_le_one < z')
    (hz : z' < z'') (h1 : z'' < sigTop zero_le_one) :
    ¬ ContinuousAt (gapBids v z' z'' 0) z' ∧ ¬ ContinuousAt (gapBids v z' z'' 1) z'' := by
  have hdiag : Continuous fun x : Sig 1 => v x x := h.cont.comp (continuous_id.prodMk continuous_id)
  constructor
  · intro hc
    have := sig_neBot_left h0
    have h2 := (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio z')))
    have h3 : Tendsto (gapBids v z' z'' 0) (nhdsWithin z' (Set.Iio z')) (nhds (v z' z')) := by
      refine ((hdiag.tendsto z').mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (gapBids_one_out fun hc => absurd hc.1 (not_le.2 hx)).symm
    have h4 := tendsto_nhds_unique h2 h3
    rw [gapBids_one_in ⟨le_rfl, hz.le⟩] at h4
    exact absurd h4 (h.own _ hz).ne'
  · intro hc
    have := sig_neBot_right h1
    have h2 := (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi z'')))
    have h3 : Tendsto (gapBids v z' z'' 1) (nhdsWithin z'' (Set.Ioi z'')) (nhds (v z'' z'')) := by
      refine ((hdiag.tendsto z'').mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (gapBids_two_out fun hc => absurd hc.2 (not_le.2 hx)).symm
    have h4 := tendsto_nhds_unique h2 h3
    rw [gapBids_two_in ⟨hz.le, le_rfl⟩] at h4
    exact absurd h4 (h.own _ hz).ne

/-- **Example 8.4: inefficiency** (Krishna, p. 120). If `z' ≤ x < y ≤ z''`, then bidder 1 wins for
sure although the object is worth more to bidder 2. This has positive probability if every
nonempty open set of signals has. -/
theorem example_8_4_inefficient (h : SymmetricValues v) (hz : z' < z'') :
    (∀ x : Fin 2 → Sig 1, z' ≤ x 0 → x 0 < x 1 → x 1 ≤ z'' →
        winProb 0 (playAt (gapBids v z' z'') x) 0 = 1 ∧ v (x 0) (x 1) < v (x 1) (x 0)) ∧
      ∀ S : SignalStructure fun _ : Fin 2 => Sig 1, S.prior.IsOpenPosMeasure →
        0 < S.prior {x | winProb 0 (playAt (gapBids v z' z'') x) 0 = 1 ∧
          v (x 0) (x 1) < v (x 1) (x 0)} := by
  have key : ∀ x : Fin 2 → Sig 1, z' ≤ x 0 → x 0 < x 1 → x 1 ≤ z'' →
      winProb 0 (playAt (gapBids v z' z'') x) 0 = 1 ∧ v (x 0) (x 1) < v (x 1) (x 0) :=
    fun x h1 h2 h3 => by
      refine ⟨winProb_of_forall_lt (gapBids_nonneg h 0 _) fun j hj => ?_, h.crossing _ _ h2⟩
      have hj' : j = 1 := by omega
      subst hj'
      exact gapBids_inside h hz ⟨h1, h2.le.trans h3⟩ ⟨h1.trans h2.le, h3⟩
  refine ⟨key, fun S hS => ?_⟩
  set U : Set (Fin 2 → Sig 1) := {x | z' < x 0 ∧ x 0 < x 1 ∧ x 1 < z''}
  have c0 : ∀ i, Continuous fun x : Fin 2 → Sig 1 => x i := fun i => continuous_apply i
  have o1 : IsOpen {x : Fin 2 → Sig 1 | z' < x 0} := isOpen_lt continuous_const (c0 0)
  have o2 : IsOpen {x : Fin 2 → Sig 1 | x 0 < x 1} := isOpen_lt (c0 0) (c0 1)
  have o3 : IsOpen {x : Fin 2 → Sig 1 | x 1 < z''} := isOpen_lt (c0 1) continuous_const
  have hU : IsOpen U := o1.inter (o2.inter o3)
  have hne : U.Nonempty := by
    obtain ⟨a, ha1, ha2⟩ := exists_between hz
    obtain ⟨b, hb1, hb2⟩ := exists_between ha2
    exact ⟨![a, b], ha1, hb1, hb2⟩
  exact (hU.measure_pos S.prior hne).trans_le
    (measure_mono fun x hx => key x hx.1.le hx.2.1 hx.2.2.le)

/-- The strategies are undominated if `v₁(z'', x) ≤ v₁(x, 1)` and `v₁(y, 0) ≤ v₁(z', y)` for
signals in the interval; elsewhere they always are within the bounds. -/
theorem gapBids_undominated_iff (h : SymmetricValues v)
    (S : SignalStructure fun _ : Fin 2 => Sig 1) :
    (∀ i, (duel S v fun x y => v y x).IsUndominated i (gapBids v z' z'' i)) ↔
      ∀ x ∈ Set.Icc z' z'', v z'' x ≤ v x (sigTop zero_le_one) ∧
        v x (sigLow zero_le_one) ≤ v z' x := by
  have e1 := duel_undominated_iff (S := S) (v₁ := v) (v₂ := fun x y => v y x) (ω := 1) zero_le_one
    h.nonneg (fun x => (h.other x).monotone) (gapBids_nonneg (z' := z') (z'' := z'') h 0)
  have e2 := duel_undominated_iff_two (S := S) (v₁ := v) (v₂ := fun x y => v y x) (ω := 1)
    zero_le_one (fun x y => h.nonneg y x) (fun x => (h.other x).monotone)
    (gapBids_nonneg (z' := z') (z'' := z'') h 1)
  constructor
  · intro hu x hx
    have h1 := (e1.1 (hu 0) x).2
    have h2 := (e2.1 (hu 1) x).1
    rw [gapBids_one_in hx] at h1
    rw [gapBids_two_in hx] at h2
    exact ⟨h1, h2⟩
  · intro hb i
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
    · refine e1.2 fun x => ?_
      by_cases hx : x ∈ Set.Icc z' z''
      · rw [gapBids_one_in hx]; exact ⟨h.mono hx.2 (sigLow_le _ _), (hb x hx).1⟩
      · rw [gapBids_one_out hx]
        exact ⟨h.mono le_rfl (sigLow_le _ _), h.mono le_rfl (le_sigTop _ _)⟩
    · refine e2.2 fun x => ?_
      by_cases hx : x ∈ Set.Icc z' z''
      · rw [gapBids_two_in hx]; exact ⟨(hb x hx).2, h.mono hx.1 (le_sigTop _ _)⟩
      · rw [gapBids_two_out hx]
        exact ⟨h.mono le_rfl (sigLow_le _ _), h.mono le_rfl (le_sigTop _ _)⟩

/-- **Example 8.4: undominated if `z'` and `z''` are close** (Krishna, p. 120). For every `z'` in
`(0, 1)` there is a point `c > z'` such that for all `z''` between `z'` and `c` neither strategy is
dominated. -/
theorem example_8_4_undominated (h : SymmetricValues v) (h0 : sigLow zero_le_one < z')
    (h1 : z' < sigTop zero_le_one) :
    ∃ c, z' < c ∧ ∀ z'', z' < z'' → z'' < c → ∀ S : SignalStructure fun _ : Fin 2 => Sig 1,
      ∀ i, (duel S v fun x y => v y x).IsUndominated i (gapBids v z' z'' i) := by
  have c1 : Continuous fun x : Sig 1 => v x x := h.cont.comp (continuous_id.prodMk continuous_id)
  have c2 : Continuous fun x : Sig 1 => v x (sigLow zero_le_one) :=
    h.cont.comp (continuous_id.prodMk continuous_const)
  have e1 : ∀ᶠ x in nhds z', v x x < v z' (sigTop zero_le_one) :=
    c1.continuousAt.eventually_lt continuousAt_const (h.other _ h1)
  have e2 : ∀ᶠ x in nhds z', v x (sigLow zero_le_one) < v z' z' :=
    c2.continuousAt.eventually_lt continuousAt_const (h.other _ h0)
  obtain ⟨c, hc, hc'⟩ := exists_Ico_subset_of_mem_nhds (e1.and e2) ⟨_, h1⟩
  refine ⟨c, hc, fun z'' hz hzc S => (gapBids_undominated_iff h S).2 fun x hx => ?_⟩
  obtain ⟨h2, h3⟩ := hc' ⟨hz.le, hzc⟩
  refine ⟨(h.mono le_rfl hx.2).trans (h2.le.trans (h.mono hx.1 le_rfl)), ?_⟩
  exact (h.mono hx.2 le_rfl).trans (h3.le.trans (h.mono le_rfl hx.1))

/-- The signal `1/4`. -/
noncomputable def sigQuarter : Sig 1 := ⟨1 / 4, by norm_num, by norm_num⟩

/-- The signal `3/4`. -/
noncomputable def sigThreeQuarters : Sig 1 := ⟨3 / 4, by norm_num, by norm_num⟩

/-- **Closeness is needed**: for the values of Figure 8.2 and `z' = 1/4`, `z'' = 3/4`, the strategy
of bidder 1 is dominated, since `β₁(1/4) = 7/12` exceeds the highest possible value `v₁(1/4, 1) =
1/2`. -/
theorem example_8_4_dominated (S : SignalStructure fun _ : Fin 2 => Sig 1) :
    ∃ α, (duel S figureValue fun x y => figureValue y x).Dominates 0 α
      (gapBids figureValue sigQuarter sigThreeQuarters 0) := by
  refine claim_8_2_dominated zero_le_one figureValue_symmetricValues.nonneg
    (fun x => (figureValue_symmetricValues.other x).monotone)
    (gapBids_nonneg figureValue_symmetricValues 0) (x := sigQuarter) ?_
  have hle : sigQuarter ≤ sigThreeQuarters := by
    change (1 / 4 : ℝ) ≤ 3 / 4
    norm_num
  rw [gapBids_one_in ⟨le_rfl, hle⟩]
  simp only [figureValue, sigTop, sigQuarter, sigThreeQuarters]
  norm_num

/-- **The strict bounds on p. 120 fail at the ends**: the text states `v₁(x, 0) < β₁(x) < v₁(x, 1)`
for `z'` and `z''` close enough; but `β₁(0) = v₁(0, 0)` and `β₁(1) = v₁(1, 1)` for all `z'` and
`z''` in `(0, 1)`. The weak inequalities are what is needed. -/
theorem example_8_4_bounds_printed_false (h0 : sigLow zero_le_one < z')
    (h1 : z'' < sigTop zero_le_one) :
    gapBids v z' z'' 0 (sigLow zero_le_one) = v (sigLow zero_le_one) (sigLow zero_le_one) ∧
      gapBids v z' z'' 0 (sigTop zero_le_one) = v (sigTop zero_le_one) (sigTop zero_le_one) :=
  ⟨gapBids_one_out fun hc => absurd hc.1 (not_le.2 h0),
    gapBids_one_out fun hc => absurd hc.2 (not_le.2 h1)⟩

/-- **Example 8.4: a continuum of undominated ex post equilibria** (Krishna, p. 120), all of them
discontinuous: one for each `z'` in `(0, 1)`. -/
theorem example_8_4_continuum (h : SymmetricValues v)
    (S : SignalStructure fun _ : Fin 2 => Sig 1) :
    ∃ B : Set.Ioo (sigLow zero_le_one) (sigTop zero_le_one) → Fin 2 → Sig 1 → ℝ,
      Function.Injective B ∧ ∀ z, (duel S v fun x y => v y x).IsExPost (B z) ∧
        (∀ i, (duel S v fun x y => v y x).IsUndominated i (B z i)) ∧
        ∀ i, ¬ Continuous (B z i) := by
  have key : ∀ z : Set.Ioo (sigLow (zero_le_one (α := ℝ))) (sigTop zero_le_one),
      ∃ z'' : Sig 1, (z : Sig 1) < z'' ∧ z'' < sigTop zero_le_one ∧
        ∀ i, (duel S v fun x y => v y x).IsUndominated i (gapBids v z z'' i) := fun z => by
    obtain ⟨c, hc, hu⟩ := example_8_4_undominated h z.2.1 z.2.2
    obtain ⟨z'', h1, h2⟩ := exists_between (lt_min hc z.2.2)
    exact ⟨z'', h1, h2.trans_le (min_le_right _ _), hu z'' h1 (h2.trans_le (min_le_left _ _)) S⟩
  choose top h1 h2 h3 using key
  have hne : ∀ z w : Set.Ioo (sigLow (zero_le_one (α := ℝ))) (sigTop zero_le_one),
      (z : Sig 1) < w → gapBids v z (top z) ≠ gapBids v w (top w) := fun z w hzw he => by
    have h4 := congrFun (congrFun he 0) z
    rw [gapBids_one_in ⟨le_rfl, (h1 z).le⟩, gapBids_one_out fun hc => absurd hc.1 (not_le.2 hzw)]
      at h4
    exact absurd h4 (h.own _ (h1 z)).ne'
  refine ⟨fun z => gapBids v z (top z), fun z w he => ?_, fun z =>
    ⟨example_8_4 h (h1 z) S, h3 z, fun i => ?_⟩⟩
  · rcases lt_trichotomy (z : Sig 1) w with hzw | hzw | hzw
    · exact absurd he (hne z w hzw)
    · exact Subtype.ext hzw
    · exact absurd he.symm (hne w z hzw)
  · obtain ⟨d1, d2⟩ := example_8_4_discontinuous h z.2.1 (h1 z) (h2 z)
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
    · exact fun hc => d1 hc.continuousAt
    · exact fun hc => d2 hc.continuousAt

end Krishna.Asymmetries

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Proposition 8.1: an informed and an uninformed bidder

Krishna, *Auction Theory*, §8.3, pp. 120-122. The object is worth `X₁` to both bidders. Bidder 1
knows `X₁`; bidder 2 only knows its distribution `F`. They take part in a first-price auction.

* `informedProfit`, `uninformedProfit`: the expected profit of either bidder from a bid.
* `IsInformedEq D β H`: bidder 1 follows the strategy `β`, bidder 2 draws her bid from the law `H`,
  and no other bid of bidder 1, for any `x`, and no other pure or mixed strategy of bidder 2 is
  better.
* `informedBid D x = E[X₁ | X₁ ≤ x]`, (8.1), and `uninformedLaw D`, the law of `β(X₁)`, (8.2).
* `proposition_8_1`: the equilibrium. `equation_8_3`: the derivative in its proof.
* `claim_8_3_no_pure`: there is no equilibrium in which bidder 2 uses a pure strategy.
* `claim_8_3_same_as_private`, `claim_8_3_zero_profit`, `claim_8_3_signal`: the remarks on
  pp. 120-122.

The value may be unbounded (`ω = ∞`), but its mean is finite, as in §2.1.
-/

namespace Krishna.Asymmetries

open MeasureTheory Filter Krishna.Foundations Krishna.Foundations.ValueDist
open Krishna.PrivateValues Krishna.InterdependentValues

/-! ### The game -/

theorem firstPrice_two_payoff (b : Fin 2 → ℝ) (i : Fin 2) (v : ℝ) :
    (firstPrice (Fin 2) 0).payoff b i v = winShare (b i) (b i.rev) * (v - b i) := by
  rw [firstPrice_payoff, winProb_eq_winShare, sub_zero, sub_zero]

/-- The expected profit of the informed bidder who bids `b` for an object worth `x`, if the bid of
the uninformed bidder has the law `H`. -/
noncomputable def informedProfit (H : Measure ℝ) (x b : ℝ) : ℝ :=
  ∫ y, (firstPrice (Fin 2) 0).payoff ![b, y] 0 x ∂H

/-- The expected profit of the uninformed bidder from the bid `b`, if the informed bidder follows
the strategy `β`. The value of the object is `x` for both. -/
noncomputable def uninformedProfit (D : ValueDist) (β : ℝ → ℝ) (b : ℝ) : ℝ :=
  ∫ x, (firstPrice (Fin 2) 0).payoff ![β x, b] 1 x ∂D.law

/-- **Equilibrium** (Krishna, p. 121): `β(x)` is an optimal bid of the informed bidder for every
value `x`, and no pure or mixed strategy of the uninformed bidder is better than `H`. -/
def IsInformedEq (D : ValueDist) (β : ℝ → ℝ) (H : Measure ℝ) : Prop :=
  (∀ x ∈ closedSupport D.ω, ∀ b, informedProfit H x b ≤ informedProfit H x (β x)) ∧
    (∀ b, uninformedProfit D β b ≤ ∫ b', uninformedProfit D β b' ∂H) ∧
    ∀ K : Measure ℝ, IsProbabilityMeasure K →
      ∫ b', uninformedProfit D β b' ∂K ≤ ∫ b', uninformedProfit D β b' ∂H

theorem informedProfit_eq (H : Measure ℝ) (x b : ℝ) :
    informedProfit H x b = ∫ y, winShare b y * (x - b) ∂H :=
  integral_congr_ae (.of_forall fun y => firstPrice_two_payoff ![b, y] 0 x)

theorem uninformedProfit_eq (D : ValueDist) (β : ℝ → ℝ) (b : ℝ) :
    uninformedProfit D β b = ∫ x, winShare b (β x) * (x - b) ∂D.law :=
  integral_congr_ae (.of_forall fun x => firstPrice_two_payoff ![β x, b] 1 x)

/-- **(8.1)** (Krishna, p. 121): the strategy `β(x) = E[X₁ | X₁ ≤ x]` of the informed bidder. (The
condition has probability zero for `x = 0`; the bid is `0` then.) -/
noncomputable def informedBid (D : ValueDist) (x : ℝ) : ℝ :=
  ∫ y, y ∂(ProbabilityTheory.cond D.law (Set.Iic x))

/-- **(8.2)** (Krishna, p. 121): the mixed strategy of the uninformed bidder, the law of
`β(X₁)`. -/
noncomputable def uninformedLaw (D : ValueDist) : Measure ℝ := D.law.map (informedBid D)

/-- **The informed bidder bids as with private values** (Krishna, p. 122): `β` is the equilibrium
strategy of Proposition 2.2 for two bidders. -/
theorem informedBid_eq (D : ValueDist) : informedBid D = firstPriceBid D 2 := by
  have := D.noAtoms_law
  funext x
  have h1 : orderStatLaw D.law (2 - 1) 1 = D.law := by
    rw [← highestDist_law D (m := 2 - 1) le_rfl, highestDist_one_law]
  rw [informedBid, firstPriceBid, h1, ProbabilityTheory.cond, ProbabilityTheory.cond,
    measure_congr Iio_ae_eq_Iic, Measure.restrict_congr_set Iio_ae_eq_Iic]

theorem informedBid_measurable (D : ValueDist) : Measurable (informedBid D) := by
  rw [informedBid_eq]; exact (firstPriceBid_monotone D le_rfl).measurable

theorem isProbabilityMeasure_uninformedLaw (D : ValueDist) :
    IsProbabilityMeasure (uninformedLaw D) := by
  have := D.isProbabilityMeasure_law
  refine ⟨?_⟩
  rw [uninformedLaw, Measure.map_apply (informedBid_measurable D) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- **(8.2)** (Krishna, p. 121): `H(b) = Prob[β(X₁) ≤ b]`. -/
theorem equation_8_2 (D : ValueDist) (b : ℝ) :
    (uninformedLaw D).real (Set.Iic b) = D.law.real {x | informedBid D x ≤ b} :=
  map_measureReal_apply (informedBid_measurable D) measurableSet_Iic

/-! ### The informed bidder -/

/-- Bidder 1 faces the same distribution of competing bids as with private values. -/
theorem informedProfit_eq_interim (D : ValueDist) (x b : ℝ) :
    informedProfit (uninformedLaw D) x b = (firstPrice (Fin 2) 0).interimPayoff (fun _ => D.law)
      (fun _ => firstPriceBid D 2) 0 x b := by
  have := D.isProbabilityMeasure_law
  have hm : Measurable fun y => winShare b y * (x - b) := (measurable_winShare b).mul_const _
  have hβ := (firstPriceBid_monotone D (N := 2) le_rfl).measurable
  rw [informedProfit_eq, uninformedLaw,
    integral_map (informedBid_measurable D).aemeasurable hm.aestronglyMeasurable, informedBid_eq,
    Format.interimPayoff]
  have hp := measurePreserving_eval (fun _ : Fin 2 => D.law) 1
  have h2 : ∫ t, winShare b (firstPriceBid D 2 t) * (x - b) ∂D.law =
      ∫ y : Fin 2 → ℝ, winShare b (firstPriceBid D 2 (y 1)) * (x - b)
        ∂(Measure.pi fun _ => D.law) := by
    have h3 := integral_map (μ := Measure.pi fun _ : Fin 2 => D.law) hp.measurable.aemeasurable
      (hm.comp hβ).aestronglyMeasurable
    rw [hp.map_eq] at h3
    exact h3
  rw [h2]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only
  rw [firstPrice_two_payoff, Function.update_self]
  congr 2

/-- **The profit of bidder 1** who bids `β(z)` (Krishna, p. 121):
`H(β(z)) (x - β(z)) = F(z) (x - β(z))`. -/
theorem claim_8_3_informed_profit (D : ValueDist) (x : ℝ) {z : ℝ} (hz : z ∈ closedSupport D.ω) :
    informedProfit (uninformedLaw D) x (informedBid D z) = D.F z * (x - informedBid D z) ∧
      (uninformedLaw D).real (Set.Iic (informedBid D z)) = D.F z := by
  have h1 := firstPriceBid_strictMonoOn D (N := 2) le_rfl
  constructor
  · rw [informedProfit_eq_interim, informedBid_eq,
      firstPrice_interimPayoff_symmetric h1 0 x hz (firstPriceBid_nonneg D le_rfl z)]
    simp
  · rw [equation_8_2, D.F_eq_measureReal, informedBid_eq]
    refine measureReal_congr ?_
    filter_upwards [D.ae_mem_openSupport] with t ht
    exact propext (h1.le_iff_le (openSupport_subset_closedSupport _ ht) hz)

/-- **(8.3)** and the steps around it (Krishna, p. 121). At an interior signal `z` the function
`F β` has the derivative `z f(z)`; and the derivative of bidder 1's profit `F(z) (x - β(z))` is
`f(z) (x - β(z)) - F(z) β'(z) = f(z) x - (F β)'(z) = f(z) (x - z)`. So it is positive for `z < x`
and negative for `z > x`. -/
theorem equation_8_3 (D : ValueDist) (x : ℝ) {z : ℝ} (hz : z ∈ openSupport D.ω) :
    D.F z * informedBid D z = ∫ t in (0 : ℝ)..z, t * D.f t ∧
      HasDerivAt (fun z => D.F z * informedBid D z) (z * D.f z) z ∧
      HasDerivAt (fun z => D.F z * (x - informedBid D z)) (D.f z * (x - z)) z ∧
      D.f z * (x - informedBid D z) - D.F z * deriv (informedBid D) z = D.f z * (x - z) := by
  have hF : ∀ y, 0 ≤ y → D.F y * firstPriceBid D 2 y = y * D.F y - ∫ t in (0 : ℝ)..y, D.F t :=
    fun y hy => by simpa using firstPriceBid_F_mul D (N := 2) le_rfl hy
  have h1 : HasDerivAt (fun z => D.F z * informedBid D z) (z * D.f z) z := by
    have h2 := ((hasDerivAt_id z).mul (D.hasDerivAt_F hz)).sub
      (D.F_continuous.integral_hasStrictDerivAt 0 z).hasDerivAt
    refine (h2.congr_deriv (by simp)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hz.1] with y hy
    rw [informedBid_eq, hF y (le_of_lt hy)]
    rfl
  have h3 : HasDerivAt (fun z => D.F z * (x - informedBid D z)) (D.f z * (x - z)) z := by
    refine (((D.hasDerivAt_F hz).mul_const x).sub h1).congr_deriv (by ring) |>.congr_of_eventuallyEq
      (.of_forall fun y => ?_)
    simp only [Pi.sub_apply]; ring
  refine ⟨by rw [informedBid_eq, hF z hz.1.le, D.integral_id_mul_f hz.1.le], h1, h3, ?_⟩
  have h4 : HasDerivAt (informedBid D) (deriv (informedBid D) z) z := by
    rw [informedBid_eq]
    exact (firstPriceBid_hasDerivAt D le_rfl hz).1.differentiableAt.hasDerivAt
  have h5 := (D.hasDerivAt_F hz).mul (h4.const_sub x)
  have h6 := h5.unique h3
  linarith

/-! ### The uninformed bidder -/

/-- Above the support the condition `X₁ ≤ x` is void. -/
theorem informedBid_of_ge (D : ValueDist) (hD : Integrable (fun x => x) D.law) :
    (∀ x, informedBid D x ≤ D.mean) ∧
      ∀ b, (∀ y ∈ openSupport D.ω, informedBid D y < b) → D.mean ≤ b := by
  have hj := claim_2_j D
  have hle : ∀ x, informedBid D x ≤ D.mean := fun x => by
    rw [informedBid_eq, ← hj]; exact (claim_2_i D hD le_rfl x).1
  refine ⟨hle, fun b hb => ?_⟩
  rw [informedBid_eq] at hb
  have ht : Tendsto (firstPriceBid D 2) atTop (nhds D.mean) := by
    rw [← hj]; exact firstPriceBid_tendsto D hD le_rfl
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨y, hy0, hy⟩ := ((eventually_ge_atTop 1).and (ht.eventually_const_lt hlt)).exists
  have hy0' : 0 < y := lt_of_lt_of_le one_pos hy0
  by_cases hyω : (y : EReal) < D.ω
  · exact lt_asymm hy (hb y ⟨hy0', hyω⟩)
  -- the support ends at a real number
  have htop : D.ω ≠ ⊤ := fun h => hyω (h ▸ EReal.coe_lt_top y)
  have hbot : D.ω ≠ ⊥ := fun h => by have := D.ω_pos; rw [h] at this; exact not_lt_bot this
  obtain ⟨w, hw⟩ : ∃ w : ℝ, D.ω = w := ⟨D.ω.toReal, (EReal.coe_toReal htop hbot).symm⟩
  have hw0 : 0 < w := by have := D.ω_pos; rw [hw] at this; exact_mod_cast this
  have hwy : w ≤ y := by rw [hw] at hyω; exact_mod_cast not_lt.1 hyω
  have hconst : ∀ u, w ≤ u → D.F u * firstPriceBid D 2 u = D.mean := fun u hu => by
    have h1 := D.setIntegral_law_Iio (fun t => t) (hw0.le.trans hu)
    have h2 := firstPriceBid_F_mul D (N := 2) le_rfl (hw0.le.trans hu)
    rw [D.integral_id_mul_f (hw0.le.trans hu)] at h1
    simp only [Nat.add_one_sub_one, pow_one] at h2
    rw [h2, ← h1, mean, ← setIntegral_univ (μ := D.law) (f := fun x => x)]
    refine setIntegral_congr_set ?_
    filter_upwards [D.ae_mem_openSupport] with t ht
    refine propext ⟨fun _ => trivial, fun _ => ?_⟩
    have : t < w := by have := ht.2; rw [hw] at this; exact_mod_cast this
    exact this.trans_le hu
  have hwm : firstPriceBid D 2 w = D.mean := by
    have := hconst w le_rfl
    rwa [D.F_eq_one (by rw [hw]), one_mul] at this
  have hc := (firstPriceBid_continuous D (N := 2) le_rfl).continuousAt (x := w)
  have hev := hc.eventually_const_lt (by rw [hwm]; exact hlt : b < firstPriceBid D 2 w)
  have hev1 : ∀ᶠ u in nhds w, 0 < u := Ioi_mem_nhds hw0
  have hev2 : ∀ᶠ u in nhdsWithin w (Set.Iio w), b < firstPriceBid D 2 u ∧ 0 < u ∧ u < w :=
    (hev.filter_mono nhdsWithin_le_nhds).and
      ((hev1.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)
  obtain ⟨u, hu1, hu2, hu3⟩ := hev2.exists
  exact lt_asymm hu1 (hb u ⟨hu2, by rw [hw]; exact_mod_cast hu3⟩)

/-- **The expected profit of the uninformed bidder** (Krishna, p. 122): it is `0` for every bid up
to `E[X₁]`, and `E[X₁] - b < 0` for `b > E[X₁]`. -/
theorem uninformedProfit_informedBid (D : ValueDist) (hD : Integrable (fun x => x) D.law) (b : ℝ) :
    uninformedProfit D (informedBid D) b = min 0 (D.mean - b) := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  obtain ⟨hle, hge⟩ := informedBid_of_ge D hD
  have hmean : 0 ≤ D.mean := by
    have := hle 0
    rwa [informedBid_eq, firstPriceBid_of_nonpos D le_rfl le_rfl] at this
  rw [uninformedProfit_eq]
  rcases lt_or_ge b 0 with hb | hb
  · rw [min_eq_left (by linarith)]
    simp [winShare_of_neg hb]
  rcases firstPriceBid_cover D (N := 2) le_rfl hb with ⟨z, hz, hzb⟩ | hall
  · have hbm : b ≤ D.mean := by rw [← hzb, ← informedBid_eq]; exact hle z
    rw [min_eq_left (sub_nonneg.2 hbm)]
    have h1 : ∫ x, winShare b (informedBid D x) * (x - b) ∂D.law =
        ∫ x in Set.Iio z, (x - b) ∂D.law := by
      rw [← integral_indicator measurableSet_Iio]
      refine integral_congr_ae ?_
      filter_upwards [D.ae_mem_openSupport,
        measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := D.law) z)] with x hx hne
      have hs := firstPriceBid_strictMonoOn D (N := 2) le_rfl
      have hx' := openSupport_subset_closedSupport _ hx
      rw [informedBid_eq, ← hzb]
      rcases lt_trichotomy x z with h | h | h
      · rw [winShare_of_lt (firstPriceBid_nonneg D le_rfl z) (hs hx' hz h), one_mul,
          Set.indicator_of_mem (show x ∈ Set.Iio z from h)]
      · exact absurd h hne
      · rw [winShare_of_gt (hs hz hx' h), zero_mul,
          Set.indicator_of_notMem fun hc : x ∈ Set.Iio _ => lt_asymm h hc]
    have h2 := firstPriceBid_F_mul D (N := 2) le_rfl hz.1
    simp only [Nat.add_one_sub_one, pow_one] at h2
    rw [h1, integral_sub hD.integrableOn (integrable_const b).integrableOn,
      D.setIntegral_law_Iio (fun t => t) hz.1, D.integral_id_mul_f hz.1, ← h2, setIntegral_const,
      D.law_real_Iio, hzb, smul_eq_mul, sub_self]
  · rw [← informedBid_eq] at hall
    have hbm := hge b hall
    rw [min_eq_right (sub_nonpos.2 hbm)]
    have h1 : ∫ x, winShare b (informedBid D x) * (x - b) ∂D.law = ∫ x, (x - b) ∂D.law := by
      refine integral_congr_ae ?_
      filter_upwards [D.ae_mem_openSupport] with x hx
      rw [winShare_of_lt hb (hall x hx), one_mul]
    rw [h1, integral_sub hD (integrable_const b)]
    simp [mean]

/-- The bids of the uninformed bidder lie in `(0, E[X₁])`. -/
theorem uninformedLaw_support (D : ValueDist) (hD : Integrable (fun x => x) D.law) :
    ∀ᵐ b ∂(uninformedLaw D), b ∈ Set.Ioo 0 D.mean := by
  refine (ae_map_iff (informedBid_measurable D).aemeasurable measurableSet_Ioo).2 ?_
  filter_upwards [D.ae_mem_openSupport] with x hx
  rw [informedBid_eq]
  refine ⟨(firstPriceBid_mem_Ioo D le_rfl hx.1).1, ?_⟩
  rw [← claim_2_j D]
  exact (claim_2_i D hD le_rfl x).2 hx.2

/-- **Second remark on p. 122** (Krishna): the expected profit of the uninformed bidder in the
equilibrium is exactly zero. -/
theorem claim_8_3_zero_profit (D : ValueDist) (hD : Integrable (fun x => x) D.law) :
    ∫ b, uninformedProfit D (informedBid D) b ∂(uninformedLaw D) = 0 := by
  refine integral_eq_zero_of_ae ((uninformedLaw_support D hD).mono fun b hb => ?_)
  simp only [Pi.zero_apply]
  rw [uninformedProfit_informedBid D hD, min_eq_left (sub_nonneg.2 hb.2.le)]

/-- **Proposition 8.1** (Krishna, p. 121). In a first-price auction in which bidder 1 knows the
common value `X₁` and bidder 2 only knows its distribution, the following is an equilibrium: bidder
1 bids `β(x) = E[X₁ | X₁ ≤ x]`, and bidder 2 chooses her bid at random from `[0, E[X₁]]` according
to the law `H` of `β(X₁)`. No bid of bidder 1 is better at any value `x` in the closed support, and
no pure or mixed strategy of bidder 2 is better. -/
theorem proposition_8_1 (D : ValueDist) (hD : Integrable (fun x => x) D.law) :
    IsInformedEq D (informedBid D) (uninformedLaw D) := by
  have hz := claim_8_3_zero_profit D hD
  have hu : ∀ b, uninformedProfit D (informedBid D) b ≤ 0 := fun b => by
    rw [uninformedProfit_informedBid D hD]; exact min_le_left _ _
  refine ⟨fun x hx b => ?_, fun b => by rw [hz]; exact hu b, fun K _ => ?_⟩
  · have h1 := proposition_2_2 (ι := Fin 2) D
    rw [Format.isSymmetricEq_iff (firstPrice_isMeasurable 0)
      (firstPriceBid_monotone D (by simp)).measurable.aemeasurable] at h1
    have h2 := h1 0 x hx b
    simp only [Fintype.card_fin] at h2
    rw [informedProfit_eq_interim, informedProfit_eq_interim, informedBid_eq]
    exact h2
  · rw [hz]; exact integral_nonpos hu

/-- **Why bids above `E[X₁]` are not used** (Krishna, pp. 121-122): such a bid wins for sure. Either
bidder would gain by a lower bid: the profit of bidder 1 is `x - b`, and that of bidder 2 is
`E[X₁] - b < 0`. -/
theorem claim_8_3_high_bids (D : ValueDist) (hD : Integrable (fun x => x) D.law) {b : ℝ}
    (hb : D.mean < b) :
    (∀ x, informedProfit (uninformedLaw D) x b = x - b ∧ informedProfit (uninformedLaw D) x b <
        informedProfit (uninformedLaw D) x ((D.mean + b) / 2)) ∧
      uninformedProfit D (informedBid D) b < 0 := by
  have := isProbabilityMeasure_uninformedLaw D
  have hmean : 0 ≤ D.mean := by
    have := (informedBid_of_ge D hD).1 0
    rwa [informedBid_eq, firstPriceBid_of_nonpos D le_rfl le_rfl] at this
  have key : ∀ x b, D.mean < b → informedProfit (uninformedLaw D) x b = x - b := fun x b hb => by
    have h1 : ∫ y, winShare b y * (x - b) ∂(uninformedLaw D) =
        ∫ _y, (x - b) ∂(uninformedLaw D) :=
      integral_congr_ae ((uninformedLaw_support D hD).mono fun y hy => by
        simp only
        rw [winShare_of_lt (hmean.trans hb.le) (hy.2.trans hb), one_mul])
    rw [informedProfit_eq, h1]
    simp
  refine ⟨fun x => ⟨key x b hb, ?_⟩, ?_⟩
  · rw [key x b hb, key x _ (by linarith)]; linarith
  · rw [uninformedProfit_informedBid D hD, min_eq_right (by linarith)]; linarith

/-- **The profit of bidder 2 when she wins** (Krishna, p. 122): for a bid `b = β(z)` with `z > 0`,
`E[X₁ | β(X₁) < b] = β(β⁻¹(b)) = b`. -/
theorem claim_8_3_winning (D : ValueDist) {z : ℝ} (hz : z ∈ closedSupport D.ω) :
    ∫ x, x ∂(ProbabilityTheory.cond D.law {x | informedBid D x < informedBid D z}) =
      informedBid D z := by
  have := D.noAtoms_law
  have hs := firstPriceBid_strictMonoOn D (N := 2) le_rfl
  have h1 : {x | informedBid D x < informedBid D z} =ᵐ[D.law] Set.Iic z := by
    refine EventuallyEq.trans ?_ Iio_ae_eq_Iic
    filter_upwards [D.ae_mem_openSupport] with t ht
    rw [informedBid_eq]
    exact propext (hs.lt_iff_lt (openSupport_subset_closedSupport _ ht) hz)
  rw [ProbabilityTheory.cond, measure_congr h1, Measure.restrict_congr_set h1]
  rfl

/-! ### Remarks -/

/-- A variable that is positive almost surely has a positive expectation. -/
theorem integral_pos_of_ae_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hi : Integrable g μ) (h : ∀ᵐ x ∂μ, 0 < g x) :
    0 < ∫ x, g x ∂μ := by
  rw [integral_pos_iff_support_of_nonneg_ae (h.mono fun x hx => hx.le) hi, pos_iff_ne_zero]
  intro h0
  have h1 : ∀ᵐ x ∂μ, False := by
    filter_upwards [h, measure_eq_zero_iff_ae_notMem.1 h0] with x hx hn
    exact hn hx.ne'
  obtain ⟨x, hx⟩ := h1.exists
  exact hx

/-- **First remark on p. 122** (Krishna): `β` is the equilibrium strategy of the symmetric
first-price auction with two bidders and independent private values with the distribution `F`; and
the bid of bidder 2 has the same law as the bid of a rival there. -/
theorem claim_8_3_same_as_private (D : ValueDist) :
    (firstPrice (Fin 2) 0).IsSymmetricEq D (informedBid D) ∧
      uninformedLaw D = D.law.map (firstPriceBid D 2) := by
  rw [uninformedLaw, informedBid_eq]
  refine ⟨?_, rfl⟩
  have h := proposition_2_2 (ι := Fin 2) D
  simpa using h

/-- **An independent signal of bidder 2 is useless** (Krishna, p. 120). If bidder 2 has a signal
`X₂` that is independent of `X₁`, and she bids `σ(X₂)`, then her expected profit is the average of
the profits from the bids `σ(x₂)`, and it is at most zero, whatever `σ`. -/
theorem claim_8_3_signal (D : ValueDist) (hD : Integrable (fun x => x) D.law) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] {σ : ℝ → ℝ} (hσ : Measurable σ) (hσi : Integrable σ ν) :
    ∫ p, (firstPrice (Fin 2) 0).payoff ![informedBid D p.1, σ p.2] 1 p.1 ∂(D.law.prod ν) =
        ∫ x₂, uninformedProfit D (informedBid D) (σ x₂) ∂ν ∧
      ∫ p, (firstPrice (Fin 2) 0).payoff ![informedBid D p.1, σ p.2] 1 p.1 ∂(D.law.prod ν) ≤
        0 := by
  have := D.isProbabilityMeasure_law
  have hint : Integrable (fun p : ℝ × ℝ =>
      (firstPrice (Fin 2) 0).payoff ![informedBid D p.1, σ p.2] 1 p.1) (D.law.prod ν) := by
    have hb : Measurable fun p : ℝ × ℝ => (![informedBid D p.1, σ p.2] : Fin 2 → ℝ) :=
      measurable_pi_iff.2 fun i => by
        rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
        · exact (informedBid_measurable D).comp measurable_fst
        · exact hσ.comp measurable_snd
    have hm := ((firstPrice_isMeasurable (ι := Fin 2) 0).payoff 1).comp (hb.prodMk measurable_fst)
    refine ((hD.comp_fst ν).abs.add (hσi.comp_snd D.law).abs).mono' hm.aestronglyMeasurable
      (.of_forall fun p => ?_)
    change ‖(firstPrice (Fin 2) 0).payoff ![informedBid D p.1, σ p.2] 1 p.1‖ ≤ |p.1| + |σ p.2|
    rw [firstPrice_two_payoff, Real.norm_eq_abs, abs_mul]
    change |winShare (σ p.2) (informedBid D p.1)| * |p.1 - σ p.2| ≤ _
    obtain ⟨h0, h1⟩ := winShare_mem (σ p.2) (informedBid D p.1)
    rw [abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (abs_sub _ _)
  have h1 : ∫ p, (firstPrice (Fin 2) 0).payoff ![informedBid D p.1, σ p.2] 1 p.1 ∂(D.law.prod ν) =
      ∫ x₂, uninformedProfit D (informedBid D) (σ x₂) ∂ν := integral_prod_symm _ hint
  refine ⟨h1, ?_⟩
  rw [h1]
  exact integral_nonpos fun x₂ => by
    rw [uninformedProfit_informedBid D hD]; exact min_le_left _ _

/-- **No pure strategy of bidder 2** (Krishna, p. 121): there is no equilibrium in which the
uninformed bidder always bids a certain amount `b`, whatever the strategy of the informed bidder. If
`b` is less than some value `x`, the informed bidder has no optimal bid at `x`; if `b` is at least
as high as all values, she wins and makes a loss; and if she stays out, the informed bidder bids
zero, so that she would gain by a small bid. -/
theorem claim_8_3_no_pure (D : ValueDist) (hD : Integrable (fun x => x) D.law) (β : ℝ → ℝ)
    (b : ℝ) : ¬ IsInformedEq D β (Measure.dirac b) := by
  have := D.isProbabilityMeasure_law
  rintro ⟨h1, h2, -⟩
  have e1 : ∀ x a, informedProfit (Measure.dirac b) x a = winShare a b * (x - a) := fun x a => by
    rw [informedProfit_eq, integral_dirac]
  rw [integral_dirac] at h2
  simp only [e1] at h1
  have hmean : 0 < D.mean :=
    integral_pos_of_ae_pos hD (D.ae_mem_openSupport.mono fun x hx => hx.1)
  rcases lt_or_ge b 0 with hb | hb
  · -- bidder 2 stays out
    have h3 : ∀ x ∈ openSupport D.ω, β x = 0 := fun x hx => by
      have h4 := h1 x (openSupport_subset_closedSupport _ hx) 0
      rw [winShare_of_lt le_rfl hb, one_mul, sub_zero] at h4
      rcases lt_trichotomy (β x) 0 with h | h | h
      · rw [winShare_of_neg h, zero_mul] at h4; exact absurd h4 (not_le.2 hx.1)
      · exact h
      · rw [winShare_of_lt h.le (hb.trans h), one_mul] at h4; linarith
    have h4 := h2 (D.mean / 2)
    have h5 : uninformedProfit D β b = 0 := by
      rw [uninformedProfit_eq]; simp [winShare_of_neg hb]
    have h6 : uninformedProfit D β (D.mean / 2) = D.mean / 2 := by
      have h7 : ∫ x, winShare (D.mean / 2) (β x) * (x - D.mean / 2) ∂D.law =
          ∫ x, (x - D.mean / 2) ∂D.law := by
        refine integral_congr_ae ?_
        filter_upwards [D.ae_mem_openSupport] with x hx
        rw [h3 x hx, winShare_of_lt (by linarith) (by linarith), one_mul]
      rw [uninformedProfit_eq, h7, integral_sub hD (integrable_const _)]
      simp only [integral_const, probReal_univ, one_smul]
      change D.mean - D.mean / 2 = D.mean / 2
      ring
    rw [h5, h6] at h4
    linarith
  by_cases hx : ∃ x ∈ closedSupport D.ω, b < x
  · obtain ⟨x, hx, hbx⟩ := hx
    rcases lt_trichotomy (β x) b with h | h | h
    · have h3 := h1 x hx ((b + x) / 2)
      rw [winShare_of_gt h, winShare_of_lt (by linarith) (by linarith)] at h3
      linarith
    · have h3 := h1 x hx (b + (x - b) / 4)
      rw [h, winShare_self hb, winShare_of_lt (by linarith) (by linarith)] at h3
      linarith
    · have h3 := h1 x hx ((β x + b) / 2)
      rw [winShare_of_lt (by linarith) h, winShare_of_lt (by linarith) (by linarith)] at h3
      linarith
  · push Not at hx
    have h3 : ∀ x ∈ closedSupport D.ω, x < b → β x < b := fun x hx hxb => by
      by_contra hc
      rw [not_lt] at hc
      have h4 := h1 x hx (-1)
      rw [winShare_of_neg (by norm_num), zero_mul] at h4
      have h5 : 0 < winShare (β x) b := by
        rcases hc.eq_or_lt with h | h
        · rw [← h, winShare_self hb]; norm_num
        · rw [winShare_of_lt (hb.trans hc) h]; exact one_pos
      nlinarith
    have h4 := h2 (-1)
    have h5 : uninformedProfit D β (-1) = 0 := by
      rw [uninformedProfit_eq]; simp [winShare_of_neg (show (-1 : ℝ) < 0 by norm_num)]
    have hlt : ∀ᵐ x ∂D.law, x < b := by
      have := D.noAtoms_law
      filter_upwards [D.ae_mem_openSupport,
        measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := D.law) b)] with x h hne
      exact lt_of_le_of_ne (hx x (openSupport_subset_closedSupport _ h)) hne
    have h6 : uninformedProfit D β b = ∫ x, (x - b) ∂D.law := by
      rw [uninformedProfit_eq]
      refine integral_congr_ae ?_
      filter_upwards [D.ae_mem_openSupport, hlt] with x h hxb
      rw [winShare_of_lt hb (h3 x (openSupport_subset_closedSupport _ h) hxb), one_mul]
    have h7 : 0 < ∫ x, (b - x) ∂D.law :=
      integral_pos_of_ae_pos ((integrable_const b).sub hD) (hlt.mono fun x hx => sub_pos.2 hx)
    have h10 : ∫ x, (x - b) ∂D.law = -∫ x, (b - x) ∂D.law := by
      rw [← integral_neg]; congr 1; funext x; ring
    rw [h5, h6, h10] at h4
    linarith

/-- **The loss of bidder 2 from a pure strategy** (Krishna, p. 121): if she always bids `b > 0`, and
the informed bidder outbids her whenever `X₁ > b` and bids less whenever `X₁ < b`, she wins exactly
if `X₁ < b` and makes a loss. -/
theorem claim_8_3_pure_loss (D : ValueDist) (hD : Integrable (fun x => x) D.law) {β : ℝ → ℝ}
    {b : ℝ} (hb : 0 < b) (hhigh : ∀ x, b < x → b < β x) (hlow : ∀ x, x < b → β x < b) :
    uninformedProfit D β b = ∫ x in Set.Iio b, (x - b) ∂D.law ∧ uninformedProfit D β b < 0 := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have h1 : uninformedProfit D β b = ∫ x in Set.Iio b, (x - b) ∂D.law := by
    rw [uninformedProfit_eq, ← integral_indicator measurableSet_Iio]
    refine integral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := D.law) b)] with x hne
    rcases lt_trichotomy x b with h | h | h
    · rw [winShare_of_lt hb.le (hlow x h), one_mul,
        Set.indicator_of_mem (show x ∈ Set.Iio b from h)]
    · exact absurd h hne
    · rw [winShare_of_gt (hhigh x h), zero_mul,
        Set.indicator_of_notMem fun hc : x ∈ Set.Iio _ => lt_asymm h hc]
  refine ⟨h1, ?_⟩
  rw [h1, integral_sub hD.integrableOn (integrable_const b).integrableOn,
    D.setIntegral_law_Iio (fun t => t) hb.le, ← D.F_mul_condMeanBelow hb, setIntegral_const,
    D.law_real_Iio, smul_eq_mul]
  nlinarith [D.F_pos hb, (D.condMeanBelow_mem_Ioo hb).2]

end Krishna.Asymmetries

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Why the exclusion principle fails: when a reserve price helps the seller

Krishna, *Auction Theory*, p. 124. A reserve price `r` raises the revenue in the event
`Y₂ < r < Y₁`: exactly one value lies above `r`. The text says that this event is rarer with
affiliated values than with independent values that have the same marginal distributions.

* `claim_8_4_rarer`: this is true with two bidders.
* `claim_8_4_rarer_printed_false`: it is not true in general with three bidders. There is a
  symmetric affiliated density on the unit cube for which the event has the probability `3/40`,
  while it has the probability `27/1000` with independent values and the same marginals.
-/

namespace Krishna.Asymmetries

open MeasureTheory Krishna.Foundations

/-- The event `Y₂ < r < Y₁`: exactly one value exceeds `r`, and the others are below `r`. -/
def singleAbove {n : ℕ} (r : ℝ) : Set (Fin n → ℝ) := {x | ∃ i, r < x i ∧ ∀ j, j ≠ i → x j < r}

/-- The sides of the box on which bidder `i` alone has a value above `r`. -/
def aboveSide {n : ℕ} (r : ℝ) (i j : Fin n) : Set ℝ := if j = i then Set.Ioi r else Set.Iio r

theorem measurableSet_aboveSide {n : ℕ} (r : ℝ) (i j : Fin n) :
    MeasurableSet (aboveSide r i j) := by
  unfold aboveSide
  split_ifs
  · exact measurableSet_Ioi
  · exact measurableSet_Iio

/-- The event is the disjoint union of the boxes, one for each bidder. -/
theorem measureReal_singleAbove {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsFiniteMeasure μ] (r : ℝ) :
    μ.real (singleAbove r) = ∑ i, μ.real (Set.univ.pi (aboveSide r i)) := by
  have hm : ∀ (x : Fin n → ℝ) (i : Fin n), x ∈ Set.univ.pi (aboveSide r i) ↔
      r < x i ∧ ∀ j, j ≠ i → x j < r := fun x i => by
    simp only [Set.mem_univ_pi, aboveSide]
    constructor
    · intro h
      refine ⟨by simpa using h i, fun j hj => ?_⟩
      have := h j
      simp only [hj, ↓reduceIte] at this
      exact this
    · rintro ⟨h1, h2⟩ j
      split_ifs with hj
      · rw [hj]; exact h1
      · exact h2 j hj
  have e : singleAbove r = ⋃ i : Fin n, Set.univ.pi (aboveSide r i) := by
    ext x
    simp only [Set.mem_iUnion, hm]
    rfl
  rw [e, measureReal_iUnion_fintype]
  · intro i j hij
    refine Set.disjoint_left.2 fun x hx hy => ?_
    exact lt_asymm ((hm x i).1 hx).1 (((hm x j).1 hy).2 i hij)
  · exact fun i => MeasurableSet.univ_pi fun j => measurableSet_aboveSide r i j

/-- Independent values with the marginal distributions of `μ`. -/
noncomputable def independentLaw {n : ℕ} (μ : Measure (Fin n → ℝ)) : Measure (Fin n → ℝ) :=
  Measure.pi fun i => μ.map fun x => x i

theorem isProbabilityMeasure_marginal {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (i : Fin n) : IsProbabilityMeasure (μ.map fun x => x i) := by
  refine ⟨?_⟩
  rw [Measure.map_apply (measurable_pi_apply i) MeasurableSet.univ, Set.preimage_univ,
    measure_univ]

theorem independentLaw_box {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] (r : ℝ)
    (i : Fin n) : (independentLaw μ).real (Set.univ.pi (aboveSide r i)) =
      ∏ j, μ.real {x | x j ∈ aboveSide r i j} := by
  have := isProbabilityMeasure_marginal μ
  rw [independentLaw, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Measure.map_apply (measurable_pi_apply j) (measurableSet_aboveSide r i j)]
  rfl

/-- Affiliated values: a high value of one bidder makes a low value of the other less likely. -/
theorem affiliated_box_le {μ : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure μ]
    (h : AffiliatedLaw μ) (r : ℝ) (i j : Fin 2) :
    μ.real ({x | r < x i} ∩ {x | x j < r}) ≤ μ.real {x | r < x i} * μ.real {x | x j < r} := by
  have m1 : MeasurableSet {x : Fin 2 → ℝ | r < x i} :=
    measurableSet_lt measurable_const (measurable_pi_apply i)
  have m2 : MeasurableSet {x : Fin 2 → ℝ | x j < r} :=
    measurableSet_lt (measurable_pi_apply j) measurable_const
  have i1 : Integrable ({x : Fin 2 → ℝ | r < x i}.indicator (1 : (Fin 2 → ℝ) → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator m1
  have i2 : Integrable ({x : Fin 2 → ℝ | x j < r}.indicator (1 : (Fin 2 → ℝ) → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator m2
  have e : ∀ x : Fin 2 → ℝ, {x : Fin 2 → ℝ | r < x i}.indicator (1 : (Fin 2 → ℝ) → ℝ) x *
      -({x : Fin 2 → ℝ | x j < r}.indicator (1 : (Fin 2 → ℝ) → ℝ) x) =
      -(({x | r < x i} ∩ {x | x j < r}).indicator (1 : (Fin 2 → ℝ) → ℝ) x) := fun x => by
    rw [Set.inter_indicator_one, Pi.mul_apply, mul_neg]
  have i3 : Integrable (fun x : Fin 2 → ℝ =>
      {x : Fin 2 → ℝ | r < x i}.indicator (1 : (Fin 2 → ℝ) → ℝ) x *
      -({x : Fin 2 → ℝ | x j < r}.indicator (1 : (Fin 2 → ℝ) → ℝ) x)) μ := by
    simp only [e]
    exact ((integrable_const (1 : ℝ)).indicator (m1.inter m2)).neg
  have key := h.integral_mul_integral_le (S := Set.univ)
    ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩ MeasurableSet.univ
    (.of_forall fun _ => trivial)
    (γ := {x : Fin 2 → ℝ | r < x i}.indicator 1)
    (δ := fun x => -({x : Fin 2 → ℝ | x j < r}.indicator (1 : (Fin 2 → ℝ) → ℝ) x))
    (fun x _ y _ hxy => ?_) (fun x _ y _ hxy => ?_) (measurable_one.indicator m1)
    (measurable_one.indicator m2).neg i1 i2.neg i3
  · simp only [e] at key
    rw [integral_neg, integral_neg, integral_indicator_one m1, integral_indicator_one m2,
      integral_indicator_one (m1.inter m2)] at key
    simp only [probReal_univ, mul_one] at key
    linarith
  · by_cases hx : r < x i
    · rw [Set.indicator_of_mem (show x ∈ {x : Fin 2 → ℝ | r < x i} from hx),
        Set.indicator_of_mem (show y ∈ {x : Fin 2 → ℝ | r < x i} from hx.trans_le (hxy i))]
      exact le_rfl
    · rw [Set.indicator_of_notMem (show x ∉ {x : Fin 2 → ℝ | r < x i} from hx)]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  · refine neg_le_neg ?_
    by_cases hy : y j < r
    · rw [Set.indicator_of_mem (show x ∈ {x : Fin 2 → ℝ | x j < r} from (hxy j).trans_lt hy),
        Set.indicator_of_mem (show y ∈ {x : Fin 2 → ℝ | x j < r} from hy)]
      exact le_rfl
    · rw [Set.indicator_of_notMem (show y ∉ {x : Fin 2 → ℝ | x j < r} from hy)]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- **The event `Y₂ < r < Y₁` is rarer with affiliated values** (Krishna, p. 124), for two bidders:
its probability is at most the probability with independent values that have the same marginal
distributions. -/
theorem claim_8_4_rarer {μ : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure μ]
    (h : AffiliatedLaw μ) (r : ℝ) :
    μ.real (singleAbove r) ≤ (independentLaw μ).real (singleAbove r) := by
  have := isProbabilityMeasure_marginal μ
  have hI : IsProbabilityMeasure (independentLaw μ) := by unfold independentLaw; infer_instance
  rw [measureReal_singleAbove, measureReal_singleAbove]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [independentLaw_box, Fin.prod_univ_two]
  have e : Set.univ.pi (aboveSide r i) = {x : Fin 2 → ℝ | r < x i} ∩ {x | x i.rev < r} := by
    ext x
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
    · simp only [Set.mem_univ_pi, Fin.forall_fin_two]
      exact Iff.rfl
    · simp only [Set.mem_univ_pi, Fin.forall_fin_two]
      exact and_comm
  rw [e]
  refine (affiliated_box_le h r i i.rev).trans (le_of_eq ?_)
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
  · rfl
  · exact mul_comm _ _

/-! ### Three bidders -/

/-- The event that all three values exceed one half. -/
def allHigh : Set (Fin 3 → ℝ) := Set.univ.pi fun _ => Set.Ioi (1 / 2)

theorem measurableSet_allHigh : MeasurableSet allHigh :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioi

/-- The density `1/5 + (32/5) 1{all values > 1/2}` on the unit cube: with probability `4/5` the
three values are independent and uniform on `[1/2, 1]`, and with probability `1/5` they are
independent and uniform on `[0, 1]`. -/
noncomputable def clusterDens (x : Fin 3 → ℝ) : ℝ := 1 / 5 + allHigh.indicator (fun _ => 32 / 5) x

theorem clusterDens_affiliated : Affiliated clusterDens := by
  intro x y
  have h0 : ∀ z, 1 / 5 ≤ clusterDens z := fun z =>
    le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => by norm_num) z)
  have hval : ∀ z, z ∉ allHigh → clusterDens z = 1 / 5 := fun z hz => by
    rw [clusterDens, Set.indicator_of_notMem hz, add_zero]
  have htop : ∀ z, z ∈ allHigh → clusterDens z = 33 / 5 := fun z hz => by
    rw [clusterDens, Set.indicator_of_mem hz]; norm_num
  have hup : ∀ z w : Fin 3 → ℝ, z ≤ w → z ∈ allHigh → w ∈ allHigh := fun z w hzw hz i hi =>
    lt_of_lt_of_le (hz i hi) (hzw i)
  by_cases hx : x ∈ allHigh
  · have h1 := htop _ (hup _ (x ⊔ y) le_sup_left hx)
    by_cases hy : y ∈ allHigh
    · have h2 : x ⊓ y ∈ allHigh := fun i hi =>
        lt_min (show 1 / 2 < x i from hx i hi) (show 1 / 2 < y i from hy i hi)
      rw [htop _ hx, htop _ hy, h1, htop _ h2]
    · rw [htop _ hx, hval _ hy, h1]
      linarith [h0 (x ⊓ y)]
  · by_cases hy : y ∈ allHigh
    · rw [hval _ hx, htop _ hy, htop _ (hup _ (x ⊔ y) le_sup_right hy)]
      linarith [h0 (x ⊓ y)]
    · rw [hval _ hx, hval _ hy]
      exact mul_le_mul (h0 _) (h0 _) (by norm_num) ((by norm_num : (0 : ℝ) ≤ 1 / 5).trans (h0 _))

theorem clusterDens_nonneg (x : Fin 3 → ℝ) : 0 ≤ clusterDens x :=
  add_nonneg (by norm_num) (Set.indicator_nonneg (fun _ _ => by norm_num) x)

/-- The law of the three values. -/
noncomputable def clusterLaw : Measure (Fin 3 → ℝ) :=
  (cubeLaw 3).withDensity fun x => ENNReal.ofReal (clusterDens x)

theorem measurable_clusterDens : Measurable clusterDens :=
  measurable_const.add (measurable_const.indicator measurableSet_allHigh)

/-- The law is affiliated. -/
theorem clusterLaw_affiliated : AffiliatedLaw clusterLaw := by
  have := isProbabilityMeasure_unitLaw
  exact affiliatedLaw_withDensity (affiliatedLaw_pi fun _ => unitLaw) clusterDens_affiliated
    measurable_clusterDens clusterDens_nonneg

theorem clusterLaw_real {B : Set (Fin 3 → ℝ)} (hB : MeasurableSet B) : clusterLaw.real B =
    1 / 5 * (cubeLaw 3).real B + 32 / 5 * (cubeLaw 3).real (B ∩ allHigh) := by
  have := isProbabilityMeasure_cubeLaw 3
  have hi : Integrable (allHigh.indicator fun _ => (32 / 5 : ℝ)) ((cubeLaw 3).restrict B) :=
    (integrable_const _).indicator measurableSet_allHigh
  have hc : Integrable (fun _ : Fin 3 → ℝ => (1 / 5 : ℝ)) ((cubeLaw 3).restrict B) :=
    integrable_const _
  have ht : Integrable clusterDens ((cubeLaw 3).restrict B) := hc.add hi
  rw [measureReal_def, clusterLaw, withDensity_apply _ hB,
    ← ofReal_integral_eq_lintegral_ofReal ht (.of_forall clusterDens_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg clusterDens_nonneg)]
  simp only [clusterDens]
  rw [integral_add hc hi, integral_const, integral_indicator_const _
    measurableSet_allHigh, measureReal_restrict_apply_univ,
    measureReal_restrict_apply measurableSet_allHigh, smul_eq_mul, smul_eq_mul, Set.inter_comm]
  ring

theorem unitLaw_half : unitLaw.real (Set.Ioi (1 / 2)) = 1 / 2 ∧
    unitLaw.real (Set.Iio (1 / 2)) = 1 / 2 ∧ unitLaw.real Set.univ = 1 := by
  have := isProbabilityMeasure_unitLaw
  refine ⟨?_, ?_, probReal_univ⟩
  · rw [unitLaw, measureReal_restrict_apply measurableSet_Ioi,
      show Set.Ioi (1 / 2 : ℝ) ∩ Set.Icc 0 1 = Set.Ioc (1 / 2) 1 from ?_, Real.volume_real_Ioc]
    · norm_num
    · ext x
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (by linarith [h.1] : (0 : ℝ) ≤ x), h.2⟩⟩
  · rw [unitLaw, measureReal_restrict_apply measurableSet_Iio,
      show Set.Iio (1 / 2 : ℝ) ∩ Set.Icc 0 1 = Set.Ico 0 (1 / 2) from ?_, Real.volume_real_Ico]
    · norm_num
    · ext x
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, (by linarith [h.2] : x ≤ 1)⟩⟩

theorem cubeLaw_box (B : Fin 3 → Set ℝ) : (cubeLaw 3).real (Set.univ.pi B) =
    unitLaw.real (B 0) * unitLaw.real (B 1) * unitLaw.real (B 2) := by
  have := isProbabilityMeasure_unitLaw
  rw [cubeLaw, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, Fin.prod_univ_three]
  rfl

theorem isProbabilityMeasure_clusterLaw : IsProbabilityMeasure clusterLaw := by
  obtain ⟨h1, h2, h3⟩ := unitLaw_half
  have h := clusterLaw_real MeasurableSet.univ
  have := isProbabilityMeasure_cubeLaw 3
  have hc : (cubeLaw 3).real Set.univ = 1 := probReal_univ
  rw [Set.univ_inter, hc, allHigh, cubeLaw_box, h1] at h
  refine ⟨?_⟩
  rw [measureReal_def] at h
  exact (ENNReal.toReal_eq_one_iff _).1 (h.trans (by norm_num))

/-- The probability that one value lies in a given set. -/
theorem clusterLaw_marginal (j : Fin 3) {S : Set ℝ} (hS : MeasurableSet S) :
    clusterLaw.real {x | x j ∈ S} =
      1 / 5 * unitLaw.real S + 8 / 5 * unitLaw.real (S ∩ Set.Ioi (1 / 2)) := by
  obtain ⟨h1, h2, h3⟩ := unitLaw_half
  have e1 : {x : Fin 3 → ℝ | x j ∈ S} =
      Set.univ.pi (Function.update (fun _ => Set.univ) j S) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    refine ⟨fun h i => ?_, fun h => by simpa using h j⟩
    by_cases hi : i = j
    · subst hi; simpa using h
    · rw [Function.update_of_ne hi]; trivial
  have e2 : {x : Fin 3 → ℝ | x j ∈ S} ∩ allHigh =
      Set.univ.pi (Function.update (fun _ => Set.Ioi (1 / 2)) j (S ∩ Set.Ioi (1 / 2))) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, allHigh, Set.mem_univ_pi]
    constructor
    · rintro ⟨h, hx⟩ i
      by_cases hi : i = j
      · subst hi; rw [Function.update_self]; exact ⟨h, hx i⟩
      · rw [Function.update_of_ne hi]; exact hx i
    · intro h
      have hj := h j
      rw [Function.update_self] at hj
      refine ⟨hj.1, fun i => ?_⟩
      by_cases hi : i = j
      · subst hi; exact hj.2
      · have := h i
        rwa [Function.update_of_ne hi] at this
  have hm : MeasurableSet {x : Fin 3 → ℝ | x j ∈ S} := measurable_pi_apply j hS
  rw [clusterLaw_real hm, e2, e1, cubeLaw_box, cubeLaw_box]
  rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j with rfl | rfl | rfl
  all_goals
    simp only [Function.update_apply, Fin.reduceEq, ↓reduceIte, h1, h3]
    ring

/-- **With three bidders the event `Y₂ < r < Y₁` need not be rarer** than with independent values,
in contrast to the text (p. 124). The values have a symmetric affiliated density on the unit cube,
and `r = 1/2`: the event has the probability `3/40`, and it has the probability `27/1000` if the
values are independent with the same marginal distributions. -/
theorem claim_8_4_rarer_printed_false :
    IsProbabilityMeasure clusterLaw ∧ AffiliatedLaw clusterLaw ∧
      (∀ (σ : Equiv.Perm (Fin 3)) x, clusterDens (x ∘ σ) = clusterDens x) ∧
      clusterLaw.real (singleAbove (1 / 2)) = 3 / 40 ∧
      (independentLaw clusterLaw).real (singleAbove (1 / 2)) = 27 / 1000 := by
  obtain ⟨h1, h2, h3⟩ := unitLaw_half
  have hP := isProbabilityMeasure_clusterLaw
  have := isProbabilityMeasure_marginal clusterLaw
  have hI : IsProbabilityMeasure (independentLaw clusterLaw) := by
    unfold independentLaw; infer_instance
  refine ⟨hP, clusterLaw_affiliated, fun σ x => ?_, ?_, ?_⟩
  · have e : x ∘ σ ∈ allHigh ↔ x ∈ allHigh := by
      refine ⟨fun h i _ => ?_, fun h i _ => h (σ i) trivial⟩
      have := h (σ.symm i) trivial
      rwa [Function.comp_apply, Equiv.apply_symm_apply] at this
    rw [clusterDens, clusterDens]
    by_cases hx : x ∈ allHigh
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (e.2 hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem fun hc => hx (e.1 hc)]
  · have hbox : ∀ i : Fin 3, clusterLaw.real (Set.univ.pi (aboveSide (1 / 2) i)) = 1 / 40 :=
        fun i => by
      have e : Set.univ.pi (aboveSide (1 / 2) i) ∩ allHigh = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun x hx => ?_
        have hne : i + 1 ≠ i := (by decide : ∀ i : Fin 3, i + 1 ≠ i) i
        have a1 := hx.1 (i + 1) trivial
        have a2 : 1 / 2 < x (i + 1) := hx.2 (i + 1) trivial
        simp only [aboveSide, hne, ↓reduceIte] at a1
        exact lt_asymm a2 a1
      rw [clusterLaw_real (MeasurableSet.univ_pi fun j => measurableSet_aboveSide _ i j), e,
        cubeLaw_box, measureReal_empty]
      have hs : ∀ j, unitLaw.real (aboveSide (1 / 2) i j) = 1 / 2 := fun j => by
        unfold aboveSide
        split_ifs
        · exact h1
        · exact h2
      rw [hs, hs, hs]
      norm_num
    rw [measureReal_singleAbove, Fin.sum_univ_three, hbox, hbox, hbox]
    norm_num
  · have hhigh : ∀ j, clusterLaw.real {x | x j ∈ Set.Ioi (1 / 2)} = 9 / 10 := fun j => by
      rw [clusterLaw_marginal j measurableSet_Ioi, Set.inter_self, h1]; norm_num
    have hlow : ∀ j, clusterLaw.real {x | x j ∈ Set.Iio (1 / 2)} = 1 / 10 := fun j => by
      have e : Set.Iio (1 / 2 : ℝ) ∩ Set.Ioi (1 / 2) = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx =>
          lt_asymm (show x < 1 / 2 from hx.1) hx.2
      rw [clusterLaw_marginal j measurableSet_Iio, e, h2, measureReal_empty]; norm_num
    have hs : ∀ i j, clusterLaw.real {x | x j ∈ aboveSide (1 / 2) i j} =
        if j = i then 9 / 10 else 1 / 10 := fun i j => by
      unfold aboveSide
      split_ifs
      · exact hhigh j
      · exact hlow j
    rw [measureReal_singleAbove]
    simp only [independentLaw_box, hs, Fin.sum_univ_three, Fin.prod_univ_three]
    norm_num

end Krishna.Asymmetries

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Example 8.6: with an entry fee there may be no monotonic equilibrium

Krishna, *Auction Theory*, pp. 124-125. Two bidders have private values that are uniform on
`[0, 1]² ∪ [1, 2]²`. The object is sold in a second-price auction with an entry fee `e`; a negative
bid means that the bidder stays out.

* `splitDens`, `example_8_6_affiliated`, `example_8_6_conditional`: the density is affiliated, and
  a bidder with a value in `[0, 1)`, or in `(1, 2]`, knows that his rival's value lies in the same
  interval.
* `IsMonotonic`: the definition of a monotonic strategy (p. 124).
* `example_8_6`: for `0 < e < 1` no equilibrium is monotonic. `example_8_6_monotonic`: this bound
  on the fee is sharp.
* `example_8_6_equilibrium`: an equilibrium for every fee `0 < e ≤ 2`. For `e < 1` the bidders with
  values just below `1` enter, and those with values just above `1` stay out.
-/

namespace Krishna.Asymmetries

open MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

/-! ### The values -/

/-- The support `[0, 1]² ∪ [1, 2]²` (Krishna, Figure 8.3, p. 124). -/
def splitSquare : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1 ∪ Set.Icc 1 2 ×ˢ Set.Icc 1 2

/-- The uniform density on the two squares. -/
noncomputable def splitDens (p : ℝ × ℝ) : ℝ := splitSquare.indicator (fun _ => 1 / 2) p

theorem measurableSet_splitSquare : MeasurableSet splitSquare :=
  (measurableSet_Icc.prod measurableSet_Icc).union (measurableSet_Icc.prod measurableSet_Icc)

/-- **`X₁` and `X₂` are affiliated** (Krishna, p. 124). -/
theorem example_8_6_affiliated : Affiliated splitDens := by
  refine AffiliatedOn.indicator (fun _ _ _ _ => le_rfl) ⟨?_, ?_⟩ fun _ _ => by norm_num
  · rintro ⟨a, b⟩ hx ⟨c, d⟩ hy
    rcases hx with ⟨⟨a0, a1⟩, b0, b1⟩ | ⟨⟨a0, a1⟩, b0, b1⟩ <;>
      rcases hy with ⟨⟨c0, c1⟩, d0, d1⟩ | ⟨⟨c0, c1⟩, d0, d1⟩ <;> simp only at *
    · exact Or.inl ⟨⟨le_sup_of_le_left a0, sup_le a1 c1⟩, le_sup_of_le_left b0, sup_le b1 d1⟩
    · exact Or.inr ⟨⟨le_sup_of_le_right c0, sup_le (by linarith) c1⟩,
        le_sup_of_le_right d0, sup_le (by linarith) d1⟩
    · exact Or.inr ⟨⟨le_sup_of_le_left a0, sup_le a1 (by linarith)⟩,
        le_sup_of_le_left b0, sup_le b1 (by linarith)⟩
    · exact Or.inr ⟨⟨le_sup_of_le_left a0, sup_le a1 c1⟩, le_sup_of_le_left b0, sup_le b1 d1⟩
  · rintro ⟨a, b⟩ hx ⟨c, d⟩ hy
    rcases hx with ⟨⟨a0, a1⟩, b0, b1⟩ | ⟨⟨a0, a1⟩, b0, b1⟩ <;>
      rcases hy with ⟨⟨c0, c1⟩, d0, d1⟩ | ⟨⟨c0, c1⟩, d0, d1⟩ <;> simp only at *
    · exact Or.inl ⟨⟨le_inf a0 c0, inf_le_of_left_le a1⟩, le_inf b0 d0, inf_le_of_left_le b1⟩
    · exact Or.inl ⟨⟨le_inf a0 (by linarith), inf_le_of_left_le a1⟩,
        le_inf b0 (by linarith), inf_le_of_left_le b1⟩
    · exact Or.inl ⟨⟨le_inf (by linarith) c0, inf_le_of_right_le c1⟩,
        le_inf (by linarith) d0, inf_le_of_right_le d1⟩
    · exact Or.inr ⟨⟨le_inf a0 c0, inf_le_of_left_le a1⟩, le_inf b0 d0, inf_le_of_left_le b1⟩

/-- The values of a bidder; at the value `1`, which has probability zero, the conditional
distribution of the rival's value is not determined by the text. -/
def splitTypes : Set ℝ := Set.Icc 0 2 \ {1}

/-- The lower end of the interval in which both values lie if one value is `t`. -/
noncomputable def splitLow (t : ℝ) : ℝ := if t < 1 then 0 else 1

theorem splitLow_le {t : ℝ} (ht : t ∈ splitTypes) : splitLow t ≤ t ∧ t ≤ splitLow t + 1 ∧
    0 ≤ splitLow t := by
  obtain ⟨⟨h0, h2⟩, h1⟩ := ht
  unfold splitLow
  split_ifs with h
  · exact ⟨h0, by linarith, le_rfl⟩
  · exact ⟨not_lt.1 h, by linarith, zero_le_one⟩

/-- For a given value `t ≠ 1` the density is constant on one interval of length one. -/
theorem splitDens_slice {t : ℝ} (ht : t ∈ splitTypes) (s : ℝ) :
    splitDens (t, s) = (Set.Icc (splitLow t) (splitLow t + 1)).indicator (fun _ => 1 / 2) s := by
  obtain ⟨⟨h0, h2⟩, h1⟩ := ht
  have h1' : t ≠ 1 := h1
  have key : (t, s) ∈ splitSquare ↔ s ∈ Set.Icc (splitLow t) (splitLow t + 1) := by
    unfold splitLow
    split_ifs with h
    · constructor
      · rintro (⟨-, hs⟩ | ⟨ht, -⟩)
        · simpa using hs
        · exact absurd ht.1 (not_le.2 h)
      · intro hs
        exact Or.inl ⟨⟨h0, h.le⟩, by simpa using hs⟩
    · have h3 : 1 < t := lt_of_le_of_ne (not_lt.1 h) (Ne.symm h1')
      constructor
      · rintro (⟨ht, -⟩ | ⟨-, hs⟩)
        · exact absurd ht.2 (not_le.2 h3)
        · exact ⟨hs.1, hs.2.trans (by norm_num)⟩
      · intro hs
        exact Or.inr ⟨⟨h3.le, h2⟩, hs.1, hs.2.trans (by norm_num)⟩
  unfold splitDens
  by_cases hs : s ∈ Set.Icc (splitLow t) (splitLow t + 1)
  · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (key.2 hs)]
  · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem fun hc => hs (key.1 hc)]

/-- Integrals against `f(t, ·)`. -/
theorem integral_split_slice {t : ℝ} (ht : t ∈ splitTypes) (g : ℝ → ℝ) :
    ∫ s, g s * splitDens (t, s) = 1 / 2 * ∫ s in splitLow t..splitLow t + 1, g s := by
  have e : ∀ s, g s * splitDens (t, s) =
      (Set.Icc (splitLow t) (splitLow t + 1)).indicator (fun s => 1 / 2 * g s) s := fun s => by
    rw [splitDens_slice ht]
    by_cases hs : s ∈ Set.Icc (splitLow t) (splitLow t + 1)
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs, mul_comm]
    · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs, mul_zero]
  simp only [e]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul]

theorem split_marginal {t : ℝ} (ht : t ∈ splitTypes) : ∫ s, splitDens (t, s) = 1 / 2 := by
  have h := integral_split_slice ht fun _ => 1
  simp only [one_mul] at h
  rw [h]; simp

/-- The density is a symmetric joint density. -/
theorem splitPair : PairDensity splitDens where
  meas := measurable_const.indicator measurableSet_splitSquare
  nonneg p := Set.indicator_nonneg (fun _ _ => by norm_num) p
  symm a b := by
    have key : (a, b) ∈ splitSquare ↔ (b, a) ∈ splitSquare :=
      or_congr and_comm and_comm
    unfold splitDens
    by_cases h : (a, b) ∈ splitSquare
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (key.1 h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun hc => h (key.2 hc)]
  one := by
    have hint : Integrable splitDens := by
      refine IntegrableOn.integrable_indicator ?_ measurableSet_splitSquare
      refine integrableOn_const (ne_of_lt ?_)
      exact ((isCompact_Icc.prod isCompact_Icc).union
        (isCompact_Icc.prod isCompact_Icc)).measure_lt_top
    rw [Measure.volume_eq_prod] at hint ⊢
    rw [integral_prod _ hint]
    have h : ∀ᵐ t : ℝ, ∫ s, splitDens (t, s) =
        (Set.Icc (0 : ℝ) 2).indicator (fun _ => 1 / 2) t := by
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := (volume : Measure ℝ)) 1)]
        with t ht
      by_cases h2 : t ∈ Set.Icc (0 : ℝ) 2
      · rw [Set.indicator_of_mem h2, split_marginal ⟨h2, ht⟩]
      · rw [Set.indicator_of_notMem h2]
        have h0 : ∀ s, splitDens (t, s) = 0 := fun s => by
          refine Set.indicator_of_notMem ?_ _
          rintro (⟨h, -⟩ | ⟨h, -⟩)
          · exact h2 ⟨h.1, h.2.trans (by norm_num)⟩
          · exact h2 ⟨zero_le_one.trans h.1, h.2⟩
        simp only [h0, integral_zero]
    rw [integral_congr_ae h, integral_indicator measurableSet_Icc]
    simp

/-! ### The auction -/

/-- The second-price auction with the entry fee `e`; values are private. -/
noncomputable def splitAuction (e : ℝ) :
    IncompleteGame (fun _ : Fin 2 => ℝ) (fun _ : Fin 2 => ℝ) :=
  pairAuction ((secondPrice (Fin 2) 0).withEntryFee e) splitPair fun p => p.1

/-- **What a bidder knows about his rival** (Krishna, p. 124): given the own value `t ≠ 1` the
rival's value is uniform on `[0, 1]` if `t < 1`, and uniform on `[1, 2]` if `t > 1`. -/
theorem example_8_6_conditional (e : ℝ) (i : Fin 2) {t : ℝ} (ht : t ∈ splitTypes)
    (H : (Fin 2 → ℝ) → ℝ) : ∫ x, H x ∂((splitAuction e).post i t) =
      ∫ s in splitLow t..splitLow t + 1, H (Function.update (fun _ => s) i t) := by
  rw [splitAuction, pairAuction_post _ splitPair _ i (by rw [split_marginal ht]; norm_num)]
  simp only [← mul_div_assoc]
  rw [integral_div, integral_split_slice ht fun s => H (Function.update (fun _ => s) i t),
    split_marginal ht]
  ring

/-- The profit in the second-price auction, before the entry fee, with the bid `b` against the bid
`c`. -/
noncomputable def grossProfit (t b c : ℝ) : ℝ := winShare b c * (t - max 0 c)

theorem splitAuction_interim (e : ℝ) (β : Fin 2 → ℝ → ℝ) (i : Fin 2) {t : ℝ} (ht : t ∈ splitTypes)
    (b : ℝ) : (splitAuction e).interim β i t b =
      ∫ s in splitLow t..splitLow t + 1, (grossProfit t b (β i.rev s) - entryCost e b) := by
  have hne : i.rev ≠ i := (by decide : ∀ i : Fin 2, i.rev ≠ i) i
  refine (example_8_6_conditional e i ht _).trans ?_
  congr 1
  funext s
  change winProb 0 _ i * (_ - (max 0 (highestRival _ i) + entryCost e _)) +
    (1 - winProb 0 _ i) * (0 - (0 + entryCost e _)) = _
  rw [winProb_eq_winShare, highestRival_fin_two]
  simp only [Function.update_self, Function.update_of_ne hne, playAt, sub_zero, grossProfit]
  ring

theorem splitAuction_out (e : ℝ) (β : Fin 2 → ℝ → ℝ) (i : Fin 2) {t b : ℝ} (ht : t ∈ splitTypes)
    (hb : b < 0) : (splitAuction e).interim β i t b = 0 := by
  rw [splitAuction_interim e β i ht]
  simp [grossProfit, winShare_of_neg hb, entryCost, hb]

/-- **After entry it is optimal to bid the value** (Krishna, p. 125), whatever the rival bids. -/
theorem claim_8_6_truthful {t b : ℝ} (ht : 0 ≤ t) (c : ℝ) :
    grossProfit t b c ≤ grossProfit t t c := by
  unfold grossProfit
  obtain ⟨h0, h1⟩ := winShare_mem b c
  rcases lt_trichotomy c t with h | h | h
  · rw [winShare_of_lt ht h]
    exact mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 (max_le ht h.le))
  · rw [h, max_eq_right ht, sub_self, mul_zero, mul_zero]
  · rw [winShare_of_gt h, zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos h0 (sub_nonpos.2 (h.le.trans (le_max_right _ _)))

theorem grossProfit_bounds {t : ℝ} (ht : 0 ≤ t) (b c : ℝ) :
    0 ≤ grossProfit t t c ∧ grossProfit t b c ≤ t := by
  have h : ∀ c, 0 ≤ grossProfit t t c := fun c => by
    unfold grossProfit
    rcases lt_or_ge t c with h | h
    · rw [winShare_of_gt h, zero_mul]
    · exact mul_nonneg (winShare_mem _ _).1 (sub_nonneg.2 (max_le ht h))
  refine ⟨h c, (claim_8_6_truthful ht c).trans ?_⟩
  unfold grossProfit
  obtain ⟨h0, h1⟩ := winShare_mem t c
  have h2 : t - max 0 c ≤ t := by linarith [le_max_left 0 c]
  rcases le_total 0 (t - max 0 c) with h3 | h3
  · exact (mul_le_of_le_one_left h3 h1).trans h2
  · exact (mul_nonpos_of_nonneg_of_nonpos h0 h3).trans ht

theorem measurable_grossProfit (t b : ℝ) : Measurable (grossProfit t b) :=
  (measurable_winShare b).mul (measurable_const.sub (measurable_const.max measurable_id))

theorem abs_grossProfit_le (t b c : ℝ) : |grossProfit t b c| ≤ |t| + |b| := by
  unfold grossProfit
  obtain ⟨h0, h1⟩ := winShare_mem b c
  rcases lt_or_ge b 0 with hb | hb
  · rw [winShare_of_neg hb, zero_mul, abs_zero]; positivity
  rcases lt_or_ge b c with h | h
  · rw [winShare_of_gt h, zero_mul, abs_zero]; positivity
  · rw [abs_mul, abs_of_nonneg h0]
    refine (mul_le_of_le_one_left (abs_nonneg _) h1).trans ((abs_sub _ _).trans ?_)
    rw [abs_of_nonneg (le_max_left 0 c), abs_of_nonneg hb]
    linarith [max_le hb h]

theorem intervalIntegrable_grossProfit (t b : ℝ) {β : ℝ → ℝ} {l u : ℝ} (hl : l ≤ u)
    (hβ : AEMeasurable β (volume.restrict (Set.Ioo l u))) (e : ℝ) :
    IntervalIntegrable (fun s => grossProfit t b (β s) - e) volume l u := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hl]
  have hm : AEStronglyMeasurable (fun s => grossProfit t b (β s))
      (volume.restrict (Set.Ioo l u)) :=
    ((measurable_grossProfit t b).comp_aemeasurable hβ).aestronglyMeasurable
  exact ((integrable_const (|t| + |b|)).mono' hm (.of_forall fun s =>
    abs_grossProfit_le t b (β s))).sub (integrable_const e)

/-- The integral of a function that takes the value `A` below `c` and `B` above `c`. -/
theorem integral_step {l c u : ℝ} (h1 : l ≤ c) (h2 : c ≤ u) (A B : ℝ) :
    IntervalIntegrable (fun s => if s < c then A else B) volume l u ∧
      ∫ s in l..u, (if s < c then A else B) = A * (c - l) + B * (u - c) := by
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (h1.trans h2)]
    have hm : Measurable fun s : ℝ => if s < c then A else B :=
      Measurable.ite measurableSet_Iio measurable_const measurable_const
    refine (integrable_const (|A| + |B|)).mono' hm.aestronglyMeasurable (.of_forall fun s => ?_)
    rw [Real.norm_eq_abs]
    split_ifs
    · linarith [abs_nonneg B]
    · linarith [abs_nonneg A]
  · rw [integral_two_quartics h1 h2 A 0 0 0 0 B 0 0 0 0
      (fun s _ hs => by simp only [hs, ↓reduceIte]; ring)
      fun s hs _ => by simp only [not_lt.2 hs.le, ↓reduceIte]; ring]
    ring

/-- **The expected payoffs in the text** (Krishna, p. 125), if every bidder enters and bids his
value: a bidder with value `1 - ε` obtains `(1 - ε)²/2 - e`, close to `1/2` for small `ε` and `e`,
and a bidder with value `1 + ε` obtains only `ε²/2 - e`, which is negative for small `ε`. -/
theorem claim_8_6_payoffs (e : ℝ) (i : Fin 2) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    (splitAuction e).interim (fun _ x => x) i (1 - ε) (1 - ε) = (1 - ε) ^ 2 / 2 - e ∧
      (splitAuction e).interim (fun _ x => x) i (1 + ε) (1 + ε) = ε ^ 2 / 2 - e := by
  have ha : 1 - ε ∈ splitTypes := ⟨⟨by linarith, by linarith⟩, fun h => by
    have h : 1 - ε = 1 := h
    linarith⟩
  have hb : 1 + ε ∈ splitTypes := ⟨⟨by linarith, by linarith⟩, fun h => by
    have h : 1 + ε = 1 := h
    linarith⟩
  constructor
  · have hl : splitLow (1 - ε) = 0 := by
      unfold splitLow; rw [ite_eq_left (by linarith)]
    rw [splitAuction_interim e _ i ha, hl, zero_add, entryCost, ite_eq_right (by linarith),
      integral_two_quartics (m := 1 - ε) (by linarith) (by linarith) (1 - ε - e) (-1) 0 0 0
        (-e) 0 0 0 0 (fun s hs0 hs => ?_) fun s hs _ => ?_]
    · ring
    · simp only [grossProfit]
      rw [winShare_of_lt (by linarith) hs, max_eq_right hs0.le]; ring
    · simp only [grossProfit]
      rw [winShare_of_gt hs]; ring
  · have hl : splitLow (1 + ε) = 1 := by
      unfold splitLow; rw [ite_eq_right (by linarith)]
    rw [splitAuction_interim e _ i hb, hl, entryCost, ite_eq_right (by linarith),
      integral_two_quartics (m := 1 + ε) (by linarith) (by linarith) (1 + ε - e) (-1) 0 0 0
        (-e) 0 0 0 0 (fun s hs0 hs => ?_) fun s hs _ => ?_]
    · ring
    · simp only [grossProfit]
      rw [winShare_of_lt (by linarith) hs, max_eq_right (by linarith)]; ring
    · simp only [grossProfit]
      rw [winShare_of_gt hs]; ring

/-! ### No monotonic equilibrium -/

/-- **A monotonic strategy** (Krishna, p. 124) with the threshold `z`: all bidders with values
above `z` enter, those below `z` do not, and the bids of the entrants increase in the value. -/
structure IsMonotonic (β : ℝ → ℝ) (z : ℝ) : Prop where
  enter : ∀ x ∈ Set.Icc (0 : ℝ) 2, z < x → 0 ≤ β x
  out : ∀ x ∈ Set.Icc (0 : ℝ) 2, x < z → β x < 0
  mono : StrictMonoOn β {x | x ∈ Set.Icc (0 : ℝ) 2 ∧ z < x}

/-- **Example 8.6** (Krishna, pp. 124-125): for every entry fee `0 < e < 1` the second-price auction
has no symmetric equilibrium in monotonic strategies, whatever the threshold and the bids of the
entrants. -/
theorem example_8_6 {e : ℝ} (h0 : 0 < e) (h1 : e < 1) :
    ¬ ∃ (β : ℝ → ℝ) (z : ℝ), IsMonotonic β z ∧
      (splitAuction e).IsBNEOn (fun _ => splitTypes) fun _ => β := by
  rintro ⟨β, z, hβ, heq⟩
  rcases lt_or_ge z 1 with hz | hz
  · -- the bidder with a value slightly above one enters, but he hardly ever wins
    set ε := e / 8 with hε
    have ht : 1 + ε ∈ splitTypes := ⟨⟨by linarith, by linarith⟩, fun h => by
      have h : 1 + ε = 1 := h
      linarith⟩
    have hl : splitLow (1 + ε) = 1 := by
      unfold splitLow; rw [ite_eq_right (by linarith)]
    have hin := hβ.enter (1 + ε) ht.1 (by linarith)
    have h2 := heq 0 (1 + ε) ht (-1)
    rw [splitAuction_out e _ 0 ht (by norm_num), splitAuction_interim e _ 0 ht, hl, entryCost,
      ite_eq_right (not_lt.2 hin)] at h2
    have hsub : Set.Ioo (1 : ℝ) (1 + 1) ⊆ {x | x ∈ Set.Icc (0 : ℝ) 2 ∧ z < x} := fun s hs =>
      ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, by linarith [hs.1]⟩
    have hm : AEMeasurable β (volume.restrict (Set.Ioo (1 : ℝ) (1 + 1))) :=
      aemeasurable_restrict_of_monotoneOn measurableSet_Ioo (hβ.mono.monotoneOn.mono hsub)
    obtain ⟨i1, i2⟩ := integral_step (show (1 : ℝ) ≤ 1 + 2 * ε by linarith)
      (show 1 + 2 * ε ≤ 1 + 1 by linarith) (2 - e) (-e)
    have h3 := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
      (intervalIntegrable_grossProfit (1 + ε) (β (1 + ε)) (by norm_num) hm e) i1 fun s hs => ?_
    · rw [i2] at h3
      nlinarith
    · split_ifs with h
      · linarith [(grossProfit_bounds (by linarith : 0 ≤ 1 + ε) (β (1 + ε)) (β s)).2]
      · have h5 := hβ.mono (hsub ⟨by linarith, by linarith⟩) (hsub hs)
          (by linarith : 1 + ε < s)
        rw [grossProfit, winShare_of_gt h5]
        linarith
  · -- all rivals with values below one stay out
    set t := (1 + e) / 2 with ht'
    have ht : t ∈ splitTypes := ⟨⟨by linarith, by linarith⟩, fun h => by
      have h : t = 1 := h
      linarith⟩
    have hl : splitLow t = 0 := by unfold splitLow; rw [ite_eq_left (by linarith)]
    have hout := hβ.out t ht.1 (by linarith)
    have h2 := heq 0 t ht 0
    rw [splitAuction_out e _ 0 ht hout, splitAuction_interim e _ 0 ht, hl, zero_add, entryCost,
      ite_eq_right (lt_irrefl _), integral_eq_quartic zero_le_one (t - e) 0 0 0 0
        fun s hs0 hs1 => ?_] at h2
    · linarith
    · have hs := hβ.out s ⟨hs0.le, by linarith⟩ (by linarith)
      simp only [grossProfit]
      rw [winShare_of_lt le_rfl hs, max_eq_left hs.le]; ring

/-! ### The equilibrium -/

/-- The value `z > 1` with `z (z - 1) = e`, above which bidders enter. -/
noncomputable def upperEntry (e : ℝ) : ℝ := (1 + √(1 + 4 * e)) / 2

theorem upperEntry_spec {e : ℝ} (h0 : 0 < e) :
    upperEntry e * (upperEntry e - 1) = e ∧ 1 < upperEntry e ∧
      (e ≤ 2 → upperEntry e ≤ 2) ∧ (e < 2 → upperEntry e < 2) := by
  have hs := Real.sq_sqrt (show 0 ≤ 1 + 4 * e by linarith)
  have hs0 := Real.sqrt_nonneg (1 + 4 * e)
  unfold upperEntry
  refine ⟨by nlinarith, by nlinarith, fun h => ?_, fun h => ?_⟩
  · have : √(1 + 4 * e) ≤ 3 := by nlinarith
    linarith
  · have : √(1 + 4 * e) < 3 := by nlinarith
    linarith

/-- The strategy: a bidder enters if his value lies in `[√e, 1)` or if it is at least `z`, where
`z (z - 1) = e`. Entrants bid their values. -/
noncomputable def splitBid (e x : ℝ) : ℝ :=
  if (√e ≤ x ∧ x < 1) ∨ upperEntry e ≤ x then x else -1

theorem measurable_splitBid (e : ℝ) : Measurable (splitBid e) := by
  refine Measurable.ite ?_ measurable_id measurable_const
  exact measurableSet_Ico.union measurableSet_Ici

/-- **An equilibrium of the auction in Example 8.6** for every entry fee `0 < e ≤ 2`. If `e < 1`,
the bidders with values in `[√e, 1)` enter, but those with values in `(1, z)` do not: "a buyer with
signal `x'` decides to enter the auction, but a buyer with signal `x'' > x'` decides to stay
out" (Krishna, p. 124). -/
theorem example_8_6_equilibrium {e : ℝ} (h0 : 0 < e) :
    (splitAuction e).IsBNEOn (fun _ => splitTypes) (fun _ => splitBid e) ∧
      (e < 1 → √e < 1 ∧ ∀ x' ∈ Set.Ico (√e) 1, ∀ x'' ∈ Set.Ioo 1 (upperEntry e),
        x' < x'' ∧ 0 ≤ splitBid e x' ∧ splitBid e x'' < 0) := by
  obtain ⟨hu, hu1, -, -⟩ := upperEntry_spec h0
  have hsq := Real.sq_sqrt h0.le
  have hs0 := Real.sqrt_pos.2 h0
  refine ⟨fun i t ht b => ?_, fun h1 => ?_⟩
  · -- the threshold on the interval that contains `t`
    obtain ⟨l0, l1, l2⟩ := splitLow_le ht
    obtain ⟨c, hc0, hce, hcl, hbid⟩ : ∃ c : ℝ, 0 ≤ c ∧ c * (c - splitLow t) = e ∧ splitLow t ≤ c ∧
        ∀ s, splitLow t ≤ s → s < splitLow t + 1 ∨ s = t →
          splitBid e s = if c ≤ s then s else -1 := by
      unfold splitLow
      split_ifs with h
      · refine ⟨√e, hs0.le, by nlinarith, hs0.le, fun s _ hs => ?_⟩
        have hs' : s < 1 := by rcases hs with hs | hs <;> linarith
        have : ¬ upperEntry e ≤ s := by linarith
        simp only [splitBid, hs', this, and_true, or_false]
      · refine ⟨upperEntry e, by linarith, hu, hu1.le, fun s hs _ => ?_⟩
        simp only [splitBid, not_lt.2 hs, and_false, false_or]
    set l := splitLow t with hl
    have ht0 : 0 ≤ t := ht.1.1
    have hm : AEMeasurable (splitBid e) (volume.restrict (Set.Ioo l (l + 1))) :=
      (measurable_splitBid e).aemeasurable
    have hI := fun b => intervalIntegrable_grossProfit t b (by linarith : l ≤ l + 1) hm e
    -- the profit from entering with the bid `t`
    have htop : ∀ b, 0 ≤ b → (splitAuction e).interim (fun _ => splitBid e) i t b ≤
        ∫ s in l..l + 1, (grossProfit t t (splitBid e s) - e) := fun b hb => by
      rw [splitAuction_interim e _ i ht, entryCost, ite_eq_right (not_lt.2 hb)]
      exact intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) (hI b) (hI t)
        fun s _ => sub_le_sub_right (claim_8_6_truthful ht0 _) _
    have hown : ∀ s, 0 ≤ s → grossProfit t t (if c ≤ s then s else -1) =
        if s < c then t else winShare t s * (t - s) := fun s hs => by
      by_cases h : s < c
      · simp only [h, not_le.2 h, ↓reduceIte, grossProfit]
        rw [winShare_of_lt ht0 (by linarith), max_eq_left (by norm_num)]; ring
      · simp only [h, not_lt.1 h, ↓reduceIte, grossProfit, max_eq_right hs]
    rcases lt_or_ge t c with htc | htc
    · -- types below the threshold stay out
      have hb' : splitBid e t < 0 := by
        rw [hbid t l0 (Or.inr rfl), ite_eq_right (not_le.2 htc)]; norm_num
      rw [splitAuction_out e _ i ht hb']
      rcases lt_or_ge b 0 with hb | hb
      · rw [splitAuction_out e _ i ht hb]
      refine (htop b hb).trans ?_
      obtain ⟨i1, i2⟩ := integral_step (show l ≤ min c (l + 1) from le_min hcl (by linarith))
        (min_le_right _ _) (t - e) (-e)
      refine (intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) (hI t) i1
        fun s hs => ?_).trans ?_
      · rw [hbid s hs.1.le (Or.inl hs.2), hown s (l2.trans hs.1.le)]
        by_cases h : s < c
        · simp only [h, lt_min h hs.2, ↓reduceIte, le_refl]
        · have h2 : ¬ s < min c (l + 1) := fun hc => h (hc.trans_le (min_le_left _ _))
          simp only [h, h2, ↓reduceIte]
          rw [winShare_of_gt (htc.trans_le (not_lt.1 h))]
          linarith
      · rw [i2]
        have h2 : t * (min c (l + 1) - l) ≤ c * (c - l) :=
          mul_le_mul htc.le (sub_le_sub_right (min_le_left _ _) _)
            (sub_nonneg.2 (le_min hcl (by linarith))) hc0
        linarith
    · -- types above the threshold enter
      have hb' : splitBid e t = t := by
        rw [hbid t l0 (Or.inr rfl), ite_eq_left htc]
      have hv : (splitAuction e).interim (fun _ => splitBid e) i t (splitBid e t) =
          ∫ s in l..l + 1, (grossProfit t t (splitBid e s) - e) := by
        rw [hb', splitAuction_interim e _ i ht, entryCost, ite_eq_right (not_lt.2 ht0)]
      rw [hv]
      rcases le_or_gt 0 b with hb | hb
      · exact htop b hb
      rw [splitAuction_out e _ i ht hb]
      obtain ⟨i1, i2⟩ := integral_step hcl (htc.trans l1) (t - e) (-e)
      refine le_trans ?_ (intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) i1 (hI t)
        fun s hs => ?_)
      · rw [i2]
        have h2 : c * (c - l) ≤ t * (c - l) := mul_le_mul_of_nonneg_right htc (sub_nonneg.2 hcl)
        linarith
      · split_ifs with h
        · rw [hbid s hs.1.le (Or.inl hs.2), hown s (l2.trans hs.1.le), ite_eq_left h]
        · linarith [(grossProfit_bounds ht0 t (splitBid e s)).1]
  · have h2 : √e < 1 := by nlinarith
    refine ⟨h2, fun x' hx' x'' hx'' => ⟨hx'.2.trans hx''.1, ?_, ?_⟩⟩
    · rw [splitBid, ite_eq_left (Or.inl ⟨hx'.1, hx'.2⟩)]; exact hs0.le.trans hx'.1
    · rw [splitBid, ite_eq_right]
      · norm_num
      · rintro (h | h)
        · exact lt_asymm h.2 hx''.1
        · exact absurd h (not_le.2 hx''.2)

/-- **The bound on the entry fee in `example_8_6` is sharp.** For `1 ≤ e < 2` the equilibrium is
monotonic: exactly the bidders with values above `z ∈ (1, 2)` enter. -/
theorem example_8_6_monotonic {e : ℝ} (h1 : 1 ≤ e) (h2 : e < 2) :
    upperEntry e ∈ Set.Ioo (1 : ℝ) 2 ∧ IsMonotonic (splitBid e) (upperEntry e) ∧
      (splitAuction e).IsBNEOn (fun _ => splitTypes) fun _ => splitBid e := by
  obtain ⟨-, hu1, -, hu2⟩ := upperEntry_spec (show 0 < e by linarith)
  have hs : 1 ≤ √e := Real.one_le_sqrt.2 h1
  have hin : ∀ x, upperEntry e ≤ x → splitBid e x = x := fun x hx => by
    rw [splitBid, ite_eq_left (Or.inr hx)]
  refine ⟨⟨hu1, hu2 h2⟩, ⟨fun x _ hx => ?_, fun x _ hx => ?_, fun x hx y hy hxy => ?_⟩,
    (example_8_6_equilibrium (by linarith)).1⟩
  · rw [hin x hx.le]; linarith
  · rw [splitBid, ite_eq_right]
    · norm_num
    · rintro (h | h)
      · linarith [h.1, h.2]
      · exact absurd h (not_le.2 hx)
  · rwa [hin x hx.2.le, hin y hy.2.le]

end Krishna.Asymmetries

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Entry fees and the exclusion principle

Krishna, *Auction Theory*, p. 124: an entry fee excludes buyers as well as a reserve price does, "so
a similar conclusion holds", namely that with sufficiently strong affiliation excluding buyers does
not pay.

* `claim_8_4_entry_fee`: this holds if two bidders have the same value. Without fee and reserve
  price the seller obtains the whole surplus, and no equilibrium for any fee and any reserve price
  gives more. In the equilibrium of `claim_8_4_entry_fee_equilibrium` a fee lowers the revenue.
* `claim_8_4_small_fee`: it does not hold in Example 8.5, where a reserve price never pays. There a
  small entry fee raises the revenue. The loss from excluded bidders is of the second order, since
  only bidders with values below `9 e` can stay out (`small_fee_entry`); all others pay the fee.
-/

namespace Krishna.Asymmetries

open MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

/-! ### Bidders with the same value -/

theorem measurable_diagonal : Measurable fun (v : ℝ) (_ : Fin 2) => v :=
  measurable_pi_iff.2 fun _ => measurable_id

/-- Both bidders know the common value, which has the law `μ`. -/
noncomputable def sameValue (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    SignalStructure fun _ : Fin 2 => ℝ where
  prior := μ.map fun v _ => v
  prior_prob := inferInstance
  post _ := ProbabilityTheory.Kernel.deterministic (fun v _ => v) measurable_diagonal
  post_spec i := {
    markov := inferInstance
    own := fun t => by
      rw [ProbabilityTheory.Kernel.deterministic_apply,
        ae_dirac_iff (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)]
    average := by
      rw [Measure.map_map (measurable_pi_apply i) measurable_diagonal,
        Measure.deterministic_comp_eq_map]
      exact congrArg _ (Measure.map_id) }

/-- The second-price auction with the reserve price `r` and the entry fee `e`. -/
noncomputable def sameValueAuction (μ : Measure ℝ) [IsProbabilityMeasure μ] (r e : ℝ) :
    IncompleteGame (fun _ : Fin 2 => ℝ) (fun _ : Fin 2 => ℝ) :=
  sealedBidGame ((secondPrice (Fin 2) r).withEntryFee e) (sameValue μ) fun i x => x i

theorem sameValueAuction_interim (μ : Measure ℝ) [IsProbabilityMeasure μ] (r e : ℝ)
    (β : Fin 2 → ℝ → ℝ) (i : Fin 2) (t b : ℝ) :
    (sameValueAuction μ r e).interim β i t b = ((secondPrice (Fin 2) r).withEntryFee e).payoff
      (Function.update (fun j => β j t) i b) i t := by
  have e1 : (sameValueAuction μ r e).interim β i t b =
      ∫ x, (sameValueAuction μ r e).devPayoff β i b x ∂(ProbabilityTheory.Kernel.deterministic
        (fun (v : ℝ) (_ : Fin 2) => v) measurable_diagonal t) := rfl
  rw [e1, ProbabilityTheory.Kernel.deterministic_apply, integral_dirac]
  rfl

theorem withEntryFee_payoff (r e v : ℝ) (b : Fin 2 → ℝ) (i : Fin 2) :
    ((secondPrice (Fin 2) r).withEntryFee e).payoff b i v =
      winShare (b i - r) (b i.rev - r) * (v - max r (b i.rev)) - entryCost e (b i) := by
  rw [Format.payoff_eq, withEntryFee_payment, secondPrice_two_payment]
  change winProb r b i * v - _ = _
  rw [winProb_eq_winShare]
  ring

/-- **Bidders with the same value**: revenue is at most the value if no bidder makes a loss. -/
theorem sameValue_revenue_le {r e t : ℝ} (hr : 0 ≤ r) (he : 0 ≤ e) (ht : 0 ≤ t) {b : Fin 2 → ℝ}
    (h : ∀ i, 0 ≤ ((secondPrice (Fin 2) r).withEntryFee e).payoff b i t) :
    0 ≤ ((secondPrice (Fin 2) r).withEntryFee e).revenueAt b ∧
      ((secondPrice (Fin 2) r).withEntryFee e).revenueAt b ≤ t := by
  constructor
  · refine Finset.sum_nonneg fun i _ => ?_
    rw [withEntryFee_payment, secondPrice_payment]
    refine add_nonneg (mul_nonneg (winProb_nonneg _ _ _) (hr.trans (le_max_left _ _))) ?_
    unfold entryCost; split_ifs <;> linarith
  · have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h i
    simp only [Format.payoff_eq] at h1
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h1
    have h2 : ∑ i, winProb ((secondPrice (Fin 2) r).withEntryFee e).reserve b i ≤ 1 := by
      by_cases hb : ∃ i, ((secondPrice (Fin 2) r).withEntryFee e).reserve ≤ b i
      · exact (sum_winProb hb).le
      · push Not at hb
        rw [Finset.sum_eq_zero fun i _ => winProb_eq_zero_of_forall_lt hb i]
        exact zero_le_one
    have h3 := mul_le_mul_of_nonneg_right h2 ht
    unfold Format.revenueAt
    linarith

theorem ae_sameValue {μ : Measure ℝ} [IsProbabilityMeasure μ] (h0 : ∀ᵐ v ∂μ, 0 ≤ v) :
    ∀ᵐ y ∂(sameValue μ).prior, 0 ≤ y 0 ∧ y = fun _ => y 0 := by
  have h : ∀ᵐ y ∂(sameValue μ).prior, 0 ≤ y 0 ∧ y 1 = y 0 := by
    refine (ae_map_iff measurable_diagonal.aemeasurable ?_).2 (h0.mono fun v hv => ⟨hv, rfl⟩)
    exact (measurableSet_le measurable_const (measurable_pi_apply 0)).inter
      (measurableSet_eq_fun (measurable_pi_apply 1) (measurable_pi_apply 0))
  filter_upwards [h] with y hy
  refine ⟨hy.1, funext fun i => ?_⟩
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
  · rfl
  · exact hy.2

/-- **Excluding buyers does not pay under sufficiently strong affiliation** (Krishna, p. 124). Two
bidders have the same value `V ≥ 0`, so that their values are affiliated. Without a reserve price
and an entry fee it is an equilibrium to bid the value, and the expected revenue is `E[V]`. In every
equilibrium for every reserve price and entry fee the expected revenue is at most `E[V]`. -/
theorem claim_8_4_entry_fee {μ : Measure ℝ} [IsProbabilityMeasure μ] (h0 : ∀ᵐ v ∂μ, 0 ≤ v)
    (hi : Integrable (fun v => v) μ) :
    AffiliatedLaw (sameValue μ).prior ∧
      (sameValueAuction μ 0 0).IsBNE (fun _ x => x) ∧
      ∫ y, ((secondPrice (Fin 2) 0).withEntryFee 0).revenueAt y ∂(sameValue μ).prior = ∫ v, v ∂μ ∧
      ∀ r e : ℝ, 0 ≤ r → 0 ≤ e → ∀ β : Fin 2 → ℝ → ℝ,
        (sameValueAuction μ r e).IsBNEOn (fun _ => Set.Ici 0) β →
          ∫ y, ((secondPrice (Fin 2) r).withEntryFee e).revenueAt (playAt β y)
            ∂(sameValue μ).prior ≤ ∫ v, v ∂μ := by
  have hprior : ∫ y, y 0 ∂(sameValue μ).prior = ∫ v, v ∂μ :=
    integral_map measurable_diagonal.aemeasurable (measurable_pi_apply 0).aestronglyMeasurable
  have hint : Integrable (fun y : Fin 2 → ℝ => y 0) (sameValue μ).prior :=
    (integrable_map_measure (measurable_pi_apply 0).aestronglyMeasurable
      measurable_diagonal.aemeasurable).2 hi
  have hz : ∀ b, entryCost 0 b = 0 := fun b => by unfold entryCost; split_ifs <;> rfl
  refine ⟨AffLE.map (affiliatedLaw_of_linearOrder μ) measurable_diagonal (fun _ _ => rfl)
    fun _ _ => rfl, fun i t b => ?_, ?_, fun r e hr he β hβ => ?_⟩
  · rw [sameValueAuction_interim, sameValueAuction_interim, withEntryFee_payoff,
      withEntryFee_payoff, hz, hz]
    have h := secondPrice_payoff_le_self 0 (fun _ : Fin 2 => t) i t b
    rw [secondPrice_payoff, secondPrice_payoff, winProb_eq_winShare, winProb_eq_winShare,
      highestRival_fin_two, highestRival_fin_two] at h
    rw [sub_zero (winShare _ _ * _), sub_zero (winShare _ _ * _)]
    exact h
  · rw [← hprior]
    refine integral_congr_ae ((ae_sameValue h0).mono fun y hy => ?_)
    simp only
    rw [hy.2]
    simp only [Format.revenueAt, withEntryFee_payment, hz, add_zero, secondPrice_two_payment,
      sub_zero, winShare_self hy.1, max_eq_right hy.1, Fin.sum_univ_two]
    ring
  · rw [← hprior]
    have key : ∀ᵐ y ∂(sameValue μ).prior,
        0 ≤ ((secondPrice (Fin 2) r).withEntryFee e).revenueAt (playAt β y) ∧
          ((secondPrice (Fin 2) r).withEntryFee e).revenueAt (playAt β y) ≤ y 0 := by
      refine (ae_sameValue h0).mono fun y hy => ?_
      refine sameValue_revenue_le hr he hy.1 fun i => ?_
      have h1 := hβ i (y 0) hy.1 (-1)
      rw [sameValueAuction_interim, sameValueAuction_interim, withEntryFee_payoff,
        Function.update_self, winShare_of_neg (by linarith)] at h1
      have h2 : entryCost e (-1) = 0 := by norm_num [entryCost]
      have h3 : Function.update (fun j => β j (y 0)) i (β i (y 0)) = playAt β y := by
        rw [Function.update_eq_self, hy.2]; rfl
      rw [h2, h3, zero_mul, sub_zero] at h1
      exact h1
    exact integral_mono_of_nonneg (key.mono fun y h => h.1) hint (key.mono fun y h => h.2)

/-- Only bidder 1 enters, if his value is at least `e`. -/
noncomputable def loneEntry (e : ℝ) (i : Fin 2) (x : ℝ) : ℝ :=
  if i = 0 ∧ e ≤ x then x else -1

/-- **An equilibrium with an entry fee `e > 0`** when both bidders have the same value: one bidder
enters if the value is at least `e`, and the other one stays out. The expected revenue is
`e Prob[V ≥ e]`. If the law of `V` has no atoms, this is less than the revenue `E[V]` without a
fee. -/
theorem claim_8_4_entry_fee_equilibrium {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : ∀ᵐ v ∂μ, 0 ≤ v) (hi : Integrable (fun v => v) μ) {e : ℝ} (he : 0 < e) :
    (sameValueAuction μ 0 e).IsBNEOn (fun _ => Set.Ici 0) (loneEntry e) ∧
      ∫ y, ((secondPrice (Fin 2) 0).withEntryFee e).revenueAt (playAt (loneEntry e) y)
        ∂(sameValue μ).prior = e * μ.real (Set.Ici e) ∧
      (NullSingletonClass μ → e * μ.real (Set.Ici e) < ∫ v, v ∂μ) := by
  have hcost : ∀ b, 0 ≤ entryCost e b := fun b => by
    unfold entryCost; split_ifs; exacts [le_rfl, he.le]
  have hin : ∀ b, 0 ≤ b → entryCost e b = e := fun b hb => by
    rw [entryCost, ite_eq_right (not_lt.2 hb)]
  have hout : entryCost e (-1) = 0 := by norm_num [entryCost]
  have hind : ∫ v, (Set.Ici e).indicator (fun _ => e) v ∂μ = e * μ.real (Set.Ici e) := by
    rw [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_comm]
  refine ⟨fun i t ht b => ?_, ?_, fun hna => ?_⟩
  · have ht0 : 0 ≤ t := ht
    rw [sameValueAuction_interim, sameValueAuction_interim, withEntryFee_payoff,
      withEntryFee_payoff]
    simp only [sub_zero, Function.update_self]
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
    · -- the rival stays out
      have hr : ∀ b, Function.update (fun j => loneEntry e j t) 0 b (Fin.rev 0) = -1 := fun b => by
        rw [Function.update_of_ne (by decide)]
        exact ite_eq_right fun h => absurd h.1 (by decide)
      rw [hr, hr, max_eq_left (by norm_num : (-1 : ℝ) ≤ 0), sub_zero]
      have hdev : winShare b (-1) * t - entryCost e b ≤ max (t - e) 0 := by
        rcases lt_or_ge b 0 with hb | hb
        · rw [winShare_of_neg hb, zero_mul]
          exact (sub_nonpos.2 (hcost b)).trans (le_max_right _ _)
        · rw [winShare_of_lt hb (by linarith), one_mul, hin b hb]
          exact le_max_left _ _
      refine hdev.trans ?_
      by_cases hte : e ≤ t
      · have e1 : loneEntry e 0 t = t := ite_eq_left ⟨rfl, hte⟩
        rw [e1, winShare_of_lt ht0 (by linarith), hin t ht0, one_mul]
        exact max_le le_rfl (sub_nonneg.2 hte)
      · have e1 : loneEntry e 0 t = -1 := ite_eq_right fun h => hte h.2
        rw [e1, winShare_of_neg (by norm_num), hout, zero_mul, sub_zero]
        exact max_le (by linarith) le_rfl
    · have e1 : loneEntry e 1 t = -1 := ite_eq_right fun h => absurd h.1 (by decide)
      have hr : ∀ b, Function.update (fun j => loneEntry e j t) 1 b (Fin.rev 1) =
          loneEntry e 0 t := fun b => by
        rw [Function.update_of_ne (by decide)]; rfl
      rw [hr, hr, e1, winShare_of_neg (by norm_num : (-1 : ℝ) < 0), hout, zero_mul, sub_zero]
      rcases lt_or_ge b 0 with hb | hb
      · rw [winShare_of_neg hb, zero_mul]; exact sub_nonpos.2 (hcost b)
      · obtain ⟨w0, w1⟩ := winShare_mem b (loneEntry e 0 t)
        rw [hin b hb]
        by_cases hte : e ≤ t
        · have e2 : loneEntry e 0 t = t := ite_eq_left ⟨rfl, hte⟩
          rw [e2, max_eq_right ht0, sub_self, mul_zero]
          linarith
        · have h1 : t - max 0 (loneEntry e 0 t) ≤ e := by
            linarith [le_max_left 0 (loneEntry e 0 t)]
          nlinarith
  · rw [← hind]
    have hm : Measurable fun v => (Set.Ici e).indicator (fun _ => e) v :=
      measurable_const.indicator measurableSet_Ici
    rw [← integral_map (φ := fun (v : ℝ) (_ : Fin 2) => v)
      (f := fun y : Fin 2 → ℝ => (Set.Ici e).indicator (fun _ => e) (y 0))
      measurable_diagonal.aemeasurable (hm.comp (measurable_pi_apply 0)).aestronglyMeasurable]
    refine integral_congr_ae ((ae_sameValue h0).mono fun y hy => ?_)
    simp only [Format.revenueAt, withEntryFee_payment, secondPrice_two_payment, Fin.sum_univ_two,
      sub_zero, playAt]
    rw [hy.2]
    change winShare (loneEntry e 0 (y 0)) (loneEntry e 1 (y 0)) *
        max 0 (loneEntry e 1 (y 0)) + entryCost e (loneEntry e 0 (y 0)) +
      (winShare (loneEntry e 1 (y 0)) (loneEntry e 0 (y 0)) *
        max 0 (loneEntry e 0 (y 0)) + entryCost e (loneEntry e 1 (y 0))) = _
    have e1 : loneEntry e 1 (y 0) = -1 := ite_eq_right fun h => absurd h.1 (by decide)
    rw [e1, hout, winShare_of_neg (by norm_num : (-1 : ℝ) < 0),
      max_eq_left (by norm_num : (-1 : ℝ) ≤ 0)]
    by_cases hte : e ≤ y 0
    · have e2 : loneEntry e 0 (y 0) = y 0 := ite_eq_left ⟨rfl, hte⟩
      rw [e2, hin _ hy.1, Set.indicator_of_mem (show y 0 ∈ Set.Ici e from hte)]
      ring
    · have e2 : loneEntry e 0 (y 0) = -1 := ite_eq_right fun h => hte h.2
      rw [e2, hout, Set.indicator_of_notMem (show y 0 ∉ Set.Ici e from hte)]
      ring
  · rw [← hind, ← sub_pos, ← integral_sub hi ((integrable_const e).indicator measurableSet_Ici)]
    refine integral_pos_of_ae_pos (hi.sub ((integrable_const e).indicator measurableSet_Ici)) ?_
    filter_upwards [h0, compl_mem_ae_iff.2 (measure_singleton (μ := μ) 0),
      compl_mem_ae_iff.2 (measure_singleton (μ := μ) e)] with v hv hv0 hve
    have h1 : 0 < v := lt_of_le_of_ne hv fun h => hv0 h.symm
    by_cases h : e ≤ v
    · rw [Set.indicator_of_mem (show v ∈ Set.Ici e from h)]
      exact sub_pos.2 (lt_of_le_of_ne h fun h => hve h.symm)
    · rw [Set.indicator_of_notMem (show v ∉ Set.Ici e from h), sub_zero]
      exact h1

/-! ### Example 8.5 with an entry fee -/

/-- The second-price auction of Example 8.5 with the entry fee `e`. -/
noncomputable def exclusionFeeAuction (e : ℝ) :
    IncompleteGame (fun _ : Fin 2 => ℝ) (fun _ : Fin 2 => ℝ) :=
  pairAuction ((secondPrice (Fin 2) 0).withEntryFee e) exclusionPair fun p => p.1

/-- **Who enters**: if the rival bids his value whenever he enters, then a bidder with a value
`x ≥ 9 e` in Example 8.5 gains by entering, whoever else enters. -/
theorem small_fee_entry {e x : ℝ} (he : 0 < e) (hx : 9 * e ≤ x) (hx1 : x < 1)
    {β : Fin 2 → ℝ → ℝ} (hm : ∀ i, Measurable (β i)) (hβ : ∀ i s, β i s = s ∨ β i s < 0)
    (i : Fin 2) : 0 < (exclusionFeeAuction e).interim β i x x := by
  have hx0 : 0 < x := by linarith
  have ht : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨hx0, hx1.le⟩
  have h1x : 0 < 1 - x := by linarith
  have hmarg := example_8_5_marginal ht
  have hne : i.rev ≠ i := (by decide : ∀ i : Fin 2, i.rev ≠ i) i
  have e1 : (exclusionFeeAuction e).interim β i x x =
      ∫ s, (grossProfit x x (β i.rev s) - e) * (exclusionDens (x, s) / (2 * (1 - x))) := by
    rw [← hmarg]
    refine (pairAuction_post _ exclusionPair _ i (by rw [hmarg]; linarith) _).trans
      (integral_congr_ae (.of_forall fun s => ?_))
    simp only
    congr 1
    change ((secondPrice (Fin 2) 0).withEntryFee e).payoff _ i _ = _
    rw [withEntryFee_payoff]
    simp only [Function.update_self, Function.update_of_ne hne, playAt, sub_zero, grossProfit,
      entryCost, not_lt.2 hx0.le, ↓reduceIte]
  have hd := integrable_exclusion_slice x
  have hI : ∀ g : ℝ → ℝ, Measurable g → (∀ s, |g s| ≤ 2 * x) →
      Integrable fun s => g s * exclusionDens (x, s) := fun g hg hb =>
    hd.bdd_mul hg.aestronglyMeasurable (.of_forall hb)
  have hgb : ∀ c, |grossProfit x x c| ≤ 2 * x := fun c => by
    refine (abs_grossProfit_le x x c).trans ?_
    rw [abs_of_pos hx0]; linarith
  have i1 := hI (fun s => grossProfit x x (β i.rev s))
    ((measurable_grossProfit x x).comp (hm _)) fun s => hgb _
  have i2 := hI (fun s => grossProfit x x s) (measurable_grossProfit x x) hgb
  have e2 : ∫ s, grossProfit x x s * exclusionDens (x, s) = 2 / 9 * x * (1 - x ^ 3) := by
    rw [integral_exclusion_slice x fun s => grossProfit x x s,
      integral_two_quartics hx0.le hx1.le 0 (x * lowFactor x) (-lowFactor x) 0 0 0 0 0 0 0
        (fun s h0 hs => ?_) fun s hs _ => ?_]
    · unfold lowFactor; field_simp; ring
    · rw [exclusionDens_low ht h0 hs, grossProfit, winShare_of_lt hx0.le hs, max_eq_right h0.le]
      ring
    · rw [grossProfit, winShare_of_gt hs]; ring
  have h3 : ∫ s, grossProfit x x s * exclusionDens (x, s) ≤
      ∫ s, grossProfit x x (β i.rev s) * exclusionDens (x, s) := by
    refine integral_mono i2 i1 fun s => ?_
    by_cases hs : s ∈ Set.Ioc (0 : ℝ) 1
    · refine mul_le_mul_of_nonneg_right ?_ (exclusionDens_nonneg _)
      rcases hβ i.rev s with h | h
      · rw [h]
      · refine (grossProfit_bounds hx0.le x s).2.trans (le_of_eq ?_)
        rw [grossProfit, winShare_of_lt hx0.le (by linarith), max_eq_left h.le]; ring
    · simp only [exclusionDens_eq_zero (Or.inr hs), mul_zero, le_refl]
  have e3 : ∫ s, (grossProfit x x (β i.rev s) - e) * (exclusionDens (x, s) / (2 * (1 - x))) =
      ((∫ s, grossProfit x x (β i.rev s) * exclusionDens (x, s)) - e * (2 * (1 - x))) /
        (2 * (1 - x)) := by
    rw [← hmarg, ← integral_const_mul, ← integral_sub i1 (hd.const_mul e), ← integral_div]
    refine integral_congr_ae (.of_forall fun s => ?_)
    ring
  rw [e1, e3]
  refine div_pos ?_ (by linarith)
  rw [e2] at h3
  have h4 : e * (2 * (1 - x)) < 2 / 9 * x * (1 - x ^ 3) := by
    have h5 : e * (2 * (1 - x)) ≤ x / 9 * (2 * (1 - x)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h6 : 2 / 9 * x * (1 - x ^ 3) = x / 9 * (2 * (1 - x)) * (1 + x + x ^ 2) := by ring
    have h7 : 0 < x / 9 * (2 * (1 - x)) := by positivity
    rw [h6]
    nlinarith
  linarith

/-- The probability that a value is below `t` is at most `2 t`. -/
theorem exclusion_low_probability {t : ℝ} (ht : 0 ≤ t) :
    ∫ p : ℝ × ℝ, (if p.1 < t then 1 else 0) * exclusionDens p ≤ 2 * t ∧
      ∫ p : ℝ × ℝ, (if p.2 < t then 1 else 0) * exclusionDens p ≤ 2 * t := by
  have hm : Measurable fun p : ℝ × ℝ => if p.1 < t then (1 : ℝ) else 0 :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_const) measurable_const
      measurable_const
  have hi : Integrable fun p : ℝ × ℝ => (if p.1 < t then (1 : ℝ) else 0) * exclusionDens p :=
    integrable_exclusionDens.bdd_mul (c := 1) hm.aestronglyMeasurable (.of_forall fun p => by
      split_ifs <;> norm_num)
  have h1 : ∫ p : ℝ × ℝ, (if p.1 < t then 1 else 0) * exclusionDens p ≤ 2 * t := by
    rw [Measure.volume_eq_prod] at hi ⊢
    rw [integral_prod _ hi]
    have e0 : ∀ x : ℝ, ∫ y, (if x < t then (1 : ℝ) else 0) * exclusionDens (x, y) =
        (if x < t then (1 : ℝ) else 0) *
          (Set.Ioc (0 : ℝ) 1).indicator (fun t => 2 * (1 - t)) x := fun x => by
      rw [integral_const_mul, exclusion_marginal_eq]
    refine (integral_congr_ae (.of_forall e0)).trans_le ?_
    have e : ∀ x : ℝ, (if x < t then (1 : ℝ) else 0) *
        (Set.Ioc (0 : ℝ) 1).indicator (fun t => 2 * (1 - t)) x ≤
          (Set.Ioc 0 t).indicator (fun _ => 2) x := fun x => by
      by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hx]
        split_ifs with h
        · rw [Set.indicator_of_mem (show x ∈ Set.Ioc 0 t from ⟨hx.1, h.le⟩)]; linarith [hx.1]
        · rw [zero_mul]; exact Set.indicator_nonneg (fun _ _ => zero_le_two) _
      · rw [Set.indicator_of_notMem hx, mul_zero]
        exact Set.indicator_nonneg (fun _ _ => zero_le_two) _
    refine (integral_mono_of_nonneg (.of_forall fun x => ?_)
      ((integrable_indicator_iff measurableSet_Ioc).2
        (integrableOn_const (μ := volume) measure_Ioc_lt_top.ne))
      (.of_forall e)).trans (le_of_eq ?_)
    · refine mul_nonneg (by split_ifs <;> norm_num) (Set.indicator_nonneg (fun x hx => ?_) _)
      linarith [hx.2]
    · rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul]
      simp [ht, mul_comm]
  refine ⟨h1, le_trans (le_of_eq ?_) h1⟩
  rw [Measure.volume_eq_prod, ← integral_prod_swap]
  refine integral_congr_ae (.of_forall fun p => ?_)
  change _ * exclusionDens (p.2, p.1) = _ * exclusionDens (p.1, p.2)
  rw [exclusionPair.symm p.2 p.1]
  rfl

/-- Two nonnegative bids give the smaller one as revenue. -/
theorem secondPrice_revenue_pair {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    winShare a b * max 0 b + winShare b a * max 0 a = min a b := by
  rw [max_eq_right ha, max_eq_right hb]
  rcases lt_trichotomy a b with h | h | h
  · rw [winShare_of_gt h, winShare_of_lt hb h, min_eq_left h.le]; ring
  · rw [h, winShare_self hb, min_self]; ring
  · rw [winShare_of_lt ha h, winShare_of_gt h, min_eq_right h.le]; ring

/-- **A small entry fee raises the revenue in Example 8.5**, in contrast to the text (Krishna,
p. 124: "a similar conclusion holds"). Let `0 < e < 1/198`. Suppose that the bidders bid their
values when they enter, and that those with values of at least `9 e` enter, which they do in every
equilibrium by `small_fee_entry`. Whoever else enters, the expected revenue exceeds the revenue
`4/15` without an entry fee, which is the highest revenue for any reserve price (`example_8_5`). -/
theorem claim_8_4_small_fee {e : ℝ} (he : 0 < e) (he1 : e < 1 / 198) {β : Fin 2 → ℝ → ℝ}
    (hm : ∀ i, Measurable (β i)) (hβ : ∀ i s, β i s = s ∨ β i s < 0)
    (hin : ∀ i, ∀ s ∈ Set.Ico (9 * e) 1, β i s = s) :
    4 / 15 < ∫ y, ((secondPrice (Fin 2) 0).withEntryFee e).revenueAt (playAt β y)
      ∂(exclusionFeeAuction e).prior := by
  -- the revenue as a function of the values
  set R : ℝ × ℝ → ℝ := fun p => winShare (β 0 p.1) (β 1 p.2) * max 0 (β 1 p.2) +
    entryCost e (β 0 p.1) + (winShare (β 1 p.2) (β 0 p.1) * max 0 (β 0 p.1) +
      entryCost e (β 1 p.2)) with hR
  set R₀ : ℝ × ℝ → ℝ := fun p => winShare p.1 p.2 * max 0 p.2 + winShare p.2 p.1 * max 0 p.1
    with hR₀
  have e1 : ∫ y, ((secondPrice (Fin 2) 0).withEntryFee e).revenueAt (playAt β y)
      ∂(exclusionFeeAuction e).prior = ∫ p, R p * exclusionDens p := by
    rw [← pairAuction_prior ((secondPrice (Fin 2) 0).withEntryFee e) exclusionPair
      (fun p => p.1) R]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [Format.revenueAt, withEntryFee_payment, secondPrice_two_payment,
      Fin.sum_univ_two, sub_zero, playAt]
    rfl
  have e2 : ∫ p, R₀ p * exclusionDens p = 4 / 15 := by
    rw [← example_8_5.2.1, ← pairAuction_prior (secondPrice (Fin 2) 0) exclusionPair
      (fun p => p.1) R₀]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [Format.revenueAt, secondPrice_two_payment, Fin.sum_univ_two, sub_zero]
    rfl
  have i0 : Integrable fun p => R₀ p * exclusionDens p := by
    by_contra hc
    rw [integral_undef hc] at e2
    norm_num at e2
  have hwm : Measurable fun q : ℝ × ℝ => winShare q.1 q.2 := by
    unfold winShare
    refine Measurable.ite (measurableSet_lt measurable_fst measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const
        (Measurable.ite (measurableSet_eq_fun measurable_snd measurable_fst) measurable_const
          measurable_const))
  have b0 : Measurable fun p : ℝ × ℝ => β 0 p.1 := (hm 0).comp measurable_fst
  have b1 : Measurable fun p : ℝ × ℝ => β 1 p.2 := (hm 1).comp measurable_snd
  have hRm : Measurable R :=
    (((hwm.comp (b0.prodMk b1)).mul (measurable_const.max b1)).add
      ((measurable_entryCost e).comp b0)).add
      (((hwm.comp (b1.prodMk b0)).mul (measurable_const.max b0)).add
        ((measurable_entryCost e).comp b1))
  have hcost : ∀ b, 0 ≤ entryCost e b ∧ entryCost e b ≤ e := fun b => by
    unfold entryCost; split_ifs <;> constructor <;> linarith
  have hR0 : ∀ p, 0 ≤ R p := fun p => by
    have h1 := (hcost (β 0 p.1)).1
    have h2 := (hcost (β 1 p.2)).1
    have h3 := mul_nonneg (winShare_mem (β 0 p.1) (β 1 p.2)).1 (le_max_left 0 (β 1 p.2))
    have h4 := mul_nonneg (winShare_mem (β 1 p.2) (β 0 p.1)).1 (le_max_left 0 (β 0 p.1))
    simp only [hR]
    linarith
  have hmax : ∀ i, ∀ s ∈ Set.Ioc (0 : ℝ) 1, max 0 (β i s) ≤ 1 := fun i s hs => by
    rcases hβ i s with h | h
    · rw [h]; exact max_le zero_le_one hs.2
    · rw [max_eq_left h.le]; exact zero_le_one
  have i1 : Integrable fun p => R p * exclusionDens p := by
    refine (integrable_exclusionDens.const_mul (2 + 2 * e)).mono'
      (hRm.mul measurable_exclusionDens).aestronglyMeasurable (.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hR0 p) (exclusionDens_nonneg p))]
    by_cases hp : p.1 ∈ Set.Ioc (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioc (0 : ℝ) 1
    · refine mul_le_mul_of_nonneg_right ?_ (exclusionDens_nonneg p)
      have h1 := (hcost (β 0 p.1)).2
      have h2 := (hcost (β 1 p.2)).2
      have h3 := mul_le_mul (winShare_mem (β 0 p.1) (β 1 p.2)).2 (hmax 1 p.2 hp.2)
        (le_max_left _ _) zero_le_one
      have h4 := mul_le_mul (winShare_mem (β 1 p.2) (β 0 p.1)).2 (hmax 0 p.1 hp.1)
        (le_max_left _ _) zero_le_one
      simp only [hR]
      linarith
    · have h0 : exclusionDens p = 0 := exclusionDens_eq_zero (a := p.1) (b := p.2)
        (not_and_or.1 hp)
      rw [h0, mul_zero, mul_zero]
  -- the comparison for given values
  have hlow : ∀ q : ℝ × ℝ → Prop, ∀ hq : DecidablePred q, MeasurableSet {p | q p} →
      Integrable fun p : ℝ × ℝ => (if q p then (1 : ℝ) else 0) * exclusionDens p :=
    fun q hq hqm => integrable_exclusionDens.bdd_mul (c := 1)
      (Measurable.ite hqm measurable_const measurable_const).aestronglyMeasurable
      (.of_forall fun p => by split_ifs <;> norm_num)
  have j1 := hlow (fun p => p.1 < 9 * e) inferInstance
    (measurableSet_lt measurable_fst measurable_const)
  have j2 := hlow (fun p => p.2 < 9 * e) inferInstance
    (measurableSet_lt measurable_snd measurable_const)
  have hpt : ∀ p : ℝ × ℝ, R₀ p * exclusionDens p + 2 * e * exclusionDens p -
      (11 * e * ((if p.1 < 9 * e then 1 else 0) * exclusionDens p) +
        11 * e * ((if p.2 < 9 * e then 1 else 0) * exclusionDens p)) ≤ R p * exclusionDens p := by
    intro p
    have hd := exclusionDens_nonneg p
    by_cases hp : p.1 ∈ Set.Ioc (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioc (0 : ℝ) 1
    · have hmin : R₀ p = min p.1 p.2 := secondPrice_revenue_pair hp.1.1.le hp.2.1.le
      by_cases h1 : p.1 < 9 * e
      · have h3 : R₀ p + 2 * e - (11 * e + 11 * e * (if p.2 < 9 * e then 1 else 0)) ≤ R p := by
          have h4 := min_le_left p.1 p.2
          have h5 := hR0 p
          have h6 : 0 ≤ 11 * e * (if p.2 < 9 * e then (1 : ℝ) else 0) := by
            split_ifs <;> norm_num [he.le]
          rw [hmin]; linarith
        have := mul_le_mul_of_nonneg_right h3 hd
        simp only [h1, ↓reduceIte]
        linarith
      · by_cases h2 : p.2 < 9 * e
        · have h3 : R₀ p + 2 * e - 11 * e ≤ R p := by
            have h4 := min_le_right p.1 p.2
            have h5 := hR0 p
            rw [hmin]; linarith
          have := mul_le_mul_of_nonneg_right h3 hd
          simp only [h1, h2, ↓reduceIte]
          linarith
        · by_cases hone : p.1 = 1 ∨ p.2 = 1
          · have h0 : exclusionDens p = 0 := by
              have h3 : max p.1 p.2 = 1 := by
                rcases hone with h | h
                · rw [h]; exact max_eq_left hp.2.2
                · rw [h]; exact max_eq_right hp.1.2
              rw [exclusionDens, Set.indicator_of_mem (show p ∈ halfOpenSquare from hp), h3]
              norm_num
            simp only [h0, mul_zero, add_zero, sub_zero, le_refl]
          · push Not at hone
            have h3 := hin 0 p.1 ⟨not_lt.1 h1, lt_of_le_of_ne hp.1.2 hone.1⟩
            have h4 := hin 1 p.2 ⟨not_lt.1 h2, lt_of_le_of_ne hp.2.2 hone.2⟩
            have h5 : R p = R₀ p + 2 * e := by
              simp only [hR, hR₀, h3, h4, entryCost, not_lt.2 hp.1.1.le, not_lt.2 hp.2.1.le,
                ↓reduceIte]
              ring
            simp only [h1, h2, ↓reduceIte, h5]
            linarith
    · have h0 : exclusionDens p = 0 := exclusionDens_eq_zero (a := p.1) (b := p.2)
        (not_and_or.1 hp)
      simp only [h0, mul_zero, add_zero, sub_zero, le_refl]
  have hle := integral_mono ((i0.add (integrable_exclusionDens.const_mul (2 * e))).sub
    ((j1.const_mul (11 * e)).add (j2.const_mul (11 * e)))) i1 hpt
  have h1 : ∫ p, exclusionDens p = 1 := exclusionPair.one
  obtain ⟨l1, l2⟩ := exclusion_low_probability (t := 9 * e) (by linarith)
  have hsplit : ∫ p : ℝ × ℝ, (R₀ p * exclusionDens p + 2 * e * exclusionDens p -
      (11 * e * ((if p.1 < 9 * e then 1 else 0) * exclusionDens p) +
        11 * e * ((if p.2 < 9 * e then 1 else 0) * exclusionDens p))) =
      4 / 15 + 2 * e - (11 * e * (∫ p : ℝ × ℝ, (if p.1 < 9 * e then 1 else 0) * exclusionDens p) +
        11 * e * ∫ p : ℝ × ℝ, (if p.2 < 9 * e then 1 else 0) * exclusionDens p) := by
    have k1 : Integrable fun p => R₀ p * exclusionDens p + 2 * e * exclusionDens p :=
      i0.add (integrable_exclusionDens.const_mul (2 * e))
    have k2 : Integrable fun p : ℝ × ℝ => 11 * e * ((if p.1 < 9 * e then 1 else 0) *
        exclusionDens p) + 11 * e * ((if p.2 < 9 * e then 1 else 0) * exclusionDens p) :=
      (j1.const_mul (11 * e)).add (j2.const_mul (11 * e))
    rw [integral_sub k1 k2,
      integral_add i0 (integrable_exclusionDens.const_mul (2 * e)),
      integral_add (j1.const_mul (11 * e)) (j2.const_mul (11 * e)), integral_const_mul,
      integral_const_mul, integral_const_mul, e2, h1, mul_one]
  rw [e1]
  refine lt_of_lt_of_le ?_ hle
  refine lt_of_lt_of_eq ?_ hsplit.symm
  have m1 := mul_le_mul_of_nonneg_left l1 (by linarith : 0 ≤ 11 * e)
  have m2 := mul_le_mul_of_nonneg_left l2 (by linarith : 0 ≤ 11 * e)
  nlinarith

end Krishna.Asymmetries

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Problem 8.1: the first-price auction with a reserve price and affiliated private values

Krishna, *Auction Theory*, p. 125. The model is that of §6.4 with private values, `u(x) = x₁`.

* `reserveStrategy`: the strategy `β(x, r) = x - ∫_r^x L(y | x) dy` of (8.4) for `x ≥ r`. A bidder
  with `x < r` stays out; this is represented by the bid `x` below the reserve price.
* `equation_8_4`: the formula (8.4), and `β(x, r) = E[max(r, Y)]` for `Y` with the distribution
  function `L(· | x)`.
* `problem_8_1`: the strategy is a symmetric equilibrium.

The proof uses the auction without a reserve price in which the object is worth `max(r, x) - r` to a
bidder with signal `x`: the bids above `r` in the auction with the reserve price `r` are the bids of
that auction plus `r`.
-/

namespace Krishna.Asymmetries

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues
open Krishna.InterdependentValues Krishna.InterdependentValues.SymmetricModel

variable {k : ℕ}

/-- The value above the reserve price. -/
noncomputable def excessValue (r x : ℝ) : ℝ := max r x - r

theorem excessValue_of_ge {r x : ℝ} (h : r ≤ x) : excessValue r x = x - r := by
  rw [excessValue, max_eq_right h]

theorem excessValue_of_le {r x : ℝ} (h : x ≤ r) : excessValue r x = 0 := by
  rw [excessValue, max_eq_left h, sub_self]

theorem excessValue_bounds {r x : ℝ} (hr : 0 ≤ r) : 0 ≤ excessValue r x ∧
    excessValue r x ≤ |x| := by
  rcases le_total r x with h | h
  · rw [excessValue_of_ge h]
    exact ⟨by linarith, by linarith [le_abs_self x]⟩
  · rw [excessValue_of_le h]
    exact ⟨le_rfl, abs_nonneg x⟩

theorem excessValue_mono (r : ℝ) : Monotone (excessValue r) := fun _ _ h =>
  sub_le_sub_right (max_le_max_left r h) r

theorem measurable_excessValue (r : ℝ) (k : ℕ) :
    Measurable fun x : Fin (k + 2) → ℝ => excessValue r (x 0) := by
  have h : Measurable (excessValue r) := (measurable_const.max measurable_id).sub_const r
  have h0 : Measurable fun x : Fin (k + 2) → ℝ => x 0 := measurable_pi_apply 0
  exact h.comp h0

/-- The symmetric model with private values in which the object is worth `max(r, x) - r` to a bidder
with signal `x`. The signals are those of `M`. -/
noncomputable def excessModel (M : SymmetricModel k) (hu : ∀ x ∈ cube (k + 2) M.ω, M.u x = x 0)
    {r : ℝ} (hr : 0 ≤ r) : SymmetricModel k where
  ω := M.ω
  f := M.f
  u x := excessValue r (x 0)
  ω_pos := M.ω_pos
  f_meas := M.f_meas
  f_nonneg := M.f_nonneg
  f_one := M.f_one
  f_symm := M.f_symm
  f_aff := M.f_aff
  f_zero := M.f_zero
  u_meas := measurable_excessValue r k
  u_symm σ x y := by simp only [Fin.cons_zero]
  u_mono x _ y _ hxy := excessValue_mono r (hxy 0)
  u_zero := excessValue_of_le hr
  u_int := by
    refine M.u_int.mono ((measurable_excessValue r k).mul M.f_meas).aestronglyMeasurable
      (.of_forall fun x => ?_)
    by_cases hx : x ∈ cube (k + 2) M.ω
    · obtain ⟨h0, h1⟩ := excessValue_bounds (x := x 0) hr
      rw [norm_mul, norm_mul, hu x hx, Real.norm_of_nonneg h0]
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    · rw [M.f_zero x hx, mul_zero, mul_zero]
  u_int_slice t ht := by
    have hm : Measurable fun w : Fin (k + 1) → ℝ => (Fin.cons t w : Fin (k + 2) → ℝ) :=
      (measurable_fin_cons (k + 1)).comp measurable_prodMk_left
    have hg := ((measurable_excessValue r k).mul M.f_meas).comp hm
    refine (M.u_int_slice t ht).mono hg.aestronglyMeasurable (.of_forall fun w => ?_)
    by_cases hx : (Fin.cons t w : Fin (k + 2) → ℝ) ∈ cube (k + 2) M.ω
    · obtain ⟨h0, h1⟩ := excessValue_bounds (x := (Fin.cons t w : Fin (k + 2) → ℝ) 0) hr
      rw [norm_mul, norm_mul, hu _ hx, Real.norm_of_nonneg h0]
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    · rw [M.f_zero _ hx, mul_zero, mul_zero]

variable {M : SymmetricModel k} {r : ℝ}

theorem excessModel_reduced (hu : ∀ x ∈ cube (k + 2) M.ω, M.u x = x 0) (hr : 0 ≤ r) :
    (excessModel M hu hr).IsReducedValue fun x _ => excessValue r x := by
  refine ⟨fun t s h => ?_, fun _ _ _ _ _ _ _ _ h _ => excessValue_mono r h,
    excessValue_of_le hr⟩
  have hp : 0 < (excessModel M hu hr).pairMass t s := h
  have : (excessModel M hu hr).condVal (excessModel M hu hr).u t s =
      (excessModel M hu hr).condVal (fun _ => excessValue r t) t s :=
    condVal_congr fun z _ _ => by
      change excessValue r ((Fin.cons t _ : Fin (k + 2) → ℝ) 0) = _
      rw [Fin.cons_zero]
  rw [this, condVal, integral_const_mul]
  exact (mul_div_cancel_right₀ _ hp.ne').symm

theorem excessModel_regular (hu : ∀ x ∈ cube (k + 2) M.ω, M.u x = x 0) (hr : 0 ≤ r)
    (hR : M.FirstPriceRegular) : (excessModel M hu hr).FirstPriceRegular where
  types := hR.types
  cdf_pos := hR.cdf_pos
  finite := hR.finite
  hazard_int := hR.hazard_int

/-- The bid of (8.4) without the reserve price: the mean of `max(r, y) - r` under `L(· | x)`. -/
noncomputable def excessBid (M : SymmetricModel k) (r x : ℝ) : ℝ :=
  M.firstPriceBid (fun x _ => excessValue r x) x

/-- **The strategy in Problem 8.1** (Krishna, equation (8.4), p. 125). For `x ≥ r` it is
`β(x, r) = E[max(r, Y)]`, where `Y` has the distribution function `L(· | x)`; `equation_8_4` has the
formula of the text. A bidder with `x < r` does not participate: his bid `x` is below the reserve
price. -/
noncomputable def reserveStrategy (M : SymmetricModel k) (r x : ℝ) : ℝ :=
  if x < r then x else r + excessBid M r x

theorem reserveStrategy_of_lt {x : ℝ} (h : x < r) : reserveStrategy M r x = x := by
  simp only [reserveStrategy, h, ↓reduceIte]

theorem reserveStrategy_of_ge {x : ℝ} (h : r ≤ x) :
    reserveStrategy M r x = r + excessBid M r x := by
  simp only [reserveStrategy, not_lt.2 h, ↓reduceIte]

/-- **Equation (8.4)** (Krishna, p. 125): `β(x, r) = x - ∫_r^x L(y | x) dy` for `x ≥ r`. -/
theorem equation_8_4 (hR : M.FirstPriceRegular) (hr : 0 < r) {x : ℝ} (hrx : r ≤ x)
    (hx : x ∈ M.bidDomain) :
    reserveStrategy M r x = x - ∫ y in r..x, M.lossCdf y x ∧
      reserveStrategy M r x = ∫ y, max r y ∂(M.lossLaw x) := by
  have hx0 := hr.trans_le hrx
  obtain ⟨hP, hs, hc⟩ := hR.isRate.rateLaw_cdf hx0 hx
  have hP' : IsProbabilityMeasure (M.lossLaw x) := hP
  have h1 : excessBid M r x = ∫ y, excessValue r y ∂(M.lossLaw x) := firstPriceBid_eq hx
  have hm : Measurable (excessValue r) := (measurable_const.max measurable_id).sub_const r
  have hmem : ∀ᵐ y ∂(M.lossLaw x), excessValue r y ∈ Set.Icc 0 (x - r) :=
    hs.mono fun y hy => ⟨(excessValue_bounds hr.le).1, by
      rw [← excessValue_of_ge hrx]; exact excessValue_mono r hy.2⟩
  have hint : Integrable (excessValue r) (M.lossLaw x) :=
    (integrable_const (x - r)).mono' hm.aestronglyMeasurable
      (hmem.mono fun y hy => by rw [Real.norm_of_nonneg hy.1]; exact hy.2)
  have h2 : ∫ y, excessValue r y ∂(M.lossLaw x) =
      ∫ p in (0 : ℝ)..x - r, (1 - M.lossCdf (p + r) x) := by
    refine integral_of_cdf hm (sub_nonneg.2 hrx) hmem fun p hp => ?_
    refine Eq.trans ?_ (hc (p + r))
    congr 1
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_Iic, excessValue, tsub_le_iff_right, sup_le_iff,
      and_iff_right_iff_imp]
    exact fun _ => by linarith [hp.1]
  have hi : IntervalIntegrable (fun y => M.lossCdf y x) volume r x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hrx]
    have hmo : Monotone fun y => M.lossCdf y x := fun a b hab => by
      change rateCdf _ _ _ ≤ rateCdf _ _ _
      rw [← hc, ← hc]
      exact measureReal_mono (Set.Iic_subset_Iic.2 hab)
    refine (integrable_const (1 : ℝ)).mono' hmo.measurable.aestronglyMeasurable
      (.of_forall fun y => ?_)
    change ‖rateCdf _ _ _‖ ≤ 1
    rw [← hc, Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  constructor
  · rw [reserveStrategy_of_ge hrx, h1, h2,
      intervalIntegral.integral_comp_add_right (fun y => 1 - M.lossCdf y x) r, zero_add,
      sub_add_cancel, intervalIntegral.integral_sub intervalIntegrable_const hi]
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  · rw [reserveStrategy_of_ge hrx, h1]
    simp only [excessValue] at hint ⊢
    have h3 : Integrable (fun y => max r y) (M.lossLaw x) :=
      (hint.add (integrable_const r)).congr (.of_forall fun y => by
        change max r y - r + r = max r y
        ring)
    rw [integral_sub h3 (integrable_const r)]
    simp

theorem excessBid_bounds (hu : ∀ x ∈ cube (k + 2) M.ω, M.u x = x 0) (hr : 0 ≤ r)
    (hR : M.FirstPriceRegular) {x : ℝ} (hx : x ∈ closedSupport M.ω) :
    0 ≤ excessBid M r x ∧ excessBid M r x ≤ excessValue r x :=
  (firstPriceBid_properties (excessModel_reduced hu hr) (excessModel_regular hu hr hR)).2.1 x hx

theorem excessBid_monotone (hu : ∀ x ∈ cube (k + 2) M.ω, M.u x = x 0) (hr : 0 ≤ r)
    (hR : M.FirstPriceRegular) : MonotoneOn (excessBid M r) (closedSupport M.ω) :=
  (firstPriceBid_properties (excessModel_reduced hu hr) (excessModel_regular hu hr hR)).2.2.1

theorem excessBid_strict (hR : M.FirstPriceRegular) (hr : 0 < r) :
    StrictMonoOn (excessBid M r) {x | x ∈ closedSupport M.ω ∧ r ≤ x} := by
  have hrate := hR.isRate
  have hW : MonotoneOn (excessValue r) M.bidDomain := (excessValue_mono r).monotoneOn _
  have hW0 : ∀ y ∈ M.bidDomain, 0 ≤ excessValue r y := fun y _ => (excessValue_bounds hr.le).1
  have heq : ∀ x ∈ M.bidDomain, excessBid M r x = rateBid M.hazard (excessValue r) x :=
    fun x hx => firstPriceBid_eq_rateBid hx
  have hlt : ∀ x ∈ M.bidDomain, r < x → rateBid M.hazard (excessValue r) x < x - r :=
    fun x hx hrx => by
      have h := hrate.rateBid_le_mix hW hW0 hr hrx.le hx
      rw [excessValue_of_le le_rfl, excessValue_of_ge hrx.le, zero_mul, zero_add] at h
      have h1 := mul_pos (sub_pos.2 hrx) (rateKernel_pos M.hazard r x)
      linarith
  rintro x ⟨hx, hrx⟩ y ⟨hy, -⟩ hxy
  have hry := hrx.trans_lt hxy
  by_cases hyd : y ∈ M.bidDomain
  · have hxd := mem_bidDomain_of_le hR hx.1 hxy.le hyd
    have hx0 := hr.trans_le hrx
    obtain ⟨h1, h2⟩ := hrate.rateBid_sub hW hW0 hx0 hxy hyd
    rw [heq x hxd, heq y hyd, ← sub_pos, ← h2]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on h1 (fun t ht => ?_) hxy
    have htd := mem_bidDomain_of_le hR (hx0.trans ht.1).le ht.2.le hyd
    have hrt := hrx.trans_lt ht.1
    refine mul_pos (hR.hazard_pos (mem_open_of_lt (hx0.trans ht.1) ht.2 hy)) ?_
    rw [excessValue_of_ge hrt.le]
    exact sub_pos.2 (hlt t htd hrt)
  · have e : excessBid M r y = y - r := by
      rw [← excessValue_of_ge hry.le]
      exact firstPriceBid_of_notMem hyd
    have hle : excessBid M r x ≤ x - r := by
      by_cases hxd : x ∈ M.bidDomain
      · rw [heq x hxd, ← excessValue_of_ge hrx]
        exact hrate.rateBid_le hW hW0 hxd
      · rw [← excessValue_of_ge hrx]
        exact (firstPriceBid_of_notMem hxd).le
    rw [e]
    linarith

/-- **The strategy is increasing.** -/
theorem reserveStrategy_strictMonoOn (hu : ∀ x ∈ cube (k + 2) M.ω, M.u x = x 0) (hr : 0 < r)
    (hR : M.FirstPriceRegular) : StrictMonoOn (reserveStrategy M r) (closedSupport M.ω) := by
  intro x hx y hy hxy
  rcases lt_or_ge x r with h | h
  · rw [reserveStrategy_of_lt h]
    rcases lt_or_ge y r with h' | h'
    · rwa [reserveStrategy_of_lt h']
    · rw [reserveStrategy_of_ge h']
      linarith [(excessBid_bounds hu hr.le hR hy).1]
  · rw [reserveStrategy_of_ge h, reserveStrategy_of_ge (h.trans hxy.le)]
    exact add_lt_add_right (excessBid_strict hR hr ⟨hx, h⟩ ⟨hy, h.trans hxy.le⟩ hxy) r

/-- In the auction without a reserve price no bid gives more than the best imitation of another
type, also if the strategy of the others is constant for low signals. -/
theorem deviation_le_mimic {v : ℝ → ℝ → ℝ} (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular)
    {x : ℝ} (hx : x ∈ M.types) (b : ℝ) :
    ∫ s in M.below (M.firstPriceBid v) b, (v x s - b) ∂(M.highestLaw x) ≤
      M.mimicProfit v x x := by
  have hprop := firstPriceBid_properties hv hR
  have hβ := hprop.2.2.1
  have hP := M.isProbabilityMeasure_highestLaw hx
  set β := M.firstPriceBid v
  have h00 : 0 ≤ M.mimicProfit v x x := by
    have := mimicProfit_le hv hR hx M.zero_mem_closedSupport
    rwa [mimicProfit, Set.Ioc_self, setIntegral_empty] at this
  set S := M.below β b
  have hSm : MeasurableSet S := measurableSet_below hβ b
  rcases S.eq_empty_or_nonempty with he | hne
  · rw [he, setIntegral_empty]; exact h00
  obtain ⟨z, m, hzS, hz⟩ := exists_seq_cofinal hne
  have hvi := (integrable_v hv hx).1
  have hle : ∀ n, ∫ s in S, (v x s - b) ∂(M.highestLaw x) ≤
      M.mimicProfit v x x + ∫ s, (S ∩ Set.Ioi (z n)).indicator (v x) s ∂(M.highestLaw x) := by
    intro n
    have hzc := (hzS n).1
    have hz0 := (hprop.2.1 _ hzc).1
    have hsplit : S = {s | s ∈ closedSupport M.ω ∧ s < z n} ∪ (S ∩ Set.Ici (z n)) := by
      ext s
      constructor
      · intro hs
        rcases lt_or_ge s (z n) with h | h
        exacts [Or.inl ⟨hs.1, h⟩, Or.inr ⟨hs, h⟩]
      · rintro (hs | hs)
        exacts [⟨hs.1, (hβ hs.1 hzc hs.2.le).trans_lt (hzS n).2⟩, hs.1]
    have hdisj : Disjoint {s | s ∈ closedSupport M.ω ∧ s < z n} (S ∩ Set.Ici (z n)) :=
      Set.disjoint_left.2 fun s h1 h2 => absurd h1.2 (not_lt.2 h2.2)
    have hi1 : Integrable (fun s => v x s - β (z n)) (M.highestLaw x) :=
      hvi.sub (integrable_const _)
    have hi2 : Integrable (fun s => v x s - b) (M.highestLaw x) := hvi.sub (integrable_const _)
    have hae : (S ∩ Set.Ici (z n) : Set ℝ) =ᵐ[M.highestLaw x] (S ∩ Set.Ioi (z n) : Set ℝ) := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1
        (M.highestLaw_absolutelyContinuous x (measure_singleton (z n)))] with s hs
      exact propext ⟨fun h => ⟨h.1, lt_of_le_of_ne h.2 fun h' => hs h'.symm⟩,
        fun h => ⟨h.1, Set.mem_Ici.2 (le_of_lt (Set.mem_Ioi.1 h.2))⟩⟩
    calc ∫ s in S, (v x s - b) ∂(M.highestLaw x)
        ≤ ∫ s in S, (v x s - β (z n)) ∂(M.highestLaw x) :=
          integral_mono hi2.integrableOn hi1.integrableOn fun s => by
            have := (hzS n).2; simp only; linarith
      _ = (∫ s in {s | s ∈ closedSupport M.ω ∧ s < z n}, (v x s - β (z n)) ∂(M.highestLaw x)) +
          ∫ s in S ∩ Set.Ici (z n), (v x s - β (z n)) ∂(M.highestLaw x) := by
        conv_lhs => rw [hsplit]
        exact setIntegral_union hdisj (hSm.inter measurableSet_Ici) hi1.integrableOn
          hi1.integrableOn
      _ ≤ _ := by
        refine add_le_add ?_ ?_
        · rw [setIntegral_congr_set (closed_ae_eq_Ioc hzc x)]
          exact mimicProfit_le hv hR hx hzc
        · rw [setIntegral_congr_set hae, integral_indicator (hSm.inter measurableSet_Ioi)]
          exact integral_mono hi1.integrableOn hvi.integrableOn fun s => sub_le_self _ hz0
  have hlim : Tendsto (fun n => ∫ s, (S ∩ Set.Ioi (z n)).indicator (v x) s ∂(M.highestLaw x)) atTop
      (nhds (∫ _, (0 : ℝ) ∂(M.highestLaw x))) := by
    refine tendsto_integral_of_dominated_convergence (fun s => ‖v x s‖)
      (fun n => hvi.1.indicator (hSm.inter measurableSet_Ioi)) hvi.norm
      (fun n => .of_forall fun s => norm_indicator_le_norm_self _ _) ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1
      (M.highestLaw_absolutelyContinuous x (measure_singleton m))] with s hs
    refine tendsto_const_nhds.congr' ?_
    by_cases hsS : s ∈ S
    · filter_upwards [hz s hsS hs] with n hn
      exact (Set.indicator_of_notMem (fun h => absurd h.2 (not_lt.2 hn)) _).symm
    · exact .of_forall fun n => (Set.indicator_of_notMem (fun h => hsS h.1) _).symm
  rw [integral_zero] at hlim
  simpa using ge_of_tendsto' (hlim.const_add (M.mimicProfit v x x)) hle

/-- **Problem 8.1** (Krishna, p. 125). In the first-price auction with the reserve price `r > 0` and
affiliated private values it is a symmetric equilibrium that bidders with values `x < r` do not
participate, and bidders with values `x ≥ r` bid `β(x, r) = x - ∫_r^x L(y | x) dy`: the strategy is
optimal against all alternative bids. The reserve price need not be small, and `ω` may be
infinite. -/
theorem problem_8_1 (hu : ∀ x ∈ cube (k + 2) M.ω, M.u x = x 0) (hR : M.FirstPriceRegular)
    (hr : 0 < r) (hrω : r ∈ closedSupport M.ω) :
    M.IsSymmetricEq (firstPrice _ r) (reserveStrategy M r) ∧
      (∀ x < r, reserveStrategy M r x < r) ∧
      ∀ x ∈ M.bidDomain, r ≤ x → r ≤ reserveStrategy M r x ∧
        reserveStrategy M r x = x - ∫ y in r..x, M.lossCdf y x := by
  have hv := isReducedValue_private hu
  have hv' := excessModel_reduced hu hr.le
  have hR' := excessModel_regular hu hr.le hR
  have hβ := reserveStrategy_strictMonoOn hu hr hR
  refine ⟨fun i t ht b => ?_, fun x hx => by rwa [reserveStrategy_of_lt hx], fun x hx hrx =>
    ⟨?_, (equation_8_4 hR hr hrx hx).1⟩⟩
  swap
  · rw [reserveStrategy_of_ge hrx]
    linarith [(excessBid_bounds hu hr.le hR hx.1).1]
  have hP := M.isProbabilityMeasure_highestLaw ht
  have htc := M.types_subset ht
  have hint : ∀ b, r ≤ b → (M.auction (firstPrice _ r)).interim (fun _ => reserveStrategy M r) i t b
      = ∫ s in M.below (reserveStrategy M r) b, (t - b) ∂(M.highestLaw t) := fun b hb =>
    (interim_eq_setIntegral (firstPrice_paysByHighest r) hv hβ ht i hb
      (integrable_const b).integrableOn).2
  have hout : ∀ b < r,
      (M.auction (firstPrice _ r)).interim (fun _ => reserveStrategy M r) i t b = 0 := fun b hb =>
    interim_of_lt_reserve (firstPrice_paysByHighest r) _ i t hb
  change _ ≤ (M.auction (firstPrice _ r)).interim (fun _ => reserveStrategy M r) i t
    (reserveStrategy M r t)
  rcases lt_or_ge t r with htr | htr
  · rw [reserveStrategy_of_lt htr, hout t htr]
    rcases lt_or_ge b r with hb | hb
    · rw [hout b hb]
    · rw [hint b hb]
      exact integral_nonpos fun s => by change t - b ≤ 0; linarith
  · -- the profit is that of the bid minus `r` in the auction with the values `max(r, x) - r`
    have hown : (M.auction (firstPrice _ r)).interim (fun _ => reserveStrategy M r) i t
        (reserveStrategy M r t) =
        (excessModel M hu hr.le).mimicProfit (fun x _ => excessValue r x) t t := by
      have h0 := (excessBid_bounds hu hr.le hR htc).1
      rw [hint _ (by rw [reserveStrategy_of_ge htr]; linarith), below_eq hβ htc,
        setIntegral_congr_set (closed_ae_eq_Ioc htc t), mimicProfit, excessValue_of_ge htr,
        reserveStrategy_of_ge htr]
      change _ = ∫ s in Set.Ioc 0 t, (t - r - excessBid M r t) ∂(M.highestLaw t)
      congr 1
      funext s
      ring
    rw [hown]
    have h00 : 0 ≤ (excessModel M hu hr.le).mimicProfit (fun x _ => excessValue r x) t t := by
      have := mimicProfit_le hv' hR' ht M.zero_mem_closedSupport
      rwa [mimicProfit, Set.Ioc_self, setIntegral_empty] at this
    rcases lt_trichotomy b r with hb | hb | hb
    · rw [hout b hb]; exact h00
    · have hrb : reserveStrategy M r r = r := by
        have h := excessBid_bounds hu hr.le hR hrω
        rw [excessValue_of_le le_rfl] at h
        rw [reserveStrategy_of_ge le_rfl, le_antisymm h.2 h.1, add_zero]
      refine le_trans (le_of_eq ?_) (mimicProfit_le hv' hR' ht hrω)
      have h := excessBid_bounds hu hr.le hR hrω
      rw [excessValue_of_le le_rfl] at h
      have h1 : excessBid M r r = 0 := le_antisymm h.2 h.1
      rw [hint b hb.ge, hb, ← congrArg (M.below (reserveStrategy M r)) hrb, below_eq hβ hrω,
        setIntegral_congr_set (closed_ae_eq_Ioc hrω t), mimicProfit, excessValue_of_ge htr]
      change _ = ∫ s in Set.Ioc 0 r, (t - r - excessBid M r r) ∂(M.highestLaw t)
      rw [h1]
      simp only [sub_zero]
    · refine le_trans (le_of_eq ?_) (deviation_le_mimic hv' hR' ht (b - r))
      rw [hint b hb.le, excessValue_of_ge htr]
      have hset : M.below (reserveStrategy M r) b = M.below (excessBid M r) (b - r) := by
        ext s
        refine and_congr_right fun hs => ?_
        rcases lt_or_ge s r with h | h
        · have h1 := excessBid_bounds hu hr.le hR hs
          rw [excessValue_of_le h.le] at h1
          rw [reserveStrategy_of_lt h, le_antisymm h1.2 h1.1]
          exact ⟨fun _ => sub_pos.2 hb, fun _ => h.trans hb⟩
        · rw [reserveStrategy_of_ge h, lt_sub_iff_add_lt']
      rw [hset]
      change _ = ∫ s in M.below (excessBid M r) (b - r), (t - r - (b - r)) ∂(M.highestLaw t)
      congr 1
      funext s
      ring

end Krishna.Asymmetries

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Private values that are independent given an unobserved variable with two outcomes

Tools for Problem 8.2 of Krishna, *Auction Theory* (p. 125). The variable `Z` takes two values with
probability `1/2` each; given `Z` the private values are independent draws from `D` or from `E`.

* `affiliated_mixture`: the values are affiliated if the likelihood ratio of `E` and `D` is
  nondecreasing.
* `mixtureModel`: the symmetric model.
* `mixture_highestCdf`, `mixture_hazard`: the conditional distribution of the highest rival value,
  and the rate `g(t | t) / G(t | t)`.
-/

namespace Krishna.Asymmetries

open MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

/-- **A mixture of two product densities is affiliated** if the likelihood ratio `l` is
nondecreasing. -/
theorem affiliated_mixture {n : ℕ} {a l : ℝ → ℝ} (ha : ∀ t, 0 ≤ a t) (hl : Monotone l)
    (hl0 : ∀ t, 0 ≤ l t) : Affiliated fun x : Fin n → ℝ =>
      1 / 2 * ∏ i, a (x i) + 1 / 2 * ∏ i, a (x i) * l (x i) := by
  have e : (fun x : Fin n → ℝ => 1 / 2 * ∏ i, a (x i) + 1 / 2 * ∏ i, a (x i) * l (x i)) =
      fun x => (∏ i, a (x i)) * (1 / 2 * (1 + ∏ i, l (x i))) := by
    funext x
    rw [Finset.prod_mul_distrib]
    ring
  have hp0 : ∀ x : Fin n → ℝ, 0 ≤ ∏ i, l (x i) := fun x => Finset.prod_nonneg fun i _ => hl0 _
  have hmono : ∀ x y : Fin n → ℝ, x ≤ y → ∏ i, l (x i) ≤ ∏ i, l (y i) := fun x y hxy =>
    Finset.prod_le_prod₀ (fun i _ => hl0 _) fun i _ => hl (hxy i)
  have hmod : ∀ x y : Fin n → ℝ, (∏ i, l (x i)) * ∏ i, l (y i) =
      (∏ i, l ((x ⊔ y) i)) * ∏ i, l ((x ⊓ y) i) := fun x y => by
    simp only [← Finset.prod_mul_distrib, Pi.sup_apply, Pi.inf_apply]
    exact Finset.prod_congr rfl fun i _ => (affiliated_eq_of_linearOrder l _ _).symm
  rw [e]
  refine (affiliated_of_independent fun _ => a).mul ?_
    (fun _ => Finset.prod_nonneg fun _ _ => ha _) fun x => by have := hp0 x; positivity
  refine Affiliated.const_mul (fun x y => ?_) _
  have h1 := hmono _ _ (le_sup_left : x ≤ x ⊔ y)
  have h2 := hmono _ _ (inf_le_left : x ⊓ y ≤ x)
  have h3 := hmono _ _ (le_sup_right : y ≤ x ⊔ y)
  have h4 := hmod x y
  have hx := hp0 x
  have hy := hp0 y
  have hi := hp0 (x ⊓ y)
  set p := ∏ i, l (x i)
  set q := ∏ i, l (y i)
  set s := ∏ i, l ((x ⊔ y) i)
  set m := ∏ i, l ((x ⊓ y) i)
  have key : p + q ≤ s + m := by
    rcases hx.eq_or_lt with h | h
    · linarith
    · have : p * (p + q) ≤ p * (s + m) := by nlinarith
      exact le_of_mul_le_mul_left this h
  nlinarith

variable {k : ℕ} {D E : ValueDist}

/-- The joint density of the values. -/
noncomputable def mixtureDens (D E : ValueDist) (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  1 / 2 * ∏ i, D.f (x i) + 1 / 2 * ∏ i, E.f (x i)

/-- The assumptions: the two distributions have the same bounded support, and the joint density is
affiliated. -/
structure IsMixture (D E : ValueDist) (k : ℕ) : Prop where
  same : E.ω = D.ω
  bounded : D.ω < ⊤
  aff : Affiliated (mixtureDens D E (k + 2))

/-- The model with values drawn from `D` only. -/
theorem IsMixture.left (h : IsMixture D E k) : IndepValues D k fun x => x 0 :=
  indepValues_private D (D.integrable_id_of_finite h.bounded) k

/-- The model with values drawn from `E` only. -/
theorem IsMixture.right (h : IsMixture D E k) : IndepValues E k fun x => x 0 :=
  indepValues_private E (E.integrable_id_of_finite (h.same ▸ h.bounded)) k

theorem integrable_prod_density {n : ℕ} (D : ValueDist) :
    Integrable fun x : Fin n → ℝ => ∏ i, D.f (x i) :=
  not_imp_comm.1 integral_undef (by rw [integral_prod_density D]; exact one_ne_zero)

/-- **The symmetric model with private values that are independent given `Z`.** -/
noncomputable def mixtureModel (h : IsMixture D E k) : SymmetricModel k where
  ω := D.ω
  f := mixtureDens D E (k + 2)
  u x := x 0
  ω_pos := D.ω_pos
  f_meas := ((indepModel h.left).f_meas.const_mul _).add ((indepModel h.right).f_meas.const_mul _)
  f_nonneg x := add_nonneg (mul_nonneg (by norm_num) ((indepModel h.left).f_nonneg x))
    (mul_nonneg (by norm_num) ((indepModel h.right).f_nonneg x))
  f_one := by
    unfold mixtureDens
    rw [integral_add ((integrable_prod_density D).const_mul _)
      ((integrable_prod_density E).const_mul _), integral_const_mul, integral_const_mul,
      integral_prod_density, integral_prod_density]
    norm_num
  f_symm σ x := by
    have h1 := (indepModel h.left).f_symm σ x
    have h2 := (indepModel h.right).f_symm σ x
    exact congrArg₂ (fun a b => 1 / 2 * a + 1 / 2 * b) h1 h2
  f_aff := h.aff
  f_zero x hx := by
    have h1 : ∏ i, D.f (x i) = 0 := (indepModel h.left).f_zero x hx
    have h2 : ∏ i, E.f (x i) = 0 := (indepModel h.right).f_zero x (by
      change x ∉ cube (k + 2) E.ω
      rwa [h.same])
    rw [mixtureDens, h1, h2]; ring
  u_meas := measurable_pi_apply 0
  u_symm _ _ _ := rfl
  u_mono _ _ _ _ hxy := hxy 0
  u_zero := rfl
  u_int := by
    refine (((indepModel h.left).u_int.const_mul (1 / 2)).add
      ((indepModel h.right).u_int.const_mul (1 / 2))).congr (.of_forall fun x => ?_)
    change 1 / 2 * (x 0 * ∏ i, D.f (x i)) + 1 / 2 * (x 0 * ∏ i, E.f (x i)) =
      x 0 * (1 / 2 * ∏ i, D.f (x i) + 1 / 2 * ∏ i, E.f (x i))
    ring
  u_int_slice t _ := by
    have hs : ∀ D : ValueDist, Integrable fun w : Fin (k + 1) → ℝ =>
        ∏ i, D.f ((Fin.cons t w : Fin (k + 2) → ℝ) i) := fun D => by
      simp only [Fin.prod_univ_succ (n := k + 1), Fin.cons_zero, Fin.cons_succ]
      exact (integrable_prod_density D).const_mul _
    exact (((hs D).const_mul _).add ((hs E).const_mul _)).const_mul t

variable (h : IsMixture D E k)

theorem mixture_private : ∀ x ∈ cube (k + 2) (mixtureModel h).ω, (mixtureModel h).u x = x 0 :=
  fun _ _ => rfl

theorem mixture_marg (t : ℝ) : (mixtureModel h).marg t = 1 / 2 * D.f t + 1 / 2 * E.f t := by
  have hs : ∀ D : ValueDist, Integrable fun w : Fin (k + 1) → ℝ =>
      ∏ i, D.f ((Fin.cons t w : Fin (k + 2) → ℝ) i) := fun D => by
    simp only [Fin.prod_univ_succ (n := k + 1), Fin.cons_zero, Fin.cons_succ]
    exact (integrable_prod_density D).const_mul _
  rw [← indepModel_marg h.left, ← indepModel_marg h.right]
  refine (integral_add ((hs D).const_mul _) ((hs E).const_mul _)).trans ?_
  rw [integral_const_mul, integral_const_mul]
  rfl

theorem mixture_pairMass (t s : ℝ) : (mixtureModel h).pairMass t s =
    1 / 2 * (D.f t * (D.f s * D.F s ^ k)) + 1 / 2 * (E.f t * (E.f s * E.F s ^ k)) := by
  rw [← indepModel_pairMass h.left, ← indepModel_pairMass h.right]
  refine (integral_add ((indepModel_finiteAt h.left t s).const_mul _)
    ((indepModel_finiteAt h.right t s).const_mul _)).trans ?_
  rw [integral_const_mul, integral_const_mul]
  rfl

theorem mixture_finiteAt (t s : ℝ) : (mixtureModel h).FiniteAt t s :=
  ((indepModel_finiteAt h.left t s).const_mul (1 / 2)).add
    ((indepModel_finiteAt h.right t s).const_mul (1 / 2))

theorem mixture_types {t : ℝ} (ht : t ∈ openSupport D.ω) : t ∈ (mixtureModel h).types := by
  rw [SymmetricModel.mem_types, mixture_marg]
  have h1 := D.f_pos t ht.1 ht.2
  have h2 := E.f_nonneg t
  positivity

/-- **`G(y | t)`** is the average of `F(y | z)^{N-1}` with the posterior probabilities of `z`. -/
theorem mixture_highestCdf {t : ℝ} (ht : t ∈ openSupport D.ω) (y : ℝ) :
    (mixtureModel h).highestCdf t y =
      (D.f t * D.F y ^ (k + 1) + E.f t * E.F y ^ (k + 1)) / (D.f t + E.f t) := by
  have hE : t ∈ openSupport E.ω := by rwa [h.same]
  have key : ∀ {D : ValueDist} (hD : IndepValues D k fun x => x 0), t ∈ openSupport D.ω →
      Integrable (fun s => D.f s * D.F s ^ k) ∧
      D.F y ^ (k + 1) = (k + 1) * ∫ s in Set.Iic y, D.f s * D.F s ^ k := fun {D} hD ht => by
    have hp := D.f_pos t ht.1 ht.2
    have h1 := indepModel_open_subset hD ht
    have h2 := SymmetricModel.integrable_highestDensity h1
    have h3 := SymmetricModel.highestCdf_eq_integral h1 y
    have e : ∀ s, (indepModel hD).highestDensity t s = (k + 1) * (D.f s * D.F s ^ k) := fun s => by
      rw [SymmetricModel.highestDensity, indepModel_pairMass, indepModel_marg]
      field_simp
    rw [indepModel_highestCdf hD h1] at h3
    simp only [e] at h3
    rw [integral_const_mul] at h3
    refine ⟨?_, h3⟩
    have h4 : Integrable fun s => ((k : ℝ) + 1)⁻¹ * (indepModel hD).highestDensity t s :=
      h2.const_mul _
    refine h4.congr (.of_forall fun s => ?_)
    simp only [e]
    have : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  obtain ⟨i1, e1⟩ := key h.left ht
  obtain ⟨i2, e2⟩ := key h.right hE
  have hp := D.f_pos t ht.1 ht.2
  have hp' := E.f_pos t hE.1 hE.2
  rw [SymmetricModel.highestCdf_eq_integral (mixture_types h ht), e1, e2]
  have e : ∀ s, (mixtureModel h).highestDensity t s =
      (k + 1) / (D.f t + E.f t) * (D.f t * (D.f s * D.F s ^ k) + E.f t * (E.f s * E.F s ^ k)) :=
    fun s => by
      rw [SymmetricModel.highestDensity, mixture_pairMass, mixture_marg]
      field_simp
  simp only [e]
  rw [integral_const_mul, integral_add (i1.integrableOn.const_mul _) (i2.integrableOn.const_mul _),
    integral_const_mul, integral_const_mul]
  field_simp

/-- **`g(t | t) / G(t | t)`.** -/
theorem mixture_hazard {t : ℝ} (ht : t ∈ openSupport D.ω) : (mixtureModel h).hazard t =
    (k + 1) * (D.f t ^ 2 * D.F t ^ k + E.f t ^ 2 * E.F t ^ k) /
      (D.f t * D.F t ^ (k + 1) + E.f t * E.F t ^ (k + 1)) := by
  have hE : t ∈ openSupport E.ω := by rwa [h.same]
  have hp := D.f_pos t ht.1 ht.2
  have hp' := E.f_pos t hE.1 hE.2
  have hF := D.F_pos ht.1
  have hF' := E.F_pos ht.1
  rw [SymmetricModel.hazard, mixture_highestCdf h ht, SymmetricModel.highestDensity,
    mixture_pairMass, mixture_marg]
  field_simp

theorem mixture_cdf_pos {t : ℝ} (ht : t ∈ openSupport D.ω) :
    0 < (mixtureModel h).highestCdf t t := by
  have hE : t ∈ openSupport E.ω := by rwa [h.same]
  have hp := D.f_pos t ht.1 ht.2
  have hp' := E.f_pos t hE.1 hE.2
  have hF := D.F_pos ht.1
  have hF' := E.F_pos ht.1
  rw [mixture_highestCdf h ht]
  positivity

end Krishna.Asymmetries

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The model of Problem 8.2

Krishna, *Auction Theory*, p. 125. `Z` is `1/10` or `2`, each with probability `1/2`. Given `Z = z`
the private values are independent draws from `F(x | z) = exp(z (1 - 1/x))` on `(0, 1]`.

* `expDist`: the distribution `F(· | z)`.
* `numberModel k`: the symmetric model with `k + 2` bidders. Its values are affiliated
  (`problem_8_2_affiliated`), and it is regular (`numberModel_regular`).
* `numberModel_lossCdf`: a closed form, `L(y | x) = (S(y) / S(x))^{(n-1)/n}` for `n` bidders, where
  `S(t) = (1/10) F(t | 1/10)^n + 2 F(t | 2)^n`.
* `numberBid`, `problem_8_2_equilibrium`: the strategy `β⁽ⁿ⁾(x, r)` of (8.4) for `r = 1/2` is a
  symmetric equilibrium.
-/

namespace Krishna.Asymmetries

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

/-! ### The distributions -/

theorem hasDerivAt_expCdf (z : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun x : ℝ => Real.exp (z * (1 - 1 / x))) (z / x ^ 2 * Real.exp (z * (1 - 1 / x)))
      x := by
  have h1 : HasDerivAt (fun x : ℝ => 1 - 1 / x) (1 / x ^ 2) x := by
    have h := (hasDerivAt_inv hx).const_sub 1
    simp only [← one_div] at h
    exact h.congr_deriv (by ring)
  exact (h1.const_mul z).exp.congr_deriv (by ring)

theorem tendsto_expCdf_zero {z : ℝ} (hz : 0 < z) :
    Tendsto (fun x : ℝ => Real.exp (z * (1 - 1 / x))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  refine Real.tendsto_exp_atBot.comp ?_
  refine Tendsto.const_mul_atBot hz ?_
  have h : Tendsto (fun x : ℝ => 1 / x) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simp only [one_div]; exact tendsto_inv_nhdsGT_zero
  simp only [sub_eq_add_neg]
  exact tendsto_atBot_add_const_left _ 1 (tendsto_neg_atTop_atBot.comp h)

theorem mem_unit_openSupport {x : ℝ} : x ∈ openSupport ((1 : ℝ) : EReal) ↔ 0 < x ∧ x < 1 := by
  rw [openSupport_coe]; exact Iff.rfl

/-- **`F(x | z) = exp(z (1 - 1/x))`** on `(0, 1]` (Krishna, p. 125). -/
noncomputable def expDist (z : ℝ) (hz : 0 < z) : ValueDist :=
  ValueDist.ofCDF ((1 : ℝ) : EReal) (by exact_mod_cast one_pos)
    (fun x => Real.exp (z * (1 - 1 / x))) (fun x => z / x ^ 2 * Real.exp (z * (1 - 1 / x)))
    (fun _ hx => hasDerivAt_expCdf z hx.1.ne')
    (fun x hx => mul_pos (div_pos hz (pow_pos hx.1 2)) (Real.exp_pos _))
    (fun x hx => by
      have hx0 : x ≠ 0 := hx.1.ne'
      have h1 : ContinuousAt (fun x : ℝ => z / x ^ 2 * Real.exp (z * (1 - 1 / x))) x := by
        have : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
        fun_prop (disch := assumption)
      exact h1.continuousWithinAt)
    (tendsto_expCdf_zero hz)
    (by
      rw [upperEnd_coe]
      have h1 : ContinuousAt (fun x : ℝ => Real.exp (z * (1 - 1 / x))) 1 :=
        (hasDerivAt_expCdf z one_ne_zero).continuousAt
      have h2 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
      simpa using h2)

theorem expDist_f {z : ℝ} (hz : 0 < z) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    (expDist z hz).f x = z / x ^ 2 * Real.exp (z * (1 - 1 / x)) :=
  ValueDist.ofCDF_f _ _ _ _ _ (mem_unit_openSupport.2 ⟨h0, h1⟩)

theorem expDist_f_out {z : ℝ} (hz : 0 < z) {x : ℝ} (h : ¬ (0 < x ∧ x < 1)) :
    (expDist z hz).f x = 0 := by
  change (openSupport ((1 : ℝ) : EReal)).indicator
    (fun x => z / x ^ 2 * Real.exp (z * (1 - 1 / x))) x = 0
  exact Set.indicator_of_notMem (fun hc => h (mem_unit_openSupport.1 hc)) _

theorem expDist_F {z : ℝ} (hz : 0 < z) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    (expDist z hz).F x = Real.exp (z * (1 - 1 / x)) :=
  ValueDist.ofCDF_F _ _ _ _ _ (mem_unit_openSupport.2 ⟨h0, h1⟩)

/-- The distribution for `Z = 1/10`. -/
noncomputable def lowDist : ValueDist := expDist (1 / 10) (by norm_num)

/-- The distribution for `Z = 2`. -/
noncomputable def highDist : ValueDist := expDist 2 (by norm_num)

/-- The likelihood ratio of the two distributions, extended to the real line. -/
noncomputable def likelihood (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else 20 * Real.exp (19 / 10 * (1 - 1 / t))

theorem highDist_f (t : ℝ) : highDist.f t = lowDist.f t * likelihood t := by
  by_cases h : 0 < t ∧ t < 1
  · have h0 := h.1
    rw [highDist, lowDist, expDist_f _ h.1 h.2, expDist_f _ h.1 h.2, likelihood,
      ite_eq_right (not_le.2 h.1)]
    have e : Real.exp (2 * (1 - 1 / t)) =
        Real.exp (1 / 10 * (1 - 1 / t)) * Real.exp (19 / 10 * (1 - 1 / t)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]
    ring
  · rw [highDist, lowDist, expDist_f_out _ h, expDist_f_out _ h, zero_mul]

/-- **The values are affiliated** (Krishna, pp. 125, 127), for every number of bidders. -/
theorem problem_8_2_affiliated (n : ℕ) : Affiliated (mixtureDens lowDist highDist n) := by
  have h0 : ∀ t, 0 ≤ likelihood t := fun t => by
    unfold likelihood
    split_ifs
    · exact le_rfl
    · positivity
  have hl : Monotone likelihood := fun a b hab => by
    rcases le_or_gt a 0 with ha | ha
    · have e : likelihood a = 0 := by simp only [likelihood, ha, ↓reduceIte]
      rw [e]; exact h0 b
    · have hb := ha.trans_le hab
      simp only [likelihood, not_le.2 ha, not_le.2 hb, ↓reduceIte]
      have := one_div_le_one_div_of_le ha hab
      gcongr
  have h := affiliated_mixture (n := n) lowDist.f_nonneg hl h0
  simp only [← highDist_f] at h
  exact h

theorem numberMixture (k : ℕ) : IsMixture lowDist highDist k where
  same := rfl
  bounded := EReal.coe_lt_top 1
  aff := problem_8_2_affiliated (k + 2)

/-- **The model of Problem 8.2** with `k + 2` bidders. -/
noncomputable def numberModel (k : ℕ) : SymmetricModel k := mixtureModel (numberMixture k)

/-! ### The closed form of `L` -/

/-- `S(t) = (1/10) F(t | 1/10)^n + 2 F(t | 2)^n`. -/
noncomputable def sumExp (n t : ℝ) : ℝ :=
  1 / 10 * Real.exp (n / 10 * (1 - 1 / t)) + 2 * Real.exp (2 * n * (1 - 1 / t))

theorem sumExp_pos (n t : ℝ) : 0 < sumExp n t := by unfold sumExp; positivity

/-- `S(t)^{(n-1)/n}`. -/
noncomputable def lossWeight (n t : ℝ) : ℝ := Real.exp ((1 - 1 / n) * Real.log (sumExp n t))

theorem lossWeight_pos (n t : ℝ) : 0 < lossWeight n t := Real.exp_pos _

theorem hasDerivAt_sumExp (n : ℝ) {t : ℝ} (ht : t ≠ 0) : HasDerivAt (sumExp n)
    (n / t ^ 2 * (1 / 100 * Real.exp (n / 10 * (1 - 1 / t)) +
      4 * Real.exp (2 * n * (1 - 1 / t)))) t :=
  (((hasDerivAt_expCdf (n / 10) ht).const_mul (1 / 10)).add
    ((hasDerivAt_expCdf (2 * n) ht).const_mul 2)).congr_deriv (by ring)

theorem continuousAt_lossWeight (n : ℝ) {t : ℝ} (ht : t ≠ 0) : ContinuousAt (lossWeight n) t :=
  (((hasDerivAt_sumExp n ht).continuousAt.log (sumExp_pos n t).ne').const_mul _).rexp

/-- The rate `g(t | t) / G(t | t)` is `(n - 1)/n` times the logarithmic derivative of `S`. -/
theorem numberModel_hazard (k : ℕ) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    (numberModel k).hazard t = (1 - 1 / ((k + 2 : ℕ) : ℝ)) * (((k + 2 : ℕ) : ℝ) / t ^ 2 *
      (1 / 100 * Real.exp (((k + 2 : ℕ) : ℝ) / 10 * (1 - 1 / t)) +
        4 * Real.exp (2 * ((k + 2 : ℕ) : ℝ) * (1 - 1 / t))) / sumExp ((k + 2 : ℕ) : ℝ) t) := by
  have hs := sumExp_pos ((k + 2 : ℕ) : ℝ) t
  have e1 : Real.exp (((k + 2 : ℕ) : ℝ) / 10 * (1 - 1 / t)) =
      Real.exp (1 / 10 * (1 - 1 / t)) ^ (k + 2) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have e2 : Real.exp (2 * ((k + 2 : ℕ) : ℝ) * (1 - 1 / t)) =
      Real.exp (2 * (1 - 1 / t)) ^ (k + 2) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [numberModel, mixture_hazard (numberMixture k) (mem_unit_openSupport.2 ⟨h0, h1⟩), lowDist,
    highDist, expDist_f _ h0 h1, expDist_f _ h0 h1, expDist_F _ h0 h1, expDist_F _ h0 h1]
  rw [sumExp, e1, e2] at hs ⊢
  have p1 := Real.exp_pos (1 / 10 * (1 - 1 / t))
  have p2 := Real.exp_pos (2 * (1 - 1 / t))
  set a := Real.exp (1 / 10 * (1 - 1 / t))
  set b := Real.exp (2 * (1 - 1 / t))
  have hk : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
  rw [hk]
  have hk0 : (k : ℝ) + 2 ≠ 0 := by positivity
  have d1 : (1 / 10 / t ^ 2 * a * a ^ (k + 1) + 2 / t ^ 2 * b * b ^ (k + 1)) =
      1 / t ^ 2 * (1 / 10 * a ^ (k + 2) + 2 * b ^ (k + 2)) := by ring
  have d2 : (1 / 10 / t ^ 2 * a) ^ 2 * a ^ k + (2 / t ^ 2 * b) ^ 2 * b ^ k =
      1 / t ^ 4 * (1 / 100 * a ^ (k + 2) + 4 * b ^ (k + 2)) := by ring
  rw [d1, d2]
  have h2 : 1 / t ^ 2 * (1 / 10 * a ^ (k + 2) + 2 * b ^ (k + 2)) ≠ 0 := by positivity
  rw [div_eq_iff h2]
  field_simp
  ring

theorem continuousAt_hazard (k : ℕ) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    ContinuousAt (numberModel k).hazard t := by
  have hs := (sumExp_pos ((k + 2 : ℕ) : ℝ) t).ne'
  have hc := (hasDerivAt_sumExp ((k + 2 : ℕ) : ℝ) h0.ne').continuousAt
  have h2 : t ^ 2 ≠ 0 := pow_ne_zero 2 h0.ne'
  have ht := h0.ne'
  refine ContinuousAt.congr_of_eventuallyEq (f := fun t => (1 - 1 / ((k + 2 : ℕ) : ℝ)) *
    (((k + 2 : ℕ) : ℝ) / t ^ 2 * (1 / 100 * Real.exp (((k + 2 : ℕ) : ℝ) / 10 * (1 - 1 / t)) +
      4 * Real.exp (2 * ((k + 2 : ℕ) : ℝ) * (1 - 1 / t))) / sumExp ((k + 2 : ℕ) : ℝ) t)) ?_ ?_
  · refine continuousAt_const.mul (ContinuousAt.div ?_ hc hs)
    fun_prop (disch := assumption)
  · filter_upwards [Ioo_mem_nhds h0 h1] with s hs
    exact numberModel_hazard k hs.1 hs.2

theorem numberModel_types {k : ℕ} {t : ℝ} (ht : t ∈ (numberModel k).types) : 0 < t ∧ t < 1 := by
  by_contra hc
  have h1 : (numberModel k).marg t = 0 := by
    rw [numberModel, mixture_marg, lowDist, highDist, expDist_f_out _ hc, expDist_f_out _ hc]
    ring
  exact absurd ht (by rw [SymmetricModel.mem_types, h1]; exact lt_irrefl _)

theorem numberModel_hazard_int (k : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    IntervalIntegrable (numberModel k).hazard volume a b := by
  refine ContinuousOn.intervalIntegrable fun t ht => ?_
  rw [Set.uIcc_of_le hab] at ht
  exact (continuousAt_hazard k (ha.trans_le ht.1) (ht.2.trans_lt hb)).continuousWithinAt

/-- **The regularity conditions hold.** -/
theorem numberModel_regular (k : ℕ) : (numberModel k).FirstPriceRegular where
  types _ ht := mixture_types (numberMixture k) ht
  cdf_pos _ ht := mixture_cdf_pos (numberMixture k) ht
  finite t _ := mixture_finiteAt (numberMixture k) t t
  hazard_int _ _ ha hab hb := numberModel_hazard_int k ha hab (numberModel_types hb).2

/-- **The closed form** `L(y | x) = (S(y) / S(x))^{(n-1)/n}` for `n = k + 2` bidders and
`0 < y ≤ x < 1`. -/
theorem numberModel_lossCdf (k : ℕ) {y x : ℝ} (hy : 0 < y) (hyx : y ≤ x) (hx : x < 1) :
    (numberModel k).lossCdf y x =
      lossWeight ((k + 2 : ℕ) : ℝ) y / lossWeight ((k + 2 : ℕ) : ℝ) x := by
  set n := ((k + 2 : ℕ) : ℝ) with hn
  have h1 : ∫ t in y..x, (numberModel k).hazard t =
      (1 - 1 / n) * Real.log (sumExp n x) - (1 - 1 / n) * Real.log (sumExp n y) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => (1 - 1 / n) * Real.log (sumExp n t)) (fun t ht => ?_)
      (numberModel_hazard_int k hy hyx hx)
    rw [Set.uIcc_of_le hyx] at ht
    have ht0 := hy.trans_le ht.1
    rw [numberModel_hazard k ht0 (ht.2.trans_lt hx)]
    exact ((hasDerivAt_sumExp n ht0.ne').log (sumExp_pos n t).ne').const_mul _
  rw [SymmetricModel.equation_6_7 hy hyx]
  change Real.exp (-∫ t in y..x, (numberModel k).hazard t) = _
  rw [h1, neg_sub, Real.exp_sub]
  rfl

/-! ### The equilibrium -/

/-- **`β⁽ⁿ⁾(x, r)`** for `n = k + 2` bidders and the reserve price `r = 1/2` (Krishna, p. 125). -/
noncomputable def numberBid (k : ℕ) (x : ℝ) : ℝ := reserveStrategy (numberModel k) (1 / 2) x

/-- The strategy is a symmetric equilibrium of the first-price auction, by Problem 8.1. -/
theorem problem_8_2_equilibrium (k : ℕ) :
    (numberModel k).IsSymmetricEq (firstPrice _ (1 / 2)) (numberBid k) := by
  have h0 : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have h2 : (1 / 2 : ℝ) ∈ closedSupport (numberModel k).ω := ⟨h0.le, EReal.coe_le_coe_iff.2 h1⟩
  exact (problem_8_1 (mixture_private (numberMixture k)) (numberModel_regular k) h0 h2).1

/-- The formula (8.4) in this example. -/
theorem numberBid_eq (k : ℕ) {x : ℝ} (hx : 1 / 2 ≤ x) (hx1 : x < 1) :
    numberBid k x = x - ∫ y in (1 / 2 : ℝ)..x, (numberModel k).lossCdf y x ∧
      numberBid k x = x - (∫ y in (1 / 2 : ℝ)..x, lossWeight ((k + 2 : ℕ) : ℝ) y) /
        lossWeight ((k + 2 : ℕ) : ℝ) x := by
  have hx0 : 0 < x := by linarith
  have h1 := (equation_8_4 (numberModel_regular k) (by norm_num : (0 : ℝ) < 1 / 2) hx
    (SymmetricModel.mem_bidDomain_of_types (numberModel_regular k)
      (mixture_types (numberMixture k) (mem_unit_openSupport.2 ⟨hx0, hx1⟩)))).1
  refine ⟨h1, h1.trans ?_⟩
  congr 1
  rw [← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [Set.uIcc_of_le hx] at hy
  exact numberModel_lossCdf k (by linarith [hy.1]) hy.2 hx1

end Krishna.Asymmetries

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Problem 8.2: more bidders may bid less

Krishna, *Auction Theory*, p. 125. The result, `problem_8_2`, holds for every number `n ≥ 2` of
bidders: there is a value `x` in `(1/2, 1)` at which the equilibrium bid with `n + 1` bidders is
below the one with `n` bidders. The proof does not use numerical integration.

With `s_n = S_n^{(n-1)/n}` the bids are `x - ∫_r^x s_n(y) dy / s_n(x)`.

* `exists_lower_bid`: if the bids with `n + 1` bidders were at least as high for all values, then
  `∫_r^x s_{n+1} / ∫_r^x s_n` would be nondecreasing in `x` and at most `s_{n+1}(x) / s_n(x)`. So it
  suffices to find two points at which this fails.
* `lossWeight_drop`: the two points for `n = 2, 3`, from the slope of `s_{n+1} / s_n` at `r`.
* `lossWeight_gain`: a bound for `log (s_{n+1} / s_n)`, and `lossWeight_average`: the two points for
  `n ≥ 4`.
-/

namespace Krishna.Asymmetries

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

/-! ### The comparison -/

/-- If `s'(x) / s(x)` is below the ratio of the integrals of `s'` and `s` over an initial interval,
then at some point `z ≤ x` the bid of the form `z - ∫ s / s(z)` is higher for `s` than for `s'`. -/
theorem exists_lower_bid {s s' : ℝ → ℝ} (hs : ContinuousOn s (Set.Ioi 0))
    (hs' : ContinuousOn s' (Set.Ioi 0)) (h0 : ∀ t, 0 < s t) (h0' : ∀ t, 0 < s' t) {r x₀ x : ℝ}
    (hr : 0 < r) (hrx : r < x₀) (hx : x₀ ≤ x)
    (h : s' x * ∫ y in r..x₀, s y < s x * ∫ y in r..x₀, s' y) :
    ∃ z ∈ Set.Icc x₀ x, (∫ y in r..z, s y) / s z < (∫ y in r..z, s' y) / s' z := by
  by_contra hc
  push Not at hc
  have hint : ∀ {f : ℝ → ℝ}, ContinuousOn f (Set.Ioi 0) → ∀ z, 0 < z →
      IntervalIntegrable f volume r z := fun hf z hz =>
    (hf.mono fun t ht => (lt_min hr hz).trans_le ht.1).intervalIntegrable
  have hd : ∀ {f : ℝ → ℝ}, ContinuousOn f (Set.Ioi 0) → ∀ z, 0 < z →
      HasDerivAt (fun z => ∫ y in r..z, f y) (f z) z := fun hf z hz =>
    intervalIntegral.integral_hasDerivAt_right (hint hf z hz)
      (hf.stronglyMeasurableAtFilter isOpen_Ioi z hz) (hf.continuousAt (Ioi_mem_nhds hz))
  have hpos : ∀ {f : ℝ → ℝ}, ContinuousOn f (Set.Ioi 0) → (∀ t, 0 < f t) → ∀ z, r < z →
      0 < ∫ y in r..z, f y := fun hf hf0 z hz =>
    intervalIntegral.intervalIntegral_pos_of_pos_on (hint hf z (hr.trans hz)) (fun t _ => hf0 t) hz
  have hz : ∀ z ∈ Set.Icc x₀ x, 0 < z ∧ 0 < ∫ y in r..z, s y := fun z hz =>
    ⟨(hr.trans hrx).trans_le hz.1, hpos hs h0 z (hrx.trans_le hz.1)⟩
  have hmono : MonotoneOn (fun z => (∫ y in r..z, s' y) / ∫ y in r..z, s y) (Set.Icc x₀ x) := by
    have hdiv : ∀ z ∈ Set.Icc x₀ x, HasDerivAt (fun z => (∫ y in r..z, s' y) / ∫ y in r..z, s y)
        ((s' z * (∫ y in r..z, s y) - (∫ y in r..z, s' y) * s z) / (∫ y in r..z, s y) ^ 2) z :=
      fun z hzm => (hd hs' z (hz z hzm).1).div (hd hs z (hz z hzm).1) (hz z hzm).2.ne'
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun z hzm => (hdiv z hzm).continuousAt.continuousWithinAt)
      (fun z hzm => (hdiv z (interior_subset hzm)).differentiableAt.differentiableWithinAt)
      fun z hzm => ?_
    have hzm := interior_subset hzm
    rw [(hdiv z hzm).deriv]
    refine div_nonneg (sub_nonneg.2 ?_) (sq_nonneg _)
    have := hc z hzm
    rw [div_le_div_iff₀ (h0' z) (h0 z)] at this
    linarith
  have h1 := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  have h2 := hc x ⟨hx, le_rfl⟩
  simp only at h1
  have p0 := (hz x₀ ⟨le_rfl, hx⟩).2
  have p1 := (hz x ⟨hx, le_rfl⟩).2
  have hsx := h0 x
  rw [div_le_div_iff₀ (h0' x) (h0 x)] at h2
  rw [div_le_div_iff₀ p0 p1] at h1
  set P := ∫ y in r..x, s y
  set P' := ∫ y in r..x, s' y
  set R := ∫ y in r..x₀, s y
  set R' := ∫ y in r..x₀, s' y
  have h3 : s x * R' * P ≤ s' x * R * P := by
    calc s x * R' * P = s x * (R' * P) := by ring
      _ ≤ s x * (P' * R) := mul_le_mul_of_nonneg_left h1 hsx.le
      _ = P' * s x * R := by ring
      _ ≤ P * s' x * R := mul_le_mul_of_nonneg_right h2 p0.le
      _ = s' x * R * P := by ring
  exact absurd (le_of_mul_le_mul_right h3 p1) (not_le.2 h)

theorem continuousOn_lossWeight (n : ℝ) : ContinuousOn (lossWeight n) (Set.Ioi 0) := fun _ ht =>
  (continuousAt_lossWeight n (ne_of_gt ht)).continuousWithinAt

/-! ### Two and three bidders -/

/-- If `s_{n+1} / s_n` is lower at some `x` than at the reserve price, then it is lower than its
average over a short interval. -/
theorem lossWeight_drop {n m : ℝ} {x : ℝ} (hx : 1 / 2 < x)
    (h : lossWeight m x * lossWeight n (1 / 2) < lossWeight n x * lossWeight m (1 / 2)) :
    ∃ x₀, 1 / 2 < x₀ ∧ x₀ ≤ x ∧ lossWeight m x * ∫ y in (1 / 2 : ℝ)..x₀, lossWeight n y <
      lossWeight n x * ∫ y in (1 / 2 : ℝ)..x₀, lossWeight m y := by
  have h2 : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have c1 := (continuousAt_lossWeight n h2).const_mul (lossWeight m x)
  have c2 := (continuousAt_lossWeight m h2).const_mul (lossWeight n x)
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.1 (c1.eventually_lt c2 h)
  set x₀ := min x (1 / 2 + δ / 2) with hx₀
  have hx1 : 1 / 2 < x₀ := lt_min hx (by linarith)
  have hint : ∀ n, IntervalIntegrable (lossWeight n) volume (1 / 2) x₀ := fun n =>
    ((continuousOn_lossWeight n).mono fun t ht => by
      rw [Set.uIcc_of_le hx1.le] at ht
      exact lt_of_lt_of_le (by norm_num) ht.1).intervalIntegrable
  refine ⟨x₀, hx1, min_le_left _ _, ?_⟩
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← sub_pos,
    ← intervalIntegral.integral_sub ((hint m).const_mul _) ((hint n).const_mul _)]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (((hint m).const_mul _).sub ((hint n).const_mul _)) (fun t ht => sub_pos.2 (hd ?_)) hx1
  rw [Real.dist_eq, abs_of_pos (sub_pos.2 ht.1)]
  linarith [ht.2, min_le_right x (1 / 2 + δ / 2)]

/-- The logarithmic slope of `s_n` at `1/2`. -/
theorem hasDerivAt_log_lossWeight {n : ℝ} (hn : 0 < n) :
    HasDerivAt (fun t => (1 - 1 / n) * Real.log (sumExp n t)) (4 * (n - 1) *
      ((1 / 100 + 4 * Real.exp (-(19 / 10 * n))) / (1 / 10 + 2 * Real.exp (-(19 / 10 * n)))))
        (1 / 2) := by
  have h2 : (1 / 2 : ℝ) ≠ 0 := by norm_num
  refine (((hasDerivAt_sumExp n h2).log (sumExp_pos n _).ne').const_mul _).congr_deriv ?_
  have e1 : Real.exp (n / 10 * (1 - 1 / (1 / 2))) = Real.exp (-(n / 10)) := by congr 1; ring
  have e2 : Real.exp (2 * n * (1 - 1 / (1 / 2))) =
      Real.exp (-(n / 10)) * Real.exp (-(19 / 10 * n)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [sumExp, e1, e2]
  have p1 := Real.exp_pos (-(n / 10))
  have p2 := Real.exp_pos (-(19 / 10 * n))
  field_simp
  ring

/-- `s_{n+1} / s_n` falls just above the reserve price if the slopes at `1/2` are in the opposite
order. -/
theorem exists_drop {n m : ℝ} (hn : 0 < n) (hm : 0 < m)
    (h : (m - 1) * ((1 / 100 + 4 * Real.exp (-(19 / 10 * m))) /
        (1 / 10 + 2 * Real.exp (-(19 / 10 * m)))) <
      (n - 1) * ((1 / 100 + 4 * Real.exp (-(19 / 10 * n))) /
        (1 / 10 + 2 * Real.exp (-(19 / 10 * n))))) :
    ∃ x, 1 / 2 < x ∧ x < 1 ∧
      lossWeight m x * lossWeight n (1 / 2) < lossWeight n x * lossWeight m (1 / 2) := by
  have hd := (hasDerivAt_log_lossWeight hm).sub (hasDerivAt_log_lossWeight hn)
  have hneg : 4 * (m - 1) * ((1 / 100 + 4 * Real.exp (-(19 / 10 * m))) /
      (1 / 10 + 2 * Real.exp (-(19 / 10 * m)))) - 4 * (n - 1) *
      ((1 / 100 + 4 * Real.exp (-(19 / 10 * n))) / (1 / 10 + 2 * Real.exp (-(19 / 10 * n)))) < 0 :=
    by linarith
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hd).eventually (gt_mem_nhds hneg)
  have h2 : ∀ᶠ x in nhdsWithin (1 / 2 : ℝ) (Set.Ioi (1 / 2)), x ∈ Set.Ioo (1 / 2 : ℝ) 1 :=
    Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨x, hx1, hx2⟩ := ((h1.filter_mono (nhdsWithin_mono _ fun x (hx : x ∈ Set.Ioi _) =>
    ne_of_gt hx)).and h2).exists
  refine ⟨x, hx2.1, hx2.2, ?_⟩
  rw [slope_def_field, div_neg_iff] at hx1
  have hx3 := sub_pos.2 hx2.1
  have h3 := (hx1.resolve_left fun hc => absurd hc.2 (not_lt.2 hx3.le)).1
  simp only [Pi.sub_apply] at h3
  simp only [lossWeight, ← Real.exp_add]
  exact Real.exp_lt_exp.2 (by linarith)

/-- `e^{-19/10}` is between `0.14` and `0.16`. -/
theorem exp_nineteen_bounds : 14 / 100 < Real.exp (-(19 / 10)) ∧
    Real.exp (-(19 / 10)) < 16 / 100 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have e : Real.exp (-(19 / 10)) * (Real.exp 1 * Real.exp 1) = Real.exp (1 / 10) := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have h3 : 1.1 ≤ Real.exp (1 / 10) := by
    have := Real.add_one_le_exp (1 / 10 : ℝ); norm_num at this ⊢; linarith
  have h4 : Real.exp (1 / 10) ≤ 10 / 9 := by
    have := Real.add_one_le_exp (-(1 / 10) : ℝ)
    rw [Real.exp_neg] at this
    have h5 : 9 / 10 ≤ (Real.exp (1 / 10))⁻¹ := by linarith
    have h6 := (le_inv_comm₀ (by norm_num) (Real.exp_pos _)).1 h5
    norm_num at h6 ⊢
    exact h6
  have hw := Real.exp_pos (-(19 / 10))
  have h7 : 7.38 < Real.exp 1 * Real.exp 1 := by nlinarith
  have h8 : Real.exp 1 * Real.exp 1 < 7.39 := by nlinarith
  constructor <;> nlinarith

theorem exists_drop_two_three {n : ℝ} (hn : n = 2 ∨ n = 3) : ∃ x, 1 / 2 < x ∧ x < 1 ∧
    lossWeight (n + 1) x * lossWeight n (1 / 2) < lossWeight n x * lossWeight (n + 1) (1 / 2) := by
  obtain ⟨h1, h2⟩ := exp_nineteen_bounds
  have hw : ∀ m : ℕ, Real.exp (-(19 / 10 * (m : ℝ))) = Real.exp (-(19 / 10)) ^ m := fun m => by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have e2 := hw 2
  have e3 := hw 3
  have e4 := hw 4
  norm_num at e2 e3 e4
  set w := Real.exp (-(19 / 10)) with hwdef
  have hw2 : (14 / 100 : ℝ) ^ 2 < w ^ 2 := pow_lt_pow_left₀ h1 (by norm_num) two_ne_zero
  have hw3 : (14 / 100 : ℝ) ^ 3 < w ^ 3 := pow_lt_pow_left₀ h1 (by norm_num) three_ne_zero
  have hw3' : w ^ 3 < (16 / 100 : ℝ) ^ 3 := pow_lt_pow_left₀ h2 (by linarith) three_ne_zero
  have hw4' : w ^ 4 < (16 / 100 : ℝ) ^ 4 := pow_lt_pow_left₀ h2 (by linarith) four_ne_zero
  have p2 : 0 < w ^ 2 := by positivity
  have p3 : 0 < w ^ 3 := by positivity
  have p4 : 0 < w ^ 4 := by positivity
  rcases hn with rfl | rfl
  · refine exists_drop (by norm_num) (by norm_num) ?_
    norm_num
    rw [e2, e3, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · refine exists_drop (by norm_num) (by norm_num) ?_
    norm_num
    rw [e3, e4, ← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-! ### Four or more bidders -/

/-- `x ↦ x e^{-x}` is decreasing for `x ≥ 1`. -/
theorem mul_exp_neg_le {v₀ v : ℝ} (h1 : 1 ≤ v₀) (h : v₀ ≤ v) :
    v * Real.exp (-v) ≤ v₀ * Real.exp (-v₀) := by
  have h0 : 0 < v₀ := by linarith
  have h2 : v / v₀ ≤ Real.exp (v - v₀) := by
    refine le_trans ?_ (Real.add_one_le_exp (v - v₀))
    rw [div_le_iff₀ h0]
    nlinarith
  rw [div_le_iff₀ h0] at h2
  calc v * Real.exp (-v) ≤ Real.exp (v - v₀) * v₀ * Real.exp (-v) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = v₀ * (Real.exp (v - v₀) * Real.exp (-v)) := by ring
    _ = v₀ * Real.exp (-v₀) := by rw [← Real.exp_add]; congr 2; ring

/-- `log 20` and `e^{-(5/2) log 20} = 20^{-5/2}`. -/
theorem log_twenty_bounds : 29956 / 10000 < Real.log 20 ∧ Real.log 20 < 29959 / 10000 ∧
    Real.exp (-(5 / 2 * Real.log 20)) < 1 / 1788 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have e1 : Real.log 20 = Real.log 2 + Real.log 10 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have e2 : 3 * Real.log 10 = 10 * Real.log 2 - Real.log (128 / 125) := by
    have h3 : Real.log ((10 : ℝ) ^ 3) = 3 * Real.log 10 := by rw [Real.log_pow]; norm_num
    have h4 : Real.log ((2 : ℝ) ^ 10) = 10 * Real.log 2 := by rw [Real.log_pow]; norm_num
    rw [← h3, ← h4, ← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 128 / 125 by norm_num)
  have h4 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 128 / 125 by norm_num)
  norm_num at h3 h4
  refine ⟨by linarith, by linarith, ?_⟩
  have h5 : Real.exp (5 / 2 * Real.log 20) ^ 2 = 20 ^ 5 := by
    rw [← Real.exp_nat_mul]
    have : ((2 : ℕ) : ℝ) * (5 / 2 * Real.log 20) = ((5 : ℕ) : ℝ) * Real.log 20 := by
      push_cast; ring
    rw [this, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have h6 : 1788 < Real.exp (5 / 2 * Real.log 20) := by
    refine lt_of_pow_lt_pow_left₀ 2 (Real.exp_pos _).le ?_
    rw [h5]; norm_num
  rw [Real.exp_neg, one_div]
  exact inv_strictAnti₀ (by norm_num) h6

/-- `log s_n(1/(1+a))`. -/
noncomputable def logWeight (n a : ℝ) : ℝ :=
  (1 - 1 / n) * (Real.log (1 / 10) + Real.log (1 + 20 * Real.exp (-(19 / 10 * n * a)))) -
    (n - 1) * a / 10

theorem lossWeight_eq {n : ℝ} (hn : n ≠ 0) (t : ℝ) :
    lossWeight n t = Real.exp (logWeight n (1 / t - 1)) := by
  have e : sumExp n t = 1 / 10 * (1 + 20 * Real.exp (-(19 / 10 * n * (1 / t - 1)))) *
      Real.exp (-(n * (1 / t - 1) / 10)) := by
    have e2 : Real.exp (2 * n * (1 - 1 / t)) = Real.exp (-(19 / 10 * n * (1 / t - 1))) *
        Real.exp (-(n * (1 / t - 1) / 10)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e1 : n / 10 * (1 - 1 / t) = -(n * (1 / t - 1) / 10) := by ring
    rw [sumExp, e2, e1]; ring
  have hp : 0 < 1 + 20 * Real.exp (-(19 / 10 * n * (1 / t - 1))) := by positivity
  rw [lossWeight, e, Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by norm_num) hp.ne', Real.log_exp, logWeight]
  congr 1
  field_simp
  ring

/-- **The gain**: with `c = log 20 / (19 n / 10)`, where the two terms of `S_n` are equal, the
ratio `s_{n+1} / s_n` at `a ≥ 5c/2` exceeds the ratio at `c` by at least the given amount. -/
theorem lossWeight_gain {n : ℝ} (hn : 1 ≤ n) {a : ℝ}
    (ha : 5 / 2 * (Real.log 20 / (19 / 10 * n)) ≤ a) :
    (1 / n * (n / (n + 1) * (Real.log 20 / 2 - Real.log 20 ^ 2 / (8 * n)) - Real.log 2 / (n + 1) -
        50 * Real.log 20 * Real.exp (-(5 / 2 * Real.log 20))) -
          (a - Real.log 20 / (19 / 10 * n)) / 10) ≤
      (logWeight (n + 1) a - logWeight n a) -
        (logWeight (n + 1) (Real.log 20 / (19 / 10 * n)) -
          logWeight n (Real.log 20 / (19 / 10 * n))) := by
  have hn0 : 0 < n := by linarith
  obtain ⟨hl1, hl2, -⟩ := log_twenty_bounds
  set l := Real.log 20 with hl
  set c := l / (19 / 10 * n) with hc
  have hc0 : 19 / 10 * n * c = l := by rw [hc]; field_simp
  have he : Real.exp (-l) = 1 / 20 := by
    rw [Real.exp_neg, hl, Real.exp_log (by norm_num)]; norm_num
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  -- the values at `c`
  have k1 : logWeight n c = (1 - 1 / n) * (Real.log (1 / 10) + Real.log 2) - (n - 1) * c / 10 := by
    rw [logWeight, hc0, he]; norm_num
  have k2 : Real.log (1 + 20 * Real.exp (-(19 / 10 * (n + 1) * c))) ≤
      Real.log 2 - l / n / 2 + (l / n) ^ 2 / 8 := by
    have e1 : 20 * Real.exp (-(19 / 10 * (n + 1) * c)) = Real.exp (-(l / n)) := by
      have : -(19 / 10 * (n + 1) * c) = -l + -(l / n) := by
        rw [hc]; field_simp; ring
      rw [this, Real.exp_add, he]; ring
    rw [e1]
    have h1 := Real.cosh_le_exp_half_sq (l / n / 2)
    rw [Real.cosh_eq] at h1
    have h2 : 1 + Real.exp (-(l / n)) ≤ 2 * Real.exp (-(l / n / 2) + (l / n / 2) ^ 2 / 2) := by
      have e2 : 1 + Real.exp (-(l / n)) = 2 * (Real.exp (-(l / n / 2)) *
          ((Real.exp (l / n / 2) + Real.exp (-(l / n / 2))) / 2)) := by
        have e3 : Real.exp (-(l / n / 2)) * Real.exp (l / n / 2) = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        have e4 : Real.exp (-(l / n / 2)) * Real.exp (-(l / n / 2)) = Real.exp (-(l / n)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [← e4]; linear_combination -e3
      rw [e2, Real.exp_add]
      have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(l / n / 2))).le
      linarith
    refine (Real.log_le_log (by positivity) h2).trans (le_of_eq ?_)
    rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
    ring
  -- the values at `a`
  set η := 20 * Real.exp (-(19 / 10 * n * a)) with hη
  set η' := 20 * Real.exp (-(19 / 10 * (n + 1) * a)) with hη'
  have p1 : 0 < η := by positivity
  have p2 : 0 < η' := by positivity
  have k3 : η - η' ≤ 1 / n * (50 * l * Real.exp (-(5 / 2 * l))) := by
    have e1 : η' = η * Real.exp (-(19 / 10 * a)) := by
      rw [hη, hη', mul_assoc 20 (Real.exp _), ← Real.exp_add]; congr 2; ring
    have e2 := Real.add_one_le_exp (-(19 / 10 * a))
    have h1 : η - η' ≤ η * (19 / 10 * a) := by rw [e1]; nlinarith
    have h2 := mul_exp_neg_le (v₀ := 5 / 2 * l) (v := 19 / 10 * n * a) (by linarith) (by
      have := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 19 / 10 * n)
      calc 5 / 2 * l = 19 / 10 * n * (5 / 2 * c) := by rw [← hc0]; ring
        _ ≤ _ := this)
    calc η - η' ≤ η * (19 / 10 * a) := h1
      _ = 1 / n * (20 * (19 / 10 * n * a * Real.exp (-(19 / 10 * n * a)))) := by
          rw [hη]; field_simp
      _ ≤ 1 / n * (20 * (5 / 2 * l * Real.exp (-(5 / 2 * l)))) := by gcongr
      _ = _ := by ring
  have k4 : Real.log (1 + η) - Real.log (1 + η') ≤ η - η' := by
    rw [← Real.log_div (by positivity) (by positivity)]
    have h1 := Real.log_le_sub_one_of_pos (show 0 < (1 + η) / (1 + η') by positivity)
    have hle : η' ≤ η := by
      rw [hη, hη']
      have : -(19 / 10 * (n + 1) * a) ≤ -(19 / 10 * n * a) := by nlinarith
      gcongr
    have h2 : (1 + η) / (1 + η') - 1 ≤ η - η' := by
      rw [div_sub_one (by positivity), div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have k5 : 0 ≤ Real.log (1 + η') := Real.log_nonneg (by linarith)
  have q1 : 1 - 1 / (n + 1) = n / (n + 1) := by field_simp; ring
  have q2 : 1 - 1 / n ≤ n / (n + 1) := by
    rw [← q1]
    have := one_div_le_one_div_of_le hn0 (by linarith : n ≤ n + 1)
    linarith
  have q3 : 0 ≤ 1 - 1 / n := by
    have : 1 / n ≤ 1 := by rw [div_le_one hn0]; exact hn
    linarith
  have k6 : -(1 / n * (50 * l * Real.exp (-(5 / 2 * l)))) ≤
      n / (n + 1) * Real.log (1 + η') - (1 - 1 / n) * Real.log (1 + η) := by
    have h1 := mul_le_mul_of_nonneg_right q2 k5
    have h2 := mul_le_mul_of_nonneg_left (k4.trans k3) q3
    have h3 : (1 - 1 / n) * (1 / n * (50 * l * Real.exp (-(5 / 2 * l)))) ≤
        1 / n * (50 * l * Real.exp (-(5 / 2 * l))) :=
      mul_le_of_le_one_left (by positivity) (by linarith [one_div_pos.2 hn0])
    nlinarith
  have k7 := mul_le_mul_of_nonneg_left k2 (by positivity : 0 ≤ n / (n + 1))
  rw [k1]
  simp only [logWeight, q1]
  rw [← hη, ← hη']
  have e5 : (1 / n * (n / (n + 1) * (l / 2 - l ^ 2 / (8 * n)) - Real.log 2 / (n + 1) -
        50 * l * Real.exp (-(5 / 2 * l))) - (a - c) / 10) =
      -(1 / n * (50 * l * Real.exp (-(5 / 2 * l)))) - (a - c) / 10 -
        n / (n + 1) * (Real.log 2 - l / n / 2 + (l / n) ^ 2 / 8) + (1 - 1 / n) * Real.log 2 := by
    field_simp
    ring
  rw [e5]
  nlinarith

/-- An average with decreasing weights: `∫ s(y) (K - (a - a₀)) dy > 0` for `a = 1/y - 1`, if
`s(y) y² e^{q a}` is nondecreasing, and `K` exceeds the mean of `a - a₀` under the uniform
distribution on `[a₀, 1]`, or under the exponential distribution with the parameter `q`. -/
theorem weighted_average_pos {s : ℝ → ℝ} (hs : ContinuousOn s (Set.Ioi 0)) (h0 : ∀ t, 0 < s t)
    {q a₀ K : ℝ} (ha : 0 < a₀) (ha1 : a₀ < 1) (hK : 0 < K)
    (hM : MonotoneOn (fun y => s y * y ^ 2 * Real.exp (q * (1 / y - 1))) (Set.Ioi 0))
    (h : (q = 0 ∧ (1 - a₀) / 2 < K) ∨ (0 < q ∧ 1 / q < K)) :
    0 < ∫ y in (1 / 2 : ℝ)..1 / (1 + a₀), s y * (K - (1 / y - 1 - a₀)) := by
  set x₀ := 1 / (1 + a₀) with hx₀
  have hx1 : 1 / 2 < x₀ := one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hsub : Set.uIcc (1 / 2 : ℝ) x₀ ⊆ Set.Ioi 0 := fun y hy => by
    rw [Set.uIcc_of_le hx1.le] at hy
    exact lt_of_lt_of_le (by norm_num) hy.1
  have hinv : ContinuousOn (fun y : ℝ => 1 / y) (Set.Ioi 0) :=
    continuousOn_const.div continuousOn_id fun y hy => ne_of_gt hy
  have hK' : ContinuousOn (fun y : ℝ => K - (1 / y - 1 - a₀)) (Set.Ioi 0) :=
    continuousOn_const.sub ((hinv.sub continuousOn_const).sub continuousOn_const)
  set M : ℝ → ℝ := fun y => s y * y ^ 2 * Real.exp (q * (1 / y - 1)) with hMdef
  -- the value at which the integrand changes sign
  set z := 1 / (1 + a₀ + K) with hz
  have hz0 : 0 < z := by positivity
  have hzi : 1 / z = 1 + a₀ + K := by rw [hz, one_div_one_div]
  have hc : 0 < M z := by have := h0 z; positivity
  set g : ℝ → ℝ := fun y => M z * (Real.exp (-(q * (1 / y - 1))) * (1 / y ^ 2) *
    (K - (1 / y - 1 - a₀))) with hg
  have hgc : ContinuousOn g (Set.Ioi 0) := by
    refine continuousOn_const.mul (ContinuousOn.mul (ContinuousOn.mul ?_ ?_) hK')
    · exact ((continuousOn_const.mul (hinv.sub continuousOn_const)).neg).rexp
    · exact continuousOn_const.div (by fun_prop) fun y hy => (pow_pos hy 2).ne'
  have hle : ∫ y in (1 / 2 : ℝ)..x₀, g y ≤
      ∫ y in (1 / 2 : ℝ)..x₀, s y * (K - (1 / y - 1 - a₀)) := by
    refine intervalIntegral.integral_mono_on hx1.le (hgc.mono hsub).intervalIntegrable
      ((hs.mul hK').mono hsub).intervalIntegrable fun y hy => ?_
    have hy0 : 0 < y := lt_of_lt_of_le (by norm_num) hy.1
    have e : s y = M y * (Real.exp (-(q * (1 / y - 1))) * (1 / y ^ 2)) := by
      have h1 : Real.exp (q * (1 / y - 1)) * Real.exp (-(q * (1 / y - 1))) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc s y = s y * (Real.exp (q * (1 / y - 1)) * Real.exp (-(q * (1 / y - 1)))) *
            (y ^ 2 * (1 / y ^ 2)) := by rw [h1]; field_simp
        _ = _ := by simp only [hMdef]; ring
    have hw : 0 < Real.exp (-(q * (1 / y - 1))) * (1 / y ^ 2) := by positivity
    have key : 0 ≤ (M y - M z) * (K - (1 / y - 1 - a₀)) := by
      rcases le_total y z with h1 | h1
      · have h2 := one_div_le_one_div_of_le hy0 h1
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hM hy0 hz0 h1)) (by linarith)
      · have h2 := one_div_le_one_div_of_le hz0 h1
        exact mul_nonneg (sub_nonneg.2 (hM hz0 hy0 h1)) (by linarith)
    have h3 := mul_nonneg hw.le key
    rw [e]
    simp only [hg]
    nlinarith
  refine lt_of_lt_of_le ?_ hle
  have hu : ∀ y, 0 < y → HasDerivAt (fun y : ℝ => 1 / y - 1 - a₀) (-(1 / y ^ 2)) y := fun y hy => by
    have h1 := ((hasDerivAt_inv hy.ne').sub_const 1).sub_const a₀
    simp only [← one_div] at h1
    exact h1
  have hx₀i : 1 / x₀ = 1 + a₀ := by rw [hx₀, one_div_one_div]
  rcases h with ⟨hq, h⟩ | ⟨hq, h⟩
  · have hd : ∀ y ∈ Set.uIcc (1 / 2 : ℝ) x₀, HasDerivAt (fun y => M z *
        ((1 / y - 1 - a₀) ^ 2 / 2 - K * (1 / y - 1 - a₀))) (g y) y := fun y hy => by
      have h1 := hu y (hsub hy)
      refine ((((h1.pow 2).div_const 2).sub (h1.const_mul K)).const_mul (M z)).congr_deriv ?_
      simp only [hg, hq, zero_mul, neg_zero, Real.exp_zero]
      push_cast
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hgc.mono hsub).intervalIntegrable,
      hx₀i]
    have e : M z * ((1 + a₀ - 1 - a₀) ^ 2 / 2 - K * (1 + a₀ - 1 - a₀)) -
        M z * ((1 / (1 / 2) - 1 - a₀) ^ 2 / 2 - K * (1 / (1 / 2) - 1 - a₀)) =
        M z * ((1 - a₀) * (K - (1 - a₀) / 2)) := by ring
    rw [e]
    exact mul_pos hc (mul_pos (by linarith) (by linarith))
  · have hd : ∀ y ∈ Set.uIcc (1 / 2 : ℝ) x₀, HasDerivAt (fun y => M z * Real.exp (-(q * a₀)) *
        (Real.exp (-(q * (1 / y - 1 - a₀))) * ((K - (1 / y - 1 - a₀) - 1 / q) / q))) (g y) y :=
      fun y hy => by
        have h1 := hu y (hsub hy)
        have h2 : HasDerivAt (fun y : ℝ => Real.exp (-(q * (1 / y - 1 - a₀))))
            (Real.exp (-(q * (1 / y - 1 - a₀))) * -(q * -(1 / y ^ 2))) y :=
          (h1.const_mul q).fun_neg.exp
        have h3 := (((h1.const_sub K).sub_const (1 / q)).div_const q)
        refine ((h2.mul h3).const_mul (M z * Real.exp (-(q * a₀)))).congr_deriv ?_
        have e : Real.exp (-(q * (1 / y - 1))) =
            Real.exp (-(q * a₀)) * Real.exp (-(q * (1 / y - 1 - a₀))) := by
          rw [← Real.exp_add]; congr 1; ring
        simp only [hg]
        rw [e]
        set E := Real.exp (-(q * (1 / y - 1 - a₀)))
        set E' := Real.exp (-(q * a₀))
        have hy0 : y ≠ 0 := ne_of_gt (hsub hy)
        field_simp
        ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hgc.mono hsub).intervalIntegrable,
      hx₀i, ← mul_sub]
    refine mul_pos (by positivity) ?_
    have e1 : 1 + a₀ - 1 - a₀ = 0 := by ring
    have e2 : (1 : ℝ) / (1 / 2) - 1 - a₀ = 1 - a₀ := by ring
    rw [e1, e2, mul_zero, neg_zero, Real.exp_zero, one_mul, sub_zero, sub_pos]
    have hE : Real.exp (-(q * (1 - a₀))) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hq.le (by linarith)))
    have hE0 := Real.exp_pos (-(q * (1 - a₀)))
    have h1 : 0 < (K - 1 / q) / q := div_pos (by linarith) hq
    rcases le_total ((K - (1 - a₀) - 1 / q) / q) 0 with h2 | h2
    · exact (mul_nonpos_of_nonneg_of_nonpos hE0.le h2).trans_lt h1
    · refine (mul_le_of_le_one_left h2 hE).trans_lt ?_
      exact (div_lt_div_iff_of_pos_right hq).2 (by linarith)

theorem lossWeight_monotone {n : ℝ} (hn : 1 ≤ n) {q : ℝ} (hq : q = 0 ∨ q = (n - 1) / 10) :
    MonotoneOn (fun y => lossWeight n y * y ^ 2 * Real.exp (q * (1 / y - 1))) (Set.Ioi 0) := by
  have hn0 : 0 < n := by linarith
  have key : ∀ y, lossWeight n y * y ^ 2 * Real.exp (q * (1 / y - 1)) =
      Real.exp ((1 - 1 / n) * (Real.log (1 / 10) +
        Real.log (1 + 20 * Real.exp (-(19 / 10 * n * (1 / y - 1)))))) * y ^ 2 *
          Real.exp (-(((n - 1) / 10 - q) * (1 / y - 1))) := fun y => by
    set Q := (1 - 1 / n) * (Real.log (1 / 10) +
      Real.log (1 + 20 * Real.exp (-(19 / 10 * n * (1 / y - 1)))))
    have e : Real.exp (Q - (n - 1) * (1 / y - 1) / 10) * Real.exp (q * (1 / y - 1)) =
        Real.exp Q * Real.exp (-(((n - 1) / 10 - q) * (1 / y - 1))) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [lossWeight_eq hn0.ne', logWeight]
    linear_combination y ^ 2 * e
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  simp only [key]
  have h1 := one_div_le_one_div_of_le hx' hxy
  have h2 : 0 ≤ 1 - 1 / n := by
    have : 1 / n ≤ 1 := by rw [div_le_one hn0]; exact hn
    linarith
  have h3 : 0 ≤ (n - 1) / 10 - q := by
    rcases hq with rfl | rfl
    · linarith
    · linarith
  have h4 : -(19 / 10 * n * (1 / x - 1)) ≤ -(19 / 10 * n * (1 / y - 1)) := by
    have : 0 ≤ 19 / 10 * n := by positivity
    nlinarith
  have h5 : -(((n - 1) / 10 - q) * (1 / x - 1)) ≤ -(((n - 1) / 10 - q) * (1 / y - 1)) := by
    nlinarith
  gcongr

/-- A quadratic inequality, for `4 ≤ n ≤ 23`. -/
theorem average_bound_low {n l B : ℝ} (hn : 4 ≤ n) (h : n ≤ 23) (hl : 29956 / 10000 < l)
    (hB : 11774 / 1000 * n - 21355 / 1000 ≤ B) : (n + 1) * (n - 25 / 19 * l) / 2 < B := by
  have h1 : (n + 1) * (n - 25 / 19 * l) ≤ (n + 1) * (n - 394 / 100) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2 := mul_nonneg (sub_nonneg.2 hn) (sub_nonneg.2 h)
  nlinarith

/-- A quadratic inequality, for `n ≥ 24`. -/
theorem average_bound_high {n B : ℝ} (h : 24 ≤ n)
    (hB : 11774 / 1000 * n - 21355 / 1000 ≤ B) : n * (n + 1) * 1 < B * ((n - 1) / 10) := by
  have h1 := mul_le_mul_of_nonneg_right hB (by linarith : 0 ≤ (n - 1) / 10)
  have h2 := mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h)
  nlinarith

/-- The two points for `n ≥ 4` bidders. -/
theorem lossWeight_average {n : ℝ} (hn : 4 ≤ n) (hn' : n ≤ 23 ∨ 24 ≤ n) :
    ∃ x₀ x, 1 / 2 < x₀ ∧ x₀ ≤ x ∧ x < 1 ∧
      lossWeight (n + 1) x * ∫ y in (1 / 2 : ℝ)..x₀, lossWeight n y <
        lossWeight n x * ∫ y in (1 / 2 : ℝ)..x₀, lossWeight (n + 1) y := by
  have hn0 : 0 < n := by linarith
  obtain ⟨hl1, hl2, hE⟩ := log_twenty_bounds
  have hlog := Real.log_two_lt_d9
  set l := Real.log 20 with hl
  set c := l / (19 / 10 * n) with hc
  have hc0 : 0 < c := by positivity
  have hnc : n * c = 10 / 19 * l := by rw [hc]; field_simp
  have hc1 : 5 / 2 * c < 1 := by nlinarith
  set T := 50 * l * Real.exp (-(5 / 2 * l)) with hT
  have hT1 : T < 8379 / 100000 := by
    have h1 : 50 * l * Real.exp (-(5 / 2 * l)) ≤ 50 * l * (1 / 1788) :=
      mul_le_mul_of_nonneg_left hE.le (by linarith)
    linarith
  set H := 1 / n * (n / (n + 1) * (l / 2 - l ^ 2 / (8 * n)) - Real.log 2 / (n + 1) - T) -
    3 / 2 * c / 10 with hH
  have hHn : n * (n + 1) * H = n * l / 2 - l ^ 2 / 8 - Real.log 2 - (n + 1) * T -
      (n + 1) * (3 / 38 * l) := by
    have e : n * (n + 1) * H = n * l / 2 - l ^ 2 / 8 - Real.log 2 - (n + 1) * T -
        (n + 1) * (3 / 20 * (n * c)) := by
      rw [hH]; field_simp; ring
    rw [e, hnc]; ring
  have hl3 : l ^ 2 < 8976 / 1000 := by nlinarith
  have hlow : 11774 / 1000 * n - 21355 / 1000 ≤ 10 * (n * (n + 1) * H) := by
    rw [hHn]
    have h1 := mul_le_mul_of_nonneg_left hl1.le hn0.le
    have h2 := mul_le_mul_of_nonneg_left hT1.le (by linarith : 0 ≤ n + 1)
    have h3 := mul_le_mul_of_nonneg_left hl2.le (by linarith : 0 ≤ n + 1)
    linarith
  have hH0 : 0 < 10 * H := by
    have h1 : 0 < n * (n + 1) * H := by nlinarith
    have h2 : 0 < n * (n + 1) := by positivity
    have := (mul_pos_iff_of_pos_left h2).1 h1
    linarith
  set x := 1 / (1 + c) with hx
  set x₀ := 1 / (1 + 5 / 2 * c) with hx₀
  have hx1 : 1 / 2 < x₀ := one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hxx : x₀ ≤ x := one_div_le_one_div_of_le (by linarith) (by linarith)
  have hxl : x < 1 := by rw [hx, div_lt_one (by linarith)]; linarith
  refine ⟨x₀, x, hx1, hxx, hxl, ?_⟩
  -- the average
  have havg : 0 < ∫ y in (1 / 2 : ℝ)..x₀, lossWeight n y * (10 * H - (1 / y - 1 - 5 / 2 * c)) := by
    rcases hn' with h | h
    · refine weighted_average_pos (q := 0) (continuousOn_lossWeight n) (lossWeight_pos n)
        (by linarith) hc1 hH0 (lossWeight_monotone (by linarith) (Or.inl rfl)) (Or.inl ⟨rfl, ?_⟩)
      have h2 : 0 < n * (n + 1) := by positivity
      refine lt_of_mul_lt_mul_left ?_ h2.le
      have e : n * (n + 1) * ((1 - 5 / 2 * c) / 2) = (n + 1) * (n - 25 / 19 * l) / 2 := by
        have : n * (n + 1) * ((1 - 5 / 2 * c) / 2) = (n + 1) * (n - 5 / 2 * (n * c)) / 2 := by
          ring
        rw [this, hnc]; ring
      have e2 : n * (n + 1) * (10 * H) = 10 * (n * (n + 1) * H) := by ring
      rw [e, e2]
      exact average_bound_low hn h hl1 hlow
    · have hq : 0 < (n - 1) / 10 := by linarith
      refine weighted_average_pos (q := (n - 1) / 10) (continuousOn_lossWeight n)
        (lossWeight_pos n) (by linarith) hc1 hH0 (lossWeight_monotone (by linarith) (Or.inr rfl))
        (Or.inr ⟨hq, ?_⟩)
      rw [div_lt_iff₀ hq]
      have h2 : 0 < n * (n + 1) := by positivity
      refine lt_of_mul_lt_mul_left ?_ h2.le
      have h3 : n * (n + 1) * (10 * H * ((n - 1) / 10)) =
          10 * (n * (n + 1) * H) * ((n - 1) / 10) := by ring
      rw [h3]
      exact average_bound_high h hlow
  -- the ratio of the weights
  have hpt : ∀ y ∈ Set.Icc (1 / 2 : ℝ) x₀, lossWeight (n + 1) x / 10 *
      (lossWeight n y * (10 * H - (1 / y - 1 - 5 / 2 * c))) ≤
      lossWeight n x * lossWeight (n + 1) y - lossWeight (n + 1) x * lossWeight n y := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le (by norm_num) hy.1
    have hya : 5 / 2 * c ≤ 1 / y - 1 := by
      have h1 := one_div_le_one_div_of_le hy0 hy.2
      rw [hx₀, one_div_one_div] at h1
      linarith
    have hgain := lossWeight_gain (by linarith : 1 ≤ n) hya
    rw [← hl, ← hc, ← hT] at hgain
    have hxi : 1 / x - 1 = c := by rw [hx, one_div_one_div]; ring
    rw [lossWeight_eq hn0.ne', lossWeight_eq hn0.ne', lossWeight_eq (by linarith : n + 1 ≠ 0),
      lossWeight_eq (by linarith : n + 1 ≠ 0), hxi, ← Real.exp_add, ← Real.exp_add]
    set A := logWeight (n + 1) (1 / y - 1)
    set B := logWeight n (1 / y - 1)
    set A' := logWeight (n + 1) c
    set B' := logWeight n c
    have h1 := Real.add_one_le_exp (A - B - (A' - B'))
    have e : Real.exp (B' + A) = Real.exp (A' + B) * Real.exp (A - B - (A' - B')) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : (10 * H - (1 / y - 1 - 5 / 2 * c)) / 10 ≤ A - B - (A' - B') := by
      refine le_trans (le_of_eq ?_) hgain
      rw [hH]; ring
    have h3 := Real.exp_pos (A' + B)
    have h4 := mul_le_mul_of_nonneg_left (show (10 * H - (1 / y - 1 - 5 / 2 * c)) / 10 ≤
      Real.exp (A - B - (A' - B')) - 1 by linarith) h3.le
    rw [e]
    calc Real.exp A' / 10 * (Real.exp B * (10 * H - (1 / y - 1 - 5 / 2 * c))) =
          Real.exp (A' + B) * ((10 * H - (1 / y - 1 - 5 / 2 * c)) / 10) := by
          rw [Real.exp_add]; ring
      _ ≤ _ := h4
      _ = _ := by ring
  have hsub : Set.uIcc (1 / 2 : ℝ) x₀ ⊆ Set.Ioi 0 := fun y hy => by
    rw [Set.uIcc_of_le hx1.le] at hy
    exact lt_of_lt_of_le (by norm_num) hy.1
  have hint : ∀ n, IntervalIntegrable (lossWeight n) volume (1 / 2) x₀ := fun n =>
    ((continuousOn_lossWeight n).mono hsub).intervalIntegrable
  have hint2 : IntervalIntegrable (fun y => lossWeight n y *
      (10 * H - (1 / y - 1 - 5 / 2 * c))) volume (1 / 2) x₀ := by
    refine (((continuousOn_lossWeight n).mul ?_).mono hsub).intervalIntegrable
    exact continuousOn_const.sub (((continuousOn_const.div continuousOn_id fun y hy =>
      ne_of_gt hy).sub continuousOn_const).sub continuousOn_const)
  have hfin := intervalIntegral.integral_mono_on hx1.le (hint2.const_mul _)
    (((hint (n + 1)).const_mul (lossWeight n x)).sub
      ((hint n).const_mul (lossWeight (n + 1) x))) hpt
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    ((hint (n + 1)).const_mul _) ((hint n).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hfin
  have := mul_pos (div_pos (lossWeight_pos (n + 1) x) (by norm_num : (0 : ℝ) < 10)) havg
  linarith

/-- **Problem 8.2** (Krishna, p. 125): an increase in the number of bidders may cause bids to
decrease. For **every** number `n = k + 2 ≥ 2` of bidders there is a value `x > r = 1/2` with
`β⁽ⁿ⁾(x, r) > β⁽ⁿ⁺¹⁾(x, r)`. -/
theorem problem_8_2 (k : ℕ) :
    ∃ x, 1 / 2 < x ∧ x < 1 ∧ numberBid (k + 1) x < numberBid k x := by
  set n : ℝ := ((k + 2 : ℕ) : ℝ) with hn
  have hn1 : ((k + 1 + 2 : ℕ) : ℝ) = n + 1 := by rw [hn]; push_cast; ring
  obtain ⟨x₀, x, h1, h2, h3, h4⟩ : ∃ x₀ x, 1 / 2 < x₀ ∧ x₀ ≤ x ∧ x < 1 ∧
      lossWeight (n + 1) x * ∫ y in (1 / 2 : ℝ)..x₀, lossWeight n y <
        lossWeight n x * ∫ y in (1 / 2 : ℝ)..x₀, lossWeight (n + 1) y := by
    rcases (by omega : k + 2 = 2 ∨ k + 2 = 3 ∨ (4 ≤ k + 2 ∧ (k + 2 ≤ 23 ∨ 24 ≤ k + 2))) with
      h | h | ⟨h, h'⟩
    · obtain ⟨x, h1, h2, h3⟩ := exists_drop_two_three (Or.inl (by rw [hn, h]; norm_num) :
        n = 2 ∨ n = 3)
      obtain ⟨x₀, h4, h5, h6⟩ := lossWeight_drop h1 h3
      exact ⟨x₀, x, h4, h5, h2, h6⟩
    · obtain ⟨x, h1, h2, h3⟩ := exists_drop_two_three (Or.inr (by rw [hn, h]; norm_num) :
        n = 2 ∨ n = 3)
      obtain ⟨x₀, h4, h5, h6⟩ := lossWeight_drop h1 h3
      exact ⟨x₀, x, h4, h5, h2, h6⟩
    · exact lossWeight_average (by rw [hn]; exact_mod_cast h)
        (h'.imp (fun h => by rw [hn]; exact_mod_cast h) fun h => by rw [hn]; exact_mod_cast h)
  obtain ⟨z, hz, h5⟩ := exists_lower_bid (continuousOn_lossWeight n)
    (continuousOn_lossWeight (n + 1)) (lossWeight_pos n) (lossWeight_pos (n + 1)) (by norm_num)
    h1 h2 h4
  have hz1 : 1 / 2 < z := h1.trans_le hz.1
  have hz2 : z < 1 := hz.2.trans_lt h3
  refine ⟨z, hz1, hz2, ?_⟩
  rw [(numberBid_eq (k + 1) hz1.le hz2).2, (numberBid_eq k hz1.le hz2).2, hn1, ← hn]
  linarith

end Krishna.Asymmetries

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Problem 8.3: a second-price auction without a monotone equilibrium

Krishna, *Auction Theory*, p. 126. There are three bidders and each has a low or a high signal:
`X₁ ∈ {1, 2}`, `X₂ ∈ {0, 4}`, `X₃ ∈ {0, 3}`. The signals of bidders 1 and 3 are perfectly
correlated and equally likely to be low or high. Bidder 2's signal is independent of them and is low
with probability `p`. The values are `V₁ = X₁ + X₂`, `V₂ = X₂` and `V₃ = X₃`.

* `problem_8_3_affiliated`: the signals are affiliated.
* `problem_8_3`: for `2/3 < p < 1` no equilibrium in undominated strategies is increasing, even in
  the weak sense. Bidder 1 bids more than `4` with the low signal and less than `3` with the high
  one (`problem_8_3_bids`).
* `problem_8_3_equilibrium`: there are undominated equilibria, which are not increasing.
* `problem_8_3_sharp`: for `0 < p ≤ 2/3` there is an increasing one.

Signals are coded as `false` (low) and `true` (high). A negative bid means that the bidder stays
out.
-/

namespace Krishna.Asymmetries

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-! ### The signals -/

/-- The signal profile in which bidders 1 and 3 have the signal `s` and bidder 2 the signal `t`. -/
def pairedProfile (s t : Bool) : Fin 3 → Bool := ![s, t, s]

/-- The signals `X₁ ∈ {1, 2}`, `X₂ ∈ {0, 4}`, `X₃ ∈ {0, 3}` as numbers. -/
noncomputable def signalLevel (i : Fin 3) (s : Bool) : ℝ :=
  if i = 0 then if s then 2 else 1 else if i = 1 then if s then 4 else 0 else if s then 3 else 0

/-- The larger code is the larger signal. -/
theorem signalLevel_strictMono (i : Fin 3) : StrictMono (signalLevel i) := by
  intro s t h
  obtain ⟨rfl, rfl⟩ : s = false ∧ t = true := by revert s t; decide
  fin_cases i <;> norm_num [signalLevel]

/-- The probability of a signal profile. -/
noncomputable def pairedMass (p : ℝ) (x : Fin 3 → Bool) : ℝ :=
  if x 0 = x 2 then 1 / 2 * (if x 1 then 1 - p else p) else 0

/-- **Problem 8.3 (a)** (Krishna, p. 126): the signals are affiliated. -/
theorem problem_8_3_affiliated {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : Affiliated (pairedMass p) := by
  have h2 : 0 ≤ 1 - p := sub_nonneg.2 h1
  have h3 := mul_nonneg h0 h2
  intro x y
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, x = ![a, b, c] :=
    ⟨x 0, x 1, x 2, by funext i; fin_cases i <;> rfl⟩
  obtain ⟨a', b', c', rfl⟩ : ∃ a b c, y = ![a, b, c] :=
    ⟨y 0, y 1, y 2, by funext i; fin_cases i <;> rfl⟩
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;>
    simp [pairedMass] <;> nlinarith

/-- The law that is `A` with probability `q` and `B` with probability `1 - q`. -/
noncomputable def coinLaw {α : Type*} [MeasurableSpace α] (q : ℝ) (A B : Measure α) : Measure α :=
  ENNReal.ofReal q • A + ENNReal.ofReal (1 - q) • B

theorem ofReal_add_compl {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    ENNReal.ofReal q + ENNReal.ofReal (1 - q) = 1 := by
  rw [← ENNReal.ofReal_add h0 (sub_nonneg.2 h1), add_sub_cancel, ENNReal.ofReal_one]

theorem isProbabilityMeasure_coinLaw {α : Type*} [MeasurableSpace α] {q : ℝ} (h0 : 0 ≤ q)
    (h1 : q ≤ 1) (A B : Measure α) [IsProbabilityMeasure A] [IsProbabilityMeasure B] :
    IsProbabilityMeasure (coinLaw q A B) := ⟨by
  simp only [coinLaw, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ofReal_add_compl h0 h1⟩

theorem integral_coinLaw {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Finite α]
    {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (a b : α) (g : α → ℝ) :
    ∫ x, g x ∂(coinLaw q (Measure.dirac a) (Measure.dirac b)) = q * g a + (1 - q) * g b := by
  rw [coinLaw, integral_add_measure
    ((Integrable.of_finite (μ := Measure.dirac a)).smul_measure ENNReal.ofReal_ne_top)
    ((Integrable.of_finite (μ := Measure.dirac b)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (sub_nonneg.2 h1), smul_eq_mul, smul_eq_mul]

/-- The joint law of the signals. -/
noncomputable def pairedPrior (p : ℝ) : Measure (Fin 3 → Bool) :=
  coinLaw (1 / 2)
    (coinLaw p (Measure.dirac (pairedProfile false false))
      (Measure.dirac (pairedProfile false true)))
    (coinLaw p (Measure.dirac (pairedProfile true false))
      (Measure.dirac (pairedProfile true true)))

/-- The conditional law of the signals given a bidder's own signal: bidders 1 and 3 know each
other's signal and nothing about bidder 2's; bidder 2 knows nothing about the others'. -/
noncomputable def pairedPosterior (p : ℝ) (i : Fin 3) (s : Bool) : Measure (Fin 3 → Bool) :=
  if i = 1 then coinLaw (1 / 2) (Measure.dirac (pairedProfile false s))
    (Measure.dirac (pairedProfile true s))
  else coinLaw p (Measure.dirac (pairedProfile s false)) (Measure.dirac (pairedProfile s true))

/-- The prior has the stated probabilities. -/
theorem pairedPrior_singleton {p : ℝ} (h1 : p ≤ 1) (x : Fin 3 → Bool) :
    pairedPrior p {x} = ENNReal.ofReal (pairedMass p x) := by
  have h2 : 0 ≤ 1 - p := sub_nonneg.2 h1
  have e : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, x = ![a, b, c] :=
    ⟨x 0, x 1, x 2, by funext i; fin_cases i <;> rfl⟩
  simp only [pairedPrior, coinLaw, e, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton _), pairedProfile, Set.indicator_apply,
    Set.mem_singleton_iff, Pi.one_apply, pairedMass]
  cases a <;> cases b <;> cases c <;>
    simp [ENNReal.ofReal_mul]

/-- The information structure of Problem 8.3. -/
noncomputable def pairedSignals (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    SignalStructure fun _ : Fin 3 => Bool where
  prior := pairedPrior p
  prior_prob := by
    have := isProbabilityMeasure_coinLaw h0 h1 (Measure.dirac (pairedProfile false false))
      (Measure.dirac (pairedProfile false true))
    have := isProbabilityMeasure_coinLaw h0 h1 (Measure.dirac (pairedProfile true false))
      (Measure.dirac (pairedProfile true true))
    exact isProbabilityMeasure_coinLaw (by norm_num) (by norm_num) _ _
  post i := ⟨pairedPosterior p i, measurable_of_finite _⟩
  post_spec i := {
    markov := ⟨fun s => by
      change IsProbabilityMeasure (pairedPosterior p i s)
      unfold pairedPosterior
      split_ifs
      · exact isProbabilityMeasure_coinLaw (by norm_num) (by norm_num) _ _
      · exact isProbabilityMeasure_coinLaw h0 h1 _ _⟩
    own := fun s => by
      change ∀ᵐ x ∂(pairedPosterior p i s), x i = s
      have hd : ∀ y : Fin 3 → Bool, y i = s → ∀ᵐ x ∂(Measure.dirac y), x i = s := fun y hy => by
        rw [ae_dirac_eq]; exact hy
      have hc : ∀ (q : ℝ) (y z : Fin 3 → Bool), y i = s → z i = s →
          ∀ᵐ x ∂(coinLaw q (Measure.dirac y) (Measure.dirac z)), x i = s := fun q y z hy hz =>
        ae_add_measure_iff.2 ⟨Measure.ae_smul_measure (hd y hy) _,
          Measure.ae_smul_measure (hd z hz) _⟩
      unfold pairedPosterior
      split_ifs with hi
      · subst hi; exact hc _ _ _ rfl rfl
      · refine hc _ _ _ ?_ ?_ <;> (fin_cases i <;> first | rfl | exact absurd rfl hi)
    average := by
      ext s hs
      have hp := ofReal_add_compl h0 h1
      have hh := ofReal_add_compl (q := 1 / 2) (by norm_num) (by norm_num)
      have hm : ∀ f : Bool → ENNReal, Measurable f := fun f => measurable_of_finite f
      have hm' : ∀ f : (Fin 3 → Bool) → ENNReal, Measurable f := fun f => measurable_of_finite f
      rw [Measure.bind_apply hs (ProbabilityTheory.Kernel.aemeasurable _),
        lintegral_map (hm _) (measurable_pi_apply i)]
      change ∫⁻ x, pairedPosterior p i (x i) s ∂(pairedPrior p) = _
      simp only [pairedPrior, coinLaw, lintegral_add_measure, lintegral_smul_measure,
        lintegral_dirac, smul_eq_mul, Measure.add_apply, Measure.smul_apply]
      by_cases hi : i = 1
      · subst hi
        simp only [pairedPosterior, ↓reduceIte, coinLaw, Measure.add_apply, Measure.smul_apply,
          smul_eq_mul]
        change ENNReal.ofReal (1 / 2) * (ENNReal.ofReal p * (ENNReal.ofReal (1 / 2) *
            Measure.dirac (pairedProfile false false) s + ENNReal.ofReal (1 - 1 / 2) *
              Measure.dirac (pairedProfile true false) s) + ENNReal.ofReal (1 - p) *
            (ENNReal.ofReal (1 / 2) * Measure.dirac (pairedProfile false true) s +
              ENNReal.ofReal (1 - 1 / 2) * Measure.dirac (pairedProfile true true) s)) +
          ENNReal.ofReal (1 - 1 / 2) * (ENNReal.ofReal p * (ENNReal.ofReal (1 / 2) *
            Measure.dirac (pairedProfile false false) s + ENNReal.ofReal (1 - 1 / 2) *
              Measure.dirac (pairedProfile true false) s) + ENNReal.ofReal (1 - p) *
            (ENNReal.ofReal (1 / 2) * Measure.dirac (pairedProfile false true) s +
              ENNReal.ofReal (1 - 1 / 2) * Measure.dirac (pairedProfile true true) s)) = _
        rw [← add_mul, hh]
        ring
      · have e : ∀ a b, pairedPosterior p i (pairedProfile a b i) s =
            ENNReal.ofReal p * Measure.dirac (pairedProfile a false) s +
              ENNReal.ofReal (1 - p) * Measure.dirac (pairedProfile a true) s := fun a b => by
          have : pairedProfile a b i = a := by
            fin_cases i <;> first | rfl | exact absurd rfl hi
          rw [this, pairedPosterior, ite_eq_right hi]
          rfl
        simp only [e, ← add_mul, hp, one_mul] }

/-! ### The auction -/

/-- The values `V₁ = X₁ + X₂`, `V₂ = X₂`, `V₃ = X₃`. -/
noncomputable def pairedValue (i : Fin 3) (x : Fin 3 → Bool) : ℝ :=
  signalLevel i (x i) + if i = 0 then signalLevel 1 (x 1) else 0

theorem signalLevel_zero (s : Bool) : signalLevel 0 s = 1 ∨ signalLevel 0 s = 2 := by
  cases s <;> norm_num [signalLevel]

theorem pairedValue_zero (x : Fin 3 → Bool) : (x 1 = false → pairedValue 0 x = signalLevel 0 (x 0))
    ∧ (x 1 = true → pairedValue 0 x = signalLevel 0 (x 0) + 4) := by
  constructor <;> intro h
  · simp only [pairedValue, ↓reduceIte, h]; norm_num [signalLevel]
  · simp only [pairedValue, ↓reduceIte, h]; norm_num [signalLevel]

/-- The second-price auction of Problem 8.3. -/
noncomputable def pairedAuction (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IncompleteGame (fun _ : Fin 3 => ℝ) (fun _ : Fin 3 => Bool) where
  signals := pairedSignals p h0 h1
  payoff i b x := (secondPrice (Fin 3) 0).payoff b i (pairedValue i x)

/-- The payoff from the bid `b` when the others bid `a`. -/
noncomputable def bidPayoff (a : Fin 3 → ℝ) (i : Fin 3) (b v : ℝ) : ℝ :=
  (secondPrice (Fin 3) 0).payoff (Function.update a i b) i v

theorem bidPayoff_win {a : Fin 3 → ℝ} {i : Fin 3} {b : ℝ} (v : ℝ)
    (h : max 0 (highestRival a i) < b) : bidPayoff a i b v = v - max 0 (highestRival a i) := by
  rw [bidPayoff, secondPrice_payoff, highestRival_update, winProb_of_forall_lt, one_mul]
  · rw [Function.update_self]; exact ((le_max_left _ _).trans_lt h).le
  · intro j hj
    rw [Function.update_self, Function.update_of_ne hj]
    exact (le_highestRival a hj).trans_lt ((le_max_right _ _).trans_lt h)

theorem bidPayoff_lose {a : Fin 3 → ℝ} {i : Fin 3} {b : ℝ} (v : ℝ)
    (h : b < max 0 (highestRival a i)) : bidPayoff a i b v = 0 := by
  rw [bidPayoff, secondPrice_payoff]
  rcases lt_max_iff.1 h with h | h
  · rw [winProb_of_lt_reserve (by rwa [Function.update_self]), zero_mul]
  · obtain ⟨j, hj, hjb⟩ := exists_highestRival_eq a i
    rw [winProb_of_lt (j := j) (by
      rw [Function.update_self, Function.update_of_ne hj, ← hjb]; exact h), zero_mul]

/-- In general the payoff is a fraction of the gain from winning; the fraction is positive for a
highest bid and at most `1/2` in a tie. -/
theorem bidPayoff_eq (a : Fin 3 → ℝ) (i : Fin 3) (b : ℝ) : ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1 ∧
    (max 0 (highestRival a i) ≤ b → 0 < w) ∧ (b ≤ highestRival a i → w ≤ 1 / 2) ∧
      ∀ v, bidPayoff a i b v = w * (v - max 0 (highestRival a i)) := by
  refine ⟨winProb 0 (Function.update a i b) i, winProb_nonneg _ _ _, winProb_le_one _ _ _,
    fun h => ?_, fun h => ?_, fun v => ?_⟩
  · refine winProb_pos_iff.2 (mem_winners.2 ⟨?_, fun j => ?_⟩)
    · rw [Function.update_self]; exact (le_max_left _ _).trans h
    · by_cases hj : j = i
      · rw [hj]
      · rw [Function.update_self, Function.update_of_ne hj]
        exact (le_highestRival a hj).trans ((le_max_right _ _).trans h)
  · by_cases hi : i ∈ winners 0 (Function.update a i b)
    · obtain ⟨j, hj, hjb⟩ := exists_highestRival_eq a i
      have h1 := mem_winners.1 hi
      rw [Function.update_self] at h1
      have h2 : j ∈ winners 0 (Function.update a i b) := by
        refine mem_winners.2 ⟨?_, fun l => ?_⟩ <;> rw [Function.update_of_ne hj, ← hjb]
        · exact h1.1.trans h
        · exact (h1.2 l).trans h
      have h3 : 2 ≤ (winners 0 (Function.update a i b)).card :=
        Finset.one_lt_card.2 ⟨i, hi, j, h2, hj.symm⟩
      rw [winProb_of_mem hi, one_div]
      exact inv_anti₀ two_pos (by exact_mod_cast h3)
    · rw [winProb_of_notMem hi]; norm_num
  · rw [bidPayoff, secondPrice_payoff, highestRival_update]

theorem highestRival_zero (a : Fin 3 → ℝ) : highestRival a 0 = max (a 1) (a 2) := by
  refine le_antisymm ((highestRival_le_iff _ _ _).2 fun l hl => ?_)
    (max_le (le_highestRival a (by decide)) (le_highestRival a (by decide)))
  obtain rfl | rfl : l = 1 ∨ l = 2 := by omega
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem highestRival_const (m : ℝ) (i : Fin 3) : highestRival (fun _ : Fin 3 => m) i = m :=
  (exists_highestRival_eq (fun _ : Fin 3 => m) i).elim fun _ h => h.2

/-! ### Undominated strategies -/

/-- Bids of bidders 2 and 3 in undominated strategies: their value, except that a bidder with the
value zero may stay out. -/
theorem problem_8_3_undominated {p : ℝ} {h0 : 0 ≤ p} {h1 : p ≤ 1} {i : Fin 3} (hi : i ≠ 0)
    {β : Bool → ℝ} (h : (pairedAuction p h0 h1).IsUndominated i β) (s : Bool) :
    β s = signalLevel i s ∨ (signalLevel i s = 0 ∧ β s < 0) := by
  classical
  have hv : ∀ x, pairedValue i x = signalLevel i (x i) := fun x => by simp [pairedValue, hi]
  have hv0 : 0 ≤ signalLevel i s := by
    unfold signalLevel; split_ifs <;> norm_num
  by_contra hc
  push Not at hc
  refine h ⟨Function.update β s (signalLevel i s), fun x a => ?_, ?_⟩
  · change (secondPrice (Fin 3) 0).payoff _ _ (pairedValue i x) ≤
      (secondPrice (Fin 3) 0).payoff _ _ (pairedValue i x)
    by_cases hx : x i = s
    · rw [hx, Function.update_self, hv, hx]
      exact secondPrice_payoff_le_self 0 a i _ _
    · rw [Function.update_of_ne hx]
  · rcases lt_or_ge (β s) 0 with hb | hb
    · have hpos : 0 < signalLevel i s :=
        lt_of_le_of_ne hv0 fun he => absurd (hc.2 he.symm) (not_le.2 hb)
      refine ⟨fun _ => s, fun _ => signalLevel i s / 2, ?_⟩
      change bidPayoff _ i _ (pairedValue i _) < bidPayoff _ i _ (pairedValue i _)
      rw [Function.update_self, hv, bidPayoff_lose _ (hb.trans_le (le_max_left _ _)),
        bidPayoff_win _ (by rw [highestRival_const, max_eq_right (by linarith)]; linarith),
        highestRival_const, max_eq_right (by linarith)]
      linarith
    · refine ⟨fun _ => s, fun _ => (β s + signalLevel i s) / 2, ?_⟩
      change (secondPrice (Fin 3) 0).payoff _ _ (pairedValue i _) <
        (secondPrice (Fin 3) 0).payoff _ _ (pairedValue i _)
      rw [Function.update_self, hv]
      exact secondPrice_payoff_lt_self hv0 hb hc.1 i

/-- Bidding one's value is undominated for bidders 2 and 3. -/
theorem undominated_value {p : ℝ} {h0 : 0 ≤ p} {h1 : p ≤ 1} {i : Fin 3} (hi : i ≠ 0) :
    (pairedAuction p h0 h1).IsUndominated i (signalLevel i) := by
  rintro ⟨α, -, x, a, hlt⟩
  refine absurd hlt (not_lt.2 ?_)
  change (secondPrice (Fin 3) 0).payoff _ _ (pairedValue i x) ≤
    (secondPrice (Fin 3) 0).payoff _ _ (pairedValue i x)
  have hv : pairedValue i x = signalLevel i (x i) := by simp [pairedValue, hi]
  rw [hv]
  exact secondPrice_payoff_le_self 0 a i _ _

/-- A strategy of bidder 1 is undominated if every bid is between the lowest and the highest value
that is possible given the signal, `X₁` and `X₁ + 4`. -/
theorem undominated_bidder_one {p : ℝ} {h0 : 0 ≤ p} {h1 : p ≤ 1} {β : Bool → ℝ}
    (h : ∀ s, signalLevel 0 s ≤ β s ∧ β s ≤ signalLevel 0 s + 4) :
    (pairedAuction p h0 h1).IsUndominated 0 β := by
  rintro ⟨α, hall, x, a, hlt⟩
  have hne : α (x 0) ≠ β (x 0) := fun he => by rw [he] at hlt; exact lt_irrefl _ hlt
  have hs : 1 ≤ signalLevel 0 (x 0) := by
    rcases signalLevel_zero (x 0) with h | h <;> rw [h]; norm_num
  have h2 := h (x 0)
  have hv := (pairedValue_zero ![x 0, false, x 0]).1 rfl
  have hv' := (pairedValue_zero ![x 0, true, x 0]).2 rfl
  change _ = signalLevel 0 (x 0) at hv
  change _ = signalLevel 0 (x 0) + 4 at hv'
  have hle : ∀ t m, bidPayoff (fun _ => m) 0 (β (x 0)) (pairedValue 0 ![x 0, t, x 0]) ≤
      bidPayoff (fun _ => m) 0 (α (x 0)) (pairedValue 0 ![x 0, t, x 0]) := fun t m =>
    hall ![x 0, t, x 0] fun _ => m
  rcases lt_or_gt_of_ne hne with hc | hc
  · obtain ⟨m, hm1, hm2⟩ := exists_between (max_lt hc (by linarith : 0 < β (x 0)))
    have hm : max 0 (highestRival (fun _ : Fin 3 => m) 0) = m := by
      rw [highestRival_const, max_eq_right ((le_max_right _ _).trans hm1.le)]
    have h3 := hle true m
    rw [bidPayoff_win _ (by rwa [hm]), bidPayoff_lose _ (by
      rw [hm]; exact (le_max_left _ _).trans_lt hm1), hm, hv'] at h3
    linarith
  · obtain ⟨m, hm1, hm2⟩ := exists_between hc
    have hm : max 0 (highestRival (fun _ : Fin 3 => m) 0) = m := by
      rw [highestRival_const, max_eq_right (by linarith)]
    have h3 := hle false m
    rw [bidPayoff_lose _ (by rwa [hm]), bidPayoff_win _ (by rwa [hm]), hm, hv] at h3
    linarith

/-! ### Bidder 1's problem -/

/-- Bidder 1's expected payoff: his signal reveals `X₃`, and `X₂` is low with probability `p`. -/
theorem pairedAuction_interim {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (β : Fin 3 → Bool → ℝ) (s : Bool)
    (b : ℝ) : (pairedAuction p h0 h1).interim β 0 s b =
      p * bidPayoff (playAt β (pairedProfile s false)) 0 b (signalLevel 0 s) +
        (1 - p) * bidPayoff (playAt β (pairedProfile s true)) 0 b (signalLevel 0 s + 4) := by
  have e : (pairedAuction p h0 h1).interim β 0 s b =
      ∫ x, (pairedAuction p h0 h1).devPayoff β 0 b x ∂(coinLaw p
        (Measure.dirac (pairedProfile s false)) (Measure.dirac (pairedProfile s true))) := rfl
  rw [e, integral_coinLaw h0 h1]
  have e1 : signalLevel 0 s = pairedValue 0 (pairedProfile s false) :=
    ((pairedValue_zero (pairedProfile s false)).1 rfl).symm
  have e2 : signalLevel 0 s + 4 = pairedValue 0 (pairedProfile s true) :=
    ((pairedValue_zero (pairedProfile s true)).2 rfl).symm
  rw [e2, e1]
  rfl

/-- The highest competing bids against bidder 1 when bidders 2 and 3 use undominated strategies. -/
theorem competing_bids {β : Fin 3 → Bool → ℝ} (h : ∀ i, i ≠ 0 → ∀ s,
    β i s = signalLevel i s ∨ (signalLevel i s = 0 ∧ β i s < 0)) :
    max 0 (highestRival (playAt β (pairedProfile false false)) 0) = 0 ∧
      highestRival (playAt β (pairedProfile false true)) 0 = 4 ∧
      highestRival (playAt β (pairedProfile true false)) 0 = 3 ∧
      highestRival (playAt β (pairedProfile true true)) 0 = 4 := by
  have a1 : β 1 false ≤ 0 := by
    rcases h 1 (by decide) false with h | h
    · rw [h]; norm_num [signalLevel]
    · exact h.2.le
  have a2 : β 2 false ≤ 0 := by
    rcases h 2 (by decide) false with h | h
    · rw [h]; norm_num [signalLevel]
    · exact h.2.le
  have a3 : β 1 true = 4 := by
    rcases h 1 (by decide) true with h | h
    · rw [h]; norm_num [signalLevel]
    · exact absurd h.1 (by norm_num [signalLevel])
  have a4 : β 2 true = 3 := by
    rcases h 2 (by decide) true with h | h
    · rw [h]; norm_num [signalLevel]
    · exact absurd h.1 (by norm_num [signalLevel])
  simp only [highestRival_zero]
  change max 0 (max (β 1 false) (β 2 false)) = 0 ∧ max (β 1 true) (β 2 false) = 4 ∧
    max (β 1 false) (β 2 true) = 3 ∧ max (β 1 true) (β 2 true) = 4
  rw [a3, a4]
  exact ⟨max_eq_left (max_le a1 a2), max_eq_left (by linarith), max_eq_right (by linarith),
    max_eq_left (by norm_num)⟩

/-- **Bidder 1's bids**: in an equilibrium with undominated strategies of bidders 2 and 3 and
`2/3 < p < 1`, bidder 1 bids more than `4` with the low signal and less than `3` with the high
signal. -/
theorem problem_8_3_bids {p : ℝ} (hp : 2 / 3 < p) (hp1 : p < 1) (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {β : Fin 3 → Bool → ℝ} (hβ : (pairedAuction p h0 h1).IsBNE β)
    (hu : ∀ i, i ≠ 0 → (pairedAuction p h0 h1).IsUndominated i (β i)) :
    4 < β 0 false ∧ β 0 true < 3 := by
  obtain ⟨m1, m2, m3, m4⟩ := competing_bids fun i hi s => problem_8_3_undominated hi (hu i hi) s
  have hq : 0 < 1 - p := by linarith
  constructor
  · by_contra hc
    push Not at hc
    have h2 := hβ 0 false 5
    rw [pairedAuction_interim, pairedAuction_interim, bidPayoff_win _ (by rw [m1]; norm_num),
      bidPayoff_win _ (by rw [m2]; norm_num), m1, m2] at h2
    obtain ⟨w, w0, w1, -, -, hw⟩ :=
      bidPayoff_eq (playAt β (pairedProfile false false)) 0 (β 0 false)
    obtain ⟨w', w0', -, -, w2', hw'⟩ :=
      bidPayoff_eq (playAt β (pairedProfile false true)) 0 (β 0 false)
    have w3 := w2' (by rw [m2]; exact hc)
    rw [hw, hw', m1, m2] at h2
    norm_num [signalLevel] at h2
    nlinarith
  · by_contra hc
    push Not at hc
    have h2 := hβ 0 true (-1)
    rw [pairedAuction_interim, pairedAuction_interim, bidPayoff_lose _ (by rw [m3]; norm_num),
      bidPayoff_lose _ (by rw [m4]; norm_num)] at h2
    obtain ⟨w, w0, w1, wp, -, hw⟩ :=
      bidPayoff_eq (playAt β (pairedProfile true false)) 0 (β 0 true)
    have hwp := wp (by rw [m3]; exact max_le (by linarith) hc)
    rcases hc.lt_or_eq with h3 | h3
    · obtain ⟨w', w0', w1', -, -, hw'⟩ :=
        bidPayoff_eq (playAt β (pairedProfile true true)) 0 (β 0 true)
      rw [bidPayoff_win _ (by rw [m3]; exact max_lt (by linarith) h3), hw', m3, m4] at h2
      norm_num [signalLevel] at h2
      nlinarith
    · rw [hw, bidPayoff_lose _ (by rw [m4, ← h3]; norm_num), m3] at h2
      norm_num [signalLevel] at h2
      nlinarith

/-- **Problem 8.3 (b)** (Krishna, p. 126): for `2/3 < p < 1` there is no equilibrium in pure
strategies such that the strategies are increasing and undominated. This holds even if "increasing"
only means nondecreasing. -/
theorem problem_8_3 {p : ℝ} (hp : 2 / 3 < p) (hp1 : p < 1) :
    ¬ ∃ β : Fin 3 → Bool → ℝ, (∀ i, Monotone (β i)) ∧
      (pairedAuction p (by linarith) hp1.le).IsUndominatedEq β := by
  rintro ⟨β, hm, hβ, hu⟩
  have h := problem_8_3_bids hp hp1 _ _ hβ fun i _ => hu i
  have h2 := hm 0 (Bool.false_le true)
  linarith [h.1, h.2]

/-! ### Equilibria -/

/-- Bidders 2 and 3 bid their values; bidder 1 bids `l` with the low and `h` with the high
signal. -/
noncomputable def pairedBids (l h : ℝ) (i : Fin 3) (s : Bool) : ℝ :=
  if i = 0 then if s then h else l else signalLevel i s

theorem pairedBids_isBNE {p l h : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hl : 4 < l)
    (hh : (h < 3 ∧ 2 / 3 ≤ p) ∨ (4 < h ∧ p ≤ 2 / 3)) :
    (pairedAuction p h0 h1).IsBNE (pairedBids l h) := by
  intro i s b
  by_cases hi : i = 0
  · subst hi
    obtain ⟨m1, m2, m3, m4⟩ := competing_bids (β := pairedBids l h) fun i hi s =>
      Or.inl (by simp only [pairedBids, hi, ↓reduceIte])
    have hq : 0 ≤ 1 - p := by linarith
    rw [pairedAuction_interim, pairedAuction_interim]
    cases s
    · have e : pairedBids l h 0 false = l := by simp [pairedBids]
      rw [e, bidPayoff_win (b := l) _ (by rw [m1]; linarith),
        bidPayoff_win (b := l) _ (by rw [m2]; exact max_lt (by linarith) hl)]
      obtain ⟨w, w0, w1, -, -, hw⟩ := bidPayoff_eq (playAt (pairedBids l h)
        (pairedProfile false false)) 0 b
      obtain ⟨w', w0', w1', -, -, hw'⟩ := bidPayoff_eq (playAt (pairedBids l h)
        (pairedProfile false true)) 0 b
      rw [hw, hw', m1, m2]
      norm_num [signalLevel]
      nlinarith
    · have e : pairedBids l h 0 true = h := by simp [pairedBids]
      rw [e]
      -- the payoff of an arbitrary bid is at most `max 0 (2 - 3 p)`
      have hbd : p * bidPayoff (playAt (pairedBids l h) (pairedProfile true false)) 0 b
          (signalLevel 0 true) + (1 - p) * bidPayoff (playAt (pairedBids l h)
            (pairedProfile true true)) 0 b (signalLevel 0 true + 4) ≤ max 0 (2 - 3 * p) := by
        rcases lt_or_ge 3 b with hb | hb
        · obtain ⟨w', w0', w1', -, -, hw'⟩ := bidPayoff_eq (playAt (pairedBids l h)
            (pairedProfile true true)) 0 b
          rw [bidPayoff_win _ (by rw [m3]; exact max_lt (by linarith) hb), hw', m3, m4]
          refine le_trans ?_ (le_max_right _ _)
          norm_num [signalLevel]
          nlinarith
        · obtain ⟨w, w0, w1, -, -, hw⟩ := bidPayoff_eq (playAt (pairedBids l h)
            (pairedProfile true false)) 0 b
          rw [hw, bidPayoff_lose _ (by rw [m4]; exact lt_max_of_lt_right (by linarith)), m3]
          refine le_trans ?_ (le_max_left _ _)
          norm_num [signalLevel]
          nlinarith
      refine hbd.trans ?_
      rcases hh with ⟨hh, hp⟩ | ⟨hh, hp⟩
      · rw [bidPayoff_lose _ (by rw [m3]; exact lt_max_of_lt_right hh),
          bidPayoff_lose _ (by rw [m4]; exact lt_max_of_lt_right (by linarith))]
        rw [max_eq_left (by linarith)]
        simp
      · rw [bidPayoff_win _ (by rw [m3]; exact max_lt (by linarith) (by linarith)),
          bidPayoff_win _ (by rw [m4]; exact max_lt (by linarith) hh), m3, m4,
          max_eq_right (by linarith)]
        norm_num [signalLevel]
        linarith
  · refine integral_mono_ae ?_ ?_ ?_
    · have := ((pairedAuction p h0 h1).post_spec i).markov
      exact Integrable.of_finite
    · have := ((pairedAuction p h0 h1).post_spec i).markov
      exact Integrable.of_finite
    · filter_upwards [((pairedAuction p h0 h1).post_spec i).own s] with x hx
      have hv : pairedValue i x = pairedBids l h i s := by simp [pairedValue, pairedBids, hi, hx]
      change (secondPrice (Fin 3) 0).payoff _ _ (pairedValue i x) ≤
        (secondPrice (Fin 3) 0).payoff _ _ (pairedValue i x)
      rw [hv]
      exact secondPrice_payoff_le_self 0 _ i _ _

theorem pairedBids_undominated {p l h : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hl : 1 ≤ l ∧ l ≤ 5)
    (hh : 2 ≤ h ∧ h ≤ 6) (i : Fin 3) :
    (pairedAuction p h0 h1).IsUndominated i (pairedBids l h i) := by
  by_cases hi : i = 0
  · subst hi
    refine undominated_bidder_one fun s => ?_
    cases s <;> norm_num [signalLevel, pairedBids] <;> constructor <;> linarith [hl.1, hl.2, hh.1,
      hh.2]
  · have e : pairedBids l h i = signalLevel i := by
      funext s; simp only [pairedBids, hi, ↓reduceIte]
    rw [e]
    exact undominated_value hi

/-- **There are undominated equilibria for `2/3 ≤ p ≤ 1`, but they are not increasing**: bidders 2
and 3 bid their values and bidder 1 bids `9/2` with the low and `5/2` with the high signal. -/
theorem problem_8_3_equilibrium {p : ℝ} (hp : 2 / 3 ≤ p) (h1 : p ≤ 1) :
    (pairedAuction p (by linarith) h1).IsUndominatedEq (pairedBids (9 / 2) (5 / 2)) ∧
      pairedBids (9 / 2) (5 / 2) 0 true < pairedBids (9 / 2) (5 / 2) 0 false :=
  ⟨⟨pairedBids_isBNE _ h1 (by norm_num) (Or.inl ⟨by norm_num, hp⟩),
    pairedBids_undominated _ h1 (by norm_num) (by norm_num)⟩, by norm_num [pairedBids]⟩

/-- **The bound `2/3` is sharp**: for `p ≤ 2/3` there is an undominated equilibrium with strictly
increasing strategies. Bidder 1 bids `9/2` with the low and `5` with the high signal. -/
theorem problem_8_3_sharp {p : ℝ} (h0 : 0 ≤ p) (hp : p ≤ 2 / 3) :
    (pairedAuction p h0 (by linarith)).IsUndominatedEq (pairedBids (9 / 2) 5) ∧
      ∀ i, StrictMono (pairedBids (9 / 2) 5 i) := by
  refine ⟨⟨pairedBids_isBNE h0 _ (by norm_num) (Or.inr ⟨by norm_num, hp⟩),
    pairedBids_undominated h0 _ (by norm_num) (by norm_num)⟩, fun i => ?_⟩
  by_cases hi : i = 0
  · subst hi
    intro s t h
    obtain ⟨rfl, rfl⟩ : s = false ∧ t = true := by revert s t; decide
    norm_num [pairedBids]
  · have e : pairedBids (9 / 2) 5 i = signalLevel i := by
      funext s; simp only [pairedBids, hi, ↓reduceIte]
    rw [e]
    exact signalLevel_strictMono i

end Krishna.Asymmetries

set_option linter.style.longLine false
#print axioms Krishna.Asymmetries.unitLaw
#print axioms Krishna.Asymmetries.isProbabilityMeasure_unitLaw
#print axioms Krishna.Asymmetries.unitSignals
#print axioms Krishna.Asymmetries.cubeLaw
#print axioms Krishna.Asymmetries.unitSignals_prior
#print axioms Krishna.Asymmetries.isProbabilityMeasure_cubeLaw
#print axioms Krishna.Asymmetries.integral_unitLaw
#print axioms Krishna.Asymmetries.ae_cubeLaw
#print axioms Krishna.Asymmetries.ae_unitLaw_mem
#print axioms Krishna.Asymmetries.ae_unitLaw_ne
#print axioms Krishna.Asymmetries.ae_cubeLaw_mem
#print axioms Krishna.Asymmetries.ae_cubeLaw_ne
#print axioms Krishna.Asymmetries.cubeLaw_eq_restrict
#print axioms Krishna.Asymmetries.cubeLaw_pos
#print axioms Krishna.Asymmetries.ae_cubeLaw_linear
#print axioms Krishna.Asymmetries.integrable_cubeLaw
#print axioms Krishna.Asymmetries.integral_cubeLaw_succ
#print axioms Krishna.Asymmetries.integral_cubeLaw_one
#print axioms Krishna.Asymmetries.integral_square
#print axioms Krishna.Asymmetries.integral_cube
#print axioms Krishna.Asymmetries.integral_of_cdf
#print axioms Krishna.Asymmetries.measurable_deviation
#print axioms Krishna.Asymmetries.integral_cut
#print axioms Krishna.Asymmetries.integral_quartic
#print axioms Krishna.Asymmetries.integral_eq_quartic
#print axioms Krishna.Asymmetries.integral_two_quartics
#print axioms Krishna.Asymmetries.integral_max
#print axioms Krishna.Asymmetries.Sig
#print axioms Krishna.Asymmetries.sigLow
#print axioms Krishna.Asymmetries.sigTop
#print axioms Krishna.Asymmetries.sigLow_le
#print axioms Krishna.Asymmetries.le_sigTop
#print axioms Krishna.Asymmetries.duelProfit
#print axioms Krishna.Asymmetries.duel
#print axioms Krishna.Asymmetries.secondPrice_two_payoff
#print axioms Krishna.Asymmetries.duelProfit_neg
#print axioms Krishna.Asymmetries.duelProfit_win
#print axioms Krishna.Asymmetries.duelProfit_lose
#print axioms Krishna.Asymmetries.duelProfit_tie
#print axioms Krishna.Asymmetries.duelProfit_le
#print axioms Krishna.Asymmetries.duelProfit_value
#print axioms Krishna.Asymmetries.duel_payoff_one
#print axioms Krishna.Asymmetries.duel_payoff_two
#print axioms Krishna.Asymmetries.duel_noRegret
#print axioms Krishna.Asymmetries.duel_interimIntegrable
#print axioms Krishna.Asymmetries.duelProfit_cap
#print axioms Krishna.Asymmetries.duelProfit_floor
#print axioms Krishna.Asymmetries.duelProfit_between
#print axioms Krishna.Asymmetries.duel_undominated_iff
#print axioms Krishna.Asymmetries.duel_undominated_iff_two
#print axioms Krishna.Asymmetries.claim_8_2_symmetric
#print axioms Krishna.Asymmetries.claim_8_2_never_drops
#print axioms Krishna.Asymmetries.claim_8_2_dominated
#print axioms Krishna.Asymmetries.claim_8_2_never_drops_dominated
#print axioms Krishna.Asymmetries.threeValue
#print axioms Krishna.Asymmetries.threeAuction
#print axioms Krishna.Asymmetries.linearBids
#print axioms Krishna.Asymmetries.measurable_linearBids
#print axioms Krishna.Asymmetries.measurable_threeValue
#print axioms Krishna.Asymmetries.example_8_1_dominant
#print axioms Krishna.Asymmetries.threeProfit
#print axioms Krishna.Asymmetries.measurable_threeProfit
#print axioms Krishna.Asymmetries.secondPrice_three_payoff
#print axioms Krishna.Asymmetries.threeAuction_interim_eq
#print axioms Krishna.Asymmetries.threePi
#print axioms Krishna.Asymmetries.threeAuction_interim
#print axioms Krishna.Asymmetries.example_8_1_payoff
#print axioms Krishna.Asymmetries.threeAuction_interim_neg
#print axioms Krishna.Asymmetries.example_8_1_best_reply
#print axioms Krishna.Asymmetries.example_8_1_equilibrium
#print axioms Krishna.Asymmetries.threePrice
#print axioms Krishna.Asymmetries.measurable_threePrice
#print axioms Krishna.Asymmetries.threePrice_le_iff
#print axioms Krishna.Asymmetries.priceCdf
#print axioms Krishna.Asymmetries.example_8_1_price_law
#print axioms Krishna.Asymmetries.example_8_1_revenue
#print axioms Krishna.Asymmetries.partner
#print axioms Krishna.Asymmetries.threeValuations
#print axioms Krishna.Asymmetries.threeValuations_v
#print axioms Krishna.Asymmetries.tablePlan
#print axioms Krishna.Asymmetries.example_8_1_table
#print axioms Krishna.Asymmetries.claim_8_1_break_even
#print axioms Krishna.Asymmetries.partner_cases
#print axioms Krishna.Asymmetries.threeValue_partner
#print axioms Krishna.Asymmetries.pathExit
#print axioms Krishna.Asymmetries.tablePlan_regular_common
#print axioms Krishna.Asymmetries.tablePlan_regular_private
#print axioms Krishna.Asymmetries.tablePlan_regular
#print axioms Krishna.Asymmetries.english_outcome_common
#print axioms Krishna.Asymmetries.english_outcome_private
#print axioms Krishna.Asymmetries.example_8_1_english_equilibrium
#print axioms Krishna.Asymmetries.example_8_1_english_noRegret
#print axioms Krishna.Asymmetries.englishPayment
#print axioms Krishna.Asymmetries.sum_englishPayment
#print axioms Krishna.Asymmetries.example_8_1_english_outcome
#print axioms Krishna.Asymmetries.integral_max'
#print axioms Krishna.Asymmetries.integral_payment_common
#print axioms Krishna.Asymmetries.integral_payment
#print axioms Krishna.Asymmetries.abs_ite_le
#print axioms Krishna.Asymmetries.integral_square_congr
#print axioms Krishna.Asymmetries.example_8_1_english_payments
#print axioms Krishna.Asymmetries.example_8_1_english_integrals
#print axioms Krishna.Asymmetries.example_8_1
#print axioms Krishna.Asymmetries.publicValue
#print axioms Krishna.Asymmetries.openAuction
#print axioms Krishna.Asymmetries.hiddenAuction
#print axioms Krishna.Asymmetries.cappedBids
#print axioms Krishna.Asymmetries.hiddenAuction_eq
#print axioms Krishna.Asymmetries.measurable_cappedBids
#print axioms Krishna.Asymmetries.measurable_publicValue
#print axioms Krishna.Asymmetries.lt_cappedBid_iff
#print axioms Krishna.Asymmetries.example_8_2_open
#print axioms Krishna.Asymmetries.example_8_2_hidden
#print axioms Krishna.Asymmetries.claim_8_2_two_thirds
#print axioms Krishna.Asymmetries.example_8_2_regret_printed_false
#print axioms Krishna.Asymmetries.secondPrice_two_revenue
#print axioms Krishna.Asymmetries.example_8_2_price
#print axioms Krishna.Asymmetries.integral_min_line
#print axioms Krishna.Asymmetries.example_8_2_conditional
#print axioms Krishna.Asymmetries.example_8_2_conditional_printed_false
#print axioms Krishna.Asymmetries.hiddenRevenue
#print axioms Krishna.Asymmetries.openRevenue
#print axioms Krishna.Asymmetries.example_8_2
#print axioms Krishna.Asymmetries.CommonValue
#print axioms Krishna.Asymmetries.CommonValue.mk
#print axioms Krishna.Asymmetries.CommonValue.nonneg
#print axioms Krishna.Asymmetries.CommonValue.left
#print axioms Krishna.Asymmetries.CommonValue.right
#print axioms Krishna.Asymmetries.CommonValue.meas
#print axioms Krishna.Asymmetries.CommonValue.mono
#print axioms Krishna.Asymmetries.commonValue_average
#print axioms Krishna.Asymmetries.commonBids
#print axioms Krishna.Asymmetries.commonBids_strictMono
#print axioms Krishna.Asymmetries.commonBids_symm
#print axioms Krishna.Asymmetries.ontoIso
#print axioms Krishna.Asymmetries.commonBids_noRegret
#print axioms Krishna.Asymmetries.example_8_3_bounds
#print axioms Krishna.Asymmetries.example_8_3_bounds_printed_false
#print axioms Krishna.Asymmetries.example_8_3
#print axioms Krishna.Asymmetries.example_8_3_asymmetric
#print axioms Krishna.Asymmetries.powerIso
#print axioms Krishna.Asymmetries.powerIso_apply
#print axioms Krishna.Asymmetries.example_8_3_continuum
#print axioms Krishna.Asymmetries.SymmetricValues
#print axioms Krishna.Asymmetries.SymmetricValues.mk
#print axioms Krishna.Asymmetries.SymmetricValues.nonneg
#print axioms Krishna.Asymmetries.SymmetricValues.own
#print axioms Krishna.Asymmetries.SymmetricValues.other
#print axioms Krishna.Asymmetries.SymmetricValues.cont
#print axioms Krishna.Asymmetries.SymmetricValues.crossing
#print axioms Krishna.Asymmetries.figureValue
#print axioms Krishna.Asymmetries.figureValue_symmetricValues
#print axioms Krishna.Asymmetries.gapBids
#print axioms Krishna.Asymmetries.gapBids_one_in
#print axioms Krishna.Asymmetries.gapBids_one_out
#print axioms Krishna.Asymmetries.gapBids_two_in
#print axioms Krishna.Asymmetries.gapBids_two_out
#print axioms Krishna.Asymmetries.SymmetricValues.mono
#print axioms Krishna.Asymmetries.not_mem_gap
#print axioms Krishna.Asymmetries.gapBids_inside
#print axioms Krishna.Asymmetries.gapBids_test
#print axioms Krishna.Asymmetries.gapBids_nonneg
#print axioms Krishna.Asymmetries.example_8_4
#print axioms Krishna.Asymmetries.sig_neBot_left
#print axioms Krishna.Asymmetries.sig_neBot_right
#print axioms Krishna.Asymmetries.example_8_4_discontinuous
#print axioms Krishna.Asymmetries.example_8_4_inefficient
#print axioms Krishna.Asymmetries.gapBids_undominated_iff
#print axioms Krishna.Asymmetries.example_8_4_undominated
#print axioms Krishna.Asymmetries.sigQuarter
#print axioms Krishna.Asymmetries.sigThreeQuarters
#print axioms Krishna.Asymmetries.example_8_4_dominated
#print axioms Krishna.Asymmetries.example_8_4_bounds_printed_false
#print axioms Krishna.Asymmetries.example_8_4_continuum
#print axioms Krishna.Asymmetries.firstPrice_two_payoff
#print axioms Krishna.Asymmetries.informedProfit
#print axioms Krishna.Asymmetries.uninformedProfit
#print axioms Krishna.Asymmetries.IsInformedEq
#print axioms Krishna.Asymmetries.informedProfit_eq
#print axioms Krishna.Asymmetries.uninformedProfit_eq
#print axioms Krishna.Asymmetries.informedBid
#print axioms Krishna.Asymmetries.uninformedLaw
#print axioms Krishna.Asymmetries.informedBid_eq
#print axioms Krishna.Asymmetries.informedBid_measurable
#print axioms Krishna.Asymmetries.isProbabilityMeasure_uninformedLaw
#print axioms Krishna.Asymmetries.equation_8_2
#print axioms Krishna.Asymmetries.informedProfit_eq_interim
#print axioms Krishna.Asymmetries.claim_8_3_informed_profit
#print axioms Krishna.Asymmetries.equation_8_3
#print axioms Krishna.Asymmetries.informedBid_of_ge
#print axioms Krishna.Asymmetries.uninformedProfit_informedBid
#print axioms Krishna.Asymmetries.uninformedLaw_support
#print axioms Krishna.Asymmetries.claim_8_3_zero_profit
#print axioms Krishna.Asymmetries.proposition_8_1
#print axioms Krishna.Asymmetries.claim_8_3_high_bids
#print axioms Krishna.Asymmetries.claim_8_3_winning
#print axioms Krishna.Asymmetries.integral_pos_of_ae_pos
#print axioms Krishna.Asymmetries.claim_8_3_same_as_private
#print axioms Krishna.Asymmetries.claim_8_3_signal
#print axioms Krishna.Asymmetries.claim_8_3_no_pure
#print axioms Krishna.Asymmetries.claim_8_3_pure_loss
#print axioms Krishna.Asymmetries.integral_inv_quartic
#print axioms Krishna.Asymmetries.integral_ite_le
#print axioms Krishna.Asymmetries.halfOpenSquare
#print axioms Krishna.Asymmetries.exclusionDens
#print axioms Krishna.Asymmetries.example_8_5_density
#print axioms Krishna.Asymmetries.exclusionDens_eq_zero
#print axioms Krishna.Asymmetries.one_le_inv_cube
#print axioms Krishna.Asymmetries.exclusionDens_nonneg
#print axioms Krishna.Asymmetries.measurable_exclusionDens
#print axioms Krishna.Asymmetries.example_8_5_affiliated
#print axioms Krishna.Asymmetries.lowFactor
#print axioms Krishna.Asymmetries.integral_exclusion_slice
#print axioms Krishna.Asymmetries.exclusionDens_low
#print axioms Krishna.Asymmetries.exclusionDens_high
#print axioms Krishna.Asymmetries.intervalIntegrable_exclusion
#print axioms Krishna.Asymmetries.integrable_exclusion_slice
#print axioms Krishna.Asymmetries.example_8_5_marginal
#print axioms Krishna.Asymmetries.exclusion_marginal_eq
#print axioms Krishna.Asymmetries.integrable_exclusionDens
#print axioms Krishna.Asymmetries.exclusionPair
#print axioms Krishna.Asymmetries.exclusionAuction
#print axioms Krishna.Asymmetries.example_8_5_truthful
#print axioms Krishna.Asymmetries.secondPrice_two_payment
#print axioms Krishna.Asymmetries.integral_exclusion_payment
#print axioms Krishna.Asymmetries.example_8_5_condCdf
#print axioms Krishna.Asymmetries.example_8_5_payment
#print axioms Krishna.Asymmetries.example_8_5_payment_split
#print axioms Krishna.Asymmetries.exclusionPayment
#print axioms Krishna.Asymmetries.integrable_payment_dens
#print axioms Krishna.Asymmetries.exclusionPayment_eq
#print axioms Krishna.Asymmetries.example_8_5_exAnte
#print axioms Krishna.Asymmetries.example_8_5_derivative
#print axioms Krishna.Asymmetries.example_8_5_derivative_printed_false
#print axioms Krishna.Asymmetries.example_8_5
#print axioms Krishna.Asymmetries.singleAbove
#print axioms Krishna.Asymmetries.aboveSide
#print axioms Krishna.Asymmetries.measurableSet_aboveSide
#print axioms Krishna.Asymmetries.measureReal_singleAbove
#print axioms Krishna.Asymmetries.independentLaw
#print axioms Krishna.Asymmetries.isProbabilityMeasure_marginal
#print axioms Krishna.Asymmetries.independentLaw_box
#print axioms Krishna.Asymmetries.affiliated_box_le
#print axioms Krishna.Asymmetries.claim_8_4_rarer
#print axioms Krishna.Asymmetries.allHigh
#print axioms Krishna.Asymmetries.measurableSet_allHigh
#print axioms Krishna.Asymmetries.clusterDens
#print axioms Krishna.Asymmetries.clusterDens_affiliated
#print axioms Krishna.Asymmetries.clusterDens_nonneg
#print axioms Krishna.Asymmetries.clusterLaw
#print axioms Krishna.Asymmetries.measurable_clusterDens
#print axioms Krishna.Asymmetries.clusterLaw_affiliated
#print axioms Krishna.Asymmetries.clusterLaw_real
#print axioms Krishna.Asymmetries.unitLaw_half
#print axioms Krishna.Asymmetries.cubeLaw_box
#print axioms Krishna.Asymmetries.isProbabilityMeasure_clusterLaw
#print axioms Krishna.Asymmetries.clusterLaw_marginal
#print axioms Krishna.Asymmetries.claim_8_4_rarer_printed_false
#print axioms Krishna.Asymmetries.splitSquare
#print axioms Krishna.Asymmetries.splitDens
#print axioms Krishna.Asymmetries.measurableSet_splitSquare
#print axioms Krishna.Asymmetries.example_8_6_affiliated
#print axioms Krishna.Asymmetries.splitTypes
#print axioms Krishna.Asymmetries.splitLow
#print axioms Krishna.Asymmetries.splitLow_le
#print axioms Krishna.Asymmetries.splitDens_slice
#print axioms Krishna.Asymmetries.integral_split_slice
#print axioms Krishna.Asymmetries.split_marginal
#print axioms Krishna.Asymmetries.splitPair
#print axioms Krishna.Asymmetries.splitAuction
#print axioms Krishna.Asymmetries.example_8_6_conditional
#print axioms Krishna.Asymmetries.grossProfit
#print axioms Krishna.Asymmetries.splitAuction_interim
#print axioms Krishna.Asymmetries.splitAuction_out
#print axioms Krishna.Asymmetries.claim_8_6_truthful
#print axioms Krishna.Asymmetries.grossProfit_bounds
#print axioms Krishna.Asymmetries.measurable_grossProfit
#print axioms Krishna.Asymmetries.abs_grossProfit_le
#print axioms Krishna.Asymmetries.intervalIntegrable_grossProfit
#print axioms Krishna.Asymmetries.integral_step
#print axioms Krishna.Asymmetries.claim_8_6_payoffs
#print axioms Krishna.Asymmetries.IsMonotonic
#print axioms Krishna.Asymmetries.IsMonotonic.mk
#print axioms Krishna.Asymmetries.IsMonotonic.enter
#print axioms Krishna.Asymmetries.IsMonotonic.out
#print axioms Krishna.Asymmetries.IsMonotonic.mono
#print axioms Krishna.Asymmetries.example_8_6
#print axioms Krishna.Asymmetries.upperEntry
#print axioms Krishna.Asymmetries.upperEntry_spec
#print axioms Krishna.Asymmetries.splitBid
#print axioms Krishna.Asymmetries.measurable_splitBid
#print axioms Krishna.Asymmetries.example_8_6_equilibrium
#print axioms Krishna.Asymmetries.example_8_6_monotonic
#print axioms Krishna.Asymmetries.measurable_diagonal
#print axioms Krishna.Asymmetries.sameValue
#print axioms Krishna.Asymmetries.sameValueAuction
#print axioms Krishna.Asymmetries.sameValueAuction_interim
#print axioms Krishna.Asymmetries.withEntryFee_payoff
#print axioms Krishna.Asymmetries.sameValue_revenue_le
#print axioms Krishna.Asymmetries.ae_sameValue
#print axioms Krishna.Asymmetries.claim_8_4_entry_fee
#print axioms Krishna.Asymmetries.loneEntry
#print axioms Krishna.Asymmetries.claim_8_4_entry_fee_equilibrium
#print axioms Krishna.Asymmetries.exclusionFeeAuction
#print axioms Krishna.Asymmetries.small_fee_entry
#print axioms Krishna.Asymmetries.exclusion_low_probability
#print axioms Krishna.Asymmetries.secondPrice_revenue_pair
#print axioms Krishna.Asymmetries.claim_8_4_small_fee
#print axioms Krishna.Asymmetries.excessValue
#print axioms Krishna.Asymmetries.excessValue_of_ge
#print axioms Krishna.Asymmetries.excessValue_of_le
#print axioms Krishna.Asymmetries.excessValue_bounds
#print axioms Krishna.Asymmetries.excessValue_mono
#print axioms Krishna.Asymmetries.measurable_excessValue
#print axioms Krishna.Asymmetries.excessModel
#print axioms Krishna.Asymmetries.excessModel_reduced
#print axioms Krishna.Asymmetries.excessModel_regular
#print axioms Krishna.Asymmetries.excessBid
#print axioms Krishna.Asymmetries.reserveStrategy
#print axioms Krishna.Asymmetries.reserveStrategy_of_lt
#print axioms Krishna.Asymmetries.reserveStrategy_of_ge
#print axioms Krishna.Asymmetries.equation_8_4
#print axioms Krishna.Asymmetries.excessBid_bounds
#print axioms Krishna.Asymmetries.excessBid_monotone
#print axioms Krishna.Asymmetries.excessBid_strict
#print axioms Krishna.Asymmetries.reserveStrategy_strictMonoOn
#print axioms Krishna.Asymmetries.deviation_le_mimic
#print axioms Krishna.Asymmetries.problem_8_1
#print axioms Krishna.Asymmetries.affiliated_mixture
#print axioms Krishna.Asymmetries.mixtureDens
#print axioms Krishna.Asymmetries.IsMixture
#print axioms Krishna.Asymmetries.IsMixture.mk
#print axioms Krishna.Asymmetries.IsMixture.same
#print axioms Krishna.Asymmetries.IsMixture.bounded
#print axioms Krishna.Asymmetries.IsMixture.aff
#print axioms Krishna.Asymmetries.IsMixture.left
#print axioms Krishna.Asymmetries.IsMixture.right
#print axioms Krishna.Asymmetries.integrable_prod_density
#print axioms Krishna.Asymmetries.mixtureModel
#print axioms Krishna.Asymmetries.mixture_private
#print axioms Krishna.Asymmetries.mixture_marg
#print axioms Krishna.Asymmetries.mixture_pairMass
#print axioms Krishna.Asymmetries.mixture_finiteAt
#print axioms Krishna.Asymmetries.mixture_types
#print axioms Krishna.Asymmetries.mixture_highestCdf
#print axioms Krishna.Asymmetries.mixture_hazard
#print axioms Krishna.Asymmetries.mixture_cdf_pos
#print axioms Krishna.Asymmetries.hasDerivAt_expCdf
#print axioms Krishna.Asymmetries.tendsto_expCdf_zero
#print axioms Krishna.Asymmetries.mem_unit_openSupport
#print axioms Krishna.Asymmetries.expDist
#print axioms Krishna.Asymmetries.expDist_f
#print axioms Krishna.Asymmetries.expDist_f_out
#print axioms Krishna.Asymmetries.expDist_F
#print axioms Krishna.Asymmetries.lowDist
#print axioms Krishna.Asymmetries.highDist
#print axioms Krishna.Asymmetries.likelihood
#print axioms Krishna.Asymmetries.highDist_f
#print axioms Krishna.Asymmetries.problem_8_2_affiliated
#print axioms Krishna.Asymmetries.numberMixture
#print axioms Krishna.Asymmetries.numberModel
#print axioms Krishna.Asymmetries.sumExp
#print axioms Krishna.Asymmetries.sumExp_pos
#print axioms Krishna.Asymmetries.lossWeight
#print axioms Krishna.Asymmetries.lossWeight_pos
#print axioms Krishna.Asymmetries.hasDerivAt_sumExp
#print axioms Krishna.Asymmetries.continuousAt_lossWeight
#print axioms Krishna.Asymmetries.numberModel_hazard
#print axioms Krishna.Asymmetries.continuousAt_hazard
#print axioms Krishna.Asymmetries.numberModel_types
#print axioms Krishna.Asymmetries.numberModel_hazard_int
#print axioms Krishna.Asymmetries.numberModel_regular
#print axioms Krishna.Asymmetries.numberModel_lossCdf
#print axioms Krishna.Asymmetries.numberBid
#print axioms Krishna.Asymmetries.problem_8_2_equilibrium
#print axioms Krishna.Asymmetries.numberBid_eq
#print axioms Krishna.Asymmetries.exists_lower_bid
#print axioms Krishna.Asymmetries.continuousOn_lossWeight
#print axioms Krishna.Asymmetries.lossWeight_drop
#print axioms Krishna.Asymmetries.hasDerivAt_log_lossWeight
#print axioms Krishna.Asymmetries.exists_drop
#print axioms Krishna.Asymmetries.exp_nineteen_bounds
#print axioms Krishna.Asymmetries.exists_drop_two_three
#print axioms Krishna.Asymmetries.mul_exp_neg_le
#print axioms Krishna.Asymmetries.log_twenty_bounds
#print axioms Krishna.Asymmetries.logWeight
#print axioms Krishna.Asymmetries.lossWeight_eq
#print axioms Krishna.Asymmetries.lossWeight_gain
#print axioms Krishna.Asymmetries.weighted_average_pos
#print axioms Krishna.Asymmetries.lossWeight_monotone
#print axioms Krishna.Asymmetries.average_bound_low
#print axioms Krishna.Asymmetries.average_bound_high
#print axioms Krishna.Asymmetries.lossWeight_average
#print axioms Krishna.Asymmetries.problem_8_2
#print axioms Krishna.Asymmetries.pairedProfile
#print axioms Krishna.Asymmetries.signalLevel
#print axioms Krishna.Asymmetries.signalLevel_strictMono
#print axioms Krishna.Asymmetries.pairedMass
#print axioms Krishna.Asymmetries.problem_8_3_affiliated
#print axioms Krishna.Asymmetries.coinLaw
#print axioms Krishna.Asymmetries.ofReal_add_compl
#print axioms Krishna.Asymmetries.isProbabilityMeasure_coinLaw
#print axioms Krishna.Asymmetries.integral_coinLaw
#print axioms Krishna.Asymmetries.pairedPrior
#print axioms Krishna.Asymmetries.pairedPosterior
#print axioms Krishna.Asymmetries.pairedPrior_singleton
#print axioms Krishna.Asymmetries.pairedSignals
#print axioms Krishna.Asymmetries.pairedValue
#print axioms Krishna.Asymmetries.signalLevel_zero
#print axioms Krishna.Asymmetries.pairedValue_zero
#print axioms Krishna.Asymmetries.pairedAuction
#print axioms Krishna.Asymmetries.bidPayoff
#print axioms Krishna.Asymmetries.bidPayoff_win
#print axioms Krishna.Asymmetries.bidPayoff_lose
#print axioms Krishna.Asymmetries.bidPayoff_eq
#print axioms Krishna.Asymmetries.highestRival_zero
#print axioms Krishna.Asymmetries.highestRival_const
#print axioms Krishna.Asymmetries.problem_8_3_undominated
#print axioms Krishna.Asymmetries.undominated_value
#print axioms Krishna.Asymmetries.undominated_bidder_one
#print axioms Krishna.Asymmetries.pairedAuction_interim
#print axioms Krishna.Asymmetries.competing_bids
#print axioms Krishna.Asymmetries.problem_8_3_bids
#print axioms Krishna.Asymmetries.problem_8_3
#print axioms Krishna.Asymmetries.pairedBids
#print axioms Krishna.Asymmetries.pairedBids_isBNE
#print axioms Krishna.Asymmetries.pairedBids_undominated
#print axioms Krishna.Asymmetries.problem_8_3_equilibrium
#print axioms Krishna.Asymmetries.problem_8_3_sharp
