/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOGameTheoryManual.AuctionUniqueness
import Mathlib.Probability.Kernel.Basic

/-!
# Mixed strategies in the first-bid auction

Tirole, footnote 18 and Exercise 11.10 (p. 435), continued from `AuctionUniqueness`: uniqueness
among mixed strategies.

* **Bid distributions** (`BidDist`): the properties of a rival's bid distribution that the
  uniqueness arguments use, with `R x c` meaning "type `x` may bid `c`". A mixed strategy is a
  Markov kernel `κ` from types to bids (`fbBelowK`, `fbTieK`); its distribution satisfies
  `BidDist` with `R` any relation holding almost surely under each `κ x` (`bidDist_kernel`,
  dominated convergence and continuity of measures); a measurable pure strategy is the
  deterministic kernel (`bidDist_pure`).
* **Relational uniqueness core** (`fb_unique_core_rel`): the argument of `fb_unique_core` for any
  such relation, run on an arbitrary selection and then on every modification of it at one
  type, so that every bid of every type `t ∈ (0, 1]` is pinned down.
* **Mixed equilibria** (`IsTSymMixedEq`: for every type almost every bid is a best reply;
  payoff `fbPayK`): every symmetric mixed equilibrium is the pure linear one, `κ t` the Dirac
  mass at `(n − 1)αt/((n − 1)α + 1)` for every `t ∈ (0, 1]`, and type `0` bids `≤ 0` almost
  surely (`exercise_11_10_mixed`, `footnote_11_18_mixed`; nonvacuous,
  `exercise_11_10_mixed_instance`).
-/

namespace TIO.GameTheoryManual

open MeasureTheory Filter Topology Set ProbabilityTheory

/-! ### Bid distributions -/

/-- The properties of a rival's bid distribution used by the uniqueness proofs. `G c` is the
probability that the rival bids below `c`, `T c` that he bids exactly `c`, his valuation being
drawn from `F(t) = t^α` on `[0, 1]`, and `R x c` says that bid `c` is one his type `x` may use
(all his bids lie in `R x`). Pure strategies (`bidDist_pure`) and mixed strategies
(`bidDist_kernel`) both provide it. -/
structure BidDist (α : ℝ) (G T : ℝ → ℝ) (R : ℝ → ℝ → Prop) : Prop where
  /-- `Prob{bid < c} ≥ 0`. -/
  nonneg_G : ∀ c, 0 ≤ G c
  /-- `Prob{bid = c} ≥ 0`. -/
  nonneg_T : ∀ c, 0 ≤ T c
  /-- `Prob{bid ≤ c} ≤ 1`. -/
  le_one : ∀ c, G c + T c ≤ 1
  /-- `Prob{bid ≤ c} ≤ Prob{bid < c'}` for `c < c'`. -/
  add_le : ∀ c c', c < c' → G c + T c ≤ G c'
  /-- An atom at `c` is used by some type `x ∈ (0, 1]` other than `x = c`. -/
  witness : ∀ c, T c ≠ 0 → ∃ x ∈ Ioc (0 : ℝ) 1, x ≠ c ∧ R x c
  /-- If every type in `[x, t]` bids only `c`, the atom at `c` is at least `F(t) − F(x)`. -/
  tie_ge : ∀ c x t, 0 ≤ x → x ≤ t → t ≤ 1 → (∀ z ∈ Icc x t, ∀ c', R z c' → c' = c) →
    t ^ α - x ^ α ≤ T c
  /-- If, apart from type `t`, the types bidding below `c` are those below `t`, then
  `Prob{bid < c} = F(t)`. -/
  rank : ∀ c t, t ∈ Icc (0 : ℝ) 1 →
    (∀ x ∈ Ioc (0 : ℝ) 1, x ≠ t → ∀ c', R x c' → (c' < c ↔ x < t)) → G c = t ^ α
  /-- If the types in `(0, t)` bid at most `c`, then `Prob{bid ≤ c} ≥ F(t)`. -/
  below_ge : ∀ c t, 0 ≤ t → t ≤ 1 → (∀ z ∈ Ioo (0 : ℝ) t, ∀ c', R z c' → c' ≤ c) →
    t ^ α ≤ G c + T c
  /-- If the types in `(0, t)` bid below `c`, then `Prob{bid < c} ≥ F(t)`. -/
  below_ge_lt : ∀ c t, 0 ≤ t → t ≤ 1 → (∀ z ∈ Ioo (0 : ℝ) t, ∀ c', R z c' → c' < c) →
    t ^ α ≤ G c
  /-- If the types in `(0, t)` bid below `c'` or at most `c`, then
  `Prob{bid < c'} + Prob{bid ≤ c} ≥ F(t)`. -/
  below_union : ∀ c c' t, 0 ≤ t → t ≤ 1 →
    (∀ z ∈ Ioo (0 : ℝ) t, ∀ c'', R z c'' → c'' < c' ∨ c'' ≤ c) → t ^ α ≤ G c' + (G c + T c)
  /-- If no type bids below `c`, then `Prob{bid < c} = 0`. -/
  zero_of_ge : ∀ c, (∀ x ∈ Ioc (0 : ℝ) 1, ∀ c', R x c' → c ≤ c') → G c = 0
  /-- If no type bids in `[c₁, c₂)`, then `Prob{bid < c₁} = Prob{bid < c₂}`. -/
  gap : ∀ c₁ c₂, c₁ ≤ c₂ → (∀ x ∈ Ioc (0 : ℝ) 1, ∀ c', R x c' → ¬(c₁ ≤ c' ∧ c' < c₂)) →
    G c₁ = G c₂
  /-- Left continuity of `c ↦ Prob{bid < c}`. -/
  left_lim : ∀ c ε, 0 < ε → ∃ δ > 0, G c ≤ G (c - δ) + ε
  /-- The right limit of `c ↦ Prob{bid < c}` is `Prob{bid ≤ c}`. -/
  right_lim : ∀ c ε, 0 < ε → ∃ δ > 0, G (c + δ) ≤ G c + T c + ε
  /-- Some bid is beaten with positive probability. -/
  exists_pos : ∃ c, 0 < G c

/-! ### The bid distribution of a mixed strategy -/

/-- **Mixed strategies.** For a Markov kernel `κ` (type `x ↦` distribution `κ x` of his bid), the
probability that a rival with valuation drawn from `F(t) = t^α` bids strictly below `c`. -/
noncomputable def fbBelowK (α : ℝ) (κ : Kernel ℝ ℝ) (c : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, powDens α x * (κ x).real (Iio c)

/-- The probability that such a rival bids exactly `c`. -/
noncomputable def fbTieK (α : ℝ) (κ : Kernel ℝ ℝ) (c : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, powDens α x * (κ x).real {c}

/-- `x ↦ f(x) κ_x(S)` is integrable on `[0, 1]` for a measurable `S`. -/
theorem fbK_integrable {α : ℝ} (hα : 0 < α) (κ : Kernel ℝ ℝ) [IsMarkovKernel κ] {S : Set ℝ}
    (hS : MeasurableSet S) :
    IntervalIntegrable (fun x => powDens α x * (κ x).real S) volume 0 1 := by
  have h := powDens_intervalIntegrable hα 0 1
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h ⊢
  refine h.mul_bdd (c := 1) ?_ (Eventually.of_forall fun x => ?_)
  · exact ((κ.measurable_coe hS).ennreal_toReal).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one

/-- If almost every bid of a probability measure `μ` satisfies `R` and every bid satisfying `R`
lies in the measurable set `S`, then `μ(S) = 1`. -/
theorem fb_real_eq_one {μ : Measure ℝ} [IsProbabilityMeasure μ] {R : ℝ → Prop}
    (hR : ∀ᵐ c ∂μ, R c) {S : Set ℝ} (hS : MeasurableSet S) (h : ∀ c, R c → c ∈ S) :
    μ.real S = 1 := by
  have h0 : μ Sᶜ = 0 := measure_mono_null (fun c hc hRc => hc (h c hRc)) (ae_iff.1 hR)
  have h1 : μ.real Sᶜ = 0 := by rw [measureReal_def, h0, ENNReal.toReal_zero]
  rw [probReal_compl_eq_one_sub hS] at h1
  linarith

/-- If almost every bid of `μ` satisfies `R` and no bid satisfying `R` lies in `S`, then
`μ(S) = 0`. -/
theorem fb_real_eq_zero {μ : Measure ℝ} {R : ℝ → Prop} (hR : ∀ᵐ c ∂μ, R c) {S : Set ℝ}
    (h : ∀ c, R c → c ∉ S) : μ.real S = 0 := by
  have h0 : μ S = 0 := measure_mono_null (fun c hc hRc => h c hRc hc) (ae_iff.1 hR)
  rw [measureReal_def, h0, ENNReal.toReal_zero]

/-- `μ(Iio c) + μ{c} = μ(Iic c)`. -/
theorem fb_real_Iic (μ : Measure ℝ) [IsFiniteMeasure μ] (c : ℝ) :
    μ.real (Iio c) + μ.real {c} = μ.real (Iic c) := by
  rw [← Iio_union_right]
  exact (measureReal_union (by simp) (measurableSet_singleton c)).symm

/-- Dominated convergence for kernel bid distributions: if `κ_x(S_k) → κ_x(S)` for every `x`,
then `∫₀¹ f(x) κ_x(S_k) dx → ∫₀¹ f(x) κ_x(S) dx`. -/
theorem fbK_tendsto {α : ℝ} (hα : 0 < α) (κ : Kernel ℝ ℝ) [IsMarkovKernel κ] {S : ℕ → Set ℝ}
    {S' : Set ℝ} (hS : ∀ k, MeasurableSet (S k))
    (hlim : ∀ x, Tendsto (fun k => (κ x).real (S k)) atTop (𝓝 ((κ x).real S'))) :
    Tendsto (fun k => ∫ x in (0 : ℝ)..1, powDens α x * (κ x).real (S k)) atTop
      (𝓝 (∫ x in (0 : ℝ)..1, powDens α x * (κ x).real S')) :=
  intervalIntegral.tendsto_integral_filter_of_dominated_convergence (powDens α)
    (Eventually.of_forall fun k => (fbK_integrable hα κ (hS k)).def'.aestronglyMeasurable)
    (Eventually.of_forall fun k => Eventually.of_forall fun x hx => by
      rw [Set.uIoc_of_le zero_le_one] at hx
      have hf := powDens_nonneg hα hx.1.le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hf measureReal_nonneg)]
      exact mul_le_of_le_one_right hf measureReal_le_one)
    (powDens_intervalIntegrable hα 0 1)
    (Eventually.of_forall fun x _ => (hlim x).const_mul _)

/-- **Mixed strategies.** The bid distribution of a Markov kernel `κ` whose type `x ∈ (0, 1]`
bids almost surely in `R x` has the properties `BidDist`. -/
theorem bidDist_kernel {α : ℝ} (hα : 0 < α) (κ : Kernel ℝ ℝ) [IsMarkovKernel κ]
    {R : ℝ → ℝ → Prop} (hR : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ᵐ c ∂(κ x), R x c) :
    BidDist α (fbBelowK α κ) (fbTieK α κ) R := by
  have hf0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ powDens α x := fun x hx => powDens_nonneg hα hx.1
  have iI : ∀ c, IntervalIntegrable (fun x => powDens α x * (κ x).real (Iio c)) volume 0 1 :=
    fun c => fbK_integrable hα κ measurableSet_Iio
  have iT : ∀ c, IntervalIntegrable (fun x => powDens α x * (κ x).real {c}) volume 0 1 :=
    fun c => fbK_integrable hα κ (measurableSet_singleton c)
  have iC : ∀ c, IntervalIntegrable (fun x => powDens α x * (κ x).real (Iic c)) volume 0 1 :=
    fun c => fbK_integrable hα κ measurableSet_Iic
  have iS : ∀ t, IntervalIntegrable (fun x => powDens α x * (if x < t then 1 else 0)) volume 0 1 :=
    fun t => fb_indic_integrable hα (P := fun z => z < t)
      (measurableSet_lt measurable_id measurable_const)
  have hGT : ∀ c, fbBelowK α κ c + fbTieK α κ c =
      ∫ x in (0 : ℝ)..1, powDens α x * (κ x).real (Iic c) := by
    intro c
    unfold fbBelowK fbTieK
    rw [← intervalIntegral.integral_add (iI c) (iT c)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [← mul_add, fb_real_Iic]
  have hcdf : ∀ t, 0 ≤ t → t ≤ 1 →
      ∫ x in (0 : ℝ)..1, powDens α x * (if x < t then 1 else 0) = t ^ α := fun t h0 h1 => by
    rw [be_step_integral (powDens_intervalIntegrable hα 0 1) h0 h1, powDens_cdf hα]
  -- a lower bound `F(t) ≤ ∫ f κ(S)` when the types below `t` bid in `S` almost surely
  have hlow : ∀ t, 0 ≤ t → t ≤ 1 → ∀ S : Set ℝ, MeasurableSet S →
      (∀ x ∈ Ioo (0 : ℝ) 1, x < t → ∀ c, R x c → c ∈ S) →
      t ^ α ≤ ∫ x in (0 : ℝ)..1, powDens α x * (κ x).real S := by
    intro t h0 h1 S hS h
    rw [← hcdf t h0 h1]
    refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (iS t)
      (fbK_integrable hα κ hS) fun x hx => ?_
    have hf := powDens_nonneg hα hx.1.le
    by_cases hxt : x < t
    · rw [ite_eq_left hxt, mul_one,
        fb_real_eq_one (hR x ⟨hx.1, hx.2.le⟩) hS (h x hx hxt), mul_one]
    · rw [ite_eq_right hxt, mul_zero]
      exact mul_nonneg hf measureReal_nonneg
  -- limits
  have hleft : ∀ c, Tendsto (fun k : ℕ => fbBelowK α κ (c - 1 / ((k : ℝ) + 1))) atTop
      (𝓝 (fbBelowK α κ c)) := by
    intro c
    refine fbK_tendsto hα κ (fun k => measurableSet_Iio) fun x => ?_
    have hmono : Monotone fun k : ℕ => Iio (c - 1 / ((k : ℝ) + 1)) := by
      intro k l hkl y hy
      simp only [mem_Iio] at hy ⊢
      have : 1 / ((l : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by gcongr
      linarith
    have hU : (⋃ k : ℕ, Iio (c - 1 / ((k : ℝ) + 1))) = Iio c := by
      ext y
      simp only [mem_iUnion, mem_Iio]
      constructor
      · rintro ⟨k, hk⟩
        have : 0 < 1 / ((k : ℝ) + 1) := by positivity
        linarith
      · intro hy
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hy)
        exact ⟨n, by linarith⟩
    have h := tendsto_measure_iUnion_atTop (μ := κ x) hmono
    rw [hU] at h
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h
  have hright : ∀ c, Tendsto (fun k : ℕ => fbBelowK α κ (c + 1 / ((k : ℝ) + 1))) atTop
      (𝓝 (fbBelowK α κ c + fbTieK α κ c)) := by
    intro c
    rw [hGT]
    refine fbK_tendsto hα κ (fun k => measurableSet_Iio) fun x => ?_
    have hanti : Antitone fun k : ℕ => Iio (c + 1 / ((k : ℝ) + 1)) := by
      intro k l hkl y hy
      simp only [mem_Iio] at hy ⊢
      have : 1 / ((l : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by gcongr
      linarith
    have hI : (⋂ k : ℕ, Iio (c + 1 / ((k : ℝ) + 1))) = Iic c := by
      ext y
      simp only [mem_iInter, mem_Iio, mem_Iic]
      constructor
      · intro h
        by_contra hy
        push Not at hy
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hy)
        have := h n
        linarith
      · intro hy k
        have : 0 < 1 / ((k : ℝ) + 1) := by positivity
        linarith
    have h := tendsto_measure_iInter_atTop (μ := κ x)
      (fun k => measurableSet_Iio.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    rw [hI] at h
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_, fun c c' hcc => ?_, fun c hc => ?_,
    fun c x t hx hxt ht h => ?_, fun c t ht h => ?_, fun c t h0 h1 h => ?_,
    fun c t h0 h1 h => ?_, fun c c' t h0 h1 h => ?_, fun c h => ?_, fun c₁ c₂ hc h => ?_,
    fun c ε hε => ?_, fun c ε hε => ?_, ?_⟩
  -- nonneg_G
  · exact intervalIntegral.integral_nonneg zero_le_one fun x hx =>
      mul_nonneg (hf0 x hx) measureReal_nonneg
  -- nonneg_T
  · exact intervalIntegral.integral_nonneg zero_le_one fun x hx =>
      mul_nonneg (hf0 x hx) measureReal_nonneg
  -- le_one
  · rw [hGT]
    have h1 : ∫ x in (0 : ℝ)..1, powDens α x = 1 := by rw [powDens_cdf hα, Real.one_rpow]
    refine le_trans (intervalIntegral.integral_mono_on zero_le_one (iC c)
      (powDens_intervalIntegrable hα 0 1) fun x hx => ?_) h1.le
    exact mul_le_of_le_one_right (hf0 x hx) measureReal_le_one
  -- add_le
  · rw [hGT]
    refine intervalIntegral.integral_mono_on zero_le_one (iC c) (iI c') fun x hx => ?_
    exact mul_le_mul_of_nonneg_left (measureReal_mono fun y hy => lt_of_le_of_lt hy hcc)
      (hf0 x hx)
  -- witness
  · by_contra hne
    push Not at hne
    apply hc
    unfold fbTieK
    have hp : ∀ᵐ x ∂volume, x ∉ ({c} : Set ℝ) :=
      measure_eq_zero_iff_ae_notMem.1 (measure_singleton c)
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))]
    · simp
    filter_upwards [hp] with x hx hmem
    rw [Set.uIoc_of_le zero_le_one] at hmem
    rw [fb_real_eq_zero (hR x hmem) (S := {c}) fun c' hc' hcc' => hne x hmem hx
      (by rw [mem_singleton_iff] at hcc'; rwa [hcc'] at hc'), mul_zero]
  -- tie_ge
  · have e1 := hcdf t (hx.trans hxt) ht
    have e2 := hcdf x hx (hxt.trans ht)
    rw [← e1, ← e2, ← intervalIntegral.integral_sub (iS t) (iS x)]
    unfold fbTieK
    refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one ((iS t).sub (iS x)) (iT c)
      fun z hz => ?_
    have hf := powDens_nonneg hα hz.1.le
    have hT0 : 0 ≤ powDens α z * (κ z).real {c} := mul_nonneg hf measureReal_nonneg
    by_cases h1 : z < x
    · rw [ite_eq_left h1, ite_eq_left (h1.trans_le hxt), sub_self]
      exact hT0
    · by_cases h2 : z < t
      · rw [ite_eq_right h1, ite_eq_left h2, mul_zero, sub_zero, mul_one,
          fb_real_eq_one (hR z ⟨hz.1, hz.2.le⟩) (measurableSet_singleton c)
            (fun c' hc' => h z ⟨not_lt.1 h1, h2.le⟩ c' hc'), mul_one]
      · rw [ite_eq_right h1, ite_eq_right h2, sub_self]
        exact hT0
  -- rank
  · unfold fbBelowK
    rw [← hcdf t ht.1 ht.2]
    have hp : ∀ᵐ x ∂volume, x ∉ ({t} : Set ℝ) :=
      measure_eq_zero_iff_ae_notMem.1 (measure_singleton t)
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hp] with x hx hmem
    rw [Set.uIoc_of_le zero_le_one] at hmem
    have hxt : x ≠ t := hx
    by_cases hlt : x < t
    · rw [ite_eq_left hlt, fb_real_eq_one (hR x hmem) measurableSet_Iio
        (fun c' hc' => (h x hmem hxt c' hc').2 hlt)]
    · rw [ite_eq_right hlt, fb_real_eq_zero (hR x hmem) (S := Iio c)
        (fun c' hc' hlt' => hlt ((h x hmem hxt c' hc').1 hlt'))]
  -- below_ge
  · rw [hGT]
    exact hlow t h0 h1 _ measurableSet_Iic fun x hx hxt c' hc' => h x ⟨hx.1, hxt⟩ c' hc'
  -- below_ge_lt
  · exact hlow t h0 h1 _ measurableSet_Iio fun x hx hxt c' hc' => h x ⟨hx.1, hxt⟩ c' hc'
  -- below_union
  · rw [hGT]
    refine (hlow t h0 h1 (Iio c' ∪ Iic c) (measurableSet_Iio.union measurableSet_Iic)
      fun x hx hxt c'' hc'' => h x ⟨hx.1, hxt⟩ c'' hc'').trans ?_
    unfold fbBelowK
    rw [← intervalIntegral.integral_add (iI c') (iC c)]
    refine intervalIntegral.integral_mono_on zero_le_one
      (fbK_integrable hα κ (measurableSet_Iio.union measurableSet_Iic)) ((iI c').add (iC c))
      fun x hx => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (measureReal_union_le _ _) (hf0 x hx)
  -- zero_of_ge
  · unfold fbBelowK
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))]
    · simp
    refine Eventually.of_forall fun x hmem => ?_
    rw [Set.uIoc_of_le zero_le_one] at hmem
    rw [fb_real_eq_zero (hR x hmem) (S := Iio c) fun c' hc' hlt => not_lt.2 (h x hmem c' hc') hlt,
      mul_zero]
  -- gap
  · unfold fbBelowK
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hmem => ?_)
    rw [Set.uIoc_of_le zero_le_one] at hmem
    have h0 := fb_real_eq_zero (hR x hmem) (S := Ico c₁ c₂) fun c' hc' hmem' =>
      h x hmem c' hc' hmem'
    have e : Iio c₂ = Iio c₁ ∪ Ico c₁ c₂ := (Iio_union_Ico_eq_Iio hc).symm
    rw [e, measureReal_union (s₁ := Iio c₁) (s₂ := Ico c₁ c₂)
      (fun u hu1 hu2 y hy => absurd (hu2 hy).1 (not_le.2 (hu1 hy))) measurableSet_Ico, h0,
      add_zero]
  -- left_lim
  · have hev := (hleft c).eventually (eventually_gt_nhds (by linarith : fbBelowK α κ c - ε <
      fbBelowK α κ c))
    obtain ⟨k, hk⟩ := hev.exists
    exact ⟨1 / ((k : ℝ) + 1), by positivity, by linarith⟩
  -- right_lim
  · have hev := (hright c).eventually (eventually_lt_nhds (by linarith :
      fbBelowK α κ c + fbTieK α κ c < fbBelowK α κ c + fbTieK α κ c + ε))
    obtain ⟨k, hk⟩ := hev.exists
    exact ⟨1 / ((k : ℝ) + 1), by positivity, hk.le⟩
  -- exists_pos
  · have hT : Tendsto (fun k : ℕ => fbBelowK α κ k) atTop (𝓝 1) := by
      have h1 : ∫ x in (0 : ℝ)..1, powDens α x * (κ x).real univ = 1 := by
        simp only [probReal_univ, mul_one]
        rw [powDens_cdf hα, Real.one_rpow]
      rw [← h1]
      refine fbK_tendsto hα κ (fun k => measurableSet_Iio) fun x => ?_
      have hmono : Monotone fun k : ℕ => Iio (k : ℝ) := fun k l hkl y hy => by
        simp only [mem_Iio] at hy ⊢
        exact lt_of_lt_of_le hy (by exact_mod_cast hkl)
      have hU : (⋃ k : ℕ, Iio (k : ℝ)) = univ := by
        ext y
        simp only [mem_iUnion, mem_Iio, mem_univ, iff_true]
        exact exists_nat_gt y
      have h := tendsto_measure_iUnion_atTop (μ := κ x) hmono
      rw [hU] at h
      exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h
    obtain ⟨k, hk⟩ := (hT.eventually (eventually_gt_nhds one_pos)).exists
    exact ⟨k, hk⟩

/-- A pure (measurable) strategy is the deterministic kernel: its bid distribution `fbBelow`,
`fbTie` has the properties `BidDist`, type `x` bidding only `b(x)`. -/
theorem bidDist_pure {α : ℝ} (hα : 0 < α) {b : ℝ → ℝ} (hb : Measurable b) :
    BidDist α (fbBelow α b) (fbTie α b) (fun x c => b x = c) := by
  have e1 : fbBelow α b = fbBelowK α (Kernel.deterministic b hb) := by
    funext c
    unfold fbBelow fbBelowK
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [Kernel.deterministic_apply]
    by_cases h : b x < c
    · simp [measureReal_def, h]
    · simp [measureReal_def, h]
  have e2 : fbTie α b = fbTieK α (Kernel.deterministic b hb) := by
    funext c
    unfold fbTie fbTieK
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [Kernel.deterministic_apply]
    by_cases h : b x = c
    · simp [measureReal_def, h]
    · simp [measureReal_def, h]
  rw [e1, e2]
  refine bidDist_kernel hα _ fun x _ => ?_
  rw [Kernel.deterministic_apply, ae_dirac_eq]
  exact Filter.eventually_pure.2 rfl

/-- The bid distribution function is monotone. -/
theorem BidDist.mono {α : ℝ} {G T : ℝ → ℝ} {R : ℝ → ℝ → Prop} (D : BidDist α G T R) {c c' : ℝ}
    (h : c ≤ c') : G c ≤ G c' := by
  rcases eq_or_lt_of_le h with h | h
  · rw [h]
  · linarith [D.add_le c c' h, D.nonneg_T c]

/-- If `Prob{bid < c} = 0` for every `c < d`, then `Prob{bid < d} = 0`. -/
theorem BidDist.left_cont {α : ℝ} {G T : ℝ → ℝ} {R : ℝ → ℝ → Prop} (D : BidDist α G T R)
    {d : ℝ} (h : ∀ c < d, G c = 0) : G d = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (D.nonneg_G d)
  obtain ⟨δ, hδ, hle⟩ := D.left_lim d ε hε
  rw [h (d - δ) (by linarith), zero_add] at hle
  linarith

/-- Without atoms the bid distribution function is continuous. -/
theorem BidDist.continuous_of_noatom {α : ℝ} {G T : ℝ → ℝ} {R : ℝ → ℝ → Prop}
    (D : BidDist α G T R) (h0 : ∀ c, T c = 0) : Continuous G := by
  refine Metric.continuous_iff.2 fun c ε hε => ?_
  obtain ⟨δ₁, hδ₁, h₁⟩ := D.left_lim c (ε / 2) (by positivity)
  obtain ⟨δ₂, hδ₂, h₂⟩ := D.right_lim c (ε / 2) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun c' hc' => ?_⟩
  rw [Real.dist_eq] at hc' ⊢
  rw [h0, add_zero] at h₂
  have hd1 := min_le_left δ₁ δ₂
  have hd2 := min_le_right δ₁ δ₂
  rw [abs_lt] at hc' ⊢
  rcases le_total c' c with h | h
  · have a1 := D.mono h
    have a2 := D.mono (show c - δ₁ ≤ c' by linarith)
    constructor <;> linarith
  · have a1 := D.mono h
    have a2 := D.mono (show c' ≤ c + δ₂ by linarith)
    constructor <;> linarith

/-! ### The symmetric uniqueness argument for any strategy relation -/

/-- **Uniqueness core, relational form** (covers mixed strategies). Let the `m ≥ 1` rivals' bids
have distribution `(G, T)` with types `x` bidding in `R x` (`BidDist`), ties broken at random,
every type `t ∈ [0, 1]` using some bid, and every bid `c ∈ R t` being a best reply of type `t`.
Then every type `t ∈ (0, 1]` bids only `mα t/(mα + 1)` and type `0` only bids `≤ 0`. The proof is
that of `fb_unique_core`, run for an arbitrary selection `b(t) ∈ R t`. -/
theorem fb_unique_core_rel {α : ℝ} (hα : 0 < α) {m : ℕ} (hm : 1 ≤ m) {G T : ℝ → ℝ}
    {R : ℝ → ℝ → Prop} (D : BidDist α G T R) (hE1 : ∀ t ∈ Icc (0 : ℝ) 1, ∃ c, R t c)
    (hE2 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, R t c → ∀ d,
      (t - d) * fbWinN m (G d) (T d) ≤ (t - c) * fbWinN m (G c) (T c)) :
    (∀ t ∈ Ioc (0 : ℝ) 1, ∀ c, R t c → c = (m * α) / (m * α + 1) * t) ∧
      (∀ c, R 0 c → c ≤ 0) := by
  have hG0 := D.nonneg_G
  have hT0 := D.nonneg_T
  have hm0 : m ≠ 0 := by omega
  -- (1) no atoms
  have hnoatom : ∀ c, T c = 0 := by
    intro c
    by_contra hne
    obtain ⟨x, hx, hxc, hRx⟩ := D.witness c hne
    have hTpos : 0 < T c := lt_of_le_of_ne (hT0 c) (Ne.symm hne)
    have hW : 0 < fbWinN m (G c) (T c) := fbWinN_pos (hG0 c) hTpos
    have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    have hown := hE2 x hxI c hRx
    rcases lt_or_gt_of_ne hxc with hlt | hgt
    · have h1 := hown x
      have : (x - c) * fbWinN m (G c) (T c) < 0 := mul_neg_of_neg_of_pos (by linarith) hW
      rw [sub_self, zero_mul] at h1
      linarith
    · set B := fbWinN m (G c) (T c) with hB
      set A := (G c + T c) ^ m with hA
      have hAB : B < A := fbWinN_lt hm (hG0 c) hTpos
      have hA0 : 0 < A := hW.trans hAB
      set d := x - c with hd
      have hd0 : 0 < d := by rw [hd]; linarith
      set ε := d * (A - B) / (2 * A) with hε
      have hε0 : 0 < ε := by rw [hε]; have := sub_pos.2 hAB; positivity
      have hεd : ε < d := by
        rw [hε, div_lt_iff₀ (by positivity)]
        nlinarith [hW]
      have hdev := hown (c + ε)
      have hWA : A ≤ fbWinN m (G (c + ε)) (T (c + ε)) :=
        (pow_le_pow_left₀ (add_nonneg (hG0 c) (hT0 c))
          (D.add_le c (c + ε) (by linarith)) m).trans (fbWinN_ge (hG0 _) (hT0 _))
      have h1 : (d - ε) * A ≤ (x - (c + ε)) * fbWinN m (G (c + ε)) (T (c + ε)) := by
        rw [show x - (c + ε) = d - ε by rw [hd]; ring]
        exact mul_le_mul_of_nonneg_left hWA (by linarith)
      have h2 : (d - ε) * A = d * (A + B) / 2 := by
        rw [hε]; field_simp; ring
      have h3 : d * (A - B) / 2 ≤ 0 := by
        have : (x - c) * B = d * B := by rw [hd]
        nlinarith
      have : 0 < d * (A - B) / 2 := by have := sub_pos.2 hAB; positivity
      linarith
  have hW : ∀ c, fbWinN m (G c) (T c) = G c ^ m := fun c => by rw [hnoatom c, fbWinN_zero]
  have heq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, R t c → ∀ d, (t - d) * G d ^ m ≤ (t - c) * G c ^ m := by
    intro t ht c hc d
    have := hE2 t ht c hc d
    rwa [hW, hW] at this
  -- (2) monotonicity
  have hmono : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, x < t → ∀ c c', R x c → R t c' →
      G c ≤ G c' := by
    intro x hx t ht hxt c c' hc hc'
    have h1 := heq t ht c' hc' c
    have h2 := heq x hx c hc c'
    have : (t - x) * G c ^ m ≤ (t - x) * G c' ^ m := by nlinarith
    exact (pow_le_pow_iff_left₀ (hG0 _) (hG0 _) hm0).1 (le_of_mul_le_mul_left this (by linarith))
  -- (3) no flat at a positive level
  have hflat : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, x < t → ∀ c c', R x c → R t c' →
      G c = G c' → 0 < G c' → False := by
    intro x hx t ht hxt c c' hc hc' hq hpos
    have hR0 : 0 < G c' ^ m := pow_pos hpos m
    set x' := (2 * x + t) / 3 with hx'
    set t' := (x + 2 * t) / 3 with ht'
    have hz : ∀ z ∈ Icc x' t', ∀ c'', R z c'' → c'' = c := by
      intro z hz c'' hc''
      have hzI : z ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hz.1, hx.1], by linarith [hz.2, ht.2]⟩
      have hxz : x < z := by linarith [hz.1]
      have hzt : z < t := by linarith [hz.2]
      have hq'' : G c'' = G c' :=
        le_antisymm (hmono z hzI t ht hzt c'' c' hc'' hc') (hq ▸ hmono x hx z hzI hxz c c'' hc hc'')
      have h1 := heq z hzI c'' hc'' c
      have h2 := heq x hx c hc c''
      rw [hq'', ← hq] at h1 h2
      have hRc : 0 < G c ^ m := by rwa [hq]
      have e1 : c'' * G c ^ m ≤ c * G c ^ m := by nlinarith
      have e2 : c * G c ^ m ≤ c'' * G c ^ m := by nlinarith
      exact le_antisymm (le_of_mul_le_mul_right e1 hRc) (le_of_mul_le_mul_right e2 hRc)
    have hge := D.tie_ge c x' t' (by linarith [hx.1]) (by linarith) (by linarith [ht.2]) hz
    rw [hnoatom] at hge
    have := Real.rpow_lt_rpow (by linarith [hx.1] : (0 : ℝ) ≤ x') (by linarith : x' < t') hα
    linarith
  have hstrict : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, x < t → ∀ c c', R x c → R t c' →
      0 < G c' → G c < G c' := fun x hx t ht hxt c c' hc hc' hpos =>
    lt_of_le_of_ne (hmono x hx t ht hxt c c' hc hc') fun h => hflat x hx t ht hxt c c' hc hc' h hpos
  have hlt_b : ∀ c c', G c < G c' → c < c' := fun c c' h => by
    by_contra h'
    exact absurd (D.mono (not_lt.1 h')) (not_le.2 h)
  -- (4) positivity
  have hpos : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ c, R t c → 0 < G c := by
    intro t ht c0 hc0
    by_contra hnot
    have hq0 : G c0 = 0 := le_antisymm (not_lt.1 hnot) (hG0 _)
    set Z := {c | G c = 0} with hZ
    have hZne : Z.Nonempty := ⟨c0, hq0⟩
    obtain ⟨k, hk⟩ := D.exists_pos
    have hZbdd : BddAbove Z := ⟨k, fun c hc => by
      by_contra h
      have := D.mono (not_le.1 h).le
      rw [show G c = 0 from hc] at this
      linarith⟩
    have hbelow : ∀ c < sSup Z, G c = 0 := by
      intro c hc
      obtain ⟨c', hc', hcc'⟩ := exists_lt_of_lt_csSup hZne hc
      exact le_antisymm ((D.mono hcc'.le).trans_eq hc') (hG0 c)
    have hGs := D.left_cont hbelow
    have hall : ∀ z ∈ Ioo (0 : ℝ) t, ∀ c'', R z c'' → c'' ≤ sSup Z := by
      intro z hz c'' hc''
      have hzI : z ∈ Icc (0 : ℝ) 1 := ⟨hz.1.le, hz.2.le.trans ht.2⟩
      have := hmono z hzI t ⟨ht.1.le, ht.2⟩ hz.2 c'' c0 hc'' hc0
      rw [hq0] at this
      exact le_csSup hZbdd (le_antisymm this (hG0 _))
    have hge := D.below_ge (sSup Z) t ht.1.le ht.2 hall
    rw [hGs, hnoatom, add_zero] at hge
    have := Real.rpow_pos_of_pos ht.1 α
    linarith
  -- (5) every bid of type `t` is beaten with probability `F(t)`
  have hq : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ c, R t c → G c = t ^ α := by
    intro t ht c hc
    refine D.rank c t ⟨ht.1.le, ht.2⟩ fun x hx hxt c' hc' => ?_
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    constructor
    · intro hlt
      by_contra hge
      have hgt : t < x := lt_of_le_of_ne (not_lt.1 hge) (Ne.symm hxt)
      exact lt_asymm hlt (hlt_b _ _ (hstrict t htI x hxI hgt c c' hc hc' (hpos x hx c' hc')))
    · intro hlt
      exact hlt_b _ _ (hstrict x hxI t htI hlt c' c hc' hc (hpos t ht c hc))
  -- (6) the envelope formula, for an arbitrary selection
  set γ : ℝ := m * α with hγdef
  have hγ : 0 < γ := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    positivity
  have hγ1 : 0 < γ + 1 := by linarith
  have key : ∀ b : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, R t (b t)) →
      (∀ t ∈ Ioc (0 : ℝ) 1, b t = γ / (γ + 1) * t) ∧ G (b 0) = 0 := by
    intro b hb
    have hp : ∀ y ∈ Ioc (0 : ℝ) 1, G (b y) ^ m = y ^ γ := by
      intro y hy
      rw [hq y hy _ (hb y ⟨hy.1.le, hy.2⟩), ← Real.rpow_natCast, ← Real.rpow_mul hy.1.le,
        hγdef, mul_comm]
    have henv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        (y - b y) * G (b y) ^ m + (t - y) * G (b y) ^ m ≤ (t - b t) * G (b t) ^ m := by
      intro t ht y _
      have := heq t ht (b t) (hb t ht) (b y)
      linarith
    obtain ⟨hp00, hU⟩ := fb_envelope (U := fun t => (t - b t) * G (b t) ^ m)
      (p := fun t => G (b t) ^ m) hγ hp (pow_nonneg (hG0 _) m) henv
    refine ⟨fun t ht => ?_, (pow_eq_zero_iff hm0).1 hp00⟩
    have h := hU t ⟨ht.1.le, ht.2⟩
    rw [hp00, mul_zero, zero_add, hp t ht, Real.rpow_add_one ht.1.ne'] at h
    have htγ : 0 < t ^ γ := Real.rpow_pos_of_pos ht.1 γ
    have : t - b t = t / (γ + 1) := by
      have h' : (t - b t) * t ^ γ = t / (γ + 1) * t ^ γ := by rw [h]; ring
      exact mul_right_cancel₀ htγ.ne' h'
    have e : b t = t - t / (γ + 1) := by linarith
    rw [e]
    field_simp
    ring
  have hsel : ∀ t, ∃ c, t ∈ Icc (0 : ℝ) 1 → R t c := fun t => by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · obtain ⟨c, hc⟩ := hE1 t ht
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose b hb using hsel
  have hupd : ∀ t0 c0, R t0 c0 → ∀ t ∈ Icc (0 : ℝ) 1, R t (Function.update b t0 c0 t) := by
    intro t0 c0 hc0 t ht
    by_cases h : t = t0
    · subst h; rw [Function.update_self]; exact hc0
    · rw [Function.update_of_ne h]; exact hb t ht
  have hlin := (key b fun t ht => hb t ht).1
  refine ⟨fun t ht c hc => ?_, fun c hc => ?_⟩
  · have := (key _ (hupd t c hc)).1 t ht
    rwa [Function.update_self] at this
  · have hG := (key _ (hupd 0 c hc)).2
    rw [Function.update_self] at hG
    by_contra hc0
    push Not at hc0
    set β := γ / (γ + 1) with hβ
    have hβ0 : 0 < β := by positivity
    set y := min 1 (c / β) with hy
    have hy0 : 0 < y := lt_min one_pos (by positivity)
    have hy1 : y ≤ 1 := min_le_left _ _
    have hby : b y ≤ c := by
      rw [hlin y ⟨hy0, hy1⟩]
      calc β * y ≤ β * (c / β) := by gcongr; exact min_le_right _ _
        _ = c := by field_simp
    have := D.mono hby
    rw [hG, hq y ⟨hy0, hy1⟩ _ (hb y ⟨hy0.le, hy1⟩)] at this
    have := Real.rpow_pos_of_pos hy0 α
    linarith

/-- A probability measure on bids that is almost surely equal to `a` is the Dirac mass at `a`. -/
theorem fb_eq_dirac {μ : Measure ℝ} [IsProbabilityMeasure μ] {a : ℝ} (h : ∀ᵐ c ∂μ, c = a) :
    μ = Measure.dirac a := by
  ext S hS
  rw [Measure.dirac_apply' _ hS]
  have hnull := ae_iff.1 h
  by_cases ha : a ∈ S
  · rw [Set.indicator_of_mem ha, Pi.one_apply]
    exact (prob_compl_eq_zero_iff hS).1
      (measure_mono_null (fun c (hc : c ∈ Sᶜ) (hca : c = a) => hc (by rw [hca]; exact ha)) hnull)
  · rw [Set.indicator_of_notMem ha]
    exact measure_mono_null (fun c (hc : c ∈ S) (hca : c = a) => ha (by rw [← hca]; exact hc))
      hnull

/-! ### Exercise 11.10 and footnote 18 with mixed strategies -/

/-- **Mixed strategies** (Tirole, p. 435). The expected payoff of a bidder of valuation `t`
bidding `c` against `n − 1` rivals who use the mixed strategy `κ` (a Markov kernel from types to
bids), valuations i.i.d. `F(t) = t^α`, ties broken at random. -/
noncomputable def fbPayK (α : ℝ) (n : ℕ) (κ : Kernel ℝ ℝ) (t c : ℝ) : ℝ :=
  (t - c) * fbWinN (n - 1) (fbBelowK α κ c) (fbTieK α κ c)

/-- **Definition.** A symmetric mixed-strategy Bayesian equilibrium: when the rivals use the
kernel `κ`, for every type `t ∈ T` almost every bid drawn from `κ t` maximises `U κ t` over all
bids. -/
def IsTSymMixedEq (U : Kernel ℝ ℝ → ℝ → ℝ → ℝ) (T : Set ℝ) (κ : Kernel ℝ ℝ) : Prop :=
  ∀ t ∈ T, ∀ᵐ c ∂(κ t), ∀ d, U κ t d ≤ U κ t c

/-- **Exercise 11.10** (Tirole, p. 435) with mixed strategies. With `n ≥ 2` bidders,
`F(t) = t^α` and random tie-breaking, in every symmetric mixed-strategy Bayesian equilibrium `κ`
every type `t ∈ (0, 1]` bids the linear bid `(n − 1)αt/((n − 1)α + 1)` with probability one
(`κ t` is the Dirac mass there), and type `0` bids `≤ 0` almost surely: every mixed equilibrium is
the pure linear one. -/
theorem exercise_11_10_mixed {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 2 ≤ n) (κ : Kernel ℝ ℝ)
    [IsMarkovKernel κ] (heq : IsTSymMixedEq (fbPayK α n) (Icc 0 1) κ) :
    (∀ t ∈ Ioc (0 : ℝ) 1, κ t = Measure.dirac (fbBidN α n * t)) ∧ ∀ᵐ c ∂(κ 0), c ≤ 0 := by
  set R : ℝ → ℝ → Prop := fun x c => ∀ d, fbPayK α n κ x d ≤ fbPayK α n κ x c with hRdef
  have D := bidDist_kernel hα κ (R := R) fun x hx => heq x ⟨hx.1.le, hx.2⟩
  obtain ⟨h1, h0⟩ := fb_unique_core_rel hα (m := n - 1) (by omega) D
    (fun t ht => (heq t ht).exists) (fun t _ c hc d => hc d)
  refine ⟨fun t ht => fb_eq_dirac ?_, (heq 0 ⟨le_rfl, zero_le_one⟩).mono fun c hc => h0 c hc⟩
  exact (heq t ⟨ht.1.le, ht.2⟩).mono fun c hc => h1 t ht c hc

/-- **Footnote 18** (Tirole, p. 435) with mixed strategies: in the two-bidder uniform auction
(ties broken by a fair coin), in every symmetric mixed-strategy equilibrium each type
`t ∈ (0, 1]` bids `t/2` with probability one, and type `0` bids `≤ 0` almost surely. -/
theorem footnote_11_18_mixed (κ : Kernel ℝ ℝ) [IsMarkovKernel κ]
    (heq : IsTSymMixedEq (fbPayK 1 2) (Icc 0 1) κ) :
    (∀ t ∈ Ioc (0 : ℝ) 1, κ t = Measure.dirac (t / 2)) ∧ ∀ᵐ c ∂(κ 0), c ≤ 0 := by
  obtain ⟨h1, h0⟩ := exercise_11_10_mixed one_pos le_rfl κ heq
  refine ⟨fun t ht => ?_, h0⟩
  rw [h1 t ht]
  congr 1
  norm_num [fbBidN]
  ring

/-- **Mixed strategies**: the pure linear equilibrium, as the deterministic kernel, is a
symmetric mixed-strategy equilibrium (`exercise_11_10_mixed` is not vacuous). -/
theorem exercise_11_10_mixed_instance {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 2 ≤ n) :
    IsTSymMixedEq (fbPayK α n) (Icc 0 1)
      (Kernel.deterministic (fun t => fbBidN α n * t) (measurable_const.mul measurable_id)) := by
  set b : ℝ → ℝ := fun t => fbBidN α n * t
  have hb : Measurable b := measurable_const.mul measurable_id
  have e1 : ∀ c, fbBelowK α (Kernel.deterministic b hb) c = fbBelow α b c := by
    intro c
    unfold fbBelow fbBelowK
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [Kernel.deterministic_apply]
    by_cases h : b x < c
    · simp [measureReal_def, h]
    · simp [measureReal_def, h]
  have e2 : ∀ c, fbTieK α (Kernel.deterministic b hb) c = fbTie α b c := by
    intro c
    unfold fbTie fbTieK
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [Kernel.deterministic_apply]
    by_cases h : b x = c
    · simp [measureReal_def, h]
    · simp [measureReal_def, h]
  intro t ht
  rw [Kernel.deterministic_apply, ae_dirac_eq]
  refine Filter.eventually_pure.2 fun d => ?_
  have := exercise_11_10_random_ties hα hn t ht d
  unfold fbPayNR at this
  unfold fbPayK
  rwa [e1, e2, e1, e2]

end TIO.GameTheoryManual
