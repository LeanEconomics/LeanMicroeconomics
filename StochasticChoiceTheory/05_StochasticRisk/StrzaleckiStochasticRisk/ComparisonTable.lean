/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiRandomUtility.AdditiveUtility
import StrzaleckiStochasticRisk.FiniteLotteries
import StrzaleckiStochasticRisk.ImproperUtility
import StrzaleckiStochasticRisk.PreferenceReversals
import StrzaleckiStochasticRisk.StochasticDominance

/-!
# Random expected utility and additive random expected utility compared

Strzalecki, *Stochastic Choice Theory*, Section 4.6 (pp. 57-58), Table 4.1, rows 2 to 5. Row 1 is in
`PreferenceReversals`, and the positive statements of row 2 are in `RandomExpectedUtility`
(Linearity, Extremeness) and `AdditiveExpectedUtility` (Stochastic Independence, Positivity).

* Row 2: i.i.d. AREU violates Extremeness as soon as there are two prizes, and it violates Linearity
  iff the Bernoulli utility `v` is not constant (`claim_4_6_areu_linearity_iff`).
* Row 3: random expected utility can violate weak stochastic transitivity.
* Rows 4 and 5: random expected utility is monotone with probability one with respect to first-order
  stochastic dominance if all utilities are increasing, and with respect to the concave order if
  they are concave; these assumptions are needed (`claim_4_6_fosd_printed_false`, and
  `claim_4_6_cv_printed_false` in `RiskAversionStatics`). In an i.i.d. AREU with increasing `v` a
  dominating lottery is chosen with probability greater than `1/2`, and less than one if the shocks
  have full support.
-/

namespace Strzalecki.StochasticRisk

open MeasureTheory ProbabilityTheory RandomUtility

universe u

variable {Z : Type u} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {v : Z → ℝ}
  {ε : Ω → Lottery Z → ℝ} {ν : Measure ℝ} {ρ : SCF (Lottery Z)}

/-! ### Row 2 -/

theorem measurableSet_triple (δ : ℝ) :
    MeasurableSet {x : ℝ × ℝ × ℝ | x.2.1 ≤ x.1 - δ ∧ x.2.2 ≤ x.1 - δ} := by
  refine MeasurableSet.inter (s₁ := {x : ℝ × ℝ × ℝ | x.2.1 ≤ x.1 - δ})
    (s₂ := {x : ℝ × ℝ × ℝ | x.2.2 ≤ x.1 - δ}) ?_ ?_
  · exact measurableSet_le (by fun_prop) (by fun_prop)
  · exact measurableSet_le (by fun_prop) (by fun_prop)

/-- If two independent draws from `ν` are below a third one by `δ` with probability zero, then one
draw is below another one by `δ` with probability zero. -/
theorem gap_eq_zero_of_triple (ν : Measure ℝ) [IsProbabilityMeasure ν] {δ : ℝ}
    (h : (ν.prod (ν.prod ν)) {x | x.2.1 ≤ x.1 - δ ∧ x.2.2 ≤ x.1 - δ} = 0) : gap ν (-δ) = 0 := by
  have hm := measurableSet_triple δ
  rw [Measure.measure_prod_null hm] at h
  have h1 : (ν.prod ν) {x : ℝ × ℝ | x.2 - x.1 ≤ -δ} = 0 := by
    rw [Measure.measure_prod_null (measurableSet_gap (-δ))]
    filter_upwards [h] with x hx
    have hx' : (ν.prod ν) (Set.Iic (x - δ) ×ˢ Set.Iic (x - δ)) = 0 := hx
    rw [Measure.prod_prod, mul_self_eq_zero] at hx'
    have e : Prod.mk x ⁻¹' {x : ℝ × ℝ | x.2 - x.1 ≤ -δ} = Set.Iic (x - δ) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Iic]
      constructor <;> intro h <;> linarith
    change ν (Prod.mk x ⁻¹' {x : ℝ × ℝ | x.2 - x.1 ≤ -δ}) = 0
    rw [e, hx']
  rw [gap, measureReal_def, h1, ENNReal.toReal_zero]

/-- **I.i.d. AREU violates Extremeness** (Strzalecki, p. 57), for every `v` and every distribution
of the shocks, if there are two prizes: in a menu of two lotteries and their midpoint, the midpoint
is chosen with positive probability if the three lotteries are close to each other. -/
theorem claim_4_6_areu_not_extreme [Nontrivial Z] (h : IIDAREURep P v ε ν ρ) : ¬ Extremeness ρ := by
  classical
  intro he
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Z
  set b : Lottery Z := pointMass x
  set c : Lottery Z := pointMass y
  have hbc : b ≠ c := pointMass_injective.ne hxy
  have := h.isProbabilityMeasure b
  have := h.nullSingletonClass b
  have := h.aru.ru.isProb
  have hc2 : (CE.StochasticChoice.half : ℝ) = 1 / 2 := rfl
  -- a number `δ` such that one draw is below another one by `δ` with positive probability
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, 0 < gap ν (-δ) := by
    have h1 := (continuous_gap ν).tendsto 0
    rw [gap_zero] at h1
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1
      (h1.eventually (eventually_gt_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
    refine ⟨δ / 2, half_pos hδ, h2 ?_⟩
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  set D := EU v b - EU v c with hD
  have hden : 0 < δ + |D| := by positivity
  let a : unitInterval := ⟨δ / (δ + |D|), (div_pos hδ hden).le, by
    rw [div_le_one hden]
    linarith [abs_nonneg D]⟩
  have ha : (a : ℝ) = δ / (δ + |D|) := rfl
  have ha0 : 0 < (a : ℝ) := div_pos hδ hden
  have haD : (a : ℝ) * |D| ≤ δ := by
    rw [ha, div_mul_eq_mul_div, div_le_iff₀ hden]
    nlinarith [abs_nonneg D]
  set r := mix CE.StochasticChoice.half b c with hr
  set p₁ := mix a b r with hp₁
  set p₃ := mix a c r with hp₃
  have hne : p₁ ≠ p₃ := fun e => hbc (mix_left_injective ha0 e)
  have hmid : r = mix CE.StochasticChoice.half p₁ p₃ := by
    refine lottery_ext fun z => ?_
    simp only [hp₁, hp₃, hr, mix_weights, hc2]
    ring
  have h1r : p₁ ≠ r := fun e => by
    have h1 : r = p₃ := by
      have h2 : mix CE.StochasticChoice.half p₁ p₃ = mix CE.StochasticChoice.half p₁ p₁ := by
        rw [← hmid, mix_self, e]
      rw [← e]
      exact (mix_right_injective CE.StochasticChoice.half_lt_one' h2).symm
    exact hne (e.trans h1)
  have h3r : p₃ ≠ r := fun e => by
    have h2 : mix CE.StochasticChoice.half p₁ p₃ = mix CE.StochasticChoice.half p₃ p₃ := by
      rw [← hmid, mix_self, e]
    exact hne (mix_left_injective CE.StochasticChoice.half_pos' h2)
  have h0 : ρ.P {p₁, p₃, r} r = 0 := by
    refine (extremeness_iff ρ).1 he _ r (by simp) ?_
    have := midpoint_not_extreme hne
    rwa [← hmid] at this
  have hd1 : EU v p₁ ≤ EU v r + δ := by
    have e : EU v p₁ = EU v r + a * D / 2 := by
      simp only [hp₁, hr, EU_mix, hc2, hD]
      ring
    have h1 := mul_le_mul_of_nonneg_left (le_abs_self D) ha0.le
    linarith [mul_nonneg ha0.le (abs_nonneg D)]
  have hd3 : EU v p₃ ≤ EU v r + δ := by
    have e : EU v p₃ = EU v r - a * D / 2 := by
      simp only [hp₃, hr, EU_mix, hc2, hD]
      ring
    have h1 := mul_le_mul_of_nonneg_left (neg_abs_le D) ha0.le
    linarith [mul_nonneg ha0.le (abs_nonneg D)]
  -- the joint law of the three shocks
  have hlaw : P.map (fun ω => (ε ω r, (ε ω p₁, ε ω p₃))) = ν.prod (ν.prod ν) := by
    have h1 := (h.indep.indepFun_prodMk h.measurable_shock p₁ p₃ r h1r h3r).symm
    rw [(indepFun_iff_map_prod_eq_prod_map_map (h.measurable_shock r).aemeasurable
      ((h.measurable_shock p₁).prodMk (h.measurable_shock p₃)).aemeasurable).1 h1, h.law,
      h.map_pair hne]
  refine hδ'.ne' (gap_eq_zero_of_triple ν ?_)
  have hm := measurableSet_triple δ
  rw [← hlaw, Measure.map_apply ((h.measurable_shock r).prodMk
    ((h.measurable_shock p₁).prodMk (h.measurable_shock p₃))) hm]
  rw [h.aru.ru.prob_eq _ r (by simp), measureReal_def, ENNReal.toReal_eq_zero_iff,
    or_iff_left (measure_ne_top _ _)] at h0
  refine measure_mono_null ?_ h0
  rintro ω ⟨h1, h2⟩ q hq
  simp only at h1 h2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl
  · linarith
  · linarith
  · exact le_rfl

/-- If all lotteries have the same expected utility, i.i.d. shocks choose each element of a menu
with the same probability. -/
theorem areu_uniform (h : IIDAREURep P v ε ν ρ) (hv : ∀ x y, v x = v y) {A : Finset (Lottery Z)}
    {p : Lottery Z} (hp : p ∈ A) : ρ.P A p = (A.card : ℝ)⁻¹ := by
  classical
  have := h.isProbabilityMeasure p
  have hEU : ∀ q r : Lottery Z, EU v q = EU v r := by
    intro q r
    obtain ⟨z, -⟩ : p.weights.support.Nonempty := by
      by_contra hn
      have h1 := weights_sum_eq_one (Finset.Subset.refl p.weights.support)
      rw [Finset.not_nonempty_iff_eq_empty.1 hn, Finset.sum_empty] at h1
      exact zero_ne_one h1
    rw [show v = fun _ => v z from funext fun x => hv x z, EU_const, EU_const]
  let T : A → Set (A → ℝ) := fun x => {e | ∀ q, e q ≤ e x}
  have hT : ∀ x, MeasurableSet (T x) := fun x => by
    simp only [T, Set.ofPred_forall]
    exact MeasurableSet.iInter fun q => measurableSet_le (by fun_prop) (by fun_prop)
  have hm : Measurable fun ω (x : A) => ε ω x := measurable_pi_iff.2 fun x => h.measurable_shock x
  have h1 : ∀ x : A, ρ.P A x = (Measure.pi fun _ : A => ν).real (T x) := by
    intro x
    have hmap : P.map (fun ω (x : A) => ε ω x) = Measure.pi fun _ : A => ν := by
      rw [map_restrict_independent h.indep h.measurable_shock A]
      simp only [h.law]
    rw [h.aru.ru.prob_eq A x x.2, ← hmap, map_measureReal_apply hm (hT x)]
    congr 1
    ext ω
    simp only [argmaxEvent, T, Set.mem_ofPred_eq, Set.mem_preimage, Subtype.forall]
    refine forall₂_congr fun q _ => ?_
    rw [hEU q x, add_le_add_iff_left]
  have h2 : ∀ x y : A, ρ.P A x = ρ.P A y := by
    intro x y
    let σ := Equiv.swap x y
    have hσ := measurePreserving_piCongrLeft (fun _ : A => ν) σ
    rw [h1, h1]
    have e : (MeasurableEquiv.piCongrLeft (fun _ : A => ℝ) σ) ⁻¹' T y = T x := by
      ext e
      have h3 : ∀ q, (MeasurableEquiv.piCongrLeft (fun _ : A => ℝ) σ) e (σ q) = e q := fun q =>
        Equiv.piCongrLeft_apply_apply (fun _ : A => ℝ) σ e q
      have hy : y = σ x := (Equiv.swap_apply_left x y).symm
      simp only [T, Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · intro h4 q
        have := h4 (σ q)
        rwa [h3, hy, h3] at this
      · intro h4 q
        obtain ⟨q', rfl⟩ := σ.surjective q
        rw [h3, hy, h3]
        exact h4 q'
    rw [← e, measureReal_def, measureReal_def, hσ.measure_preimage (hT y).nullMeasurableSet]
  have h3 := ρ.sum_eq_one A ⟨p, hp⟩
  rw [Finset.sum_congr rfl fun q hq => h2 ⟨q, hq⟩ ⟨p, hp⟩, Finset.sum_const, nsmul_eq_mul] at h3
  exact eq_inv_of_mul_eq_one_right h3

/-- **I.i.d. AREU violates Linearity iff `v` is not constant** (Strzalecki, p. 57). The book says
that it violates Linearity; if all prizes are equally good, the model chooses every element of a
menu with the same probability, and Linearity holds. -/
theorem claim_4_6_areu_linearity_iff (h : IIDAREURep P v ε ν ρ) :
    Linearity ρ ↔ ∀ x y, v x = v y := by
  classical
  constructor
  · intro hl
    by_contra hn
    obtain ⟨x, y, hxy⟩ : ∃ x y, v x < v y := by
      by_contra h'
      push Not at h'
      exact hn fun x y => le_antisymm (h' y x) (h' x y)
    have := h.isProbabilityMeasure (pointMass x)
    have := h.nullSingletonClass (pointMass x)
    have hne : pointMass y ≠ pointMass x := pointMass_injective.ne fun e => by
      rw [e] at hxy
      exact lt_irrefl _ hxy
    have h1 : ∀ a : unitInterval, 0 < (a : ℝ) → (a : ℝ) < 1 →
        gap ν (v y - v x) = gap ν (a * (v y - v x)) := by
      intro a h0 h1
      have h2 := hl a h0 h1 {pointMass y, pointMass x} (pointMass y) (by simp) (pointMass x)
      have e : mixMenus a {pointMass y, pointMass x} {pointMass x} =
          {mix a (pointMass y) (pointMass x), mix a (pointMass x) (pointMass x)} := by
        ext r
        simp only [mem_mixMenus, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
          exists_eq_left]
        exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩
      rw [e, ← ρ.binary_of_ne hne, ← ρ.binary_of_ne fun e => hne (mix_left_injective h0 e),
        h.binary_eq, h.binary_eq, EU_mix, EU_mix, EU_pointMass, EU_pointMass] at h2
      rw [h2]
      congr 1
      ring
    have h2 : gap ν (v y - v x) ≤ 1 / 2 := by
      have ht : Filter.Tendsto (fun n : ℕ => gap ν (1 / ((n : ℝ) + 2) * (v y - v x)))
          Filter.atTop (nhds (1 / 2)) := by
        have h3 := (Filter.tendsto_add_atTop_iff_nat 1).2
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have h4 := ((continuous_gap ν).tendsto _).comp (h3.mul_const (v y - v x))
        rw [zero_mul, gap_zero] at h4
        refine h4.congr fun n => ?_
        change gap ν (1 / (((n + 1 : ℕ) : ℝ) + 1) * (v y - v x)) = _
        push_cast
        ring_nf
      refine ge_of_tendsto' ht fun n => ?_
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hn1 : 1 / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one hn]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      exact (h1 ⟨1 / ((n : ℝ) + 2), (div_pos one_pos hn).le, hn1.le⟩ (div_pos one_pos hn) hn1).le
    exact absurd (gap_gt_half ν (sub_pos.2 hxy)) (not_lt.2 h2)
  · intro hv a h0 h1 A p hp r
    have hr := Finset.mem_singleton_self r
    rw [areu_uniform h hv hp, areu_uniform h hv (mix_mem_mixMenus a hp hr)]
    have e : mixMenus a A {r} = A.image fun q => mix a q r := by
      ext s
      simp [mem_mixMenus]
    rw [e, Finset.card_image_of_injective _ fun q q' h => mix_left_injective h0 h]

/-- **I.i.d. AREU can satisfy Linearity**, against the text on p. 57 of Strzalecki: take a constant
Bernoulli utility. -/
theorem claim_4_6_areu_linearity_printed_false (Z : Type u) :
    ∃ ρ : SCF (Lottery Z), HasIIDAREU ρ ∧ Linearity ρ := by
  obtain ⟨h1, h2, -⟩ := uniformShock_facts
  obtain ⟨ρ, h⟩ := exists_iidAREURep (fun _ : Z => (0 : ℝ)) uniformShock h2
  exact ⟨ρ, ⟨_, _, _, _, _, _, h⟩, (claim_4_6_areu_linearity_iff h).2 fun _ _ => rfl⟩

/-! ### Row 3 -/

/-- The three orders of a Condorcet cycle on the prizes `0, 1, 2`. -/
def condorcetOrder : Fin 3 → CE.StochasticChoice.StrictUtility (Fin 3) :=
  ![Equiv.swap 0 2, Equiv.swap 1 2, Equiv.swap 0 1]

/-- **Random expected utility can violate weak stochastic transitivity** (Strzalecki, p. 58, Table
4.1, row 3): draw the ranking of three prizes from a Condorcet cycle. -/
theorem claim_4_6_reu_not_wst : ∃ ρ : SCF (Lottery (Fin 3)), HasREU ρ ∧ ¬ WST ρ := by
  have hw : CE.StochasticChoice.IsPreferenceDistribution
      (mixPreference (fun _ => (1 / 3 : ℝ)) condorcetOrder) :=
    isPreferenceDistribution_mixPreference (fun _ => by norm_num) (by norm_num) _
  have := isProbabilityMeasure_cubeMixture hw
  obtain ⟨ρ, h⟩ := claim_4_3_smooth_law (cubeMixture_absolutelyContinuous
    (mixPreference (fun _ => (1 / 3 : ℝ)) condorcetOrder))
  refine ⟨ρ, h.hasREU, fun hWST => ?_⟩
  have key : ∀ x y : Fin 3, x ≠ y → ρ.binary (pointMass x) (pointMass y) =
      ∑ i with ∀ z ∈ ({x, y} : Finset (Fin 3)), condorcetOrder i z ≤ condorcetOrder i x,
        (1 / 3 : ℝ) := by
    intro x y hxy
    classical
    rw [ρ.binary_of_ne (pointMass_injective.ne hxy), h.ru.prob_eq _ _ (by simp)]
    have e : argmaxEvent (fun u : Fin 3 → ℝ => EU u) {pointMass x, pointMass y} (pointMass x) =
        utilityEvent {x, y} x := by
      ext u
      simp [argmaxEvent, utilityEvent, EU_pointMass]
    rw [e, cubeMixture_real hw.1]
    convert sum_mixPreference (fun _ => (1 / 3 : ℝ)) condorcetOrder
      fun o => ∀ z ∈ ({x, y} : Finset (Fin 3)), o z ≤ o x
  have h01 : StochPref ρ (pointMass 0) (pointMass 1) := by
    rw [StochPref, key 0 1 (by decide), Finset.sum_const,
      show (Finset.univ.filter fun i : Fin 3 => ∀ z ∈ ({0, 1} : Finset (Fin 3)),
        condorcetOrder i z ≤ condorcetOrder i 0).card = 2 by decide]
    norm_num
  have h12 : StochPref ρ (pointMass 1) (pointMass 2) := by
    rw [StochPref, key 1 2 (by decide), Finset.sum_const,
      show (Finset.univ.filter fun i : Fin 3 => ∀ z ∈ ({1, 2} : Finset (Fin 3)),
        condorcetOrder i z ≤ condorcetOrder i 1).card = 2 by decide]
    norm_num
  have h02 := hWST _ _ _ h01 h12
  rw [StochPref, key 0 2 (by decide), Finset.sum_const,
    show (Finset.univ.filter fun i : Fin 3 => ∀ z ∈ ({0, 2} : Finset (Fin 3)),
      condorcetOrder i z ≤ condorcetOrder i 0).card = 1 by decide] at h02
  norm_num at h02

/-! ### Rows 4 and 5 -/

variable {S : Set ℝ} {U : Ω → Lottery S → ℝ} {w : S → ℝ} {η : Ω → Lottery S → ℝ}
  {τ : SCF (Lottery S)}

/-- An alternative that is at least as good with probability one is chosen for sure. -/
theorem binary_eq_one_of_ae {X : Type*} {P : Measure Ω} {U : Ω → X → ℝ} {ρ : SCF X}
    (h : RURep P U ρ) {x y : X} (hxy : x ≠ y) (h1 : ∀ᵐ ω ∂P, U ω y ≤ U ω x) :
    ρ.binary x y = 1 := by
  classical
  have := h.isProb
  rw [ρ.binary_of_ne hxy, h.prob_eq _ x (by simp)]
  refine (measureReal_congr (t := Set.univ) ?_).trans probReal_univ
  refine Filter.eventuallyEqSet_univ.2 ?_
  filter_upwards [h1] with ω hω z hz
  rcases Finset.mem_insert.1 hz with rfl | hz
  · exact le_rfl
  · rwa [Finset.mem_singleton.1 hz]

/-- **Random expected utility is monotone in first-order stochastic dominance with probability one
if the utilities are increasing with probability one** (Strzalecki, p. 58, Table 4.1, row 4). -/
theorem claim_4_6_fosd_reu (h : REURep P U τ)
    (hU : ∀ᵐ ω ∂P, Monotone fun x => U ω (pointMass x)) :
    (∀ᵐ ω ∂P, ∀ p q, FOSD p q → U ω q ≤ U ω p) ∧
      ∀ p q, p ≠ q → FOSD p q → τ.binary p q = 1 := by
  have h1 : ∀ᵐ ω ∂P, ∀ p q, FOSD p q → U ω q ≤ U ω p := by
    filter_upwards [hU, h.bernoulli.2] with ω h1 h2 p q hpq
    rw [h2]
    exact hpq _ h1
  exact ⟨h1, fun p q hpq hd => binary_eq_one_of_ae h.ru hpq (h1.mono fun ω h => h p q hd)⟩

/-- **Random expected utility is monotone in the concave order with probability one if the utilities
are concave with probability one** (Strzalecki, p. 58, Table 4.1, row 5). -/
theorem claim_4_6_cv_reu (h : REURep P U τ)
    (hU : ∀ᵐ ω ∂P, ConcaveOnPrizes fun x => U ω (pointMass x)) :
    (∀ᵐ ω ∂P, ∀ p q, ConcaveOrder p q → U ω q ≤ U ω p) ∧
      ∀ p q, p ≠ q → ConcaveOrder p q → τ.binary p q = 1 := by
  have h1 : ∀ᵐ ω ∂P, ∀ p q, ConcaveOrder p q → U ω q ≤ U ω p := by
    filter_upwards [hU, h.bernoulli.2] with ω h1 h2 p q hpq
    rw [h2]
    exact hpq _ h1
  exact ⟨h1, fun p q hpq hd => binary_eq_one_of_ae h.ru hpq (h1.mono fun ω h => h p q hd)⟩

/-- **An i.i.d. AREU with a strictly increasing `v` chooses a dominating lottery with probability
more than `1/2`, and less than one if the shocks have full support** (Strzalecki, p. 58, Table 4.1,
row 4). -/
theorem claim_4_6_fosd_areu (h : IIDAREURep P w η ν τ) (hw : StrictMono w) {p q : Lottery S}
    (hpq : p ≠ q) (hd : FOSD p q) :
    1 / 2 < τ.binary p q ∧ (ν.IsOpenPosMeasure → τ.binary p q < 1) := by
  have := h.isProbabilityMeasure p
  have := h.nullSingletonClass p
  rw [h.binary_eq]
  exact ⟨gap_gt_half ν (sub_pos.2 (hd.EU_lt hpq hw)), fun _ => gap_lt_one ν _⟩

/-- **The assumptions of row 4 of Table 4.1 are needed** (Strzalecki, p. 58), already with the two
prizes `0` and `1`. The definition of random expected utility allows decreasing utilities:
there is a random expected utility that chooses the prize `0` over the prize `1` for sure. And the
shocks of an i.i.d. AREU need not have full support: there is one with an increasing `v` that
chooses the prize `1` over the prize `0` for sure, not with a probability in `(1/2, 1)`. -/
theorem claim_4_6_fosd_printed_false : ∃ x y : ({0, 1} : Set ℝ), x < y ∧
    (∃ ρ : SCF (Lottery ({0, 1} : Set ℝ)), HasREU ρ ∧
      ρ.binary (pointMass y) (pointMass x) = 0) ∧
    ∃ ρ : SCF (Lottery ({0, 1} : Set ℝ)), (∃ v : ({0, 1} : Set ℝ) → ℝ, StrictMono v ∧
      ∃ ν : Measure ℝ, IIDAREURep (Measure.infinitePi fun _ => ν) v (fun e => e) ν ρ) ∧
      ρ.binary (pointMass y) (pointMass x) = 1 := by
  classical
  let x : ({0, 1} : Set ℝ) := ⟨0, by simp⟩
  let y : ({0, 1} : Set ℝ) := ⟨1, by simp⟩
  have hxy : x < y := by
    change (0 : ℝ) < 1
    exact one_pos
  have hne : pointMass x ≠ pointMass y := pointMass_injective.ne hxy.ne
  have hcov : ∀ z : ({0, 1} : Set ℝ), z = x ∨ z = y := by
    rintro ⟨z, hz⟩
    rcases hz with rfl | hz
    · exact Or.inl rfl
    · exact Or.inr (Subtype.ext hz)
  refine ⟨x, y, hxy, ?_, ?_⟩
  · -- the utility `-z`; different lotteries have different expected values
    have hinj : ∀ p q : Lottery ({0, 1} : Set ℝ), p ≠ q →
        EU (fun z : ({0, 1} : Set ℝ) => -(z : ℝ)) p ≠
          EU (fun z : ({0, 1} : Set ℝ) => -(z : ℝ)) q := by
      intro p q hpq he
      refine hpq ?_
      have h1 : ∀ r : Lottery ({0, 1} : Set ℝ), r.weights x + r.weights y = 1 ∧
          EU (fun z : ({0, 1} : Set ℝ) => -(z : ℝ)) r = -r.weights y := by
        intro r
        have hsub : r.weights.support ⊆ {x, y} := fun z _ => by
          rcases hcov z with h | h <;> simp [h]
        refine ⟨?_, ?_⟩
        · have h := weights_sum_eq_one hsub
          rwa [Finset.sum_pair hxy.ne] at h
        · rw [EU_eq_sum _ hsub, Finset.sum_pair hxy.ne]
          change r.weights x * -(0 : ℝ) + r.weights y * -(1 : ℝ) = _
          ring
      obtain ⟨h2, h3⟩ := h1 p
      obtain ⟨h4, h5⟩ := h1 q
      have h6 : p.weights y = q.weights y := by linarith
      refine lottery_ext fun z => ?_
      rcases hcov z with rfl | rfl <;> linarith
    obtain ⟨ρ, h⟩ := exists_reuRep (Measure.dirac ())
      (v := fun _ (z : ({0, 1} : Set ℝ)) => -(z : ℝ)) measurable_const
      fun p q hpq => Filter.Eventually.of_forall fun _ => hinj p q hpq
    refine ⟨ρ, h.hasREU, ?_⟩
    have h1 : ρ.binary (pointMass x) (pointMass y) = 1 :=
      binary_eq_one_of_ae h.ru hne (Filter.Eventually.of_forall fun _ => by
        simp only [EU_pointMass]
        exact neg_le_neg hxy.le)
    have h2 := ρ.binary_add (pointMass x) (pointMass y)
    linarith
  · obtain ⟨h1, h2, h3⟩ := uniformShock_facts
    obtain ⟨ρ, h⟩ := exists_iidAREURep (fun z : ({0, 1} : Set ℝ) => (z : ℝ)) uniformShock h2
    refine ⟨ρ, ⟨_, fun a b hab => hab, _, h⟩, ?_⟩
    rw [h.binary_eq, EU_pointMass, EU_pointMass]
    refine gap_eq_one _ h3 ?_
    change (1 : ℝ) - 0 ≤ 1 - 0
    exact le_rfl

end Strzalecki.StochasticRisk
