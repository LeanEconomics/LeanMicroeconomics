/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Probability.Distributions.Gaussian.Real
import StrzaleckiLogitMixtures.LuceLogit

/-!
# Additive random utility with i.i.d. shocks

Strzalecki, *Stochastic Choice Theory*, Section 3.2.1 (pp. 31-32) and Section 3.2.3 (pp. 32-33):
Definition 3.9, the Fechnerian formula (3.3), Axiom 3.12 and the example of the blue and the red bus
(Examples 3.11 and 3.13).

* "I.i.d. for every `x ≠ y`" in Definition 3.9 is read as joint independence of all shocks. This is
  what Example 3.11 uses for menus with three alternatives.
* The book derives Interchangeability for i.i.d. shocks "with positive density". A density is
  enough (`claim_3_2_interchangeability`): two independent copies of a real random variable are
  within any given distance of each other with positive probability.
* The shocks `±10`, `±1` and `0` of Example 3.13 are discrete, so they are not smooth as
  Definition 1.11 demands. They give the probabilities of the example, and so do small smooth
  perturbations of them (`example_3_13_independent`).
-/

namespace Strzalecki.LogitMixtures

open MeasureTheory ProbabilityTheory Filter Topology Strzalecki.RandomUtility

universe u

variable {X : Type u} {Ω : Type*} [MeasurableSpace Ω]

/-- The shocks `ε(x)`, `x ∈ X`, are independent and each has the distribution `μ`. -/
structure IIDShocks (P : Measure Ω) (μ : Measure ℝ) (ε : Ω → X → ℝ) : Prop where
  isProb : IsProbabilityMeasure μ
  indep : iIndepFun (fun x ω => ε ω x) P
  law : ∀ x, P.map (fun ω => ε ω x) = μ

/-- **Definition 3.9** (Strzalecki, p. 31): `ρ` is represented by the additive random utility
`v + ε` with i.i.d. shocks, whose common distribution is `μ`. -/
def IIDARURep (P : Measure Ω) (μ : Measure ℝ) (v : X → ℝ) (ε : Ω → X → ℝ) (ρ : SCF X) : Prop :=
  ARURep P v ε ρ ∧ IIDShocks P μ ε

theorem IIDARURep.aru {P : Measure Ω} {μ : Measure ℝ} {v : X → ℝ} {ε : Ω → X → ℝ} {ρ : SCF X}
    (h : IIDARURep P μ v ε ρ) : ARURep P v ε ρ := h.1

theorem IIDARURep.iid {P : Measure Ω} {μ : Measure ℝ} {v : X → ℝ} {ε : Ω → X → ℝ} {ρ : SCF X}
    (h : IIDARURep P μ v ε ρ) : IIDShocks P μ ε := h.2

/-- **Definition 3.9** (Strzalecki, p. 31): `ρ` has a representation by an additive random utility
with i.i.d. shocks. -/
def HasIIDARU (ρ : SCF X) : Prop := ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
  (μ : Measure ℝ) (v : X → ℝ) (ε : Ω → X → ℝ), IIDARURep P μ v ε ρ

theorem HasIIDARU.hasARU {ρ : SCF X} (h : HasIIDARU ρ) : HasARU ρ := by
  obtain ⟨Ω, m, P, μ, v, ε, h⟩ := h
  exact ⟨Ω, m, P, v, ε, h.aru⟩

/-- **Every distribution with a density defines i.i.d. additive random utility models**, for every
set `X` and every utility `v`. -/
theorem exists_iidARU (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ ≪ volume) (v : X → ℝ) :
    ∃ ρ : SCF X, IIDARURep (Measure.infinitePi fun _ : X => μ) μ v (fun e => e) ρ := by
  obtain ⟨hind, hlaw⟩ := CE.StochasticChoice.canonical_shocks (X := X) μ
  obtain ⟨ρ, hρ⟩ := exists_aruRep (Measure.infinitePi fun _ : X => μ) measurable_id'
    (isSmooth_of_independent hind (fun x => measurable_pi_apply x) fun x => by rwa [hlaw x]) v
  exact ⟨ρ, hρ, inferInstance, hind, hlaw⟩

/-- **I.i.d. probit** (Strzalecki, pp. 31 and 36): i.i.d. normal shocks with any positive variance
define an i.i.d. additive random utility model for every utility `v`. -/
theorem claim_3_2_probit {s : NNReal} (hs : s ≠ 0) (v : X → ℝ) :
    ∃ ρ : SCF X, IIDARURep (Measure.infinitePi fun _ : X => gaussianReal 0 s) (gaussianReal 0 s) v
      (fun e => e) ρ :=
  exists_iidARU _ (gaussianReal_absolutelyContinuous 0 hs) v

/-- **Logit is an i.i.d. additive random utility model** (Strzalecki, p. 31). -/
theorem claim_3_2_logit {lam : ℝ} {v : X → ℝ} {ρ : SCF X} (h : HasLogit lam v ρ) :
    HasIIDARU ρ := by
  obtain ⟨Ω, m, P, ε, h, hG⟩ := h
  have := h.ru.isProb
  have hm := fun x => measurable_pi_iff.1 h.measurable x
  by_cases hlam : lam = 0
  · subst hlam
    rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
    · exact ⟨Ω, m, P, Measure.dirac 0, v, _, h, inferInstance,
        hG.1.comp (fun _ t => 0 * t) fun _ => by fun_prop, fun x => (hX.false x).elim⟩
    · refine ⟨Ω, m, P, P.map fun ω => 0 * ε ω x, v, _, h,
        inferInstance,
        hG.1.comp (fun _ t => 0 * t) fun _ => by fun_prop, fun y => by simp only [zero_mul]⟩
  have hε : ∀ x, Measurable fun ω => ε ω x := fun x => by
    have h1 := (hm x).const_mul lam⁻¹
    simpa only [← mul_assoc, inv_mul_cancel₀ hlam, one_mul] using h1
  have := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
  refine ⟨Ω, m, P, (CE.StochasticChoice.gumbelMeasure 1).map fun t => lam * t, v, _, h,
    inferInstance,
    hG.1.comp (fun _ t => lam * t) fun _ => by fun_prop, fun x => ?_⟩
  rw [← map_eq_gumbel (hε x) (hG.2 x), Measure.map_map (by fun_prop) (hε x)]
  rfl

/-! ### The distribution of the difference of two shocks -/

/-- The distribution function `F` of the difference `ε(y) - ε(x)` of two independent shocks with
distribution `μ`. -/
noncomputable def differenceCDF (μ : Measure ℝ) (t : ℝ) : ℝ :=
  (μ.prod μ).real {p | p.2 - p.1 ≤ t}

theorem measurableSet_difference (t : ℝ) : MeasurableSet {p : ℝ × ℝ | p.2 - p.1 ≤ t} :=
  measurableSet_le (by fun_prop) measurable_const

theorem differenceCDF_mono (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Monotone (differenceCDF μ) := fun _ _ h =>
  measureReal_mono fun p (hp : p.2 - p.1 ≤ _) => (le_trans hp h : p.2 - p.1 ≤ _)

/-- For a distribution with a density the difference of the shocks has no atoms. -/
theorem measure_difference_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ ≪ volume) (t : ℝ) :
    (μ.prod μ) {p | p.2 - p.1 = t} = 0 := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.2 - p.1 = t} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  rw [Measure.measure_prod_null hm]
  refine Eventually.of_forall fun a => ?_
  have h1 : Prod.mk a ⁻¹' {p : ℝ × ℝ | p.2 - p.1 = t} = {a + t} := by
    ext b
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor <;> intro h <;> linarith
  dsimp only
  rw [h1]
  exact hμ (by simp)

/-- **The difference of the shocks is symmetric** (Strzalecki, p. 32): `F(-t) = 1 - F(t)`. -/
theorem claim_3_2_symmetric {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ ≪ volume) (t : ℝ) :
    differenceCDF μ (-t) = 1 - differenceCDF μ t := by
  have h1 : (μ.prod μ).real {p | p.2 - p.1 ≤ -t} = (μ.prod μ).real {p | t ≤ p.2 - p.1} := by
    conv_lhs => rw [← Measure.prod_swap]
    rw [map_measureReal_apply measurable_swap (measurableSet_difference (-t))]
    congr 1
    ext p
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap]
    constructor <;> intro h <;> linarith
  have h2 : (μ.prod μ).real {p | t ≤ p.2 - p.1} = (μ.prod μ).real {p | p.2 - p.1 ≤ t}ᶜ := by
    refine measureReal_congr ?_
    have h3 : ∀ᵐ p ∂(μ.prod μ), p.2 - p.1 ≠ t := by
      rw [ae_iff]
      simpa only [not_not, ne_eq] using measure_difference_eq hμ t
    refine Filter.eventuallyEqSet_iff.2 (h3.mono fun p hp => ?_)
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
    exact ⟨fun h => lt_of_le_of_ne h hp.symm, le_of_lt⟩
  rw [differenceCDF, h1, h2, probReal_compl_eq_one_sub (measurableSet_difference t), differenceCDF]

theorem differenceCDF_zero {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ ≪ volume) :
    differenceCDF μ 0 = 1 / 2 := by
  have h := claim_3_2_symmetric hμ 0
  rw [neg_zero] at h
  linarith

/-- **Two independent copies of a random variable are close to each other with positive
probability**, whatever the distribution is. -/
theorem difference_small_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] {d : ℝ} (hd : 0 < d) :
    0 < (μ.prod μ).real {p | |p.2 - p.1| < d} := by
  have h1 : ∃ k : ℤ, μ {r : ℝ | ⌊r / d⌋ = k} ≠ 0 := by
    by_contra h
    push Not at h
    have h2 := measure_iUnion_null h
    have h3 : (⋃ k : ℤ, {r : ℝ | ⌊r / d⌋ = k}) = Set.univ :=
      Set.eq_univ_of_forall fun r => Set.mem_iUnion.2 ⟨_, rfl⟩
    rw [h3, measure_univ] at h2
    exact one_ne_zero h2
  obtain ⟨k, hk⟩ := h1
  have h2 : {r : ℝ | ⌊r / d⌋ = k} ×ˢ {r : ℝ | ⌊r / d⌋ = k} ⊆ {p : ℝ × ℝ | |p.2 - p.1| < d} := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    have h3 := Int.abs_sub_lt_one_of_floor_eq_floor (hb.trans ha.symm : ⌊b / d⌋ = ⌊a / d⌋)
    rwa [← sub_div, abs_div, abs_of_pos hd, div_lt_one hd] at h3
  have h3 := measure_mono (μ := μ.prod μ) h2
  rw [Measure.prod_prod] at h3
  exact ENNReal.toReal_pos
    (ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.2 (mul_ne_zero hk hk)) h3)) (measure_ne_top _ _)

/-- **`F(t) = 1/2` only for `t = 0`.** -/
theorem differenceCDF_eq_half {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ ≪ volume) {t : ℝ} :
    differenceCDF μ t = 1 / 2 ↔ t = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ differenceCDF_zero hμ⟩
  by_contra ht
  have h1 : differenceCDF μ |t| = 1 / 2 := by
    rcases abs_choice t with h2 | h2 <;> rw [h2]
    · exact h
    · rw [claim_3_2_symmetric hμ, h]
      norm_num
  have h2 : differenceCDF μ (-|t|) = 1 / 2 := by
    rw [claim_3_2_symmetric hμ, h1]
    norm_num
  have h3 := difference_small_pos μ (abs_pos.2 ht)
  have h4 : (μ.prod μ).real {p | |p.2 - p.1| < |t|} ≤
      (μ.prod μ).real ({p | p.2 - p.1 ≤ |t|} \ {p | p.2 - p.1 ≤ -|t|}) :=
    measureReal_mono fun p hp => ⟨(show p.2 - p.1 ≤ |t| from (abs_lt.1 hp).2.le),
      fun h' : p.2 - p.1 ≤ -|t| => absurd (abs_lt.1 hp).1 (not_lt.2 h')⟩
  have hsub : {p : ℝ × ℝ | p.2 - p.1 ≤ -|t|} ⊆ {p | p.2 - p.1 ≤ |t|} :=
    fun p (hp : p.2 - p.1 ≤ -|t|) => le_trans hp (neg_le_self (abs_nonneg t))
  rw [measureReal_sdiff hsub (measurableSet_difference _)] at h4
  unfold differenceCDF at h1 h2
  linarith

/-! ### Choices from pairs -/

/-- The distribution of the shocks has a density. -/
theorem IIDARURep.law_absolutelyContinuous {P : Measure Ω} {μ : Measure ℝ} {v : X → ℝ}
    {ε : Ω → X → ℝ} {ρ : SCF X} (h : IIDARURep P μ v ε ρ) (x : X) : μ ≪ volume := by
  have h1 := h.aru.smooth {x}
  let i : ({x} : Finset X) := ⟨x, Finset.mem_singleton_self x⟩
  have hm : Measurable fun ω (y : ({x} : Finset X)) => ε ω y :=
    measurable_pi_iff.2 fun y => measurable_pi_iff.1 h.aru.measurable y
  have h2 := (h1.map (measurable_pi_apply i)).trans
    (Measure.quasiMeasurePreserving_eval (fun _ => volume) i).absolutelyContinuous
  rw [Measure.map_map (measurable_pi_apply i) hm] at h2
  rw [← h.iid.law x]
  exact h2

/-- **Equation (3.3)** (Strzalecki, p. 32): `ρ(x, y) = F(v(x) - v(y))`, where `F` is the
distribution function of the difference of two shocks; `F` is the same for all pairs. -/
theorem equation_3_3 {P : Measure Ω} {μ : Measure ℝ} {v : X → ℝ} {ε : Ω → X → ℝ} {ρ : SCF X}
    (h : IIDARURep P μ v ε ρ) (x y : X) : ρ.binary x y = differenceCDF μ (v x - v y) := by
  classical
  have := h.iid.isProb
  have := h.aru.ru.isProb
  by_cases hxy : x = y
  · subst hxy
    rw [SCF.binary_self, sub_self, differenceCDF_zero (h.law_absolutelyContinuous x)]
  have hε := fun x => measurable_pi_iff.1 h.aru.measurable x
  have h1 := (indepFun_iff_map_prod_eq_prod_map_map (hε x).aemeasurable (hε y).aemeasurable).1
    (h.iid.indep.indepFun hxy)
  rw [h.iid.law x, h.iid.law y] at h1
  rw [SCF.binary_of_ne ρ hxy, h.aru.ru.prob_eq _ x (Finset.mem_insert_self x {y}), differenceCDF,
    ← h1, map_measureReal_apply ((hε x).prodMk (hε y)) (measurableSet_difference _)]
  congr 1
  ext ω
  simp only [argmaxEvent, Set.mem_ofPred_eq, Finset.forall_mem_insert, Finset.mem_singleton,
    forall_eq, le_refl, true_and, Set.mem_preimage]
  constructor <;> intro h <;> linarith

/-- **In an i.i.d. model `x` and `y` are chosen equally often from `{x, y}` only if `v(x) = v(y)`**
(Strzalecki, p. 33: "all three modes of transportation must be indifferent in terms of `v`"). -/
theorem claim_3_2_half {P : Measure Ω} {μ : Measure ℝ} {v : X → ℝ} {ε : Ω → X → ℝ} {ρ : SCF X}
    (h : IIDARURep P μ v ε ρ) (x y : X) : ρ.binary x y = 1 / 2 ↔ v x = v y := by
  have := h.iid.isProb
  rw [equation_3_3 h, differenceCDF_eq_half (h.law_absolutelyContinuous x), sub_eq_zero]

/-- **Axiom 3.12, Interchangeability** (Strzalecki, p. 33): if `ρ(x, y) = 1/2`, then
`ρ(x, z) = ρ(y, z)` for all `z ≠ x, y`. -/
def Interchangeability (ρ : SCF X) : Prop :=
  ∀ x y z : X, z ≠ x → z ≠ y → ρ.binary x y = 1 / 2 → ρ.binary x z = ρ.binary y z

/-- **I.i.d. additive random utility satisfies Interchangeability** (Strzalecki, p. 33). The book
assumes a positive density; any density will do. -/
theorem claim_3_2_interchangeability {ρ : SCF X} (h : HasIIDARU ρ) : Interchangeability ρ := by
  obtain ⟨Ω, m, P, μ, v, ε, h⟩ := h
  intro x y z _ _ hxy
  rw [equation_3_3 h, equation_3_3 h, (claim_3_2_half h x y).1 hxy]

/-! ### Example 3.11 -/

/-- With i.i.d. shocks and equal utilities all alternatives of the menu have the same
probability. -/
theorem IIDARURep.uniform {P : Measure Ω} {μ : Measure ℝ} {v : X → ℝ} {ε : Ω → X → ℝ} {ρ : SCF X}
    (h : IIDARURep P μ v ε ρ) {A : Finset X} {c : ℝ} (hv : ∀ x ∈ A, v x = c) {x : X}
    (hx : x ∈ A) : ρ.P A x = 1 / A.card := by
  classical
  have := h.iid.isProb
  have h1 : ∀ y ∈ A, ρ.P A y = ∫ t, μ.real (Set.Iic t) ^ (A.card - 1) ∂μ := by
    intro y hy
    rw [h.aru.ru.prob_eq A y hy]
    refine (CE.StochasticChoice.weak_choice_eq_integral h.iid.indep
      (fun x => measurable_pi_iff.1 h.aru.measurable x) h.iid.law v A y).trans ?_
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [← Finset.card_erase_of_mem hy, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun z hz => ?_
    rw [hv y hy, hv z (Finset.mem_of_mem_erase hz), sub_self, zero_add]
  have h2 := ρ.sum_eq_one A ⟨x, hx⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, ← h1 x hx] at h2
  have h3 : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hx)
  rw [eq_div_iff h3, mul_comm]
  exact h2

/-- **I.i.d. models with fifty-fifty choices from pairs choose uniformly**: if `t` is chosen with
probability one half against every other element of `A`, then every element of `A` is chosen from
`A` with probability `1 / |A|`. -/
theorem claim_3_2_equal_shares {ρ : SCF X} (h : HasIIDARU ρ) {A : Finset X} {t : X}
    (h2 : ∀ x ∈ A, ρ.binary t x = 1 / 2) {x : X} (hx : x ∈ A) : ρ.P A x = 1 / A.card := by
  obtain ⟨Ω, m, P, μ, v, ε, h⟩ := h
  exact h.uniform (c := v t) (fun y hy => ((claim_3_2_half h t y).1 (h2 y hy)).symm) hx

/-- **Example 3.11, the blue bus and the red bus** (Strzalecki, p. 32): if an i.i.d. additive random
utility model has `ρ(t, bb) = ρ(t, rb) = 1/2`, then `v(t) = v(bb) = v(rb)` in every i.i.d.
representation, also `ρ(bb, rb) = 1/2`, and the train is chosen from all three with probability
`1/3`. -/
theorem example_3_11 [DecidableEq X] {ρ : SCF X} (h : HasIIDARU ρ) {t bb rb : X} (h1 : t ≠ bb)
    (h2 : t ≠ rb) (h3 : bb ≠ rb) (hb : ρ.P {t, bb} t = 1 / 2) (hr : ρ.P {t, rb} t = 1 / 2) :
    (∀ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (μ : Measure ℝ) (v : X → ℝ)
      (ε : Ω → X → ℝ), IIDARURep P μ v ε ρ → v t = v bb ∧ v t = v rb) ∧
      ρ.P {bb, rb} bb = 1 / 2 ∧ ρ.P {t, bb, rb} t = 1 / 3 := by
  rw [← SCF.binary_of_ne ρ h1] at hb
  rw [← SCF.binary_of_ne ρ h2] at hr
  refine ⟨fun Ω m P μ v ε h => ⟨(claim_3_2_half h t bb).1 hb, (claim_3_2_half h t rb).1 hr⟩, ?_, ?_⟩
  · obtain ⟨Ω, m, P, μ, v, ε, h⟩ := h
    rw [← SCF.binary_of_ne ρ h3, claim_3_2_half h, ← (claim_3_2_half h t bb).1 hb]
    exact (claim_3_2_half h t rb).1 hr
  · have hc : ({t, bb, rb} : Finset X).card = 3 :=
      Finset.card_eq_three.2 ⟨t, bb, rb, h1, h2, h3, rfl⟩
    rw [claim_3_2_equal_shares h (t := t) (fun x hx => ?_) (Finset.mem_insert_self t _), hc]
    · norm_num
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · exact SCF.binary_self ρ x
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hb
      · exact Finset.mem_singleton.1 hx ▸ hr

/-- **`n` colours of buses** (Strzalecki, p. 33): with buses `b(0), b(1), …`, each chosen with
probability one half against the train, an i.i.d. model gives the train the share `1/(n + 1)` when
there are `n` buses, and this goes to zero. -/
theorem claim_3_2_many_buses [DecidableEq X] {ρ : SCF X} (h : HasIIDARU ρ) {t : X} {b : ℕ → X}
    (hb : Function.Injective b) (ht : ∀ n, b n ≠ t) (h2 : ∀ n, ρ.P {t, b n} t = 1 / 2) :
    (∀ n, ρ.P (insert t ((Finset.range n).image b)) t = 1 / ((n : ℝ) + 1)) ∧
      Tendsto (fun n => ρ.P (insert t ((Finset.range n).image b)) t) atTop (𝓝 0) := by
  have h3 : ∀ n, ρ.P (insert t ((Finset.range n).image b)) t = 1 / ((n : ℝ) + 1) := by
    intro n
    have hn : t ∉ (Finset.range n).image b := fun hm => by
      obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hm
      exact ht k hk
    rw [claim_3_2_equal_shares h (t := t) (fun x hx => ?_) (Finset.mem_insert_self t _),
      Finset.card_insert_of_notMem hn, Finset.card_image_of_injective _ hb, Finset.card_range,
      Nat.cast_add, Nat.cast_one]
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact SCF.binary_self ρ x
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
      rw [SCF.binary_of_ne ρ (ht k).symm, h2]
  refine ⟨h3, ?_⟩
  simp only [h3]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- The hypotheses of Example 3.11 and of `claim_3_2_many_buses` hold in logit with `v = 0`. -/
theorem claim_3_2_buses_instance : ∃ ρ : SCF (Option ℕ), HasIIDARU ρ ∧
    ∀ n : ℕ, ρ.P {none, some n} none = 1 / 2 := by
  obtain ⟨ρ, hρ⟩ := claim_3_1_logit_exists one_pos (fun _ : Option ℕ => (0 : ℝ))
  refine ⟨ρ, claim_3_2_logit hρ, fun n => ?_⟩
  rw [theorem_3_1 hρ (Finset.mem_insert_self _ _), Finset.sum_pair (by simp)]
  norm_num

/-! ### Example 3.13 -/

/-- The four strict preferences of **Example 3.13** (Strzalecki, p. 33) on `{t, bb, rb} =
{0, 1, 2}`: `t ≻ bb ≻ rb`, `t ≻ rb ≻ bb`, `bb ≻ rb ≻ t` and `rb ≻ bb ≻ t`. -/
def busOrder : Fin 4 → CE.StochasticChoice.StrictUtility (Fin 3) :=
  ![Equiv.swap 0 2, (finRotate 3).symm, Equiv.swap 1 2, Equiv.refl _]

/-- The distribution of **Example 3.13**: weight `1/4` for each of the four orders. -/
noncomputable def busLaw : CE.StochasticChoice.StrictUtility (Fin 3) → ℝ :=
  mixPreference (fun _ => 1 / 4) busOrder

theorem busOrder_spec :
    (busOrder 0 2 < busOrder 0 1 ∧ busOrder 0 1 < busOrder 0 0) ∧
    (busOrder 1 1 < busOrder 1 2 ∧ busOrder 1 2 < busOrder 1 0) ∧
    (busOrder 2 0 < busOrder 2 2 ∧ busOrder 2 2 < busOrder 2 1) ∧
    (busOrder 3 0 < busOrder 3 1 ∧ busOrder 3 1 < busOrder 3 2) := by decide

/-- The choice probabilities that are wanted in the bus example (Strzalecki, p. 33): fifty-fifty
from every pair, `1/2` for the train and `1/4` for each of the buses from all three. -/
def BusShares (ρ : SCF (Fin 3)) : Prop :=
  ρ.P {0, 1} 0 = 1 / 2 ∧ ρ.P {0, 2} 0 = 1 / 2 ∧ ρ.P {1, 2} 1 = 1 / 2 ∧
    ρ.P {0, 1, 2} 0 = 1 / 2 ∧ ρ.P {0, 1, 2} 1 = 1 / 4 ∧ ρ.P {0, 1, 2} 2 = 1 / 4

/-- **Example 3.13** (Strzalecki, p. 33): the distribution over the four orders represents a
stochastic choice function with the desired probabilities; it is a random utility model and an
additive random utility model. -/
theorem example_3_13 : ∃ ρ : SCF (Fin 3), PreferenceRep busLaw ρ ∧ BusShares ρ ∧ HasRU ρ ∧
    HasARU ρ := by
  have hd : CE.StochasticChoice.IsPreferenceDistribution busLaw :=
    isPreferenceDistribution_mixPreference (fun _ => by norm_num) (by norm_num) _
  have hr := CE.StochasticChoice.inducedSystem_rationalizes busLaw hd
  have hP : ∀ A : Finset (Fin 3), ∀ x ∈ A, (CE.StochasticChoice.inducedSystem busLaw hd).P A x =
      ∑ i with ∀ y ∈ A, busOrder i y ≤ busOrder i x, (1 / 4 : ℝ) := by
    intro A x hx
    refine (hr.2 A trivial x hx).trans ?_
    convert sum_mixPreference (fun _ => (1 / 4 : ℝ)) busOrder fun o => ∀ y ∈ A, o y ≤ o x
    rfl
  have key : ∀ (A : Finset (Fin 3)) (x : Fin 3) (k : ℕ), x ∈ A →
      (Finset.univ.filter fun i : Fin 4 => ∀ y ∈ A, busOrder i y ≤ busOrder i x).card = k →
        (CE.StochasticChoice.inducedSystem busLaw hd).P A x = k * (1 / 4) := by
    intro A x k hx hk
    rw [hP A x hx, Finset.sum_const, hk, nsmul_eq_mul]
  have hru := (hasPreferenceRep_iff_hasRU _).1 ⟨_, hr⟩
  refine ⟨_, hr, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hru, (proposition_1_12 _).1 hru⟩
  · rw [key _ _ 2 (by decide) (by decide)]; norm_num
  · rw [key _ _ 2 (by decide) (by decide)]; norm_num
  · rw [key _ _ 2 (by decide) (by decide)]; norm_num
  · rw [key _ _ 2 (by decide) (by decide)]; norm_num
  · rw [key _ _ 1 (by decide) (by decide)]; norm_num
  · rw [key _ _ 1 (by decide) (by decide)]; norm_num

/-- **The desired probabilities are not those of an i.i.d. model** (Strzalecki, p. 33). -/
theorem claim_3_2_paradox {ρ : SCF (Fin 3)} (h : BusShares ρ) : ¬ HasIIDARU ρ := fun hi => by
  have h1 := (example_3_11 hi (t := 0) (bb := 1) (rb := 2) (by decide) (by decide) (by decide)
    h.1 h.2.1).2.2
  rw [h.2.2.2.1] at h1
  norm_num at h1

/-- The distribution that is `κ(a)` or `κ(-a)` with equal probabilities. -/
noncomputable def splitLaw (κ : ℝ → Measure ℝ) (a : ℝ) : Measure ℝ :=
  (2⁻¹ : ENNReal) • κ a + (2⁻¹ : ENNReal) • κ (-a)

theorem isProbabilityMeasure_splitLaw {κ : ℝ → Measure ℝ} (h : ∀ a, IsProbabilityMeasure (κ a))
    (a : ℝ) : IsProbabilityMeasure (splitLaw κ a) :=
  ⟨by simp [splitLaw, ENNReal.inv_two_add_inv_two]⟩

theorem ae_splitLaw {κ : ℝ → Measure ℝ} (h : ∀ a, ∀ᵐ r ∂κ a, |r - a| ≤ 1 / 4) {a : ℝ}
    (ha : 0 ≤ a) : ∀ᵐ r ∂splitLaw κ a, a - 1 / 4 ≤ |r| ∧ |r| ≤ a + 1 / 4 := by
  rw [splitLaw, ae_add_measure_iff]
  constructor
  · refine Measure.ae_smul_measure ((h a).mono fun r hr => ?_) _
    have h1 := abs_le.1 hr
    exact ⟨le_trans (by linarith) (le_abs_self r), abs_le.2 ⟨by linarith, by linarith⟩⟩
  · refine Measure.ae_smul_measure ((h (-a)).mono fun r hr => ?_) _
    have h1 := abs_le.1 hr
    exact ⟨le_trans (by linarith) (neg_le_abs r), abs_le.2 ⟨by linarith, by linarith⟩⟩

theorem splitLaw_pos {κ : ℝ → Measure ℝ} (hp : ∀ a, IsProbabilityMeasure (κ a))
    (h : ∀ a, ∀ᵐ r ∂κ a, |r - a| ≤ 1 / 4) {a : ℝ} (ha : 1 ≤ a) :
    (splitLaw κ a).real (Set.Ioi 0) = 1 / 2 := by
  have h1 : κ a (Set.Ioi 0) = 1 := by
    refine (prob_compl_eq_zero_iff measurableSet_Ioi).1 ?_
    refine measure_mono_null (t := {r | ¬ |r - a| ≤ 1 / 4}) (fun r hr hr' => ?_) (ae_iff.1 (h a))
    have h1 := abs_le.1 hr'
    exact hr (Set.mem_Ioi.2 (by linarith))
  have h2 : κ (-a) (Set.Ioi 0) = 0 := by
    refine measure_mono_null (t := {r | ¬ |r - -a| ≤ 1 / 4}) (fun r hr hr' => ?_)
      (ae_iff.1 (h (-a)))
    have h1 := abs_le.1 hr'
    have h3 := Set.mem_Ioi.1 hr
    linarith
  rw [measureReal_def, splitLaw]
  simp [h1, h2]

/-- **Example 3.13 with independent shocks that are not identically distributed** (Strzalecki,
p. 33; Christopher Turansick). Let `v = 0` and let `ε_t`, `ε_bb` and `ε_rb` be independent, where
`ε_t` is close to `±10` with equal probabilities, `ε_bb` is close to `±1` with equal probabilities
and `ε_rb` is close to `0`. Then the choice probabilities are the desired ones. -/
theorem claim_3_2_independent {κ : ℝ → Measure ℝ} (hp : ∀ a, IsProbabilityMeasure (κ a))
    (h : ∀ a, ∀ᵐ r ∂κ a, |r - a| ≤ 1 / 4) : ∃ ρ : SCF (Fin 3),
      RURep (Measure.infinitePi fun x => splitLaw κ (![10, 1, 0] x))
        (fun (e : Fin 3 → ℝ) x => 0 + e x) ρ ∧ BusShares ρ := by
  have hq := isProbabilityMeasure_splitLaw hp
  let m : Fin 3 → Measure ℝ := fun x => splitLaw κ (![10, 1, 0] x)
  have hm : ∀ x, IsProbabilityMeasure (m x) := fun x => hq _
  let P : Measure (Fin 3 → ℝ) := Measure.infinitePi m
  have hlaw : ∀ x, P.map (fun e => e x) = m x := fun x => Measure.infinitePi_map_eval m x
  have hind : iIndepFun (fun (x : Fin 3) (e : Fin 3 → ℝ) => e x) P :=
    iIndepFun_infinitePi (P := m) (X := fun _ => id) fun _ => measurable_id
  have hcoord : ∀ (x : Fin 3) (q : ℝ → Prop), (∀ᵐ r ∂m x, q r) → ∀ᵐ e ∂P, q (e x) :=
    fun x q hq => ae_of_ae_map (measurable_pi_apply x).aemeasurable (by rwa [hlaw x])
  have hs : ∀ᵐ e ∂P, |e 2| < |e 1| ∧ |e 1| < |e 0| := by
    filter_upwards [hcoord 0 _ (ae_splitLaw h (a := 10) (by norm_num)),
      hcoord 1 _ (ae_splitLaw h (a := 1) (by norm_num)),
      hcoord 2 _ (ae_splitLaw h (a := 0) le_rfl)] with e h0 h1 h2
    constructor <;> linarith [h0.1, h1.1, h1.2, h2.2]
  have hhalf : ∀ x : Fin 3, x ≠ 2 → P.real {e | 0 < e x} = 1 / 2 := by
    intro x hx
    have h1 := map_measureReal_apply (μ := P) (measurable_pi_apply x) (measurableSet_Ioi (a := 0))
    rw [hlaw x] at h1
    refine h1.symm.trans ?_
    fin_cases x
    · exact splitLaw_pos hp h (by norm_num)
    · exact splitLaw_pos hp h le_rfl
    · exact absurd rfl hx
  have hquart : P.real {e | ¬ 0 < e 0 ∧ 0 < e 1} = 1 / 4 := by
    have h1 := (hind.indepFun (show (0 : Fin 3) ≠ 1 by decide)).measure_inter_preimage_eq_mul
      (Set.Ioi 0)ᶜ (Set.Ioi 0) measurableSet_Ioi.compl measurableSet_Ioi
    have h2 : P.real {e | 0 < e 0}ᶜ = 1 / 2 := by
      rw [probReal_compl_eq_one_sub (measurableSet_lt measurable_const (measurable_pi_apply 0)),
        hhalf 0 (by decide)]
      norm_num
    have h3 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_mul] at h3
    refine h3.trans ((congrArg₂ (· * ·) h2 (hhalf 1 (by decide))).trans ?_)
    norm_num
  have hU : Measurable fun (e : Fin 3 → ℝ) x => 0 + e x := by fun_prop
  have hprop : IsProper P fun (e : Fin 3 → ℝ) x => 0 + e x := by
    refine isProper_iff.2 fun x y hxy => hs.mono fun e he heq => ?_
    simp only [zero_add] at heq
    fin_cases x <;> fin_cases y <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at heq hxy
    · exact hxy rfl
    · rw [heq] at he; exact lt_irrefl _ he.2
    · rw [heq] at he; exact lt_asymm he.1 he.2
    · rw [heq] at he; exact lt_irrefl _ he.2
    · exact hxy rfl
    · rw [heq] at he; exact lt_irrefl _ he.1
    · rw [heq] at he; exact lt_asymm he.1 he.2
    · rw [heq] at he; exact lt_irrefl _ he.1
    · exact hxy rfl
  refine ⟨scfOfProper P _ hU hprop, ruRep_scfOfProper P _ hU hprop, ?_⟩
  have key : ∀ (A : Finset (Fin 3)) (x : Fin 3) (q : (Fin 3 → ℝ) → Prop) (c : ℝ), x ∈ A →
      P.real {e | q e} = c → (∀ e : Fin 3 → ℝ, |e 2| < |e 1| → |e 1| < |e 0| →
        ((∀ y ∈ A, e y ≤ e x) ↔ q e)) → (scfOfProper P _ hU hprop).P A x = c := by
    intro A x q c hx hc hq
    rw [(ruRep_scfOfProper P _ hU hprop).prob_eq A x hx, ← hc]
    refine measureReal_congr (Filter.eventuallyEqSet_iff.2 (hs.mono fun e he => ?_))
    simp only [argmaxEvent, zero_add, Set.mem_ofPred_eq]
    exact hq e he.1 he.2
  have h5 : (scfOfProper P _ hU hprop).P {0, 1, 2} 0 = 1 / 2 := by
    refine key _ _ (fun e => 0 < e 0) _ (by decide) (hhalf 0 (by decide)) fun e h1 h2 => ?_
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    constructor
    · rintro ⟨-, h3, -⟩
      by_contra h4
      rw [abs_of_nonpos (not_lt.1 h4)] at h2
      linarith [neg_le_abs (e 1)]
    · intro h3
      rw [abs_of_pos h3] at h2
      exact ⟨le_rfl, by linarith [le_abs_self (e 1)], by linarith [le_abs_self (e 2)]⟩
  have h6 : (scfOfProper P _ hU hprop).P {0, 1, 2} 1 = 1 / 4 := by
    refine key _ _ (fun e => ¬ 0 < e 0 ∧ 0 < e 1) _ (by decide) hquart fun e h1 h2 => ?_
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    constructor
    · rintro ⟨h3, -, h4⟩
      refine ⟨fun h5 => ?_, ?_⟩
      · rw [abs_of_pos h5] at h2
        linarith [le_abs_self (e 1)]
      · by_contra h5
        rw [abs_of_nonpos (not_lt.1 h5)] at h1
        linarith [neg_le_abs (e 2)]
    · rintro ⟨h3, h4⟩
      rw [abs_of_nonpos (not_lt.1 h3), abs_of_pos h4] at h2
      rw [abs_of_pos h4] at h1
      exact ⟨by linarith, le_rfl, by linarith [le_abs_self (e 2)]⟩
  refine ⟨?_, ?_, ?_, h5, h6, ?_⟩
  · refine key _ _ (fun e => 0 < e 0) _ (by decide) (hhalf 0 (by decide)) fun e h1 h2 => ?_
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    constructor
    · rintro ⟨-, h3⟩
      by_contra h4
      rw [abs_of_nonpos (not_lt.1 h4)] at h2
      linarith [neg_le_abs (e 1)]
    · intro h3
      rw [abs_of_pos h3] at h2
      exact ⟨le_rfl, by linarith [le_abs_self (e 1)]⟩
  · refine key _ _ (fun e => 0 < e 0) _ (by decide) (hhalf 0 (by decide)) fun e h1 h2 => ?_
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    constructor
    · rintro ⟨-, h3⟩
      by_contra h4
      rw [abs_of_nonpos (not_lt.1 h4)] at h2
      linarith [neg_le_abs (e 2)]
    · intro h3
      rw [abs_of_pos h3] at h2
      exact ⟨le_rfl, by linarith [le_abs_self (e 2)]⟩
  · refine key _ _ (fun e => 0 < e 1) _ (by decide) (hhalf 1 (by decide)) fun e h1 h2 => ?_
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    constructor
    · rintro ⟨-, h3⟩
      by_contra h4
      rw [abs_of_nonpos (not_lt.1 h4)] at h1
      linarith [neg_le_abs (e 2)]
    · intro h3
      rw [abs_of_pos h3] at h1
      exact ⟨le_rfl, by linarith [le_abs_self (e 2)]⟩
  · have h7 := (scfOfProper P _ hU hprop).sum_eq_one {0, 1, 2} ⟨0, by decide⟩
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), h5, h6] at h7
    linarith

/-- **Example 3.13, the shocks of the book** (Strzalecki, p. 33): `v = 0`, `ε_t = ±10`,
`ε_bb = ±1` with equal probabilities and `ε_rb = 0`, independent. They give the desired
probabilities; they are discrete, so this is random utility but not additive random utility in the
sense of Definition 1.11. -/
theorem example_3_13_printed : ∃ ρ : SCF (Fin 3),
    RURep (Measure.infinitePi fun x => splitLaw Measure.dirac (![10, 1, 0] x))
      (fun (e : Fin 3 → ℝ) x => 0 + e x) ρ ∧ BusShares ρ :=
  claim_3_2_independent (fun _ => inferInstance) fun a => by
    rw [ae_dirac_eq]
    exact (by norm_num : |a - a| ≤ 1 / 4)

/-- The uniform distribution on `[a - 1/4, a + 1/4]`. -/
noncomputable def bandLaw (a : ℝ) : Measure ℝ :=
  (2 : ENNReal) • volume.restrict (Set.Icc (a - 1 / 4) (a + 1 / 4))

theorem isProbabilityMeasure_bandLaw (a : ℝ) : IsProbabilityMeasure (bandLaw a) := by
  refine ⟨?_⟩
  rw [bandLaw, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul,
    show a + 1 / 4 - (a - 1 / 4) = 2⁻¹ by ring, ENNReal.ofReal_inv_of_pos two_pos,
    ENNReal.ofReal_ofNat]
  exact ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- **Example 3.13 with smooth independent shocks**: an additive random utility model in the sense
of Definition 1.11 with `v = 0` and independent shocks that has the desired probabilities. By
`claim_3_2_paradox` the shocks cannot be identically distributed. -/
theorem example_3_13_independent : ∃ (ρ : SCF (Fin 3)) (P : Measure (Fin 3 → ℝ)),
    ARURep P (fun _ => 0) (fun e => e) ρ ∧ iIndepFun (fun (x : Fin 3) (e : Fin 3 → ℝ) => e x) P ∧
      BusShares ρ := by
  have hp := isProbabilityMeasure_bandLaw
  have hq := isProbabilityMeasure_splitLaw hp
  obtain ⟨ρ, hρ, hb⟩ := claim_3_2_independent hp fun a => by
    refine Measure.ae_smul_measure ((ae_restrict_mem measurableSet_Icc).mono fun r hr => ?_) _
    exact abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hind : iIndepFun (fun (x : Fin 3) (e : Fin 3 → ℝ) => e x)
      (Measure.infinitePi fun x => splitLaw bandLaw (![10, 1, 0] x)) :=
    iIndepFun_infinitePi (P := fun x => splitLaw bandLaw (![10, 1, 0] x)) (X := fun _ => id)
      fun _ => measurable_id
  refine ⟨ρ, _, ⟨hρ, isSmooth_of_independent hind (fun x => measurable_pi_apply x) fun x => ?_⟩,
    hind, hb⟩
  rw [Measure.infinitePi_map_eval (fun x => splitLaw bandLaw (![10, 1, 0] x)) x]
  have hb : ∀ a, bandLaw a ≪ volume := fun a =>
    Measure.AbsolutelyContinuous.smul_left Measure.restrict_le_self.absolutelyContinuous _
  exact (hb _).smul_left _ |>.add_left ((hb _).smul_left _)

end Strzalecki.LogitMixtures
