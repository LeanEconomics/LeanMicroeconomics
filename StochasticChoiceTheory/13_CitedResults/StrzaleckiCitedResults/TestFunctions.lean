/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Convex.Approximation
import Mathlib.MeasureTheory.Integral.Layercake
import StrzaleckiBayesianChoice.Blackwell
import StrzaleckiCitedResults.BayesConsistency

/-!
# More informative means more random

Strzalecki, *Stochastic Choice Theory*, Section 5.3.4 (pp. 78-79), Theorem 5.23 (Lu, 2016). The test
function of a menu `A` is `α ↦ ρ(A, A ∪ {f^α})`, where `f^α` mixes the worst act, with weight `α`,
with the best act. Modulo ties it is the distribution function of `1 - max_{f ∈ A} E_q v(f)`.

* `MoreRandom b w ρ ρ'` compares the integrals of the test functions, with the test functions of
  `ρ'` **second-order stochastically dominating** the ones of `ρ`.
* `MoreInformative μ μ'` is Blackwell dominance (Section A.6.2), in the form of Theorem A.6.4 (2)
  (iii): `∫ φ dμ' ≤ ∫ φ dμ` for every convex continuous function `φ` of the posterior.
* `theorem_5_23`: `ρ` is more random than `ρ'` iff `μ` is more informative than `μ'`.
* The book defines "`ρ` is more random" with the dominance in the other direction. With that
  definition the theorem is false: `theorem_5_23_printed_reversed`, `theorem_5_23_printed_false`.
* The hypothesis that `μ` and `μ'` have the same mean is not needed: `theorem_5_23_mean`.
-/

namespace Strzalecki.CitedResults

open StochasticRisk BayesianChoice RandomUtility MeasureTheory

variable {S Z M : Type*}

/-! ### Test functions -/

/-- The **test act** `f^α = α f_worst + (1 - α) f_best`, a constant act, for the best prize `b` and
the worst prize `w` (Strzalecki, pp. 78-79). -/
noncomputable def testAct (S : Type*) (b w : Z) (α : unitInterval) : Act S Z :=
  mixAct α (constAct S (pointMass w)) (constAct S (pointMass b))

open Classical in
/-- The **test function** `α ↦ ρ(A, A ∪ {f^α})` of the menu `A` (Strzalecki, p. 79), for real `α`;
outside `[0, 1]` it is continued by its values at `0` and `1`. -/
noncomputable def testFunction (ρ : SCF (Act S Z)) (b w : Z) (A : Finset (Act S Z)) (α : ℝ) : ℝ :=
  ∑ f ∈ A, ρ.P (insert (testAct S b w (Set.projIcc 0 1 zero_le_one α)) A) f

/-- `ρ` is **more random** than `ρ'` (Strzalecki, p. 79, with the order corrected): for every menu
`A` the test function of `ρ'` second-order stochastically dominates the test function of `ρ`, that
is, `∫₀ˣ` of the test function of `ρ'` is at most `∫₀ˣ` of the one of `ρ` for all `x`. -/
def MoreRandom (b w : Z) (ρ ρ' : SCF (Act S Z)) : Prop :=
  ∀ A : Finset (Act S Z), ∀ x ∈ Set.Icc (0 : ℝ) 1,
    ∫ α in (0 : ℝ)..x, testFunction ρ' b w A α ≤ ∫ α in (0 : ℝ)..x, testFunction ρ b w A α

/-- "More random" **as printed** (Strzalecki, p. 79): for every menu the test function of `ρ`
second-order stochastically dominates the test function of `ρ'`. -/
def MoreRandomPrinted (b w : Z) (ρ ρ' : SCF (Act S Z)) : Prop :=
  ∀ A : Finset (Act S Z), ∀ x ∈ Set.Icc (0 : ℝ) 1,
    ∫ α in (0 : ℝ)..x, testFunction ρ b w A α ≤ ∫ α in (0 : ℝ)..x, testFunction ρ' b w A α

theorem moreRandomPrinted_iff {b w : Z} {ρ ρ' : SCF (Act S Z)} :
    MoreRandomPrinted b w ρ ρ' ↔ MoreRandom b w ρ' ρ := Iff.rfl

variable [Fintype S]

/-- `μ` is **more informative** than `μ'` (Strzalecki, pp. 78, 173): Blackwell dominance in the form
of Theorem A.6.4 (2) (iii). -/
def MoreInformative (μ μ' : Measure (beliefSet S)) : Prop :=
  ∀ φ : (S → ℝ) → ℝ, ConvexOn ℝ (beliefSet S) φ → ContinuousOn φ (beliefSet S) →
    ∫ q, φ q.1 ∂μ' ≤ ∫ q, φ q.1 ∂μ

/-- **The test act has a sure expected utility** `1 - α` (Strzalecki, p. 79). -/
theorem claim_5_3_test_act {v : Z → ℝ} {b w : Z} (hb : v b = 1) (hw : v w = 0) (α : unitInterval)
    (q : beliefSet S) : aaValue v q (testAct S b w α) = 1 - α := by
  rw [testAct, mixAct_const, aaValue_const v q.2.2, EU_mix, EU_pointMass, EU_pointMass, hb, hw]
  ring

/-- **With state-independent utility the best and the worst act can be chosen constant**
(Strzalecki, pp. 78-79): the constant acts of a best and of a worst prize are best and worst among
all acts, at every belief. -/
theorem claim_5_3_best_act {v : Z → ℝ} {b w : Z} (hb : ∀ z, v z ≤ v b) (hw : ∀ z, v w ≤ v z)
    (q : beliefSet S) (f : Act S Z) :
    aaValue v q (constAct S (pointMass w)) ≤ aaValue v q f ∧
      aaValue v q f ≤ aaValue v q (constAct S (pointMass b)) := by
  have h1 : ∀ (p : Lottery Z) (c : ℝ), ∑ z ∈ p.weights.support, p.weights z * c = c := fun p c => by
    rw [← Finset.sum_mul, weights_sum_eq_one (Finset.Subset.refl _), one_mul]
  constructor <;> refine aaValue_mono v q.2.1 fun s => ?_
  · change EU v (pointMass w) ≤ _
    rw [EU_pointMass, EU_eq_sum v (Finset.Subset.refl _), ← h1 (f s) (v w)]
    exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hw z) ((f s).weights_nonneg z)
  · change _ ≤ EU v (pointMass b)
    rw [EU_pointMass, EU_eq_sum v (Finset.Subset.refl _), ← h1 (f s) (v b)]
    exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hb z) ((f s).weights_nonneg z)

/-- The value `max_{f ∈ A} E_q v(f)` of the menu `A` at the belief `q`. -/
noncomputable def actMenuValue (v : Z → ℝ) (A : Finset (Act S Z)) (hA : A.Nonempty)
    (q : S → ℝ) : ℝ :=
  menuValue (fun (f : Act S Z) s => EU v (f s)) A hA q

theorem le_actMenuValue_iff {v : Z → ℝ} {A : Finset (Act S Z)} {hA : A.Nonempty} {q : S → ℝ}
    {c : ℝ} : c ≤ actMenuValue v A hA q ↔ ∃ f ∈ A, c ≤ aaValue v q f := Finset.le_sup'_iff hA

theorem actMenuValue_le_iff {v : Z → ℝ} {A : Finset (Act S Z)} {hA : A.Nonempty} {q : S → ℝ}
    {c : ℝ} : actMenuValue v A hA q ≤ c ↔ ∀ f ∈ A, aaValue v q f ≤ c := Finset.sup'_le_iff hA _

theorem continuous_actMenuValue (v : Z → ℝ) (A : Finset (Act S Z)) (hA : A.Nonempty) :
    Continuous (actMenuValue v A hA) := continuous_menuValue _ A hA

theorem convexOn_actMenuValue (v : Z → ℝ) (A : Finset (Act S Z)) (hA : A.Nonempty) :
    ConvexOn ℝ (beliefSet S) (actMenuValue v A hA) :=
  convexOn_menuValue _ A hA (convex_beliefSet S)

theorem EU_mem_unit {v : Z → ℝ} (h0 : ∀ z, 0 ≤ v z) (h1 : ∀ z, v z ≤ 1) (p : Lottery Z) :
    0 ≤ EU v p ∧ EU v p ≤ 1 := by
  rw [EU_eq_sum v (Finset.Subset.refl p.weights.support)]
  refine ⟨Finset.sum_nonneg fun z _ => mul_nonneg (p.weights_nonneg z) (h0 z), ?_⟩
  refine le_trans (Finset.sum_le_sum (g := p.weights) fun z _ => ?_)
    (weights_sum_eq_one (Finset.Subset.refl p.weights.support)).le
  exact mul_le_of_le_one_right (p.weights_nonneg z) (h1 z)

theorem aaValue_mem_unit {v : Z → ℝ} (h0 : ∀ z, 0 ≤ v z) (h1 : ∀ z, v z ≤ 1) (q : beliefSet S)
    (f : Act S Z) : 0 ≤ aaValue v q f ∧ aaValue v q f ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun s _ => mul_nonneg (q.2.1 s) (EU_mem_unit h0 h1 _).1, ?_⟩
  refine le_trans (Finset.sum_le_sum (g := q.1) fun s _ => ?_) q.2.2.le
  exact mul_le_of_le_one_right (q.2.1 s) (EU_mem_unit h0 h1 _).2

/-- Bounds for the test function. -/
theorem AARep.testFunction_bounds {v : Z → ℝ} {μ : Measure (beliefSet S)} {ρ : SCF (Act S Z)}
    (h : AARep v μ ρ) {b w : Z} (hb : v b = 1) (hw : v w = 0) (A : Finset (Act S Z))
    (hA : A.Nonempty) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {q | 1 - α < actMenuValue v A hA q.1} ≤ testFunction ρ b w A α ∧
      testFunction ρ b w A α ≤ μ.real {q | 1 - α ≤ actMenuValue v A hA q.1} := by
  classical
  have := h.prob
  let a : unitInterval := ⟨α, hα⟩
  let k : Act S Z := testAct S b w a
  have hk : ∀ q : beliefSet S, aaValue v q k = 1 - α := claim_5_3_test_act hb hw a
  have hT : testFunction ρ b w A α = ∑ f ∈ A, ρ.P (insert k A) f := by
    rw [testFunction, Set.projIcc_of_mem zero_le_one hα]
    refine Finset.sum_congr rfl fun f _ => ?_
    congr!
  have hm : Measurable fun q : beliefSet S => actMenuValue v A hA q.1 :=
    ((continuous_actMenuValue v A hA).comp continuous_subtype_val).measurable
  rw [hT]
  by_cases hkA : k ∈ A
  · rw [Finset.insert_eq_of_mem hkA, ρ.sum_eq_one A hA]
    refine ⟨measureReal_le_one, le_of_eq ?_⟩
    have e : {q : beliefSet S | 1 - α ≤ actMenuValue v A hA q.1} = Set.univ :=
      Set.eq_univ_of_forall fun q => le_actMenuValue_iff.2 ⟨k, hkA, (hk q).ge⟩
    rw [e, probReal_univ]
  · have hkB := Finset.mem_insert_self k A
    have h1 := ρ.sum_eq_one (insert k A) ⟨k, hkB⟩
    rw [Finset.sum_insert hkA] at h1
    have h2 := h.lower _ k hkB
    have h3 := h.upper _ k hkB
    have c1 : {q : beliefSet S | 1 - α < actMenuValue v A hA q.1} =
        (bestBeliefs v (insert k A) k)ᶜ := by
      ext q
      rw [Set.mem_compl_iff, Set.mem_ofPred_eq, ← not_le, actMenuValue_le_iff]
      refine not_congr ?_
      simp only [bestBeliefs, Set.mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp, hk, le_refl,
        true_and]
    have c2 : {q : beliefSet S | 1 - α ≤ actMenuValue v A hA q.1} ⊇
        (uniqueBestBeliefs v (insert k A) k)ᶜ := by
      intro q hq
      by_contra h4
      refine hq fun g hg hne => ?_
      rw [Set.mem_ofPred_eq, le_actMenuValue_iff] at h4
      push Not at h4
      rw [hk]
      exact h4 g ((Finset.mem_insert.1 hg).resolve_left hne)
    have h5 := measureReal_mono (μ := μ) c2
    rw [probReal_compl_eq_one_sub (isOpen_uniqueBestBeliefs v _ k).measurableSet] at h5
    rw [c1, probReal_compl_eq_one_sub (isClosed_bestBeliefs v _ k).measurableSet]
    constructor <;> linarith

/-- **The test function is an increasing function from `[0, 1]` to itself** (Strzalecki, p. 79). -/
theorem claim_5_3_test_monotone {v : Z → ℝ} {μ : Measure (beliefSet S)} {ρ : SCF (Act S Z)}
    (h : AARep v μ ρ) {b w : Z} (hb : v b = 1) (hw : v w = 0) (A : Finset (Act S Z)) :
    MonotoneOn (testFunction ρ b w A) (Set.Icc 0 1) ∧
      ∀ α ∈ Set.Icc (0 : ℝ) 1, testFunction ρ b w A α ∈ Set.Icc (0 : ℝ) 1 := by
  have := h.prob
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [testFunction, MonotoneOn]
  refine ⟨fun α hα β hβ hab => ?_, fun α hα => ?_⟩
  · rcases hab.eq_or_lt with rfl | hab
    · exact le_rfl
    refine (h.testFunction_bounds hb hw A hA hα).2.trans
      (le_trans (measureReal_mono fun q hq => ?_) (h.testFunction_bounds hb hw A hA hβ).1)
    exact lt_of_lt_of_le (sub_lt_sub_left hab 1) hq
  · obtain ⟨h1, h2⟩ := h.testFunction_bounds hb hw A hA hα
    exact ⟨measureReal_nonneg.trans h1, h2.trans measureReal_le_one⟩

/-- **The integral of the test function**: `∫₀ˣ ρ(A, A ∪ {f^α}) dα` is the expected value of the
excess of the value of the menu `A` over `1 - x`. Ties do not matter. -/
theorem AARep.integral_testFunction {v : Z → ℝ} {μ : Measure (beliefSet S)} {ρ : SCF (Act S Z)}
    (h : AARep v μ ρ) {b w : Z} (hb : v b = 1) (hw : v w = 0) (h0 : ∀ z, 0 ≤ v z)
    (h1 : ∀ z, v z ≤ 1) (A : Finset (Act S Z)) (hA : A.Nonempty) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : ∫ α in (0 : ℝ)..x, testFunction ρ b w A α =
      ∫ q : beliefSet S, max (actMenuValue v A hA q.1 - (1 - x)) 0 ∂μ := by
  have := h.prob
  have := compactSpace_beliefSet (S := S)
  let H : beliefSet S → ℝ := fun q => max (actMenuValue v A hA q.1 - (1 - x)) 0
  have hc : Continuous H := (((continuous_actMenuValue v A hA).comp
    continuous_subtype_val).sub continuous_const).max continuous_const
  have hle : ∀ q, H q ≤ x := fun q => max_le (by
    have : actMenuValue v A hA q.1 ≤ 1 := actMenuValue_le_iff.2 fun f _ =>
      (aaValue_mem_unit h0 h1 q f).2
    linarith) hx.1
  have hint : Integrable H μ := Integrable.of_bound hc.aestronglyMeasurable x
    (Filter.Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact hle q)
  change _ = ∫ q, H q ∂μ
  rw [hint.integral_eq_integral_Ioc_meas_le (Filter.Eventually.of_forall fun q => le_max_right _ _)
    (Filter.Eventually.of_forall hle), ← intervalIntegral.integral_of_le hx.1]
  have h2 := intervalIntegral.integral_comp_sub_left (a := 0) (b := x)
    (fun α => testFunction ρ b w A α) x
  rw [sub_self, sub_zero] at h2
  rw [← h2]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [meas_le_ae_eq_meas_lt μ volume H] with t ht htx
  rw [Set.uIoc_of_le hx.1] at htx
  obtain ⟨h3, h4⟩ := h.testFunction_bounds hb hw A hA (α := x - t)
    ⟨sub_nonneg.2 htx.2, by linarith [htx.1, hx.2]⟩
  have e1 : {q : beliefSet S | 1 - (x - t) < actMenuValue v A hA q.1} = {q | t < H q} := by
    ext q
    simp only [H, Set.mem_ofPred_eq, lt_max_iff, not_lt.2 htx.1.le, or_false]
    constructor <;> intro h <;> linarith
  have e2 : {q : beliefSet S | 1 - (x - t) ≤ actMenuValue v A hA q.1} = {q | t ≤ H q} := by
    ext q
    simp only [H, Set.mem_ofPred_eq, le_max_iff, not_le.2 htx.1, or_false]
    constructor <;> intro h <;> linarith
  rw [e1] at h3
  rw [e2] at h4
  have h5 : μ.real {q | t ≤ H q} = μ.real {q | t < H q} := congrArg ENNReal.toReal ht
  exact le_antisymm h4 (h5 ▸ h3)

/-! ### Convex functions and menus -/

theorem integrable_belief {μ : Measure (beliefSet S)} [IsFiniteMeasure μ] {φ : (S → ℝ) → ℝ}
    (hφ : ContinuousOn φ (beliefSet S)) : Integrable (fun q : beliefSet S => φ q.1) μ := by
  have := compactSpace_beliefSet (S := S)
  have hc : Continuous fun q : beliefSet S => φ q.1 := continuousOn_iff_continuous_domRestrict.1 hφ
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact Integrable.of_bound hc.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun q => hC q (Set.mem_univ q))

/-- More informative distributions give more random choice. -/
theorem MoreInformative.moreRandom {v : Z → ℝ} {μ μ' : Measure (beliefSet S)}
    {ρ ρ' : SCF (Act S Z)} (h : AARep v μ ρ) (h' : AARep v μ' ρ') {b w : Z} (hb : v b = 1)
    (hw : v w = 0) (h0 : ∀ z, 0 ≤ v z) (h1 : ∀ z, v z ≤ 1) (hi : MoreInformative μ μ') :
    MoreRandom b w ρ ρ' := by
  intro A x hx
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [testFunction]
  rw [h.integral_testFunction hb hw h0 h1 A hA hx, h'.integral_testFunction hb hw h0 h1 A hA hx]
  refine hi (fun q => max (actMenuValue v A hA q - (1 - x)) 0) ?_ ?_
  · exact ((convexOn_actMenuValue v A hA).sub (concaveOn_const _ (convex_beliefSet S))).sup
      (convexOn_const _ (convex_beliefSet S))
  · exact (((continuous_actMenuValue v A hA).sub continuous_const).max
      continuous_const).continuousOn

/-- If `ρ` is more random, `∫ max_i ℓ_i dμ' ≤ ∫ max_i ℓ_i dμ` for finitely many linear functions. -/
theorem MoreRandom.integral_sup_le {v : Z → ℝ} {μ μ' : Measure (beliefSet S)}
    {ρ ρ' : SCF (Act S Z)} (h : AARep v μ ρ) (h' : AARep v μ' ρ') {b w : Z} (hb : v b = 1)
    (hw : v w = 0) (h0 : ∀ z, 0 ≤ v z) (h1 : ∀ z, v z ≤ 1) (hr : MoreRandom b w ρ ρ')
    {ι : Type*} (I : Finset ι) (hI : I.Nonempty) (y : ι → S → ℝ) :
    ∫ q : beliefSet S, I.sup' hI (fun i => ∑ s, q.1 s * y i s) ∂μ' ≤
      ∫ q : beliefSet S, I.sup' hI (fun i => ∑ s, q.1 s * y i s) ∂μ := by
  classical
  have := h.prob
  have := h'.prob
  -- acts with the utilities `1 / 2 + y i s / (2 K)`
  let K : ℝ := 1 + ∑ i ∈ I, ∑ s, |y i s|
  have hS : ∀ i, 0 ≤ ∑ s, |y i s| := fun i => Finset.sum_nonneg fun s _ => abs_nonneg _
  have hK : 0 < K := by
    have := Finset.sum_nonneg fun i (_ : i ∈ I) => hS i
    change 0 < 1 + ∑ i ∈ I, ∑ s, |y i s|
    linarith
  have hu : ∀ i ∈ I, ∀ s, 1 / 2 + y i s / (2 * K) ∈ unitInterval := by
    intro i hi s
    have h2 : |y i s| ≤ K := by
      have h3 := Finset.single_le_sum (f := fun s => |y i s|) (fun s _ => abs_nonneg _)
        (Finset.mem_univ s)
      have h4 := Finset.single_le_sum (f := fun i => ∑ s, |y i s|) (fun i _ => hS i) hi
      change |y i s| ≤ 1 + ∑ i ∈ I, ∑ s, |y i s|
      linarith
    have h3 : |y i s / (2 * K)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * K), div_le_iff₀ (by positivity)]
      linarith
    obtain ⟨h4, h5⟩ := abs_le.1 h3
    exact ⟨by linarith, by linarith⟩
  let G : ι → Act S Z := fun i s =>
    binaryLottery w b (Set.projIcc 0 1 zero_le_one (1 / 2 + y i s / (2 * K)))
  have hG : ∀ i ∈ I, ∀ q : beliefSet S,
      aaValue v q (G i) = 1 / 2 + (∑ s, q.1 s * y i s) / (2 * K) := by
    intro i hi q
    rw [aaValue_binary v w b _ q.2, hb, hw]
    simp only [fun s => Set.projIcc_of_mem zero_le_one (hu i hi s), mul_add,
      Finset.sum_add_distrib]
    rw [← Finset.sum_mul, q.2.2, Finset.sum_div]
    simp only [mul_div_assoc]
    ring
  have hA : (I.image G).Nonempty := hI.image G
  have hval : ∀ q : beliefSet S, actMenuValue v (I.image G) hA q.1 =
      1 / 2 + I.sup' hI (fun i => ∑ s, q.1 s * y i s) / (2 * K) := by
    intro q
    refine le_antisymm (actMenuValue_le_iff.2 fun f hf => ?_) ?_
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hf
      rw [hG i hi]
      have := Finset.le_sup' (fun i => ∑ s, q.1 s * y i s) hi
      gcongr
    · obtain ⟨i, hi, e⟩ := Finset.exists_mem_eq_sup' hI fun i => ∑ s, q.1 s * y i s
      rw [e, ← hG i hi]
      exact le_actMenuValue_iff.2 ⟨G i, Finset.mem_image_of_mem _ hi, le_rfl⟩
  have key := hr (I.image G) 1 ⟨zero_le_one, le_rfl⟩
  rw [h.integral_testFunction hb hw h0 h1 _ hA ⟨zero_le_one, le_rfl⟩,
    h'.integral_testFunction hb hw h0 h1 _ hA ⟨zero_le_one, le_rfl⟩] at key
  have hpos : ∀ q : beliefSet S, max (actMenuValue v (I.image G) hA q.1 - (1 - 1)) 0 =
      1 / 2 + I.sup' hI (fun i => ∑ s, q.1 s * y i s) / (2 * K) := by
    intro q
    rw [sub_self, sub_zero, ← hval q]
    obtain ⟨f, hf⟩ := id hA
    exact max_eq_left ((aaValue_mem_unit h0 h1 q f).1.trans (Finset.le_sup' (aaValue v q.1) hf))
  have hcont : Continuous fun q : S → ℝ => I.sup' hI fun i => ∑ s, q s * y i s :=
    Continuous.finset_sup'_apply hI fun i _ => continuous_finsetSum _ fun s _ =>
      (continuous_apply s).mul continuous_const
  have hi : ∀ ν : Measure (beliefSet S), IsProbabilityMeasure ν →
      ∫ q : beliefSet S, (1 / 2 + I.sup' hI (fun i => ∑ s, q.1 s * y i s) / (2 * K)) ∂ν =
        1 / 2 + (∫ q : beliefSet S, I.sup' hI (fun i => ∑ s, q.1 s * y i s) ∂ν) / (2 * K) := by
    intro ν hν
    rw [integral_add (integrable_const _) ((integrable_belief (φ := fun q =>
      I.sup' hI fun i => ∑ s, q s * y i s) hcont.continuousOn).div_const _), integral_const,
      probReal_univ, one_smul, integral_div]
  simp only [hpos] at key
  rw [hi μ' inferInstance, hi μ inferInstance, add_le_add_iff_left,
    div_le_div_iff_of_pos_right (by positivity)] at key
  exact key

/-- A convex continuous function on the beliefs is approximated from below by a maximum of finitely
many linear functions. -/
theorem exists_sup_approx [Nonempty S] {φ : (S → ℝ) → ℝ} (hφ : ConvexOn ℝ (beliefSet S) φ)
    (hc : ContinuousOn φ (beliefSet S)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (I : Finset (beliefSet S)) (hI : I.Nonempty) (y : beliefSet S → S → ℝ), ∀ q : beliefSet S,
      I.sup' hI (fun i => ∑ s, q.1 s * y i s) ≤ φ q.1 ∧
        φ q.1 - ε ≤ I.sup' hI (fun i => ∑ s, q.1 s * y i s) := by
  classical
  have := compactSpace_beliefSet (S := S)
  have := beliefSet_nonempty (S := S)
  -- a linear function below `φ` that is close at one belief
  have h1 : ∀ r : beliefSet S, ∃ y : S → ℝ, (∀ q : beliefSet S, ∑ s, q.1 s * y s ≤ φ q.1) ∧
      φ r.1 - ε / 2 = ∑ s, r.1 s * y s := by
    intro r
    obtain ⟨l, c, hl, hr⟩ := hφ.exists_affine_le_of_lt (𝕜 := ℝ) r.2
      (show φ r.1 - ε / 2 < φ r.1 by linarith) isClosed_beliefSet hc.lowerSemicontinuousOn
    have e : ∀ q : beliefSet S, ∑ s, q.1 s * (l (Pi.single s 1) + c) = l q.1 + c := by
      intro q
      have h2 := (l : (S → ℝ) →ₗ[ℝ] ℝ).pi_apply_eq_sum_univ q.1
      simp only [smul_eq_mul, ContinuousLinearMap.coe_coe] at h2
      simp only [mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, q.2.2, one_mul, h2]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 2
      funext t
      simp [Pi.single_apply, eq_comm]
    refine ⟨fun s => l (Pi.single s 1) + c, fun q => ?_, ?_⟩
    · rw [e]
      exact hl q
    · rw [e]
      exact hr.symm
  choose y hy hy' using h1
  have hcy : ∀ r, Continuous fun q : beliefSet S => ∑ s, q.1 s * y r s := fun r =>
    continuous_finsetSum _ fun s _ =>
      ((continuous_apply s).comp continuous_subtype_val).mul continuous_const
  have hcφ : Continuous fun q : beliefSet S => φ q.1 :=
    continuousOn_iff_continuous_domRestrict.1 hc
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover
    (fun r : beliefSet S => {q : beliefSet S | φ q.1 - ε < ∑ s, q.1 s * y r s})
    (fun r => isOpen_lt (hcφ.sub continuous_const) (hcy r)) fun r _ =>
      Set.mem_iUnion.2 ⟨r, by rw [Set.mem_ofPred_eq, ← hy' r]; linarith⟩
  have hI' : ∀ q : beliefSet S, ∃ r ∈ I, φ q.1 - ε < ∑ s, q.1 s * y r s := fun q => by
    simpa using hI (Set.mem_univ q)
  have hne : I.Nonempty := by
    obtain ⟨r, hr, -⟩ := hI' (Classical.arbitrary _)
    exact ⟨r, hr⟩
  refine ⟨I, hne, y, fun q => ⟨Finset.sup'_le _ _ fun r _ => hy r q, ?_⟩⟩
  obtain ⟨r, hr, h2⟩ := hI' q
  exact h2.le.trans (Finset.le_sup' (fun i => ∑ s, q.1 s * y i s) hr)

/-- More random choice comes from a more informative distribution. -/
theorem MoreRandom.moreInformative [Nonempty S] {v : Z → ℝ} {μ μ' : Measure (beliefSet S)}
    {ρ ρ' : SCF (Act S Z)} (h : AARep v μ ρ) (h' : AARep v μ' ρ') {b w : Z} (hb : v b = 1)
    (hw : v w = 0) (h0 : ∀ z, 0 ≤ v z) (h1 : ∀ z, v z ≤ 1) (hr : MoreRandom b w ρ ρ') :
    MoreInformative μ μ' := by
  have := h.prob
  have := h'.prob
  intro φ hφ hc
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨I, hI, y, hy⟩ := exists_sup_approx hφ hc hε
  have hcont : Continuous fun q : S → ℝ => I.sup' hI fun i => ∑ s, q s * y i s :=
    Continuous.finset_sup'_apply hI fun i _ => continuous_finsetSum _ fun s _ =>
      (continuous_apply s).mul continuous_const
  have hint := fun (ν : Measure (beliefSet S)) (_ : IsFiniteMeasure ν) =>
    integrable_belief (μ := ν) (φ := fun q => I.sup' hI fun i => ∑ s, q s * y i s)
      hcont.continuousOn
  have h2 := hr.integral_sup_le h h' hb hw h0 h1 I hI y
  have h3 := integral_mono (hint μ inferInstance) (integrable_belief hc) fun q => (hy q).1
  have h4 := integral_mono ((integrable_belief (μ := μ') hc).sub (integrable_const ε))
    (hint μ' inferInstance) fun q => (hy q).2
  simp only [Pi.sub_apply] at h4
  rw [integral_sub (integrable_belief hc) (integrable_const ε), integral_const, probReal_univ,
    one_smul] at h4
  linarith

end Strzalecki.CitedResults
