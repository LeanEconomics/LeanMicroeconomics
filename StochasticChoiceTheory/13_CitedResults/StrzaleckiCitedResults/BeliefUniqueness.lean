/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import StrzaleckiCitedResults.ActChoice

/-!
# Uniqueness of the utility and of the distribution over posteriors

Strzalecki, *Stochastic Choice Theory*, Theorem 5.18 (p. 76), uniqueness: the distribution `μ` over
posteriors is unique and the utility `v` is cardinally unique (`theorem_5_18_unique`). The proof
only uses the representation modulo ties, so the result holds for every way of breaking ties, also
if the two representations break ties differently.

Constant acts identify `v`. Binary menus of acts identify the law of every linear functional of the
posterior, because an act can have any vector of utilities in the unit cube. These laws identify
`μ`, by the theorem of Cramér and Wold.
-/

namespace Strzalecki.CitedResults

open StochasticRisk BayesianChoice RandomUtility MeasureTheory

variable {S Z : Type*} [Fintype S]

/-! ### The set of beliefs -/

theorem isClosed_beliefSet : IsClosed (beliefSet S) := by
  have h : beliefSet S = (⋂ s, {q : S → ℝ | 0 ≤ q s}) ∩ {q | ∑ s, q s = 1} := by
    ext q
    simp [beliefSet]
  rw [h]
  exact (isClosed_iInter fun s => isClosed_le continuous_const (continuous_apply s)).inter
    (isClosed_eq (continuous_finsetSum _ fun s _ => continuous_apply s) continuous_const)

theorem isCompact_beliefSet : IsCompact (beliefSet S) := by
  refine (isCompact_univ_pi fun _ : S => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    isClosed_beliefSet fun q hq s _ => ⟨hq.1 s, beliefSet_le_one hq s⟩

theorem compactSpace_beliefSet : CompactSpace (beliefSet S) :=
  isCompact_iff_compactSpace.1 isCompact_beliefSet

/-! ### Acts with given utilities -/

/-- The lottery that gives `y` with probability `t` and `x` otherwise. -/
noncomputable def binaryLottery (x y : Z) (t : unitInterval) : Lottery Z :=
  mix t (pointMass y) (pointMass x)

theorem EU_binaryLottery (v : Z → ℝ) (x y : Z) (t : unitInterval) :
    EU v (binaryLottery x y t) = v x + t * (v y - v x) := by
  rw [binaryLottery, EU_mix, EU_pointMass, EU_pointMass]
  ring

theorem aaValue_binary (v : Z → ℝ) (x y : Z) (t : S → unitInterval) {q : S → ℝ}
    (hq : q ∈ beliefSet S) : aaValue v q (fun s => binaryLottery x y (t s)) =
      v x + (∑ s, q s * t s) * (v y - v x) := by
  simp only [aaValue, EU_binaryLottery, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, hq.2, one_mul, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun s _ => by ring

/-- Every half space of beliefs is given by a comparison of two acts. -/
theorem exists_halfspace_acts {v : Z → ℝ} (hv : ∃ x y, v x < v y) (w : S → ℝ) (c : ℝ) :
    ∃ f g : Act S Z, ∃ κ > 0, ∀ q ∈ beliefSet S,
      aaValue v q f - aaValue v q g = κ * (∑ s, q s * w s - c) := by
  obtain ⟨x, y, hxy⟩ := hv
  have hd : 0 < v y - v x := sub_pos.2 hxy
  let K : ℝ := 1 + ∑ s, |w s| + |c|
  have hw : 0 ≤ ∑ s, |w s| := Finset.sum_nonneg fun s _ => abs_nonneg _
  have hK : 0 < K := by have := abs_nonneg c; change 0 < 1 + ∑ s, |w s| + |c|; linarith
  have hu : ∀ r : ℝ, |r| ≤ K → 1 / 2 + r / (2 * K) ∈ unitInterval := by
    intro r hr
    have h1 : |r / (2 * K)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * K), div_le_iff₀ (by positivity)]
      linarith
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    exact ⟨by linarith, by linarith⟩
  have h1 : ∀ s, |w s| ≤ K := fun s => by
    have := Finset.single_le_sum (f := fun s => |w s|) (fun s _ => abs_nonneg _)
      (Finset.mem_univ s)
    have h2 := abs_nonneg c
    change |w s| ≤ 1 + ∑ s, |w s| + |c|
    linarith
  have h2 : |c| ≤ K := by change |c| ≤ 1 + ∑ s, |w s| + |c|; linarith
  refine ⟨fun s => binaryLottery x y ⟨_, hu _ (h1 s)⟩, fun _ => binaryLottery x y ⟨_, hu _ h2⟩,
    (v y - v x) / (2 * K), by positivity, fun q hq => ?_⟩
  rw [aaValue_binary v x y _ hq, aaValue_binary v x y _ hq]
  have e1 : ∑ s, q s * (1 / 2 + w s / (2 * K)) = 1 / 2 + (∑ s, q s * w s) / (2 * K) := by
    simp only [mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, hq.2, one_mul, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by ring
  have e2 : ∑ s, q s * (1 / 2 + c / (2 * K)) = 1 / 2 + c / (2 * K) := by
    rw [← Finset.sum_mul, hq.2, one_mul]
  simp only [e1, e2]
  field_simp
  ring

/-! ### Uniqueness of the utility -/

/-- The best acts do not change under positive affine transformations of the utility. -/
theorem AARep.affine {v v' : Z → ℝ} {μ : Measure (beliefSet S)} {ρ : SCF (Act S Z)}
    (h : AARep v μ ρ) {a b : ℝ} (ha : 0 < a) (hv : ∀ z, v' z = a * v z + b) : AARep v' μ ρ := by
  have e : v' = fun z => a * v z + b := funext hv
  have h1 : ∀ (q : beliefSet S) (f : Act S Z), aaValue v' q f = a * aaValue v q f + b :=
    fun q f => by rw [e, aaValue_affine v q.2.2]
  refine ⟨h.prob, ?_, fun A f hf => ?_, fun A f hf => ?_⟩
  · obtain ⟨x, y, hxy⟩ := h.nonconst
    exact ⟨x, y, by rw [hv, hv]; linarith [mul_lt_mul_of_pos_left hxy ha]⟩
  · refine le_trans (le_of_eq ?_) (h.lower A f hf)
    congr 1
    ext q
    simp only [uniqueBestBeliefs, Set.mem_ofPred_eq, h1, add_lt_add_iff_right,
      mul_lt_mul_iff_right₀ ha]
  · refine (h.upper A f hf).trans (le_of_eq ?_)
    congr 1
    ext q
    simp only [bestBeliefs, Set.mem_ofPred_eq, h1, add_le_add_iff_right, mul_le_mul_iff_right₀ ha]

/-- Two utilities that represent the same `ρ` never compare two lotteries in opposite ways. -/
theorem AARep.not_opposite {v v' : Z → ℝ} {μ μ' : Measure (beliefSet S)} {ρ : SCF (Act S Z)}
    [Nonempty S] (h : AARep v μ ρ) (h' : AARep v' μ' ρ) {p q : Lottery Z} (hpq : EU v q < EU v p) :
    EU v' q ≤ EU v' p := by
  classical
  by_contra hn
  push Not at hn
  have h1 := h.constant_one hpq
  have h2 := h'.constant_one hn
  rw [Finset.pair_comm] at h2
  have hne : constAct S q ≠ constAct S p := constAct_injective.ne fun e => hpq.ne (by rw [e])
  have h3 := prob_eq_zero_of_one ρ (by simp) (by simp) hne h1
  rw [h2] at h3
  exact one_ne_zero h3

/-- If a nonconstant utility and another one never compare two lotteries in opposite ways, the
second is a nonnegative affine transformation of the first. -/
theorem exists_affine_of_not_opposite {v v' : Z → ℝ} (hv : ∃ x y, v x < v y)
    (h : ∀ p q : Lottery Z, EU v q < EU v p → EU v' q ≤ EU v' p) :
    ∃ a ≥ 0, ∃ b : ℝ, ∀ z, v' z = a * v z + b := by
  obtain ⟨x, y, hxy⟩ := hv
  refine exists_affine_of_monotone fun p q hpq => ?_
  by_contra hn
  push Not at hn
  set C := v' y - v' x with hC
  have hD : 0 < EU v' q - EU v' p := sub_pos.2 hn
  set D := EU v' q - EU v' p with hDd
  have hC0 := abs_nonneg C
  have hT : 0 < |C| + 2 * D := by linarith
  let a : unitInterval := ⟨(|C| + D) / (|C| + 2 * D), by positivity, by
    rw [div_le_one hT]; linarith⟩
  have ha : (a : ℝ) = (|C| + D) / (|C| + 2 * D) := rfl
  have ha1 : 1 - (a : ℝ) = D / (|C| + 2 * D) := by
    rw [ha]
    field_simp
    ring
  have h1 := h (mix a p (pointMass y)) (mix a q (pointMass x)) (by
    rw [EU_mix, EU_mix, EU_pointMass, EU_pointMass]
    have h2 : 0 < 1 - (a : ℝ) := by rw [ha1]; positivity
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hpq a.2.1)
      (mul_lt_mul_of_pos_left hxy h2))
  rw [EU_mix, EU_mix, EU_pointMass, EU_pointMass] at h1
  have h2 : (a : ℝ) * D ≤ (1 - a) * C := by
    rw [hDd, hC]
    linarith
  rw [ha1, ha, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hT] at h2
  nlinarith [mul_le_mul_of_nonneg_left (le_abs_self C) hD.le, mul_pos hD hD]

/-- **Cardinal uniqueness of the utility** in Theorem 5.18. -/
theorem AARep.utility_unique {v v' : Z → ℝ} {μ μ' : Measure (beliefSet S)} {ρ : SCF (Act S Z)}
    [Nonempty S] (h : AARep v μ ρ) (h' : AARep v' μ' ρ) :
    ∃ a > 0, ∃ b : ℝ, ∀ z, v' z = a * v z + b := by
  obtain ⟨a, ha, b, hab⟩ := exists_affine_of_not_opposite h.nonconst fun p q => h.not_opposite h'
  refine ⟨a, lt_of_le_of_ne ha fun e => ?_, b, hab⟩
  obtain ⟨x, y, hxy⟩ := h'.nonconst
  rw [hab, hab, ← e, zero_mul, zero_mul] at hxy
  exact lt_irrefl _ hxy

/-! ### Uniqueness of the distribution -/

/-- Half lines have the same measure if the open one has always at most the measure of the closed
one. -/
theorem measure_Ici_le_of_Ioi {ν ν' : Measure ℝ} [IsFiniteMeasure ν']
    (h : ∀ c, ν (Set.Ioi c) ≤ ν' (Set.Ici c)) (c : ℝ) : ν (Set.Ici c) ≤ ν' (Set.Ici c) := by
  have h1 : ⋂ n : ℕ, Set.Ici (c - 1 / ((n : ℝ) + 1)) = Set.Ici c := by
    ext r
    simp only [Set.mem_iInter, Set.mem_Ici]
    refine ⟨fun hr => ?_, fun hr n => le_trans (sub_le_self c (by positivity)) hr⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    linarith [hr n]
  have h2 := tendsto_measure_iInter_atTop (μ := ν')
    (s := fun n : ℕ => Set.Ici (c - 1 / ((n : ℝ) + 1)))
    (fun n => measurableSet_Ici.nullMeasurableSet)
    (fun m n hmn => Set.Ici_subset_Ici.2 (sub_le_sub_left (Nat.one_div_le_one_div hmn) c))
    ⟨0, measure_ne_top _ _⟩
  rw [h1] at h2
  refine ge_of_tendsto' h2 fun n => le_trans (measure_mono fun r hr => ?_) (h _)
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  exact lt_of_lt_of_le (sub_lt_self c this) hr

/-- **Laws of linear functionals identify the distribution over beliefs** (Cramér and Wold): it is
enough that open half spaces have at most the probability of closed ones. -/
theorem beliefMeasure_ext {μ μ' : Measure (beliefSet S)} [IsFiniteMeasure μ] [IsFiniteMeasure μ']
    (h : ∀ (w : S → ℝ) (c : ℝ), μ {q | c < ∑ s, q.1 s * w s} ≤ μ' {q | c ≤ ∑ s, q.1 s * w s})
    (h' : ∀ (w : S → ℝ) (c : ℝ), μ' {q | c < ∑ s, q.1 s * w s} ≤ μ {q | c ≤ ∑ s, q.1 s * w s}) :
    μ = μ' := by
  classical
  have hm : ∀ w : S → ℝ, Measurable fun q : beliefSet S => ∑ s, q.1 s * w s := fun w =>
    Finset.measurable_fun_sum _ fun s _ =>
      ((measurable_pi_apply s).comp measurable_subtype_coe).mul_const _
  have h1 : ∀ w : S → ℝ, μ.map (fun q => ∑ s, q.1 s * w s) =
      μ'.map (fun q => ∑ s, q.1 s * w s) := by
    intro w
    have := Measure.isFiniteMeasure_map μ fun q : beliefSet S => ∑ s, q.1 s * w s
    have := Measure.isFiniteMeasure_map μ' fun q : beliefSet S => ∑ s, q.1 s * w s
    refine Measure.ext_of_Ici _ _ fun c => le_antisymm ?_ ?_
    · refine measure_Ici_le_of_Ioi (fun c => ?_) c
      rw [Measure.map_apply (hm w) measurableSet_Ioi, Measure.map_apply (hm w) measurableSet_Ici]
      exact h w c
    · refine measure_Ici_le_of_Ioi (fun c => ?_) c
      rw [Measure.map_apply (hm w) measurableSet_Ioi, Measure.map_apply (hm w) measurableSet_Ici]
      exact h' w c
  refine (MeasurableEmbedding.subtype_coe isClosed_beliefSet.measurableSet).map_injective ?_
  have := Measure.isFiniteMeasure_map μ (Subtype.val : beliefSet S → S → ℝ)
  have := Measure.isFiniteMeasure_map μ' (Subtype.val : beliefSet S → S → ℝ)
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    Measure.map_map L.continuous.measurable measurable_subtype_coe,
    Measure.map_map L.continuous.measurable measurable_subtype_coe]
  have e : (L : (S → ℝ) → ℝ) ∘ (Subtype.val : beliefSet S → S → ℝ) =
      fun q => ∑ s, q.1 s * L (Pi.single s 1) := by
    funext q
    have h2 := (L : (S → ℝ) →ₗ[ℝ] ℝ).pi_apply_eq_sum_univ q.1
    simp only [smul_eq_mul, ContinuousLinearMap.coe_coe] at h2
    rw [Function.comp_apply, h2]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 2
    funext t
    simp [Pi.single_apply, eq_comm]
  rw [e, h1]

/-- A comparison of two acts bounds the probability of a half space of beliefs. -/
theorem AARep.halfspace_le {v : Z → ℝ} {μ μ' : Measure (beliefSet S)} {ρ : SCF (Act S Z)}
    (h : AARep v μ ρ) (h' : AARep v μ' ρ) (w : S → ℝ) (c : ℝ) :
    μ {q | c < ∑ s, q.1 s * w s} ≤ μ' {q | c ≤ ∑ s, q.1 s * w s} := by
  classical
  have := h.prob
  have := h'.prob
  obtain ⟨f, g, κ, hκ, hfg⟩ := exists_halfspace_acts (S := S) h.nonconst w c
  have hlt : ∀ q : beliefSet S, c < ∑ s, q.1 s * w s → aaValue v q g < aaValue v q f :=
    fun q hq => sub_pos.1 (by rw [hfg q q.2]; exact mul_pos hκ (sub_pos.2 hq))
  have hf : f ∈ ({f, g} : Finset (Act S Z)) := by simp
  have h1 : μ.real {q | c < ∑ s, q.1 s * w s} ≤ μ.real (uniqueBestBeliefs v {f, g} f) := by
    refine measureReal_mono fun q hq k hk hne => ?_
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact absurd rfl hne
    · rw [Finset.mem_singleton.1 hk]
      exact hlt q hq
  have h2 : μ'.real (bestBeliefs v {f, g} f) ≤ μ'.real {q | c ≤ ∑ s, q.1 s * w s} := by
    refine measureReal_mono fun q hq => ?_
    have h3 := sub_nonneg.2 (hq g (by simp))
    rw [hfg q q.2] at h3
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h3 hκ)
  have h3 := (h1.trans (h.lower _ f hf)).trans ((h'.upper _ f hf).trans h2)
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 h3

/-- **Theorem 5.18, uniqueness** (Strzalecki, p. 76): the distribution over posteriors `μ` is unique
and the utility `v` is cardinally unique. The hypothesis is our representation modulo ties, so the
uniqueness holds for all conventions on ties. -/
theorem theorem_5_18_unique [Nonempty S] {v v' : Z → ℝ} {μ μ' : Measure (beliefSet S)}
    {ρ : SCF (Act S Z)} (h : AARep v μ ρ) (h' : AARep v' μ' ρ) :
    μ' = μ ∧ ∃ a > 0, ∃ b : ℝ, ∀ z, v' z = a * v z + b := by
  have hv := h.utility_unique h'
  refine ⟨?_, hv⟩
  obtain ⟨a, ha, b, hab⟩ := hv
  have h1 := h.affine ha hab
  have := h.prob
  have := h'.prob
  exact beliefMeasure_ext (h'.halfspace_le h1) (h1.halfspace_le h')

/-- The converse of cardinal uniqueness: a positive affine transformation of the utility gives
another representation with the same distribution over posteriors. -/
theorem theorem_5_18_affine {v v' : Z → ℝ} {μ : Measure (beliefSet S)} {ρ : SCF (Act S Z)}
    (h : AARep v μ ρ) {a b : ℝ} (ha : 0 < a) (hv : ∀ z, v' z = a * v z + b) : AARep v' μ ρ :=
  h.affine ha hv

end Strzalecki.CitedResults
