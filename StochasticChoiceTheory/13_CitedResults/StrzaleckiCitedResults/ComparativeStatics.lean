/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiCitedResults.TestFunctions

/-!
# Theorem 5.23 (Lu)

Strzalecki, *Stochastic Choice Theory*, Theorem 5.23 (p. 79): of two stochastic choice functions
with Anscombe-Aumann representations with the same utility, one is more random iff its distribution
over posteriors is more informative.

* `theorem_5_23` is the theorem with the order of the test functions corrected.
* `theorem_5_23_printed_reversed`, `theorem_5_23_printed_false`: with the order as printed, "`ρ` is
  more random than `ρ'`" means that `μ'` is more informative than `μ`, and the printed equivalence
  is false.
* `theorem_5_23_mean`: distributions that are ordered by informativeness have the same mean.
* `moreInformative_iff_isDilation`: for finite support, more informative means dilation, Definition
  A.6.2.
-/

namespace Strzalecki.CitedResults

open StochasticRisk BayesianChoice RandomUtility MeasureTheory

variable {S Z M : Type*} [Fintype S]

/-- **Theorem 5.23** (Strzalecki, p. 79; Lu, 2016), corrected: let `ρ` and `ρ'` have Anscombe-Aumann
representations `(v, μ)` and `(v, μ')` modulo ties, and let `b` and `w` be a best and a worst prize.
Then `ρ` is more random than `ρ'`, in the sense that all test functions of `ρ'` second-order
stochastically dominate those of `ρ`, iff `μ` is more informative than `μ'`. The hypothesis that `μ`
and `μ'` have the same mean is not needed. -/
theorem theorem_5_23 [Nonempty S] {v : Z → ℝ} {μ μ' : Measure (beliefSet S)}
    {ρ ρ' : SCF (Act S Z)} (h : AARep v μ ρ) (h' : AARep v μ' ρ') {b w : Z}
    (hb : ∀ z, v z ≤ v b) (hw : ∀ z, v w ≤ v z) :
    MoreRandom b w ρ ρ' ↔ MoreInformative μ μ' := by
  obtain ⟨x, y, hxy⟩ := h.nonconst
  have hd : 0 < v b - v w := by linarith [hb y, hw x]
  let u : Z → ℝ := fun z => (v b - v w)⁻¹ * v z + -((v b - v w)⁻¹ * v w)
  have hu : ∀ z, u z = (v z - v w) / (v b - v w) := fun z => by
    change (v b - v w)⁻¹ * v z + -((v b - v w)⁻¹ * v w) = _
    field_simp
    ring
  have h1 := h.affine (v' := u) (inv_pos.2 hd) fun _ => rfl
  have h1' := h'.affine (v' := u) (inv_pos.2 hd) fun _ => rfl
  have hub : u b = 1 := by rw [hu, div_self hd.ne']
  have huw : u w = 0 := by rw [hu, sub_self, zero_div]
  have hu0 : ∀ z, 0 ≤ u z := fun z => by
    rw [hu]
    exact div_nonneg (sub_nonneg.2 (hw z)) hd.le
  have hu1 : ∀ z, u z ≤ 1 := fun z => by
    rw [hu, div_le_one hd]
    linarith [hb z]
  exact ⟨fun hr => hr.moreInformative h1 h1' hub huw hu0 hu1,
    fun hi => hi.moreRandom h1 h1' hub huw hu0 hu1⟩

/-- **Theorem 5.23 with the order as printed is reversed**: the test functions of `ρ` second-order
stochastically dominate the test functions of `ρ'` iff `μ'` is more informative than `μ`. -/
theorem theorem_5_23_printed_reversed [Nonempty S] {v : Z → ℝ} {μ μ' : Measure (beliefSet S)}
    {ρ ρ' : SCF (Act S Z)} (h : AARep v μ ρ) (h' : AARep v μ' ρ') {b w : Z}
    (hb : ∀ z, v z ≤ v b) (hw : ∀ z, v w ≤ v z) :
    MoreRandomPrinted b w ρ ρ' ↔ MoreInformative μ' μ := theorem_5_23 h' h hb hw

/-- **A more informative distribution has the same mean**, so the hypothesis `p_μ = p_μ'` of Theorem
5.23 (Strzalecki, p. 79) follows from either side of the equivalence. -/
theorem theorem_5_23_mean {μ μ' : Measure (beliefSet S)} (h : MoreInformative μ μ') (s : S) :
    ∫ q : beliefSet S, q.1 s ∂μ' = ∫ q : beliefSet S, q.1 s ∂μ := by
  have hc : ContinuousOn (fun q : S → ℝ => q s) (beliefSet S) := (continuous_apply s).continuousOn
  refine le_antisymm (h (fun q => q s) ⟨convex_beliefSet S, fun _ _ _ _ _ _ _ _ _ => le_rfl⟩ hc) ?_
  have h1 := h (fun q => -q s) ⟨convex_beliefSet S, fun q _ r _ a c _ _ _ => le_of_eq (by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring)⟩ hc.neg
  rw [integral_neg, integral_neg] at h1
  exact neg_le_neg_iff.1 h1

/-! ### Finite support -/

/-- The measure of a finitely supported distribution over posteriors. -/
noncomputable def lawMeasure {L : (S → ℝ) →₀ ℝ} (hL : IsBeliefLaw L) : Measure (beliefSet S) :=
  messageLaw (fun q : L.support => L q) fun q => ⟨q.1, hL.mem q.1 q.2⟩

theorem integral_lawMeasure {L : (S → ℝ) →₀ ℝ} (hL : IsBeliefLaw L) (φ : (S → ℝ) → ℝ) :
    ∫ q, φ q.1 ∂lawMeasure hL = lawIntegral L φ := by
  rw [lawMeasure, integral_messageLaw (M := L.support) (fun q => hL.nonneg q.1) _ fun q => φ q.1,
    lawIntegral_eq_sum]
  exact Finset.sum_coe_sort L.support fun q => L q * φ q

/-- For distributions with finite support, **more informative means dilation** (Definition A.6.2 and
Theorem A.6.4 (2), Strzalecki, pp. 172-173). -/
theorem moreInformative_iff_isDilation {L L' : (S → ℝ) →₀ ℝ} (hL : IsBeliefLaw L)
    (hL' : IsBeliefLaw L') :
    MoreInformative (lawMeasure hL) (lawMeasure hL') ↔ IsDilation L L' := by
  have h : IsDilation L L' ↔ ∀ φ : (S → ℝ) → ℝ, ConvexOn ℝ (beliefSet S) φ →
      ContinuousOn φ (beliefSet S) → lawIntegral L' φ ≤ lawIntegral L φ :=
    (theorem_A_6_4_2 hL hL').out 1 3
  rw [h]
  refine forall_congr' fun φ => forall₂_congr fun _ _ => ?_
  rw [integral_lawMeasure, integral_lawMeasure]

/-! ### The printed statement is false -/

/-- Full information about two equally likely states. -/
noncomputable def fullInfo : Measure (beliefSet Bool) :=
  messageLaw (fun _ : Bool => 1 / 2) fun s => ⟨certainty s, certainty_mem s⟩

/-- No information about two equally likely states. -/
noncomputable def noInfo : Measure (beliefSet Bool) :=
  messageLaw (fun _ : Unit => 1) fun _ => ⟨fun _ => 1 / 2, fun _ => by norm_num, by norm_num⟩

theorem isProbabilityMeasure_fullInfo : IsProbabilityMeasure fullInfo :=
  isProbabilityMeasure_messageLaw ⟨fun _ => by norm_num, by norm_num⟩ _

theorem isProbabilityMeasure_noInfo : IsProbabilityMeasure noInfo :=
  isProbabilityMeasure_messageLaw ⟨fun _ => zero_le_one, by simp⟩ _

theorem integral_fullInfo (φ : (Bool → ℝ) → ℝ) :
    ∫ q, φ q.1 ∂fullInfo = 1 / 2 * φ (certainty true) + 1 / 2 * φ (certainty false) := by
  rw [fullInfo, integral_messageLaw (fun _ => by norm_num) _ fun q => φ q.1, Fintype.sum_bool]

theorem integral_noInfo (φ : (Bool → ℝ) → ℝ) :
    ∫ q, φ q.1 ∂noInfo = φ fun _ => 1 / 2 := by
  rw [noInfo, integral_messageLaw (fun _ => zero_le_one) _ fun q => φ q.1]
  simp

/-- Full information is more informative than no information, and not conversely. -/
theorem fullInfo_moreInformative :
    MoreInformative fullInfo noInfo ∧ ¬ MoreInformative noInfo fullInfo := by
  constructor
  · intro φ hφ _
    rw [integral_fullInfo, integral_noInfo]
    have h := hφ.2 (certainty_mem true) (certainty_mem false)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have e : (1 / 2 : ℝ) • certainty true + (1 / 2 : ℝ) • certainty false =
        fun _ : Bool => (1 / 2 : ℝ) := by
      funext s
      cases s <;> simp [certainty]
    rw [e] at h
    exact h
  · intro h
    have hc : ConvexOn ℝ (beliefSet Bool) fun q => q true ^ 2 := by
      have h1 := (even_two.convexOn_pow (𝕜 := ℝ)).comp_linearMap
        (LinearMap.proj true : (Bool → ℝ) →ₗ[ℝ] ℝ)
      exact h1.subset (Set.subset_univ _) (convex_beliefSet Bool)
    have h1 := h (fun q => q true ^ 2) hc (by fun_prop)
    rw [integral_fullInfo fun q => q true ^ 2, integral_noInfo fun q => q true ^ 2] at h1
    simp only [certainty] at h1
    norm_num at h1

/-- **Theorem 5.23 is false with the order as printed** (Strzalecki, p. 79): with two states and two
prizes there are `ρ` with full information and `ρ'` without information, with the same utility and
the same prior, such that `μ` is more informative than `μ'`, but the test functions of `ρ` do not
second-order stochastically dominate the test functions of `ρ'`. -/
theorem theorem_5_23_printed_false : ¬ ∀ (v : Bool → ℝ) (μ μ' : Measure (beliefSet Bool))
    (ρ ρ' : SCF (Act Bool Bool)) (b w : Bool), AARep v μ ρ → AARep v μ' ρ' → (∀ z, v z ≤ v b) →
      (∀ z, v w ≤ v z) → (∀ s, ∫ q : beliefSet Bool, q.1 s ∂μ = ∫ q : beliefSet Bool, q.1 s ∂μ') →
        (MoreRandomPrinted b w ρ ρ' ↔ MoreInformative μ μ') := by
  intro h
  have := isProbabilityMeasure_fullInfo
  have := isProbabilityMeasure_noInfo
  let v : Bool → ℝ := fun z => if z then 1 else 0
  have hv : ∃ x y, v x < v y := ⟨false, true, by simp [v]⟩
  obtain ⟨_, ρ, hρ⟩ := exists_aaTieRep hv fullInfo
  obtain ⟨_, ρ', hρ'⟩ := exists_aaTieRep hv noInfo
  have hb : ∀ z, v z ≤ v true := fun z => by cases z <;> simp [v]
  have hw : ∀ z, v false ≤ v z := fun z => by cases z <;> simp [v]
  obtain ⟨h1, h2⟩ := fullInfo_moreInformative
  have h3 := (h v fullInfo noInfo ρ ρ' true false hρ.aaRep hρ'.aaRep hb hw fun s =>
    (theorem_5_23_mean h1 s).symm).2 h1
  exact h2 ((theorem_5_23_printed_reversed hρ.aaRep hρ'.aaRep hb hw).1 h3)

end Strzalecki.CitedResults
