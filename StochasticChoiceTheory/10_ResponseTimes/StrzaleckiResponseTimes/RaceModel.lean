/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiResponseTimes.ChoiceTime
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Probability.Independence.InfinitePi

/-!
# Race models

Strzalecki, *Stochastic Choice Theory*, Section 9.7.3 (pp. 132-133). Every option `x` of a finite
menu is associated with a random time `T x`, for example the time at which its evidence reaches a
boundary, and the agent chooses the option whose time comes first.

* `raceLaw`: the joint distribution of the choice and the response time;
* `raceLaw_apply`: its values for independent times;
* `raceLaw_choiceGiven`: the conditional choice probabilities for times with densities;
* `claim_9_7_static_aru`: the choices of a race are those of an additive random utility model whose
  shocks may depend on the utility;
* `claim_9_7_linear_vacuous`: linear accumulators without parametric assumptions generate every
  joint distribution of choice and response time.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]

/-- The agent chooses an option whose time comes first (Strzalecki, p. 133). -/
def IsRaceChoice {A Ω : Type*} (T : A → Ω → ℝ) (χ : Ω → A) : Prop :=
  ∀ ω y, T (χ ω) ω ≤ T y ω

/-- The joint distribution of the choice and the response time in a race. -/
noncomputable def raceLaw (P : Measure Ω) (T : A → Ω → ℝ) (χ : Ω → A) : Measure (A × ℝ) :=
  P.map fun ω => (χ ω, T (χ ω) ω)

/-- There is a measurable choice of an option whose time comes first. -/
theorem exists_raceChoice [Finite A] [Nonempty A] {T : A → Ω → ℝ} (hT : ∀ x, Measurable (T x)) :
    ∃ χ : Ω → A, Measurable χ ∧ IsRaceChoice T χ := by
  classical
  have := Fintype.ofFinite A
  obtain ⟨a0⟩ := (inferInstance : Nonempty A)
  set e : ℕ → A := fun k => if h : k < Fintype.card A then (Fintype.equivFin A).symm ⟨k, h⟩ else a0
    with he
  have hsurj : ∀ x, ∃ k, e k = x := fun x => ⟨Fintype.equivFin A x, by
    simp only [he, Fin.is_lt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]⟩
  have hex : ∀ ω, ∃ k, ∀ y, T (e k) ω ≤ T y ω := fun ω => by
    obtain ⟨x, hx⟩ := Finite.exists_min fun x => T x ω
    obtain ⟨k, hk⟩ := hsurj x
    exact ⟨k, hk ▸ hx⟩
  refine ⟨fun ω => e (Nat.find (hex ω)), ?_, fun ω => Nat.find_spec (hex ω)⟩
  refine (measurable_from_top (f := e)).comp (measurable_find hex fun k => ?_)
  have : {ω | ∀ y, T (e k) ω ≤ T y ω} = ⋂ y, {ω | T (e k) ω ≤ T y ω} := by
    ext ω; simp only [Set.mem_iInter]; rfl
  rw [this]
  exact MeasurableSet.iInter fun y => measurableSet_le (hT _) (hT _)

theorem measurable_race [Countable A] {T : A → Ω → ℝ} (hT : ∀ x, Measurable (T x)) {χ : Ω → A}
    [MeasurableSingletonClass A] (hχ : Measurable χ) :
    Measurable fun ω => (χ ω, T (χ ω) ω) := by
  have : Measurable (Function.uncurry T) := measurable_from_prod_countable_right hT
  exact hχ.prodMk (this.comp (hχ.prodMk measurable_id))

theorem isProbabilityMeasure_raceLaw (P : Measure Ω) [IsProbabilityMeasure P] (T : A → Ω → ℝ)
    (χ : Ω → A) : IsProbabilityMeasure (raceLaw P T χ) := by
  unfold raceLaw
  infer_instance

omit [MeasurableSpace A] in
/-- The probability that the time of `x` is in `B` and comes before all others. -/
theorem race_first [Fintype A] [DecidableEq A] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : A → Ω → ℝ} (hT : ∀ x, Measurable (T x)) (hind : iIndepFun T P) (x : A) {B : Set ℝ}
    (hB : MeasurableSet B) {R : ℝ → Set ℝ} (hR : MeasurableSet {q : ℝ × ℝ | q.2 ∈ R q.1}) :
    P {ω | T x ω ∈ B ∧ ∀ y ∈ Finset.univ.erase x, T y ω ∈ R (T x ω)} =
      ∫⁻ t in B, ∏ y ∈ Finset.univ.erase x, P.map (T y) (R t) ∂(P.map (T x)) := by
  set s : Finset A := Finset.univ.erase x
  set Y : Ω → s → ℝ := fun ω y => T y ω with hY
  have hYm : Measurable Y := measurable_pi_iff.2 fun y => hT y
  have hRt : ∀ t, MeasurableSet (R t) := fun t => measurable_prodMk_left (x := t) hR
  have hd : Disjoint ({x} : Finset A) s := by simp [s]
  have h1 : IndepFun (T x) Y P :=
    (hind.indepFun_finset {x} s hd hT).comp (φ := fun g : ({x} : Finset A) → ℝ =>
      g ⟨x, Finset.mem_singleton_self x⟩) (ψ := id) (measurable_pi_apply _) measurable_id
  have h2 := (indepFun_iff_map_prod_eq_prod_map_map (hT x).aemeasurable hYm.aemeasurable).1 h1
  set E : Set (ℝ × (s → ℝ)) := {q | q.1 ∈ B ∧ ∀ y, q.2 y ∈ R q.1} with hE
  have hEm : MeasurableSet E := by
    have : E = (Prod.fst ⁻¹' B) ∩ ⋂ y : s, (fun q : ℝ × (s → ℝ) => (q.1, q.2 y)) ⁻¹'
        {q : ℝ × ℝ | q.2 ∈ R q.1} := by
      ext q
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      rfl
    rw [this]
    refine (measurable_fst hB).inter (MeasurableSet.iInter fun y => ?_)
    exact (measurable_fst.prodMk ((measurable_pi_apply y).comp measurable_snd)) hR
  have h3 : P {ω | T x ω ∈ B ∧ ∀ y ∈ s, T y ω ∈ R (T x ω)} =
      (P.map fun ω => (T x ω, Y ω)) E := by
    rw [Measure.map_apply ((hT x).prodMk hYm) hEm]
    congr 1
    ext ω
    simp only [Set.mem_preimage]
    exact and_congr Iff.rfl ⟨fun h y => h y y.2, fun h y hy => h ⟨y, hy⟩⟩
  rw [h3, h2, Measure.prod_apply hEm, ← lintegral_indicator hB]
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ B
  · rw [Set.indicator_of_mem ht, Measure.map_apply hYm (measurable_prodMk_left hEm)]
    have h4 : Y ⁻¹' (Prod.mk t ⁻¹' E) = ⋂ y ∈ s, T y ⁻¹' R t := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iInter]
      exact ⟨fun h y hy => h.2 ⟨y, hy⟩, fun h => ⟨ht, fun y => h y y.2⟩⟩
    rw [h4, hind.measure_inter_preimage_eq_mul s fun y _ => hRt t]
    exact Finset.prod_congr rfl fun y _ => (Measure.map_apply (hT y) (hRt t)).symm
  · rw [Set.indicator_of_notMem ht]
    have : Prod.mk t ⁻¹' E = ∅ := by
      ext g
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      exact fun h => ht h.1
    rw [this, measure_empty]

/-- **The law of a race** with independent times that have no atoms: the probability that `x` is
chosen at a time in `B` is the integral over `B` of the probability that all other times come later,
with respect to the law of the time of `x`. -/
theorem raceLaw_apply [Fintype A] [DecidableEq A] [MeasurableSingletonClass A] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : A → Ω → ℝ} (hT : ∀ x, Measurable (T x)) (hind : iIndepFun T P)
    (hna : ∀ x t, P.map (T x) {t} = 0) {χ : Ω → A} (hχ : Measurable χ) (hrace : IsRaceChoice T χ)
    (x : A) {B : Set ℝ} (hB : MeasurableSet B) :
    raceLaw P T χ ({x} ×ˢ B) =
      ∫⁻ t in B, ∏ y ∈ Finset.univ.erase x, P.map (T y) (Set.Ioi t) ∂(P.map (T x)) := by
  have hlo := race_first hT hind x hB (R := Set.Ioi)
    (measurableSet_lt measurable_fst measurable_snd)
  have hhi := race_first hT hind x hB (R := Set.Ici)
    (measurableSet_le measurable_fst measurable_snd)
  have heq : ∀ t, ∏ y ∈ Finset.univ.erase x, P.map (T y) (Set.Ici t) =
      ∏ y ∈ Finset.univ.erase x, P.map (T y) (Set.Ioi t) := fun t =>
    Finset.prod_congr rfl fun y _ => by
      have : NullSingletonClass (P.map (T y)) := ⟨hna y⟩
      exact measure_congr Ioi_ae_eq_Ici.symm
  simp only [heq] at hhi
  rw [raceLaw, Measure.map_apply (measurable_race hT hχ) ((measurableSet_singleton x).prod hB)]
  refine le_antisymm ?_ ?_
  · rw [← hhi]
    refine measure_mono fun ω hω => ?_
    obtain ⟨h1, h2⟩ : χ ω = x ∧ T (χ ω) ω ∈ B := hω
    subst h1
    exact ⟨h2, fun y _ => hrace ω y⟩
  · rw [← hlo]
    refine measure_mono fun ω hω => ?_
    obtain ⟨h1, h2⟩ := hω
    have h3 : χ ω = x := by
      by_contra hcon
      exact absurd (hrace ω x) (not_le.2 (h2 (χ ω) (Finset.mem_erase.2 ⟨hcon, Finset.mem_univ _⟩)))
    refine ⟨h3, ?_⟩
    change T (χ ω) ω ∈ B
    rw [h3]
    exact h1

/-- The weight of `x` at time `t` in a race: the density of the time of `x` times the probability
that the other times come later. -/
noncomputable def raceWeight [Fintype A] [DecidableEq A] (f G : A → ℝ → ℝ) (x : A) (t : ℝ) : ℝ :=
  f x t * ∏ y ∈ Finset.univ.erase x, G y t

/-- **A race with densities.** The times are independent with densities `f x` and survival functions
`G x`. The response time has the density `∑ raceWeight`, and any `κ` that is proportional to the
weights is a version of the conditional choice probabilities. -/
theorem raceLaw_choiceGiven [Fintype A] [DecidableEq A] [MeasurableSingletonClass A]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : A → Ω → ℝ} (hT : ∀ x, Measurable (T x))
    (hind : iIndepFun T P) {f G : A → ℝ → ℝ} (hf : ∀ x, Measurable (f x))
    (hf0 : ∀ x t, 0 ≤ f x t) (hG : ∀ x, Measurable (G x)) (hG0 : ∀ x t, 0 ≤ G x t)
    (hlaw : ∀ x, P.map (T x) = volume.withDensity fun t => ENNReal.ofReal (f x t))
    (hsurv : ∀ x t, P.map (T x) (Set.Ioi t) = ENNReal.ofReal (G x t)) {χ : Ω → A}
    (hχ : Measurable χ) (hrace : IsRaceChoice T χ) :
    timeLaw (raceLaw P T χ) =
        volume.withDensity (fun t => ENNReal.ofReal (∑ x, raceWeight f G x t)) ∧
      ∀ κ : ℝ → A → ℝ, (∀ x, Measurable fun t => κ t x) → (∀ t x, 0 ≤ κ t x) →
        (∀ t x, (∑ z, raceWeight f G z t) * κ t x = raceWeight f G x t) →
        IsChoiceGiven (raceLaw P T χ) κ := by
  have hna : ∀ x t, P.map (T x) {t} = 0 := fun x t => by
    rw [hlaw, withDensity_apply _ (measurableSet_singleton t), Measure.restrict_singleton]
    simp
  have hw : ∀ x, Measurable (raceWeight f G x) := fun x =>
    (hf x).mul (Finset.measurable_prod _ fun y _ => hG y)
  have hw0 : ∀ x t, 0 ≤ raceWeight f G x t := fun x t =>
    mul_nonneg (hf0 x t) (Finset.prod_nonneg fun y _ => hG0 y t)
  have h1 : ∀ x {B : Set ℝ}, MeasurableSet B → raceLaw P T χ ({x} ×ˢ B) =
      ∫⁻ t in B, ENNReal.ofReal (raceWeight f G x t) := by
    intro x B hB
    have hGm : Measurable fun t => ∏ y ∈ Finset.univ.erase x, ENNReal.ofReal (G y t) :=
      Finset.measurable_prod _ fun y _ => (hG y).ennreal_ofReal
    rw [raceLaw_apply hT hind hna hχ hrace x hB]
    simp only [hsurv]
    rw [hlaw, setLIntegral_withDensity_eq_setLIntegral_mul _ (hf x).ennreal_ofReal hGm hB]
    refine lintegral_congr fun t => ?_
    simp only [Pi.mul_apply, raceWeight]
    rw [ENNReal.ofReal_mul (hf0 x t), ENNReal.ofReal_prod_of_nonneg fun y _ => hG0 y t]
  have h2 : timeLaw (raceLaw P T χ) =
      volume.withDensity (fun t => ENNReal.ofReal (∑ x, raceWeight f G x t)) := by
    ext B hB
    rw [timeLaw_apply _ hB, withDensity_apply _ hB]
    have e : (Set.univ : Set A) ×ˢ B = ⋃ x : A, {x} ×ˢ B := by
      ext ⟨x, t⟩; simp
    rw [e, measure_iUnion (fun x y hxy => ?_) fun x => (measurableSet_singleton x).prod hB,
      tsum_fintype]
    · simp only [h1 _ hB]
      rw [← lintegral_finsetSum _ fun x _ => (hw x).ennreal_ofReal]
      exact lintegral_congr fun t => (ENNReal.ofReal_sum_of_nonneg fun x _ => hw0 x t).symm
    · rw [Function.onFun, Set.disjoint_left]
      rintro ⟨a, t⟩ ⟨h5, -⟩ ⟨h6, -⟩
      exact hxy (h5.symm.trans h6)
  refine ⟨h2, fun κ hκ hκ0 hκw => ⟨hκ, hκ0, fun x B hB => ?_⟩⟩
  rw [h1 x hB, h2, setLIntegral_withDensity_eq_setLIntegral_mul _
    (Finset.measurable_sum _ fun x _ => hw x).ennreal_ofReal (hκ x).ennreal_ofReal hB]
  refine lintegral_congr fun t => ?_
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (Finset.sum_nonneg fun x _ => hw0 x t), hκw]

omit [MeasurableSpace A] in
/-- **Races and additive random utility** (Strzalecki, p. 133). For any utility `v` the choices of a
race maximise `v x + ε x` for some random shocks `ε`, whose distribution in general depends
on `v`. -/
theorem claim_9_7_static_aru {T : A → Ω → ℝ} (hT : ∀ x, Measurable (T x)) {χ : Ω → A}
    (hrace : IsRaceChoice T χ) (v : A → ℝ) :
    ∃ ε : A → Ω → ℝ, (∀ x, Measurable (ε x)) ∧ (∀ x ω, v x + ε x ω = -T x ω) ∧
      ∀ ω y, v y + ε y ω ≤ v (χ ω) + ε (χ ω) ω := by
  refine ⟨fun x ω => -T x ω - v x, fun x => (hT x).neg.sub_const _, fun x ω => by ring,
    fun ω y => ?_⟩
  have := hrace ω y
  linarith

/-- **Linear accumulators have no predictive content without parametric assumptions** (Strzalecki,
p. 133). Every joint distribution of a choice and a positive response time comes from a race in
which the evidence for `x` is the linear path `t ↦ K x t` with a random slope `K x > 0`, and the
agent stops when the first path reaches the boundary one. The slopes may be correlated. -/
theorem claim_9_7_linear_vacuous [Countable A] [MeasurableSingletonClass A] (ρ : Measure (A × ℝ))
    (hρ : ∀ᵐ q ∂ρ, 0 < q.2) :
    ∃ (K : A → A × ℝ → ℝ) (χ : A × ℝ → A), (∀ x, Measurable (K x)) ∧ Measurable χ ∧
      (∀ x q, 0 < K x q) ∧ IsRaceChoice (fun x q => 1 / K x q) χ ∧
      (∀ x q, K x q * (1 / K x q) = 1) ∧ raceLaw ρ (fun x q => 1 / K x q) χ = ρ := by
  classical
  set s : ℝ → ℝ := fun t => if 0 < t then t else 1 with hs
  have hspos : ∀ t, 0 < s t := fun t => by simp only [hs]; split_ifs <;> linarith
  have hsm : Measurable s := Measurable.ite measurableSet_Ioi measurable_id measurable_const
  set K : A → A × ℝ → ℝ := fun x q => if q.1 = x then 1 / s q.2 else 1 / (2 * s q.2) with hK
  have hKpos : ∀ x q, 0 < K x q := fun x q => by
    have := hspos q.2
    simp only [hK]; split_ifs <;> positivity
  refine ⟨K, Prod.fst, fun x => ?_, measurable_fst, hKpos, fun q y => ?_,
    fun x q => mul_one_div_cancel (hKpos x q).ne', ?_⟩
  · exact Measurable.ite (measurable_fst (measurableSet_singleton x))
      ((hsm.comp measurable_snd).const_div 1)
      (((hsm.comp measurable_snd).const_mul 2).const_div 1)
  · have := hspos q.2
    simp only [hK, ↓reduceIte, one_div_one_div]
    split_ifs
    · rw [one_div_one_div]
    · rw [one_div_one_div]; linarith
  · unfold raceLaw
    have h : (fun q : A × ℝ => (q.1, 1 / K q.1 q)) =ᵐ[ρ] id := by
      filter_upwards [hρ] with q hq
      simp only [hK, hs, hq, ↓reduceIte, one_div_one_div]
      rfl
    rw [Measure.map_congr h, Measure.map_id]

end Strzalecki.ResponseTimes
