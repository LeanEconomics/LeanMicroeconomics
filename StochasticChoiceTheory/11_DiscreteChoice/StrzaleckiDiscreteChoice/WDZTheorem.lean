/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import StrzaleckiDiscreteChoice.DensityConstruction

/-!
# The Williams-Daly-Zachary theorem

Strzalecki, *Stochastic Choice Theory*, Theorem 10.5 (p. 143): which demand systems are simple
IARU. The printed theorem is false in both directions (module `WDZCounterexamples`). Two corrected
versions are proved, both for `|X|` times continuously differentiable `ρ`:

* `theorem_10_5`: `ρ` is a simple IARU iff it satisfies translation invariance, **full** limit
  demand, symmetric partials, and gross substitutes and alternating signs with **weak**
  inequalities.
* `theorem_10_5_strict`: `ρ` is a simple IARU whose shocks have a **continuous and strictly
  positive density** iff it satisfies these conditions with strict inequalities.

Zero limit demand follows if there are at least two goods; with exactly two goods it is equivalent
to full limit demand (`theorem_10_5_two_goods`).
-/

namespace Strzalecki.DiscreteChoice

open Filter Topology MeasureTheory Strzalecki.RandomUtility Strzalecki.LogitMixtures

universe u

variable {X : Type u} [Fintype X] [DecidableEq X] {ρ : DemandSystem X} {Ω : Type*}
  [MeasurableSpace Ω] {P : Measure Ω} {ε : Ω → X → ℝ}

/-! ### Mixed differences of the shares are probabilities -/

omit [Fintype X] in
/-- The probability that `x₀` beats the goods outside `D` at the utilities `w`, on the event `T`. -/
def beatEvent (ε : Ω → X → ℝ) (x₀ : X) (D : Finset X) (T : Set Ω) (w : X → ℝ) : Set Ω :=
  {ω | ω ∈ T ∧ ∀ z, z ∉ D → w z + ε ω z ≤ w x₀ + ε ω x₀}

omit [Fintype X] [DecidableEq X] in
/-- The event is measurable. -/
theorem measurableSet_beatEvent [Finite X] (hε : Measurable ε) (x₀ : X) (D : Finset X) {T : Set Ω}
    (hT : MeasurableSet T) (w : X → ℝ) : MeasurableSet (beatEvent ε x₀ D T w) := by
  have h1 : ∀ z, Measurable fun ω => ε ω z := measurable_pi_iff.1 hε
  have e : beatEvent ε x₀ D T w =
      T ∩ ⋂ z, {ω | z ∉ D → w z + ε ω z ≤ w x₀ + ε ω x₀} := by
    ext ω
    simp [beatEvent]
  rw [e]
  classical
  refine hT.inter (MeasurableSet.iInter fun z => ?_)
  by_cases hz : z ∈ D
  · simp [hz]
  · simp only [hz, not_false_eq_true, true_implies]
    exact measurableSet_le ((h1 z).const_add _) ((h1 x₀).const_add _)

/-- The event that raising the utility of `y` from `a` to `b` takes the choice away from a good with
utility `s` and shock `ε(x₀)`. -/
def bandEvent (ε : Ω → X → ℝ) (x₀ y : X) (s a b : ℝ) : Set Ω :=
  {ω | a + ε ω y ≤ s + ε ω x₀ ∧ s + ε ω x₀ < b + ε ω y}

omit [Fintype X] [DecidableEq X] in
/-- The event is measurable. -/
theorem measurableSet_bandEvent (hε : Measurable ε) (x₀ y : X) (s a b : ℝ) :
    MeasurableSet (bandEvent ε x₀ y s a b) := by
  have h1 : ∀ z, Measurable fun ω => ε ω z := measurable_pi_iff.1 hε
  exact (measurableSet_le ((h1 y).const_add _) ((h1 x₀).const_add _)).inter
    (measurableSet_lt ((h1 x₀).const_add _) ((h1 y).const_add _))

omit [Fintype X] in
/-- **The mixed difference of the share of `x₀`** is the probability that `x₀` is best when every
`y ∈ l` has the utility `a y`, but is beaten by each `y ∈ l` alone with the utility `b y`. -/
theorem mixedDiff_beatEvent [Finite X] [IsFiniteMeasure P] (hε : Measurable ε) {x₀ : X}
    {a b v : X → ℝ} :
    ∀ (l : List X), l.Nodup → x₀ ∉ l → ∀ (D : Finset X), (∀ y ∈ l, y ∉ D) → ∀ T : Set Ω,
      MeasurableSet T → (∀ y ∈ l, a y ≤ b y) →
        mixedDiff a b l (fun w => P.real (beatEvent ε x₀ D T w)) v =
          P.real {ω | ω ∈ T ∧ (∀ y ∈ l, ω ∈ bandEvent ε x₀ y (v x₀) (a y) (b y)) ∧
            ∀ z, z ∉ D → z ∉ l → v z + ε ω z ≤ v x₀ + ε ω x₀}
  | [], _, _, D, _, T, _, _ => by simp [mixedDiff, beatEvent]
  | y :: l, hl, hx, D, hD, T, hT, hab => by
    obtain ⟨hy, hl⟩ := List.nodup_cons.1 hl
    have hx' := not_or.1 (mt List.mem_cons.2 hx)
    have hyD : y ∉ D := hD y List.mem_cons_self
    have hT' : MeasurableSet (T ∩ bandEvent ε x₀ y (v x₀) (a y) (b y)) :=
      hT.inter (measurableSet_bandEvent hε _ _ _ _ _)
    have ih := mixedDiff_beatEvent hε (v := v) l hl hx'.2 (insert y D) (fun z hz hm => by
        rcases Finset.mem_insert.1 hm with rfl | hm
        · exact hy hz
        · exact hD z (List.mem_cons_of_mem _ hz) hm) _ hT'
      fun z hz => hab z (List.mem_cons_of_mem _ hz)
    rw [mixedDiff, mixedDiff_congr l (fun _ _ => rfl) (fun _ _ => rfl)
      (ψ := fun w => P.real (beatEvent ε x₀ (insert y D)
        (T ∩ bandEvent ε x₀ y (v x₀) (a y) (b y)) w)) fun w hw => ?_, ih]
    · congr 1
      ext ω
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        refine ⟨h1, fun z hz => ?_, fun z hz hz' => ?_⟩
        · rcases List.mem_cons.1 hz with rfl | hz
          · exact h2
          · exact h3 z hz
        · have hz'' := not_or.1 (mt List.mem_cons.2 hz')
          exact h4 z (fun hm => (Finset.mem_insert.1 hm).elim hz''.1 hz) hz''.2
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨h1, h2 y List.mem_cons_self⟩, fun z hz => h2 z (List.mem_cons_of_mem _ hz),
          fun z hz hz' => ?_⟩
        have hz'' := not_or.1 (mt Finset.mem_insert.2 hz)
        exact h3 z hz''.2 fun hm => (List.mem_cons.1 hm).elim hz''.1 hz'
    · have hwx : w x₀ = v x₀ := hw x₀ hx'.2
      have hab' := hab y List.mem_cons_self
      have hsub : beatEvent ε x₀ D T (Function.update w y (b y)) ⊆
          beatEvent ε x₀ D T (Function.update w y (a y)) := by
        rintro ω ⟨h1, h2⟩
        refine ⟨h1, fun z hz => ?_⟩
        have h3 := h2 z hz
        rw [Function.update_of_ne hx'.1] at h3 ⊢
        by_cases hzy : z = y
        · subst hzy
          rw [Function.update_self] at h3 ⊢
          linarith
        · rwa [Function.update_of_ne hzy] at h3 ⊢
      change P.real _ - P.real _ = P.real _
      rw [← measureReal_sdiff hsub (measurableSet_beatEvent hε _ _ hT _)]
      congr 1
      ext ω
      simp only [Set.mem_sdiff, beatEvent, bandEvent, Set.mem_ofPred_eq, Set.mem_inter_iff,
        Function.update_of_ne hx'.1, hwx, Finset.mem_insert, not_or]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have h4 : ∀ z, z ≠ y → z ∉ D → w z + ε ω z ≤ v x₀ + ε ω x₀ := fun z hz hzD => by
          have h5 := h2 z hzD
          rwa [Function.update_of_ne hz] at h5
        have h5 := h2 y hyD
        rw [Function.update_self] at h5
        refine ⟨⟨h1, h5, ?_⟩, fun z hz => h4 z hz.1 hz.2⟩
        by_contra hlt
        refine h3 ⟨h1, fun z hz => ?_⟩
        by_cases hzy : z = y
        · subst hzy
          rw [Function.update_self]
          exact not_lt.1 hlt
        · rw [Function.update_of_ne hzy]
          exact h4 z hzy hz
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        refine ⟨⟨h1, fun z hz => ?_⟩, fun h5 => ?_⟩
        · by_cases hzy : z = y
          · subst hzy
            rwa [Function.update_self]
          · rw [Function.update_of_ne hzy]
            exact h4 z ⟨hzy, hz⟩
        · have h6 := h5.2 y hyD
          rw [Function.update_self] at h6
          exact absurd h6 (not_le.2 h3)

/-- The mixed differences of the shares of a simple IARU. -/
theorem SimpleIARURep.mixedDiff_eq (h : SimpleIARURep P ε ρ) {x₀ : X} {l : List X}
    (hl : (x₀ :: l).Nodup) {a b : X → ℝ} (hab : ∀ y ∈ l, a y ≤ b y) (v : X → ℝ) :
    mixedDiff a b l (fun w => ρ.P w x₀) v =
      P.real {ω | (∀ y ∈ l, ω ∈ bandEvent ε x₀ y (v x₀) (a y) (b y)) ∧
        ∀ z, z ∉ l → v z + ε ω z ≤ v x₀ + ε ω x₀} := by
  have := h.isProb
  obtain ⟨hx, hl⟩ := List.nodup_cons.1 hl
  have e : (fun w => ρ.P w x₀) = fun w => P.real (beatEvent ε x₀ ∅ Set.univ w) :=
    funext fun w => by
      rw [h.prob_eq]
      congr 1
      ext ω
      simp [argmaxEvent, beatEvent]
  rw [e, mixedDiff_beatEvent h.measurable l hl hx ∅ (by simp) Set.univ MeasurableSet.univ hab]
  congr 1
  ext ω
  simp

/-! ### Necessity of the conditions -/

omit [DecidableEq X] in
/-- The number of goods in a list without repetition. -/
theorem contDiff_share_list (h : ContDiff ℝ (((Fintype.card X : ℕ) : ℕ∞) : WithTop ℕ∞) ρ.P)
    {x₀ : X} {l : List X} (hl : (x₀ :: l).Nodup) :
    ContDiff ℝ (((l.length : ℕ) : ℕ∞) : WithTop ℕ∞) fun v => ρ.P v x₀ := by
  refine (contDiff_share h x₀).of_le ?_
  have h1 := hl.length_le_card
  rw [List.length_cons] at h1
  exact_mod_cast (Nat.le_succ _).trans h1

/-- **The weak forms of (iv) and (v) are necessary** for simple IARU. -/
theorem SimpleIARURep.weak_signs (h : SimpleIARURep P ε ρ)
    (hC : ContDiff ℝ (((Fintype.card X : ℕ) : ℕ∞) : WithTop ℕ∞) ρ.P) :
    WeakGrossSubstitutes ρ ∧ WeakAlternatingSigns ρ := by
  refine weak_signs_iff.2 fun v x₀ l hl _ => ?_
  refine mixedPartial_ge_of_mixedDiff (R := ‖v‖ + 1) l (List.nodup_cons.1 hl).2 _ 0
    (contDiff_share_list hC hl) (fun w _ a b hab => ?_) v
    fun z => lt_of_le_of_lt (norm_le_pi_norm v z) (lt_add_one _)
  rw [zero_mul, h.mixedDiff_eq hl fun y hy => (hab y hy).2.1]
  exact measureReal_nonneg

/-- The shocks have a **continuous and everywhere positive joint density**. -/
def HasContinuousPositiveDensity (P : Measure Ω) (ε : Ω → X → ℝ) : Prop :=
  ∃ f : (X → ℝ) → ℝ, Continuous f ∧ (∀ e, 0 < f e) ∧
    P.map ε = volume.withDensity fun e => ENNReal.ofReal (f e)

omit [DecidableEq X] in
/-- A continuous positive density is a positive density. -/
theorem HasContinuousPositiveDensity.hasPositiveDensity (h : HasContinuousPositiveDensity P ε) :
    HasPositiveDensity P ε := by
  obtain ⟨f, hf, hpos, he⟩ := h
  exact ⟨_, ENNReal.measurable_ofReal.comp hf.measurable,
    fun e => ENNReal.ofReal_pos.2 (hpos e), he⟩

/-- The linear map that replaces `e y` by `e x₀ - e y` for `y ∈ l`. -/
def shearMap (x₀ : X) (l : List X) : (X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun e z := if z ∈ l then e x₀ - e z else e z
  map_add' e e' := funext fun z => by
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c e := funext fun z => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- The map is its own inverse and therefore preserves volume. -/
theorem measurePreserving_shearMap {x₀ : X} {l : List X} (hx : x₀ ∉ l) :
    MeasurePreserving (shearMap x₀ l) volume volume := by
  have h1 : shearMap x₀ l ∘ₗ shearMap x₀ l = LinearMap.id :=
    LinearMap.ext fun e => funext fun z => by
      by_cases hz : z ∈ l <;> simp [shearMap, hz, hx]
  have h2 : LinearMap.det (shearMap x₀ l) * LinearMap.det (shearMap x₀ l) = 1 := by
    rw [← LinearMap.det_comp, h1, LinearMap.det_id]
  have h3 : LinearMap.det (shearMap x₀ l) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at h2
    exact zero_ne_one h2
  refine ⟨(shearMap x₀ l).continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi h3]
  have h4 : |(LinearMap.det (shearMap x₀ l))⁻¹| = 1 := by
    rcases mul_self_eq_one_iff.1 h2 with h5 | h5 <;> rw [h5] <;> norm_num
  rw [h4, ENNReal.ofReal_one, one_smul]

/-- The box of the transformed shocks used for the lower bound. -/
def shearBox (x₀ : X) (l : List X) (a b : X → ℝ) (s R : ℝ) (z : X) : Set ℝ :=
  if z ∈ l then Set.Ico (a z - s) (b z - s)
    else if z = x₀ then Set.Icc 0 1 else Set.Icc (-(2 * R) - 1) (-(2 * R))

/-- The volume of the box is the product of the side lengths `b y - a y`. -/
theorem volume_shearBox {x₀ : X} {l : List X} (hl : l.Nodup) {a b : X → ℝ}
    (hab : ∀ y ∈ l, a y ≤ b y) (s R : ℝ) :
    volume (Set.univ.pi (shearBox x₀ l a b s R)) = ENNReal.ofReal (boxVolume a b l) := by
  rw [volume_pi_pi]
  have h1 : ∀ z, volume (shearBox x₀ l a b s R z) =
      if z ∈ l.toFinset then ENNReal.ofReal (b z - a z) else 1 := fun z => by
    unfold shearBox
    by_cases hz : z ∈ l
    · simp [hz]
    · by_cases hzx : z = x₀
      · subst hzx
        simp [hz]
      · simp [hz, hzx]
  rw [Finset.prod_congr rfl fun z _ => h1 z, Finset.prod_ite_mem, Finset.univ_inter,
    ← ENNReal.ofReal_prod_of_nonneg fun y hy => sub_nonneg.2 (hab y (List.mem_toFinset.1 hy)),
    boxVolume, List.prod_toFinset _ hl]

/-- **The strict forms of (iv) and (v) are necessary** if the shocks have a continuous positive
density. -/
theorem SimpleIARURep.strict_signs (h : SimpleIARURep P ε ρ) (hf : HasContinuousPositiveDensity P ε)
    (hC : ContDiff ℝ (((Fintype.card X : ℕ) : ℕ∞) : WithTop ℕ∞) ρ.P) :
    GrossSubstitutes ρ ∧ AlternatingSigns ρ := by
  have := h.isProb
  obtain ⟨f, hfc, hpos, hmap⟩ := hf
  refine signs_iff.2 fun v x₀ l hl _ => ?_
  obtain ⟨hx, hl'⟩ := List.nodup_cons.1 hl
  let R : ℝ := ‖v‖ + 1
  have hR : 0 < R := by positivity
  obtain ⟨e₀, -, he₀⟩ := (isCompact_closedBall (0 : X → ℝ) (2 * R + 1)).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self (by positivity)⟩ hfc.continuousOn
  refine lt_of_lt_of_le (hpos e₀) (mixedPartial_ge_of_mixedDiff (R := R) l hl' _ (f e₀)
    (contDiff_share_list hC hl) (fun w hw a b hab => ?_) v
    fun z => lt_of_le_of_lt (norm_le_pi_norm v z) (lt_add_one _))
  have hab' : ∀ y ∈ l, a y ≤ b y := fun y hy => (hab y hy).2.1
  rw [h.mixedDiff_eq hl hab']
  let S : Set (X → ℝ) := shearMap x₀ l ⁻¹' Set.univ.pi (shearBox x₀ l a b (w x₀) R)
  have hbox : MeasurableSet (Set.univ.pi (shearBox x₀ l a b (w x₀) R)) :=
    MeasurableSet.univ_pi fun z => by
      unfold shearBox
      split_ifs
      · exact measurableSet_Ico
      · exact measurableSet_Icc
      · exact measurableSet_Icc
  have hSm : MeasurableSet S := (measurePreserving_shearMap hx).measurable hbox
  have hSv : volume S = ENNReal.ofReal (boxVolume a b l) := by
    rw [(measurePreserving_shearMap hx).measure_preimage hbox.nullMeasurableSet,
      volume_shearBox hl' hab']
  have hSx : ∀ e ∈ S, 0 ≤ e x₀ ∧ e x₀ ≤ 1 := fun e he => by
    have h1 := he x₀ (Set.mem_univ _)
    simpa [shearMap, shearBox, hx] using h1
  have hSl : ∀ e ∈ S, ∀ y ∈ l, a y - w x₀ ≤ e x₀ - e y ∧ e x₀ - e y < b y - w x₀ :=
    fun e he y hy => by
      have h1 := he y (Set.mem_univ _)
      simpa only [shearMap, LinearMap.coe_mk, AddHom.coe_mk, shearBox, hy, ↓reduceIte,
        Set.mem_Ico] using h1
  have hSo : ∀ e ∈ S, ∀ z, z ∉ l → z ≠ x₀ → -(2 * R) - 1 ≤ e z ∧ e z ≤ -(2 * R) :=
    fun e he z hz hzx => by
      have h1 := he z (Set.mem_univ _)
      simpa only [shearMap, LinearMap.coe_mk, AddHom.coe_mk, shearBox, hz, hzx, ↓reduceIte,
        Set.mem_Icc] using h1
  have hball : S ⊆ Metric.closedBall 0 (2 * R + 1) := fun e he => by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
    intro z
    rw [Real.norm_eq_abs, abs_le]
    have h1 := hSx e he
    by_cases hz : z ∈ l
    · have h2 := hSl e he z hz
      have h3 := hab z hz
      have h4 := abs_le.1 (hw x₀)
      constructor <;> linarith
    · by_cases hzx : z = x₀
      · rw [hzx]
        constructor <;> linarith
      · have h2 := hSo e he z hz hzx
        constructor <;> linarith
  have hsub : ε ⁻¹' S ⊆ {ω | (∀ y ∈ l, ω ∈ bandEvent ε x₀ y (w x₀) (a y) (b y)) ∧
      ∀ z, z ∉ l → w z + ε ω z ≤ w x₀ + ε ω x₀} := fun ω hω => by
    refine ⟨fun y hy => ?_, fun z hz => ?_⟩
    · have h2 := hSl _ hω y hy
      constructor <;> linarith
    · by_cases hzx : z = x₀
      · rw [hzx]
      · have h2 := hSo _ hω z hz hzx
        have h3 := hSx _ hω
        have h4 := abs_le.1 (hw x₀)
        have h5 := abs_le.1 (hw z)
        linarith
  have h1 : f e₀ * boxVolume a b l ≤ P.real (ε ⁻¹' S) := by
    have h2 : ENNReal.ofReal (f e₀) * volume S ≤ P (ε ⁻¹' S) := by
      rw [← Measure.map_apply h.measurable hSm, hmap, withDensity_apply _ hSm,
        ← setLIntegral_const]
      exact setLIntegral_mono (ENNReal.measurable_ofReal.comp hfc.measurable) fun e he =>
        ENNReal.ofReal_le_ofReal (he₀ (hball he))
    rw [hSv, ← ENNReal.ofReal_mul (hpos e₀).le] at h2
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h2
  exact h1.trans (measureReal_mono hsub)

/-- **Symmetric partials are necessary** for simple IARU, if `ρ` is differentiable. -/
theorem SimpleIARURep.symmetricPartials (h : SimpleIARURep P ε ρ) (hd : Differentiable ℝ ρ.P) :
    SymmetricPartials ρ := by
  have : Nonempty X := ρ.nonempty 0
  exact (claim_10_5_footnote_8 h).2.symmetricPartials hd

/-! ### Theorem 10.5, corrected -/

omit [DecidableEq X] in
/-- An `|X|` times continuously differentiable demand system is differentiable. -/
theorem differentiable_of_card
    (h : ContDiff ℝ (((Fintype.card X : ℕ) : ℕ∞) : WithTop ℕ∞) ρ.P) : Differentiable ℝ ρ.P := by
  have : Nonempty X := ρ.nonempty 0
  exact h.differentiable (by exact_mod_cast Fintype.card_ne_zero)

/-- **Theorem 10.5, Williams-Daly-Zachary, corrected** (Strzalecki, p. 143). Let `ρ` be `|X|` times
continuously differentiable. Then `ρ` is a simple IARU iff it satisfies translation invariance,
full limit demand, symmetric partials, and gross substitutes and alternating signs of the partials
with weak inequalities. -/
theorem theorem_10_5 (hC : ContDiff ℝ (((Fintype.card X : ℕ) : ℕ∞) : WithTop ℕ∞) ρ.P) :
    HasSimpleIARU ρ ↔ TranslationInvariance ρ ∧ FullLimitDemand ρ ∧ SymmetricPartials ρ ∧
      WeakGrossSubstitutes ρ ∧ WeakAlternatingSigns ρ := by
  constructor
  · rintro ⟨Ω, _, P, ε, h⟩
    exact ⟨h.translationInvariance, h.fullLimitDemand,
      h.symmetricPartials (differentiable_of_card hC), h.weak_signs hC⟩
  · rintro ⟨-, hF, hs, hg, ha⟩
    obtain ⟨x₀⟩ := ρ.nonempty 0
    exact ⟨X → ℝ, inferInstance, _, _, simpleIARURep_of_conditions hC hF hs hg ha x₀⟩

/-- **Theorem 10.5, corrected, for shocks with a density** (Strzalecki, p. 143). In Chapter 1 the
book calls a distribution smooth if it has a density. For an `|X|` times continuously differentiable
`ρ` this gives the same class: the conditions of `theorem_10_5` hold iff `ρ` is a simple IARU whose
shocks have a density, which can be chosen continuous. -/
theorem theorem_10_5_density (hC : ContDiff ℝ (((Fintype.card X : ℕ) : ℕ∞) : WithTop ℕ∞) ρ.P) :
    (∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (ε : Ω → X → ℝ),
      SimpleIARURep P ε ρ ∧ ∃ f : (X → ℝ) → ℝ, Continuous f ∧
        P.map ε = volume.withDensity fun e => ENNReal.ofReal (f e)) ↔
    TranslationInvariance ρ ∧ FullLimitDemand ρ ∧ SymmetricPartials ρ ∧
      WeakGrossSubstitutes ρ ∧ WeakAlternatingSigns ρ := by
  constructor
  · rintro ⟨Ω, m, P, ε, h, -⟩
    exact (theorem_10_5 hC).1 ⟨Ω, m, P, ε, h⟩
  · rintro ⟨-, hF, hs, hg, ha⟩
    obtain ⟨x₀⟩ := ρ.nonempty 0
    exact ⟨X → ℝ, inferInstance, _, _, simpleIARURep_of_conditions hC hF hs hg ha x₀,
      shockDensity ρ x₀, continuous_shockDensity hC x₀, Measure.map_id⟩

/-- **Theorem 10.5 with strict inequalities, corrected** (Strzalecki, p. 143). Let `ρ` be `|X|`
times continuously differentiable. Then `ρ` is a simple IARU whose shocks have a continuous and
strictly positive density iff it satisfies translation invariance, full limit demand, symmetric
partials, gross substitutes and alternating signs of the partials. -/
theorem theorem_10_5_strict (hC : ContDiff ℝ (((Fintype.card X : ℕ) : ℕ∞) : WithTop ℕ∞) ρ.P) :
    (∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (ε : Ω → X → ℝ),
      SimpleIARURep P ε ρ ∧ HasContinuousPositiveDensity P ε) ↔
    TranslationInvariance ρ ∧ FullLimitDemand ρ ∧ SymmetricPartials ρ ∧
      GrossSubstitutes ρ ∧ AlternatingSigns ρ := by
  constructor
  · rintro ⟨Ω, _, P, ε, h, hf⟩
    exact ⟨h.translationInvariance, h.fullLimitDemand,
      h.symmetricPartials (differentiable_of_card hC), h.strict_signs hf hC⟩
  · rintro ⟨-, hF, hs, hg, ha⟩
    obtain ⟨x₀⟩ := ρ.nonempty 0
    refine ⟨X → ℝ, inferInstance, _, _,
      simpleIARURep_of_conditions hC hF hs hg.weak ha.weak x₀, shockDensity ρ x₀,
      continuous_shockDensity hC x₀, fun e => ?_, ?_⟩
    · exact mul_pos (ProbabilityTheory.gaussianPDFReal_pos _ _ _ one_ne_zero)
        (topPartial_pos hg ha x₀ _)
    · exact Measure.map_id

/-- **The printed conditions with full limit demand added** (Strzalecki, p. 143): conditions (i)-(v)
together with full limit demand are sufficient for simple IARU, and with at least two goods they
are necessary if the shocks have a continuous positive density. -/
theorem theorem_10_5_printed_conditions [Nontrivial X]
    (hC : ContDiff ℝ (((Fintype.card X : ℕ) : ℕ∞) : WithTop ℕ∞) ρ.P) :
    (∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (ε : Ω → X → ℝ),
      SimpleIARURep P ε ρ ∧ HasContinuousPositiveDensity P ε) ↔
    (TranslationInvariance ρ ∧ ZeroLimitDemand ρ ∧ SymmetricPartials ρ ∧
      GrossSubstitutes ρ ∧ AlternatingSigns ρ) ∧ FullLimitDemand ρ := by
  rw [theorem_10_5_strict hC]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨h1, h2.zeroLimitDemand h1 h4.weak (differentiable_of_card hC), h3, h4, h5⟩, h2⟩
  · rintro ⟨⟨h1, -, h3, h4, h5⟩, h2⟩
    exact ⟨h1, h2, h3, h4, h5⟩

/-- With two goods, zero limit demand and translation invariance give full limit demand. -/
theorem ZeroLimitDemand.fullLimitDemand (h : ZeroLimitDemand ρ) (hT : TranslationInvariance ρ)
    (h2 : Fintype.card X = 2) : FullLimitDemand ρ := by
  intro v x
  obtain ⟨y, hy, hu⟩ : ∃ y, y ≠ x ∧ ∀ z, z = x ∨ z = y := by
    obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 (Finset.card_univ.trans h2)
    have h3 : ∀ z : X, z = a ∨ z = b := fun z => by
      have h4 := Finset.mem_univ z
      rw [he] at h4
      simpa using h4
    rcases h3 x with rfl | rfl
    · exact ⟨b, hab.symm, h3⟩
    · exact ⟨a, hab, fun z => (h3 z).symm⟩
  have hsum : ∀ w, ρ.P w x = 1 - ρ.P w y := fun w => by
    have h3 := ρ.sum_eq_one w
    have h4 : (Finset.univ : Finset X) = {x, y} := by
      ext z
      simpa using hu z
    rw [h4, Finset.sum_pair hy.symm] at h3
    linarith
  have h3 := (h v y).comp
    (tendsto_atBot_add_const_right atTop (v x + v y) tendsto_neg_atTop_atBot)
  have h4 : Tendsto (fun t => 1 - ρ.P (Function.update v y (-t + (v x + v y))) y) atTop (𝓝 1) := by
    simpa using h3.const_sub 1
  refine h4.congr fun t => ?_
  rw [hsum]
  have h5 := hT (Function.update v x t) (v x - t)
  rw [← h5]
  refine congrArg (fun w => 1 - ρ.P w y) (funext fun z => ?_)
  rcases hu z with rfl | rfl
  · rw [Function.update_of_ne hy.symm, Function.update_self]
    ring
  · rw [Function.update_self, Function.update_of_ne hy]
    ring

/-- **With exactly two goods the printed conditions (i)-(v) are sufficient** (Strzalecki,
p. 143). -/
theorem theorem_10_5_two_goods (hC : ContDiff ℝ (((Fintype.card X : ℕ) : ℕ∞) : WithTop ℕ∞) ρ.P)
    (h2 : Fintype.card X = 2) (h : TranslationInvariance ρ ∧ ZeroLimitDemand ρ ∧
      SymmetricPartials ρ ∧ GrossSubstitutes ρ ∧ AlternatingSigns ρ) : HasSimpleIARU ρ :=
  (theorem_10_5 hC).2 ⟨h.1, h.2.1.fullLimitDemand h.1 h2, h.2.2.1, h.2.2.2.1.weak, h.2.2.2.2.weak⟩

end Strzalecki.DiscreteChoice
