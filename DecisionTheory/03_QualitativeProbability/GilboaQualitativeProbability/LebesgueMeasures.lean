/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaQualitativeProbability.NonAtomicity
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Length on all subsets: σ-additive is impossible, finitely additive is possible

Gilboa, Section 11.4.1, pp. 151-152 and footnote 83.

* `claim_11_4_vitali`, `claim_11_4_vitali_unit_interval`: no σ-additive measure on all subsets of
  the line, or of `[0, 1]`, gives every interval its length and is invariant under shifts.
* `claim_11_4_lebesgue`: Lebesgue measure does so on a σ-algebra.
* `claim_11_4_finitely_additive_extension`: every probability measure on a σ-algebra extends to a
  finitely additive probability on all subsets; in particular Lebesgue measure on `[0, 1]`
  (`claim_11_4_lebesgue_extension`). The proof extends the integral to all bounded functions as a
  positive linear functional (M. Riesz).
* The extension of Lebesgue measure on `[0, 1]` is non-atomic, a second example for Savage's theorem
  besides the density of sets of natural numbers.
-/

namespace Gilboa.QualitativeProbability

open MeasureTheory Filter Topology
open scoped ENNReal unitInterval

/-! ### Vitali's argument -/

/-- The core of Vitali's argument: no σ-additive set function on the subsets of `[0, 1]` gives
`[0, 1]` and `[1/3, 2/3]` their lengths and is invariant under shifts inside `[0, 1]`. -/
theorem vitali_core {μ : Set ℝ → ℝ≥0∞}
    (hσ : ∀ A : ℕ → Set ℝ, (∀ n, A n ⊆ Set.Icc 0 1) → Pairwise (Function.onFun Disjoint A) →
      μ (⋃ n, A n) = ∑' n, μ (A n))
    (h1 : μ (Set.Icc 0 1) = 1) (h2 : μ (Set.Icc (1 / 3) (2 / 3)) = ENNReal.ofReal (1 / 3))
    (hs : ∀ (A : Set ℝ) (x : ℝ), A ⊆ Set.Icc 0 1 → (fun a => a + x) '' A ⊆ Set.Icc 0 1 →
      μ ((fun a => a + x) '' A) = μ A) : False := by
  classical
  have mono : ∀ A B : Set ℝ, A ⊆ B → B ⊆ Set.Icc 0 1 → μ A ≤ μ B := by
    intro A B hAB hB
    let C : ℕ → Set ℝ := fun n => if n = 0 then A else if n = 1 then B \ A else ∅
    have hU : ⋃ n, C n = B := by
      ext x
      simp only [Set.mem_iUnion, C]
      constructor
      · rintro ⟨n, hn⟩
        split_ifs at hn
        · exact hAB hn
        · exact hn.1
        · exact hn.elim
      · intro hx
        by_cases hxA : x ∈ A
        · exact ⟨0, by simpa using hxA⟩
        · exact ⟨1, by simp [hx, hxA]⟩
    have h := hσ C (fun n => (hU ▸ Set.subset_iUnion C n).trans hB) (by
      intro i j hij
      refine Set.disjoint_left.2 fun x hx hy => ?_
      simp only [C] at hx hy
      split_ifs at hx hy <;> simp_all)
    rw [hU] at h
    rw [h]
    exact ENNReal.le_tsum (f := fun n => μ (C n)) 0
  -- choose one point of the middle third in each class of numbers with rational differences
  let J : Set ℝ := Set.Icc (1 / 3) (2 / 3)
  have hrep : ∀ x : ℝ, ∃ v : ℝ, x ∈ J → v ∈ J ∧ ∃ q : ℚ, x - v = q := fun x =>
    ⟨x, fun hx => ⟨hx, 0, by simp⟩⟩
  let c : Set ℝ → ℝ := fun K => if h : K.Nonempty then h.choose else 0
  let cls : ℝ → Set ℝ := fun x => {v | v ∈ J ∧ ∃ q : ℚ, x - v = q}
  let ρ : ℝ → ℝ := fun x => c (cls x)
  have hρ : ∀ x ∈ J, ρ x ∈ cls x := by
    intro x hx
    have hne : (cls x).Nonempty := ⟨x, hx, 0, by simp⟩
    simp only [ρ, c, hne, ↓reduceDIte]
    exact hne.choose_spec
  have hcls : ∀ x y : ℝ, (∃ q : ℚ, x - y = q) → cls x = cls y := by
    rintro x y ⟨q, hq⟩
    ext v
    constructor
    · rintro ⟨hv, p, hp⟩
      exact ⟨hv, p - q, by push_cast; linarith⟩
    · rintro ⟨hv, p, hp⟩
      exact ⟨hv, p + q, by push_cast; linarith⟩
  let V : Set ℝ := ρ '' J
  have hVJ : V ⊆ J := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hρ x hx).1
  have hV : ∀ v ∈ V, ∀ w ∈ V, (∃ q : ℚ, v - w = q) → v = w := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ⟨q, hq⟩
    obtain ⟨-, a, ha⟩ := hρ x hx
    obtain ⟨-, b, hb⟩ := hρ y hy
    have : cls x = cls y := hcls x y ⟨a + q - b, by push_cast; linarith⟩
    simp only [ρ, this]
  -- the rational shifts of size at most one third
  have hQ : {q : ℚ | |q| ≤ 1 / 3}.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (1 : ℚ) / (n + 3)) ?_ ?_
    · intro m n hmn
      have h3 : ((m : ℚ) + 3) = n + 3 := by
        have hm : ((m : ℚ) + 3) ≠ 0 := by positivity
        have hn : ((n : ℚ) + 3) ≠ 0 := by positivity
        field_simp at hmn
        linarith
      have h4 : (m : ℚ) = n := by linarith
      exact_mod_cast h4
    · intro n
      simp only [Set.mem_ofPred_eq]
      rw [abs_of_nonneg (by positivity)]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [n.cast_nonneg (α := ℚ)])
  have := hQ.to_subtype
  obtain ⟨_⟩ := nonempty_denumerable {q : ℚ | |q| ≤ 1 / 3}
  let e := (Denumerable.eqv {q : ℚ | |q| ≤ 1 / 3}).symm
  let A : ℕ → Set ℝ := fun n => (fun a => a + ((e n : ℚ) : ℝ)) '' V
  have he : ∀ n, -(1 / 3) ≤ ((e n : ℚ) : ℝ) ∧ ((e n : ℚ) : ℝ) ≤ 1 / 3 := by
    intro n
    have h3 : |(e n : ℚ)| ≤ 1 / 3 := (e n).2
    rw [abs_le] at h3
    constructor
    · have := h3.1
      have h4 : ((-(1 / 3) : ℚ) : ℝ) ≤ ((e n : ℚ) : ℝ) := by exact_mod_cast this
      push_cast at h4
      exact h4
    · have := h3.2
      have h4 : ((e n : ℚ) : ℝ) ≤ ((1 / 3 : ℚ) : ℝ) := by exact_mod_cast this
      push_cast at h4
      exact h4
  have hV1 : V ⊆ Set.Icc 0 1 := fun v hv =>
    ⟨by linarith [(hVJ hv).1], by linarith [(hVJ hv).2]⟩
  have hA1 : ∀ n, A n ⊆ Set.Icc 0 1 := by
    rintro n _ ⟨v, hv, rfl⟩
    have h3 := hVJ hv
    have h4 := he n
    exact ⟨by linarith [h3.1, h4.1], by linarith [h3.2, h4.2]⟩
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro m n hmn
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, hvw⟩
    simp only at hvw
    have hvw' : v = w := hV v hv w hw ⟨e n - e m, by push_cast; linarith⟩
    subst hvw'
    have h3 : ((e n : ℚ) : ℝ) = ((e m : ℚ) : ℝ) := by linarith
    have h4 : (e n : ℚ) = (e m : ℚ) := by exact_mod_cast h3
    exact hmn (e.injective (Subtype.ext h4)).symm
  have hcover : J ⊆ ⋃ n, A n := by
    intro x hx
    obtain ⟨h3, q, hq⟩ := hρ x hx
    have hq' : |q| ≤ 1 / 3 := by
      have : |(q : ℝ)| ≤ 1 / 3 := by
        rw [← hq, abs_le]
        constructor <;> linarith [hx.1, hx.2, h3.1, h3.2]
      have h4 : ((|q| : ℚ) : ℝ) ≤ ((1 / 3 : ℚ) : ℝ) := by
        push_cast
        exact this
      exact_mod_cast h4
    refine Set.mem_iUnion.2 ⟨e.symm ⟨q, hq'⟩, ρ x, ⟨x, hx, rfl⟩, ?_⟩
    simp only [Equiv.apply_symm_apply]
    linarith
  have hsum := hσ A hA1 hd
  have hshift : ∀ n, μ (A n) = μ V := fun n => hs V _ hV1 (hA1 n)
  simp only [hshift] at hsum
  have hU1 : ⋃ n, A n ⊆ Set.Icc 0 1 := Set.iUnion_subset hA1
  by_cases h0 : μ V = 0
  · rw [h0, tsum_zero] at hsum
    have := mono _ _ hcover hU1
    rw [hsum, h2, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
    norm_num at this
  · rw [ENNReal.tsum_const_eq_top_of_ne_zero h0] at hsum
    have := mono _ _ hU1 subset_rfl
    rw [hsum, h1] at this
    exact absurd this (by simp)

/-- **Lebesgue's observation for the line** (Gilboa, pp. 151-152, footnote 83): no σ-additive
measure on all subsets of the real line has `μ [a, b] = b - a` for `a ≤ b` and `μ (A + x) = μ A`. -/
theorem claim_11_4_vitali :
    ¬ ∃ μ : Set ℝ → ℝ≥0∞,
      (∀ A : ℕ → Set ℝ, Pairwise (Function.onFun Disjoint A) → μ (⋃ n, A n) = ∑' n, μ (A n)) ∧
        (∀ a b : ℝ, a ≤ b → μ (Set.Icc a b) = ENNReal.ofReal (b - a)) ∧
          ∀ (A : Set ℝ) (x : ℝ), μ ((fun a => a + x) '' A) = μ A := by
  rintro ⟨μ, h1, h2, h3⟩
  refine vitali_core (fun A _ hd => h1 A hd) ?_ ?_ fun A x _ _ => h3 A x
  · rw [h2 0 1 zero_le_one, sub_zero, ENNReal.ofReal_one]
  · rw [h2 _ _ (by norm_num)]
    norm_num

/-- **The same for `[0, 1]`** (Gilboa, p. 152): no σ-additive measure on all subsets of `[0, 1]`
gives every interval its length and is invariant under the shifts that stay in `[0, 1]`. -/
theorem claim_11_4_vitali_unit_interval :
    ¬ ∃ μ : Set ℝ → ℝ≥0∞,
      (∀ A : ℕ → Set ℝ, (∀ n, A n ⊆ Set.Icc 0 1) → Pairwise (Function.onFun Disjoint A) →
        μ (⋃ n, A n) = ∑' n, μ (A n)) ∧
        (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → μ (Set.Icc a b) = ENNReal.ofReal (b - a)) ∧
          ∀ (A : Set ℝ) (x : ℝ), A ⊆ Set.Icc 0 1 → (fun a => a + x) '' A ⊆ Set.Icc 0 1 →
            μ ((fun a => a + x) '' A) = μ A := by
  rintro ⟨μ, h1, h2, h3⟩
  refine vitali_core h1 ?_ ?_ h3
  · rw [h2 0 1 le_rfl zero_le_one le_rfl, sub_zero, ENNReal.ofReal_one]
  · rw [h2 _ _ (by norm_num) (by norm_num) (by norm_num)]
    norm_num

/-- **Lebesgue's solution** (Gilboa, p. 152): the Lebesgue measurable sets (`NullMeasurableSet`)
form a σ-algebra that contains the intervals. On it there is a σ-additive measure that gives
intervals their length and is invariant under shifts. -/
theorem claim_11_4_lebesgue :
    IsSigmaAlgebra {A : Set ℝ | NullMeasurableSet A} ∧
      (∀ a b : ℝ, NullMeasurableSet (Set.Icc a b)) ∧
      (∀ A : ℕ → Set ℝ, (∀ n, NullMeasurableSet (A n)) →
        Pairwise (Function.onFun Disjoint A) →
        volume (⋃ n, A n) = ∑' n, volume (A n)) ∧
        (∀ a b : ℝ, volume (Set.Icc a b) = ENNReal.ofReal (b - a)) ∧
          ∀ (A : Set ℝ) (x : ℝ), volume ((fun a => a + x) '' A) = volume A :=
  ⟨⟨⟨MeasurableSet.empty.nullMeasurableSet, fun _ h => h.compl, fun _ _ h k => h.union k⟩,
      fun _ h => NullMeasurableSet.iUnion h⟩, fun _ _ => measurableSet_Icc.nullMeasurableSet,
    fun _ hA hd => measure_iUnion₀ (fun _ _ hij => (hd hij).aedisjoint) hA,
    fun _ _ => Real.volume_Icc,
    fun A x => by simp⟩

/-! ### Extension to all subsets -/

variable {S : Type*}

/-- The bounded real functions on `S`. -/
def boundedFns (S : Type*) : Submodule ℝ (S → ℝ) where
  carrier := {f | ∃ C : ℝ, ∀ s, |f s| ≤ C}
  add_mem' := by
    rintro f g ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨C + D, fun s => (abs_add_le _ _).trans (add_le_add (hC s) (hD s))⟩
  zero_mem' := ⟨0, fun s => by simp⟩
  smul_mem' := by
    rintro c f ⟨C, hC⟩
    refine ⟨|c| * C, fun s => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hC s) (abs_nonneg c)

/-- The measurable functions among the bounded ones. -/
def boundedMeasurable (S : Type*) [MeasurableSpace S] : Submodule ℝ (boundedFns S) where
  carrier := {f | Measurable (f : S → ℝ)}
  add_mem' := fun {_ _} hf hg => Measurable.add hf hg
  zero_mem' := measurable_const
  smul_mem' := fun c {_} hf => Measurable.const_smul hf c

theorem integrable_of_bounded [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (f : boundedMeasurable S) : Integrable (fun s => (f : boundedFns S).1 s) P := by
  obtain ⟨C, hC⟩ := (f : boundedFns S).2
  exact Integrable.of_bound (Measurable.aestronglyMeasurable f.2) C
    (Eventually.of_forall fun s => by simpa using hC s)

/-- The integral as a linear functional on the bounded measurable functions. -/
noncomputable def integralFunctional [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P] :
    boundedFns S →ₗ.[ℝ] ℝ where
  domain := boundedMeasurable S
  toFun :=
    { toFun := fun f => ∫ s, (f : boundedFns S).1 s ∂P
      map_add' := fun f g => integral_add (integrable_of_bounded P f) (integrable_of_bounded P g)
      map_smul' := fun c _ => integral_const_mul c _ }

/-- The cone of nonnegative bounded functions. -/
def nonnegCone (S : Type*) : PointedCone ℝ (boundedFns S) where
  carrier := {f | ∀ s, 0 ≤ f.1 s}
  add_mem' := fun {_ _} hf hg s => add_nonneg (hf s) (hg s)
  zero_mem' := fun _ => le_rfl
  smul_mem' := fun c {_} hf s => mul_nonneg c.2 (hf s)

open Classical in
/-- The indicator of a set as a bounded function. -/
noncomputable def indicatorFn (A : Set S) : boundedFns S :=
  ⟨fun s => if s ∈ A then 1 else 0, 1, fun s => by
    by_cases h : s ∈ A <;> simp [h]⟩

/-- **Finitely additive extension** (Gilboa, p. 152): every probability measure on a σ-algebra
extends to a finitely additive probability on all subsets. -/
theorem claim_11_4_finitely_additive_extension [MeasurableSpace S] (P : Measure S)
    [IsProbabilityMeasure P] :
    ∃ μ : Set S → ℝ, IsFiniteProb Set.univ μ ∧ ∀ A, MeasurableSet A → μ A = P.real A := by
  classical
  obtain ⟨g, hg1, hg2⟩ := riesz_extension (nonnegCone S) (integralFunctional P)
    (fun _ hf => integral_nonneg fun s => hf s) (by
      rintro ⟨f, C, hC⟩
      refine ⟨⟨⟨fun _ => C, |C|, fun _ => le_rfl⟩, measurable_const⟩, fun s => ?_⟩
      have := (abs_le.1 (hC s)).1
      change 0 ≤ C + f s
      linarith)
  have hmeas : ∀ A, MeasurableSet A → g (indicatorFn A) = P.real A := by
    intro A hA
    have hm : indicatorFn A ∈ boundedMeasurable S :=
      Measurable.ite hA measurable_const measurable_const
    have h1 := hg1 ⟨indicatorFn A, hm⟩
    refine h1.trans ?_
    change ∫ s, (if s ∈ A then (1 : ℝ) else 0) ∂P = P.real A
    have h2 : (fun s => if s ∈ A then (1 : ℝ) else 0) = A.indicator 1 := by
      funext s
      simp [Set.indicator]
    rw [h2, integral_indicator_one hA]
  refine ⟨fun A => g (indicatorFn A), ⟨fun A _ => hg2 _ fun s => ?_, fun A _ B _ hd => ?_, ?_⟩,
    hmeas⟩
  · change (0 : ℝ) ≤ if s ∈ A then 1 else 0
    split_ifs <;> norm_num
  · have : indicatorFn (A ∪ B) = indicatorFn A + indicatorFn B := by
      apply Subtype.ext
      funext s
      change (indicatorFn (A ∪ B)).1 s = (indicatorFn A).1 s + (indicatorFn B).1 s
      simp only [indicatorFn, Set.mem_union]
      have hn : ¬ (s ∈ A ∧ s ∈ B) := fun h => Set.disjoint_left.1 hd h.1 h.2
      by_cases h1 : s ∈ A <;> by_cases h2 : s ∈ B
      · exact (hn ⟨h1, h2⟩).elim
      all_goals simp [h1, h2]
    rw [this, map_add]
  · rw [hmeas _ MeasurableSet.univ]
    simp

/-! ### Lebesgue measure on the unit interval -/

/-- The unit interval has finite partitions into Borel sets of arbitrarily small length. -/
theorem lebesgue_smallPartitions :
    HasSmallPartitions {A : Set I | MeasurableSet A} (volume : Measure I).real := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let q : I → ℕ := fun x => ⌊(x : ℝ) * (n + 1)⌋₊
  have hq : Measurable q := Measurable.nat_floor (measurable_subtype_coe.mul_const _)
  refine ⟨n + 2, fun i => q ⁻¹' {i.val}, fun i => hq (measurableSet_singleton _), ⟨?_, ?_⟩, ?_⟩
  · exact fun i j hij => Set.disjoint_left.2 fun x hx hy => hij (Fin.ext (hx.symm.trans hy))
  · refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨⟨q x, ?_⟩, rfl⟩
    have h1 : q x ≤ n + 1 := Nat.floor_le_of_le (by
      push_cast
      nlinarith [x.2.2])
    omega
  · intro i
    refine lt_of_le_of_lt ?_ hn
    have hsub : (Subtype.val '' (q ⁻¹' {i.val}) : Set ℝ) ⊆
        Set.Ico ((i.val : ℝ) / (n + 1)) ((i.val : ℝ) / (n + 1) + 1 / (n + 1)) := by
      rintro _ ⟨x, hx, rfl⟩
      have hx' : ⌊(x : ℝ) * (n + 1)⌋₊ = i.val := hx
      have h1 := Nat.floor_le (mul_nonneg x.2.1 hn1.le)
      have h2 := Nat.lt_floor_add_one ((x : ℝ) * (n + 1))
      rw [hx'] at h1 h2
      refine ⟨(div_le_iff₀ hn1).2 h1, ?_⟩
      rw [← add_div]
      exact (lt_div_iff₀ hn1).2 h2
    unfold Measure.real
    rw [unitInterval.volume_apply]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono hsub).trans ?_)
    rw [Real.volume_Ico]
    simp

/-- Lebesgue measure on the unit interval is non-atomic in all three senses of Gilboa, p. 154. -/
theorem claim_11_4_lebesgue_nonAtomic :
    IsNonAtomic {A : Set I | MeasurableSet A} (volume : Measure I).real :=
  (nonAtomic_iff_smallPartitions (isFiniteProb_measure _) isSigmaAlgebra_measurable).2
    lebesgue_smallPartitions

/-- An extension that agrees with a probability measure on the σ-algebra also agrees with it on the
completed σ-algebra. -/
theorem extension_nullMeasurable [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {μ : Set S → ℝ} (hμ : IsFiniteProb Set.univ μ) (he : ∀ A, MeasurableSet A → μ A = P.real A)
    {A : Set S} (hA : NullMeasurableSet A P) : μ A = P.real A := by
  obtain ⟨B, hBA, hB, hBe⟩ := hA.exists_measurable_subset_ae_eq
  obtain ⟨C, hAC, hC, hCe⟩ := hA.exists_measurable_superset_ae_eq
  have h1 := hμ.mono isSetAlgebra_univ (Set.mem_univ B) (Set.mem_univ A) hBA
  have h2 := hμ.mono isSetAlgebra_univ (Set.mem_univ A) (Set.mem_univ C) hAC
  rw [he B hB, measureReal_congr hBe] at h1
  rw [he C hC, measureReal_congr hCe] at h2
  exact le_antisymm h2 h1

/-- **Lebesgue measure on all subsets** (Gilboa, p. 152): there is a finitely additive probability
on all subsets of `[0, 1]` that coincides with Lebesgue measure on the Lebesgue measurable subsets.
Every such probability is non-atomic in the sense of the book, so it satisfies the requirements of
Savage's theorem. -/
theorem claim_11_4_lebesgue_extension :
    (∃ μ : Set I → ℝ, IsFiniteProb Set.univ μ ∧
      ∀ A, NullMeasurableSet A volume → μ A = (volume : Measure I).real A) ∧
      ∀ μ : Set I → ℝ, IsFiniteProb Set.univ μ →
        (∀ A, NullMeasurableSet A volume → μ A = (volume : Measure I).real A) →
          IsNonAtomic Set.univ μ := by
  obtain ⟨ν, hν, hνe⟩ := claim_11_4_finitely_additive_extension (volume : Measure I)
  refine ⟨⟨ν, hν, fun A hA => extension_nullMeasurable hν hνe hA⟩, fun μ hμ he => ?_⟩
  rw [nonAtomic_iff_smallPartitions hμ isSigmaAlgebra_univ]
  intro ε hε
  obtain ⟨n, P, hP, hpart, hlt⟩ := lebesgue_smallPartitions ε hε
  refine ⟨n, P, fun _ => Set.mem_univ _, hpart, fun i => ?_⟩
  rw [he _ (MeasurableSet.nullMeasurableSet (hP i))]
  exact hlt i

end Gilboa.QualitativeProbability
