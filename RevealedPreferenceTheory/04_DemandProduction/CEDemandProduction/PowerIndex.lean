/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEDemandProduction.EfficiencyIndex
import CEDemandProduction.PowerNested
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Probability.ConditionalProbability

/-!
# Bronars' index

Chambers and Echenique, *Revealed Preference Theory*, Section 5.2.1 (p. 75): the probability that
bundles chosen independently and uniformly at random on the budget lines violate GARP.

The uniform distribution on a budget line in `ℝⁿ` is the normalised `(n - 1)`-dimensional Hausdorff
measure of the line. With two goods it is the distribution of the bundle whose budget share of good
1 is uniform on `[0, 1]` (`claim_5_2_1_uniform_shares`), which is how the text describes the
simulation. The index is zero for nested budgets, and it is computed for two crossing budgets.
-/

namespace CE.DemandProduction

open CE.Foundations CE.RationalDemand MeasureTheory
open scoped ENNReal

variable {κ ι : Type*} [Fintype ι]

/-- The budget line: nonnegative bundles that cost exactly `m`. -/
def budgetLine (p : ι → ℝ) (m : ℝ) : Set (ι → ℝ) := {x | 0 ≤ x ∧ p ⬝ᵥ x = m}

/-- The **uniform distribution** on the budget line. -/
noncomputable abbrev budgetUniform (p : ι → ℝ) (m : ℝ) : Measure (ι → ℝ) :=
  ProbabilityTheory.cond (Measure.hausdorffMeasure ((Fintype.card ι : ℝ) - 1)) (budgetLine p m)

/-- The choices that violate GARP at the prices `p`. -/
def violatingChoices (p : κ → ι → ℝ) : Set (κ → ι → ℝ) :=
  {x | ¬ MatrixGARP fun k l => p k ⬝ᵥ (x l - x k)}

/-- **Bronars' index** (p. 75): the probability that independent uniform choices on the budget lines
violate GARP. -/
noncomputable def bronarsIndex [Fintype κ] (p : κ → ι → ℝ) (m : κ → ℝ) : ℝ≥0∞ :=
  Measure.pi (fun k => budgetUniform (p k) (m k)) (violatingChoices p)

/-- For a dataset, `violatingChoices` is the failure of GARP. -/
theorem power_violating_iff (D : Dataset κ (Orthant ι)) :
    D.x ∈ violatingChoices D.p ↔ ¬ D.GARP := by
  rw [Dataset.garp_iff_matrixGARP]
  rfl

theorem budgetLine_measurable (p : ι → ℝ) (m : ℝ) : MeasurableSet (budgetLine p m) :=
  ((isClosed_le continuous_const continuous_id).inter
    (isClosed_eq (continuous_const.dotProduct continuous_id) continuous_const)).measurableSet

/-- The index is a probability: at most one. -/
theorem claim_5_2_1_le_one [Fintype κ] (p : κ → ι → ℝ) (m : κ → ℝ) : bronarsIndex p m ≤ 1 := by
  refine (measure_mono (Set.subset_univ _)).trans ?_
  rw [Measure.pi_univ]
  exact Finset.prod_le_one fun k _ => prob_le_one

/-- Almost all choices are on the budget lines. -/
theorem power_ae_line [Fintype κ] (p : κ → ι → ℝ) (m : κ → ℝ) :
    ∀ᵐ x ∂Measure.pi (fun k => budgetUniform (p k) (m k)), ∀ k, x k ∈ budgetLine (p k) (m k) :=
  ae_all_iff.2 fun k => Measure.tendsto_eval_ae_ae.eventually
    (ProbabilityTheory.ae_cond_mem (budgetLine_measurable (p k) (m k)))

/-- The dataset of choices on budget lines. -/
def lineData {p : κ → ι → ℝ} (hp : ∀ k i, 0 < p k i) {m : κ → ℝ} {x : κ → ι → ℝ}
    (hx : ∀ k, x k ∈ budgetLine (p k) (m k)) : Dataset κ (Orthant ι) where
  x := x
  p := p
  mem k := (hx k).1
  price_pos := hp

/-- **Bronars' index of nested budgets is zero** (Chambers-Echenique, pp. 74-75): if of any two
budgets that differ one is inside the other without reaching its budget line, the test of GARP has
no power. -/
theorem claim_5_2_1_nested_zero [Fintype κ] {p : κ → ι → ℝ} (hp : ∀ k i, 0 < p k i) {m : κ → ℝ}
    (h : ∀ k l, powerBudget (p k) (m k) = powerBudget (p l) (m l) ∨
      StrictlyInside (p k) (m k) (p l) (m l) ∨ StrictlyInside (p l) (m l) (p k) (m k)) :
    bronarsIndex p m = 0 := by
  refine measure_eq_zero_iff_ae_notMem.2 ((power_ae_line p m).mono fun x hx => ?_)
  refine (power_violating_iff (lineData hp hx)).not.2 (not_not.2 (claim_5_2_nested _ fun k l => ?_))
  have hk : (lineData hp hx).p k ⬝ᵥ (lineData hp hx).x k = m k := (hx k).2
  have hl : (lineData hp hx).p l ⬝ᵥ (lineData hp hx).x l = m l := (hx l).2
  rw [observedBudget, observedBudget, hk, hl]
  exact h k l

/-! ### Budget shares -/

/-- The vectors of budget shares: nonnegative numbers with sum one. -/
def budgetShares (ι : Type*) [Fintype ι] : Set (ι → ℝ) := {s | (∀ i, 0 ≤ s i) ∧ ∑ i, s i = 1}

/-- **Bundles and budget shares** (Chambers-Echenique, p. 75): for a positive income every bundle on
the budget line comes from exactly one vector of budget shares, and every vector of shares gives a
bundle on the budget line. -/
theorem claim_5_2_1_shares {p : ι → ℝ} (hp : ∀ i, 0 < p i) {m : ℝ} (hm : 0 < m) :
    (∀ s ∈ budgetShares ι, (fun i => s i * m / p i) ∈ budgetLine p m) ∧
      ∀ x ∈ budgetLine p m, ∃! s, s ∈ budgetShares ι ∧ x = fun i => s i * m / p i := by
  constructor
  · rintro s ⟨h0, h1⟩
    refine ⟨fun i => div_nonneg (mul_nonneg (h0 i) hm.le) (hp i).le, ?_⟩
    have : ∀ i, p i * (s i * m / p i) = s i * m := fun i => mul_div_cancel₀ _ (hp i).ne'
    simp only [dotProduct, this, ← Finset.sum_mul, h1, one_mul]
  · rintro x ⟨h0, h1⟩
    refine ⟨fun i => p i * x i / m, ⟨⟨fun i => ?_, ?_⟩, ?_⟩, ?_⟩
    · exact div_nonneg (mul_nonneg (hp i).le (h0 i)) hm.le
    · rw [← Finset.sum_div]
      exact (congrArg (· / m) h1).trans (div_self hm.ne')
    · funext i
      have := (hp i).ne'
      field_simp
    · rintro s ⟨-, rfl⟩
      funext i
      have := (hp i).ne'
      field_simp

/-- **The second method** (Chambers-Echenique, p. 75): the numbers `θ_l z_l / ∑ θ_h z_h` are budget
shares if `θ`, `z` are nonnegative and the sum is positive. -/
theorem claim_5_2_1_second_method {θ z : ι → ℝ} (hθ : 0 ≤ θ) (hz : 0 ≤ z)
    (h : 0 < ∑ i, θ i * z i) : (fun l => θ l * z l / ∑ i, θ i * z i) ∈ budgetShares ι :=
  ⟨fun l => div_nonneg (mul_nonneg (hθ l) (hz l)) h.le, by
    rw [← Finset.sum_div, div_self h.ne']⟩

/-! ### Two goods -/

/-- The bundle with budget share `s` of good 1. -/
noncomputable def shareBundle (p : Fin 2 → ℝ) (m s : ℝ) : Fin 2 → ℝ :=
  ![s * m / p 0, (1 - s) * m / p 1]

theorem shareBundle_eq (p : Fin 2 → ℝ) (m s : ℝ) :
    shareBundle p m s = AffineMap.lineMap (![0, m / p 1] : Fin 2 → ℝ) ![m / p 0, 0] s := by
  funext i
  fin_cases i <;> simp [shareBundle, AffineMap.lineMap_apply] <;> ring

/-- The budget line is the segment of the bundles with shares in `[0, 1]`. -/
theorem budgetLine_eq_image {p : Fin 2 → ℝ} (hp : ∀ i, 0 < p i) {m : ℝ} (hm : 0 < m) :
    budgetLine p m = shareBundle p m '' Set.Icc 0 1 := by
  have h0 := (hp 0).ne'
  have h1 := (hp 1).ne'
  ext x
  constructor
  · rintro ⟨hx, hc⟩
    rw [dotProduct, Fin.sum_univ_two] at hc
    have a0 : 0 ≤ p 0 * x 0 := mul_nonneg (hp 0).le (hx 0)
    have a1 : 0 ≤ p 1 * x 1 := mul_nonneg (hp 1).le (hx 1)
    refine ⟨p 0 * x 0 / m, ⟨div_nonneg a0 hm.le, (div_le_one hm).2 (by linarith)⟩, ?_⟩
    have e0 : p 0 * x 0 / m * m / p 0 = x 0 := by field_simp
    have e1 : (1 - p 0 * x 0 / m) * m / p 1 = x 1 := by
      rw [sub_mul, div_mul_cancel₀ _ hm.ne', one_mul, div_eq_iff h1]
      linarith
    funext i
    fin_cases i
    exacts [e0, e1]
  · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact div_nonneg (mul_nonneg hs0 hm.le) (hp 0).le
      · exact div_nonneg (mul_nonneg (sub_nonneg.2 hs1) hm.le) (hp 1).le
    · simp only [shareBundle, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      field_simp
      ring

/-- **Uniform choice on the budget line is a uniform budget share** (Chambers-Echenique, p. 75), for
two goods: the probability of a set of bundles is the length of the set of shares in `[0, 1]` whose
bundle is in it. -/
theorem claim_5_2_1_uniform_shares {p : Fin 2 → ℝ} (hp : ∀ i, 0 < p i) {m : ℝ} (hm : 0 < m)
    (A : Set (Fin 2 → ℝ)) :
    budgetUniform p m A = volume (Set.Icc 0 1 ∩ shareBundle p m ⁻¹' A) := by
  have hdim : ((Fintype.card (Fin 2) : ℝ) - 1) = 1 := by norm_num
  have himage : ∀ s : Set ℝ, Measure.hausdorffMeasure 1 (shareBundle p m '' s) =
      nndist (![0, m / p 1] : Fin 2 → ℝ) ![m / p 0, 0] • volume s := by
    intro s
    rw [← hausdorffMeasure_real, ← hausdorffMeasure_lineMap_image]
    exact congrArg _ (Set.image_congr fun s _ => shareBundle_eq p m s)
  have hne : (nndist (![0, m / p 1] : Fin 2 → ℝ) ![m / p 0, 0] : ℝ≥0∞) ≠ 0 := by
    rw [ENNReal.coe_ne_zero, ne_eq, nndist_eq_zero]
    intro h
    have := congrFun h 0
    simp only [Matrix.cons_val_zero] at this
    exact (div_pos hm (hp 0)).ne this
  rw [ProbabilityTheory.cond_apply (budgetLine_measurable p m), hdim, budgetLine_eq_image hp hm,
    ← Set.image_inter_preimage, himage, himage, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
    ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, mul_one, ← mul_assoc,
    ENNReal.inv_mul_cancel hne ENNReal.coe_ne_top, one_mul]

/-- The uniform distribution on a budget line of two goods is a probability measure. -/
theorem budgetUniform_univ {p : Fin 2 → ℝ} (hp : ∀ i, 0 < p i) {m : ℝ} (hm : 0 < m) :
    budgetUniform p m Set.univ = 1 := by
  rw [claim_5_2_1_uniform_shares hp hm, Set.preimage_univ, Set.inter_univ, Real.volume_Icc,
    sub_zero, ENNReal.ofReal_one]

/-- Almost all bundles on a budget line of two goods are strictly positive. -/
theorem power_ae_pos {p : Fin 2 → ℝ} (hp : ∀ i, 0 < p i) {m : ℝ} (hm : 0 < m) :
    ∀ᵐ x ∂budgetUniform p m, ∀ i, 0 < x i := by
  rw [ae_iff, claim_5_2_1_uniform_shares hp hm]
  refine measure_mono_null (t := {0, 1}) ?_ ((Set.toFinite _).measure_zero _)
  rintro s ⟨⟨h0, h1⟩, h⟩
  by_contra hne
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
  refine h fun i => ?_
  fin_cases i
  · exact div_pos (mul_pos (lt_of_le_of_ne h0 (Ne.symm hne.1)) hm) (hp 0)
  · exact div_pos (mul_pos (sub_pos.2 (lt_of_le_of_ne h1 hne.2)) hm) (hp 1)

/-- **Two goods: nested budgets in the weak sense.** Even if nested budget lines meet on an axis,
where the printed claim of p. 71 fails, violations of GARP have probability zero. -/
theorem claim_5_2_1_nested_two_goods [Fintype κ] {p : κ → Fin 2 → ℝ} (hp : ∀ k i, 0 < p k i)
    {m : κ → ℝ} (hm : ∀ k, 0 < m k)
    (h : ∀ k l, powerBudget (p k) (m k) ⊆ powerBudget (p l) (m l) ∨
      powerBudget (p l) (m l) ⊆ powerBudget (p k) (m k)) : bronarsIndex p m = 0 := by
  have hpos : ∀ᵐ x ∂Measure.pi (fun k => budgetUniform (p k) (m k)), ∀ k i, 0 < x k i :=
    ae_all_iff.2 fun k => (Measure.tendsto_eval_ae_ae (i := k)
      (μ := fun k => budgetUniform (p k) (m k))).eventually (power_ae_pos (hp k) (hm k))
  refine measure_eq_zero_iff_ae_notMem.2 (((power_ae_line p m).and hpos).mono fun x ⟨hx, hx0⟩ => ?_)
  refine (power_violating_iff (lineData hp hx)).not.2
    (not_not.2 (claim_5_2_nested_interior _ hx0 fun k l => ?_))
  have hk : (lineData hp hx).p k ⬝ᵥ (lineData hp hx).x k = m k := (hx k).2
  have hl : (lineData hp hx).p l ⬝ᵥ (lineData hp hx).x l = m l := (hx l).2
  rw [observedBudget, observedBudget, hk, hl]
  exact h k l

/-- The prices `(1, 2)` and `(2, 1)`. -/
def crossingPrices (k : Bool) : Fin 2 → ℝ := if k then ![2, 1] else ![1, 2]

/-- **Bronars' index of two crossing budgets**: for the prices `(1, 2)`, `(2, 1)` and incomes 12 it
is exactly `1/9`. A violation needs a share of good 1 of at most one third in the first budget and
at least two thirds in the second. -/
theorem claim_5_2_1_crossing : bronarsIndex crossingPrices (fun _ => 12) = 1 / 9 := by
  have hp : ∀ k i, 0 < crossingPrices k i := by
    intro k i
    cases k <;> fin_cases i <;> norm_num [crossingPrices]
  let A : Bool → Set (Fin 2 → ℝ) := fun k => {x | crossingPrices (!k) ⬝ᵥ x ≤ 12}
  have hA : ∀ k, budgetUniform (crossingPrices k) 12 (A k) = ENNReal.ofReal (1 / 3) := by
    intro k
    rw [claim_5_2_1_uniform_shares (hp k) (by norm_num)]
    cases k
    · have : Set.Icc 0 1 ∩ shareBundle (crossingPrices false) 12 ⁻¹' A false =
          Set.Icc (0 : ℝ) (1 / 3) := by
        ext s
        simp only [A, crossingPrices, shareBundle, dotProduct, Fin.sum_univ_two, Set.mem_inter_iff,
          Set.mem_Icc, Set.mem_preimage, Set.mem_ofPred_eq]
        norm_num
        constructor
        · rintro ⟨⟨h0, h1⟩, h2⟩
          exact ⟨h0, by linarith⟩
        · rintro ⟨h0, h1⟩
          exact ⟨⟨h0, by linarith⟩, by linarith⟩
      rw [this, Real.volume_Icc, sub_zero]
    · have : Set.Icc 0 1 ∩ shareBundle (crossingPrices true) 12 ⁻¹' A true =
          Set.Icc (2 / 3 : ℝ) 1 := by
        ext s
        simp only [A, crossingPrices, shareBundle, dotProduct, Fin.sum_univ_two, Set.mem_inter_iff,
          Set.mem_Icc, Set.mem_preimage, Set.mem_ofPred_eq]
        norm_num
        constructor
        · rintro ⟨⟨h0, h1⟩, h2⟩
          exact ⟨by linarith, h1⟩
        · rintro ⟨h0, h1⟩
          exact ⟨⟨by linarith, h1⟩, by linarith⟩
      rw [this, Real.volume_Icc]
      norm_num
  -- the crossing point has probability zero
  have hnull : ∀ᵐ x ∂budgetUniform (crossingPrices false) 12, crossingPrices true ⬝ᵥ x ≠ 12 := by
    rw [ae_iff, claim_5_2_1_uniform_shares (hp false) (by norm_num)]
    refine measure_mono_null (t := {1 / 3}) ?_ (measure_singleton _)
    rintro s ⟨-, h⟩
    simp only [crossingPrices, shareBundle, dotProduct, Fin.sum_univ_two, Set.mem_preimage,
      Set.mem_ofPred_eq, not_not] at h
    norm_num at h
    rw [Set.mem_singleton_iff]
    linarith
  have hnull' : ∀ᵐ x ∂Measure.pi (fun k => budgetUniform (crossingPrices k) 12),
      crossingPrices true ⬝ᵥ x false ≠ 12 :=
    (Measure.tendsto_eval_ae_ae (i := false)
      (μ := fun k => budgetUniform (crossingPrices k) 12)).eventually hnull
  have hset : violatingChoices crossingPrices
      =ᵐ[Measure.pi fun k => budgetUniform (crossingPrices k) 12] Set.univ.pi A := by
    refine Filter.eventuallyEqSet_iff.2 (((power_ae_line crossingPrices fun _ => 12).and
      hnull').mono fun x ⟨hx, hne⟩ => ?_)
    have hc : ∀ k, crossingPrices k ⬝ᵥ x k = 12 := fun k => (hx k).2
    rw [violatingChoices, Set.mem_ofPred_eq, matrixGARP_bool _ fun k => by simp]
    simp only [dotProduct_sub, hc, sub_nonpos, sub_neg, Set.mem_pi, Set.mem_univ, true_implies, A,
      Set.mem_ofPred_eq, Bool.forall_bool, Bool.not_false, Bool.not_true]
    constructor
    · intro h
      by_contra hc
      refine h ⟨fun h1 h2 => hc ⟨h2.le, h1⟩, fun h1 h2 => hc ⟨h1, h2.le⟩⟩
    · rintro ⟨h1, h2⟩ ⟨h3, -⟩
      exact h3 h2 (lt_of_le_of_ne h1 hne)
  rw [bronarsIndex, measure_congr hset, Measure.pi_pi, Fintype.prod_bool, hA, hA,
    ← ENNReal.ofReal_mul (by norm_num), show (1 / 3 : ℝ) * (1 / 3) = 1 / 9 by norm_num,
    ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one]
  norm_num

end CE.DemandProduction
