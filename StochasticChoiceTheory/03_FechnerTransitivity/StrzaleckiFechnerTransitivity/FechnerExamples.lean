/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.MeasureTheory.Function.Floor
import StrzaleckiFechnerTransitivity.IdentificationIID
import StrzaleckiRandomUtility.RandomUtilityForms

/-!
# Models that are Fechnerian and models that are not

Strzalecki, *Stochastic Choice Theory*, Section 3.6 (pp. 36-38): Examples 3.17 and 3.18, Richness
and the size of `X`, random utility without a Fechnerian representation, and the claim that for
finite `X` every Fechnerian model is an i.i.d. ARU model.

* The two step functions of Examples 3.17 and 3.18 do not have the shape of Definition 3.16. That
  the models are not Fechnerian for any other `v` and `F` needs enough variation in `v`: three
  alternatives in a suitable position (`example_3_17`, `example_3_18`). Without it the models can be
  Fechnerian (`example_3_17_degenerate`, `example_3_18_two_levels`).
* "This condition [Richness] implies that `X` is infinite" fails if `ρ(x, y) = 1/2` for all pairs;
  otherwise it is true (`claim_3_6_richness_infinite`).
* "When `X` is finite, all Fechnerian models can be written" as i.i.d. ARU with a positive density
  is false (`claim_3_6_finite_printed_false`): two independent copies of a random variable are close
  to each other too often (`difference_concentration`). It is true for two alternatives
  (`claim_3_6_two_options`).
-/

namespace Strzalecki.FechnerTransitivity

open MeasureTheory ProbabilityTheory Strzalecki.RandomUtility Strzalecki.LogitMixtures

universe u

variable {X : Type u} {ρ : SCF X}

/-! ### The shape of the psychometric function -/

/-- **"An S-shaped `F` leads to an S-shaped psychometric function"** (Strzalecki, p. 37), if the
perceived strength of the stimulus `x` is linear, `v(x) = α x + β` with `α > 0`: if `F` is convex to
the left and concave to the right of zero, then `ρ(·, y)` is convex to the left and concave to the
right of `y`. (For a general increasing `v` this fails already for the normal distribution function;
see `example_1_15_s_shape_printed_false` in the first project.) -/
theorem claim_3_6_s_shape {ρ : SCF ℝ} {F : ℝ → ℝ} {α β : ℝ} (hα : 0 < α)
    (h : FechnerRep (fun x => α * x + β) F ρ) (h1 : ConvexOn ℝ (Set.Iic 0) F)
    (h2 : ConcaveOn ℝ (Set.Ici 0) F) (y : ℝ) :
    ConvexOn ℝ (Set.Iic y) (fun x => ρ.binary x y) ∧
      ConcaveOn ℝ (Set.Ici y) fun x => ρ.binary x y := by
  have h3 : ∀ x, ρ.binary x y = F (α * (x - y)) := fun x => by
    rw [h.binary_eq]
    congr 1
    ring
  have h4 : ∀ a b x z : ℝ, a + b = 1 →
      α * (a * x + b * z - y) = a * (α * (x - y)) + b * (α * (z - y)) := fun a b x z hab => by
    linear_combination α * y * hab
  simp only [h3]
  refine ⟨⟨convex_Iic y, fun x hx z hz a b ha hb hab => ?_⟩,
    ⟨convex_Ici y, fun x hx z hz a b ha hb hab => ?_⟩⟩
  · have h5 := h1.2 (mul_nonpos_of_nonneg_of_nonpos hα.le (sub_nonpos.2 hx) : α * (x - y) ≤ 0)
      (mul_nonpos_of_nonneg_of_nonpos hα.le (sub_nonpos.2 hz) : α * (z - y) ≤ 0) ha hb hab
    simp only [smul_eq_mul] at h5 ⊢
    rwa [h4 a b x z hab]
  · have h5 := h2.2 (mul_nonneg hα.le (sub_nonneg.2 hx) : 0 ≤ α * (x - y))
      (mul_nonneg hα.le (sub_nonneg.2 hz) : 0 ≤ α * (z - y)) ha hb hab
    simp only [smul_eq_mul] at h5 ⊢
    rwa [h4 a b x z hab]

/-! ### Example 3.17: just-noticeable difference -/

/-- The step function of **Example 3.17** (Strzalecki, p. 37). The book does not define it at `±δ`;
here the value there is `1/2`. -/
noncomputable def jndF (δ t : ℝ) : ℝ := if t < -δ then 0 else if t ≤ δ then 1 / 2 else 1

theorem jndF_neg {δ : ℝ} (hδ : 0 ≤ δ) (t : ℝ) : jndF δ (-t) = 1 - jndF δ t := by
  unfold jndF
  split_ifs <;> linarith

theorem jndF_of_abs_le {δ t : ℝ} (h : |t| ≤ δ) : jndF δ t = 1 / 2 := by
  have h1 := abs_le.1 h
  simp only [jndF, not_lt.2 h1.1, h1.2, ↓reduceIte]

theorem jndF_of_lt {δ t : ℝ} (hδ : 0 ≤ δ) (h : δ < t) : jndF δ t = 1 := by
  have h1 : ¬ t < -δ := by linarith
  simp only [jndF, h1, not_le.2 h, ↓reduceIte]

/-- The model of just-noticeable differences exists for every `v` and every threshold `δ ≥ 0`. -/
theorem claim_3_6_jnd_exists (v : X → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ ρ : SCF X, ∀ x y, ρ.binary x y = jndF δ (v x - v y) := by
  refine exists_scf_of_binary _ (fun x y => ?_) fun x y => ?_
  · unfold jndF
    split_ifs <;> norm_num
  · rw [← neg_sub (v x) (v y), jndF_neg hδ]
    ring

/-- **Example 3.17** (Strzalecki, p. 37): the model of just-noticeable differences is not
Fechnerian, for any choice of `v` and `F`, if there are three alternatives such that `x` cannot be
told from `y` and `y` not from `z`, but `x` can be told from `z`. -/
theorem example_3_17 {v : X → ℝ} {δ : ℝ} (hρ : ∀ x y, ρ.binary x y = jndF δ (v x - v y))
    (hδ : 0 ≤ δ) {x y z : X} (hxy : |v x - v y| ≤ δ) (hyz : |v y - v z| ≤ δ)
    (hxz : δ < v x - v z) : ¬ HasFechnerRep ρ := fun h => by
  obtain ⟨w, hw⟩ := hasFechnerRep_iff.1 h
  have h1 : w y = w x :=
    le_antisymm (hw.half_le_iff.1 (by rw [hρ, jndF_of_abs_le hxy]))
      (hw.half_le_iff.1 (by rw [hρ, jndF_of_abs_le (abs_sub_comm (v x) (v y) ▸ hxy)]))
  have h2 : w z = w y :=
    le_antisymm (hw.half_le_iff.1 (by rw [hρ, jndF_of_abs_le hyz]))
      (hw.half_le_iff.1 (by rw [hρ, jndF_of_abs_le (abs_sub_comm (v y) (v z) ▸ hyz)]))
  have h3 := hw.half_lt_iff.1 (by rw [hρ, jndF_of_lt hδ hxz]; norm_num : 1 / 2 < ρ.binary x z)
  linarith

/-- An instance of Example 3.17: the real line with `v(x) = x` and any `δ > 0`. -/
theorem example_3_17_instance {δ : ℝ} (hδ : 0 < δ) : ∃ ρ : SCF ℝ,
    (∀ x y, ρ.binary x y = jndF δ (x - y)) ∧ ¬ HasFechnerRep ρ := by
  obtain ⟨ρ, h⟩ := claim_3_6_jnd_exists (id : ℝ → ℝ) hδ.le
  have h1 : |δ| ≤ δ := (abs_of_pos hδ).le
  exact ⟨ρ, h, example_3_17 h hδ.le (x := 2 * δ) (y := δ) (z := 0)
    (by simpa only [id, two_mul, add_sub_cancel_right] using h1) (by simpa only [id, sub_zero])
    (by simp only [id]; linarith)⟩

/-- If no two alternatives can be told apart, then the model of Example 3.17 is Fechnerian, with a
constant utility. -/
theorem example_3_17_degenerate {v : X → ℝ} {δ : ℝ}
    (hρ : ∀ x y, ρ.binary x y = jndF δ (v x - v y)) (h : ∀ x y, |v x - v y| ≤ δ) :
    HasFechnerRep ρ :=
  hasFechnerRep_iff.2 ⟨fun _ => 0, fun x y z w => by
    simp only [hρ, jndF_of_abs_le (h _ _), le_refl]⟩

/-- **Semiorders** (Strzalecki, p. 37; Luce 1956): in Example 3.17 the relation "`x` is always
chosen over `y`" is a semiorder: it is irreflexive, and `x P y`, `z P w` imply `x P w` or `z P y`,
and `x P y`, `y P z` imply `x P w` or `w P z` for every `w`. -/
theorem claim_3_6_semiorder {v : X → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hρ : ∀ x y, ρ.binary x y = jndF δ (v x - v y)) :
    (∀ x, ρ.binary x x ≠ 1) ∧
    (∀ x y z w, ρ.binary x y = 1 → ρ.binary z w = 1 → ρ.binary x w = 1 ∨ ρ.binary z y = 1) ∧
    ∀ x y z w, ρ.binary x y = 1 → ρ.binary y z = 1 → ρ.binary x w = 1 ∨ ρ.binary w z = 1 := by
  have h1 : ∀ x y, ρ.binary x y = 1 ↔ δ < v x - v y := fun x y => by
    rw [hρ]
    refine ⟨fun h => ?_, jndF_of_lt hδ⟩
    by_contra! h2
    unfold jndF at h
    split_ifs at h <;> norm_num at h
  simp only [h1, ne_eq]
  refine ⟨fun x => by rw [sub_self]; exact not_lt.2 hδ, fun x y z w h2 h3 => ?_,
    fun x y z w h2 h3 => ?_⟩
  · by_contra! h4
    linarith [h4.1, h4.2]
  · by_contra! h4
    linarith [h4.1, h4.2]

/-- **Interval orders** (Strzalecki, p. 37): if the threshold `δ(y) ≥ 0` depends on the alternative,
the relation `x P y :⇔ v(x) - v(y) > δ(y)` is still an interval order: it is irreflexive, and
`x P y`, `z P w` imply `x P w` or `z P y`. The second property of semiorders can fail. -/
theorem claim_3_6_interval_order :
    (∀ (v δ : X → ℝ), (∀ x, 0 ≤ δ x) → (∀ x, ¬ δ x < v x - v x) ∧
      ∀ x y z w, δ y < v x - v y → δ w < v z - v w → δ w < v x - v w ∨ δ y < v z - v y) ∧
    ∃ v δ : Fin 4 → ℝ, (∀ x, 0 ≤ δ x) ∧ ∃ x y z w, δ y < v x - v y ∧ δ z < v y - v z ∧
      ¬ δ w < v x - v w ∧ ¬ δ z < v w - v z := by
  constructor
  · refine fun v δ hδ => ⟨fun x => by rw [sub_self]; exact not_lt.2 (hδ x), fun x y z w h1 h2 => ?_⟩
    by_contra! h3
    linarith [h3.1, h3.2]
  · refine ⟨![2, 1, 0, 0], ![0, 0, 0, 5], fun x => ?_, 0, 1, 2, 3, ?_⟩
    · fin_cases x <;> norm_num
    · norm_num

/-! ### Example 3.18: the constant-error model -/

/-- The step function of **Example 3.18** (Strzalecki, p. 37), with error probability `p`. -/
noncomputable def constantErrorF (p t : ℝ) : ℝ :=
  if t < 0 then p else if t = 0 then 1 / 2 else 1 - p

theorem constantErrorF_neg (p t : ℝ) : constantErrorF p (-t) = 1 - constantErrorF p t := by
  unfold constantErrorF
  rcases lt_trichotomy t 0 with h | rfl | h
  · have h1 : ¬ -t < 0 := by linarith
    have h2 : -t ≠ 0 := by linarith
    simp only [h, h1, h2, ↓reduceIte]
  · norm_num
  · have h1 : ¬ t < 0 := by linarith
    simp only [neg_lt_zero.2 h, h1, h.ne', ↓reduceIte, sub_sub_cancel]

theorem constantErrorF_of_pos (p : ℝ) {t : ℝ} (h : 0 < t) : constantErrorF p t = 1 - p := by
  simp only [constantErrorF, not_lt.2 h.le, h.ne', ↓reduceIte]

/-- The constant-error model exists for every `v` and every `p ∈ [0, 1]`. -/
theorem claim_3_6_constant_error_exists (v : X → ℝ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∃ ρ : SCF X, ∀ x y, ρ.binary x y = constantErrorF p (v x - v y) := by
  refine exists_scf_of_binary _ (fun x y => ?_) fun x y => ?_
  · unfold constantErrorF
    split_ifs <;> linarith
  · rw [← neg_sub (v x) (v y), constantErrorF_neg]
    ring

/-- **Example 3.18** (Strzalecki, p. 37): the constant-error model with `0 < p < 1/2` is not
Fechnerian, for any choice of `v` and `F`, if `v` takes at least three values. -/
theorem example_3_18 {v : X → ℝ} {p : ℝ} (hp : p < 1 / 2)
    (hρ : ∀ x y, ρ.binary x y = constantErrorF p (v x - v y)) {x y z : X} (hxy : v y < v x)
    (hyz : v z < v y) : ¬ HasFechnerRep ρ := fun h => by
  obtain ⟨w, hw⟩ := hasFechnerRep_iff.1 h
  have h1 : ρ.binary x y = 1 - p := by rw [hρ, constantErrorF_of_pos p (sub_pos.2 hxy)]
  have h2 : ρ.binary x z = 1 - p := by rw [hρ, constantErrorF_of_pos p (by linarith)]
  have h3 : ρ.binary y z = 1 - p := by rw [hρ, constantErrorF_of_pos p (sub_pos.2 hyz)]
  have h4 := hw.eq_iff.1 (h1.trans h2.symm)
  have h5 := hw.half_lt_iff.1 (by rw [h3]; linarith : 1 / 2 < ρ.binary y z)
  linarith

/-- An instance of Example 3.18: three alternatives with utilities `2, 1, 0`. -/
theorem example_3_18_instance {p : ℝ} (h0 : 0 < p) (hp : p < 1 / 2) : ∃ ρ : SCF (Fin 3),
    (∀ x y, ρ.binary x y =
      constantErrorF p ((![2, 1, 0] : Fin 3 → ℝ) x - (![2, 1, 0] : Fin 3 → ℝ) y)) ∧
      ¬ HasFechnerRep ρ := by
  obtain ⟨ρ, h⟩ := claim_3_6_constant_error_exists (![2, 1, 0] : Fin 3 → ℝ) h0.le (by linarith)
  exact ⟨ρ, h, example_3_18 hp h (x := 0) (y := 1) (z := 2) (by simp) (by simp)⟩

/-- With only two utility levels, here `0` and `1`, the constant-error model is Fechnerian. -/
theorem example_3_18_two_levels {v : X → ℝ} {p : ℝ} (hp : p < 1 / 2)
    (hρ : ∀ x y, ρ.binary x y = constantErrorF p (v x - v y)) (hv : ∀ x, v x = 0 ∨ v x = 1) :
    HasFechnerRep ρ := by
  have h1 : constantErrorF p 1 = 1 - p := constantErrorF_of_pos p one_pos
  have h2 : constantErrorF p (-1) = p := by rw [constantErrorF_neg, h1]; ring
  have h3 : constantErrorF p 0 = 1 / 2 := by simp [constantErrorF]
  have h4 : p < 1 - p := by linarith
  have h5 : 1 / 2 < 1 - p := by linarith
  refine hasFechnerRep_iff.2 ⟨v, fun x y z w => ?_⟩
  rw [hρ, hρ]
  rcases hv x with hx | hx <;> rcases hv y with hy | hy <;> rcases hv z with hz | hz <;>
    rcases hv w with hw | hw <;> rw [hx, hy, hz, hw] <;>
    simp only [sub_self, sub_zero, zero_sub, h1, h2, h3] <;>
    constructor <;> intro h <;> linarith

/-! ### Richness and the size of `X` -/

/-- **Richness implies that `X` is infinite** (Strzalecki, p. 38), if `ρ(x, y) ≠ 1/2` for some
pair. -/
theorem claim_3_6_richness_infinite (hR : Richness ρ) (h : ∃ x y, ρ.binary x y ≠ 1 / 2) :
    Infinite X := by
  obtain ⟨x, y, hxy⟩ : ∃ x y, 1 / 2 < ρ.binary x y := by
    obtain ⟨x, y, h⟩ := h
    rcases lt_or_gt_of_ne h with h1 | h1
    · exact ⟨y, x, by rw [binary_swap ρ x y]; linarith⟩
    · exact ⟨x, y, h1⟩
  have h1 : Set.Icc (1 / 2) (ρ.binary x y) ⊆ Set.range fun w => ρ.binary w y := fun r hr => by
    obtain ⟨w, hw⟩ := hR y y x r (by rw [ρ.binary_self]; exact hr.1) hr.2
    exact ⟨w, hw⟩
  by_contra hX
  rw [not_infinite_iff_finite] at hX
  exact (Set.Icc_infinite hxy) ((Set.finite_range _).subset h1)

/-- **Richness alone does not imply that `X` is infinite** (Strzalecki, p. 38): with fifty-fifty
choices from all pairs it holds for every `X`, for example with two elements. -/
theorem claim_3_6_richness_infinite_printed_false : ∃ ρ : SCF (Fin 2), Richness ρ := by
  obtain ⟨ρ, hρ⟩ := exists_scf_of_binary (fun _ _ : Fin 2 => (1 / 2 : ℝ)) (fun _ _ => by norm_num)
    fun _ _ => by norm_num
  refine ⟨ρ, fun x y z α h1 h2 => ⟨x, ?_⟩⟩
  rw [hρ] at h1 h2 ⊢
  exact le_antisymm h1 h2

/-! ### Random utility that is not Fechnerian -/

/-- The three cyclic orders of `{0, 1, 2}`. -/
def cyclicOrder : Fin 3 → CE.StochasticChoice.StrictUtility (Fin 3) :=
  ![Equiv.refl _, finRotate 3, (finRotate 3).symm]

/-- **"In general, RU is not Fechnerian"** (Strzalecki, p. 37; Marschak 1959): a random utility
model, also an additive one, without any Fechnerian representation. The three cyclic orders have
probability `1/3` each. -/
theorem claim_3_6_ru_not_fechnerian : ∃ ρ : SCF (Fin 3), HasRU ρ ∧ HasARU ρ ∧
    ¬ HasFechnerRep ρ := by
  let w := mixPreference (fun _ => (1 / 3 : ℝ)) cyclicOrder
  have hd : CE.StochasticChoice.IsPreferenceDistribution w :=
    isPreferenceDistribution_mixPreference (fun _ => by norm_num) (by norm_num) _
  have hr := CE.StochasticChoice.inducedSystem_rationalizes w hd
  have hP : ∀ A : Finset (Fin 3), ∀ x ∈ A, (CE.StochasticChoice.inducedSystem w hd).P A x =
      ∑ i with ∀ y ∈ A, cyclicOrder i y ≤ cyclicOrder i x, (1 / 3 : ℝ) := by
    intro A x hx
    refine (hr.2 A trivial x hx).trans ?_
    convert sum_mixPreference (fun _ => (1 / 3 : ℝ)) cyclicOrder fun o => ∀ y ∈ A, o y ≤ o x
  have key : ∀ x y : Fin 3, x ≠ y →
      (Finset.univ.filter fun i : Fin 3 => ∀ z ∈ ({x, y} : Finset (Fin 3)),
        cyclicOrder i z ≤ cyclicOrder i x).card = 2 →
        1 / 2 < SCF.binary (CE.StochasticChoice.inducedSystem w hd) x y := by
    intro x y hxy hk
    rw [SCF.binary_of_ne _ hxy, hP _ x (Finset.mem_insert_self _ _), Finset.sum_const, hk,
      nsmul_eq_mul]
    norm_num
  have hru := (hasPreferenceRep_iff_hasRU _).1 ⟨_, hr⟩
  refine ⟨_, hru, (proposition_1_12 _).1 hru, fun h => ?_⟩
  obtain ⟨v, hv⟩ := hasFechnerRep_iff.1 h
  have h1 := hv.half_lt_iff.1 (key 1 0 (by decide) (by decide))
  have h2 := hv.half_lt_iff.1 (key 2 1 (by decide) (by decide))
  have h3 := hv.half_lt_iff.1 (key 0 2 (by decide) (by decide))
  linarith

/-! ### Fechnerian models that are not i.i.d. ARU -/

/-- **Two independent copies of a random variable are often close to each other**: if they are
within distance `2d` of each other with probability `q`, then they are within distance `d` with
probability at least `q/5`. -/
theorem difference_concentration (μ : Measure ℝ) [IsProbabilityMeasure μ] {d : ℝ} (hd : 0 < d) :
    (μ.prod μ).real {p | |p.2 - p.1| ≤ 2 * d} ≤ 5 * (μ.prod μ).real {p | |p.2 - p.1| < d} := by
  let A : ℤ → Set ℝ := fun k => {r | ⌊r / d⌋ = k}
  let E : ℤ → Set (ℝ × ℝ) := fun j => {p | ⌊p.2 / d⌋ = ⌊p.1 / d⌋ + j}
  have hfl : Measurable fun r : ℝ => ⌊r / d⌋ := Int.measurable_floor.comp (by fun_prop)
  have hA : ∀ k, MeasurableSet (A k) := fun k => hfl (measurableSet_singleton k)
  have hE : ∀ j, (μ.prod μ) (E j) = ∑' k, μ (A k) * μ (A (k + j)) := by
    intro j
    have h1 : E j = ⋃ k, A k ×ˢ A (k + j) := by
      ext ⟨a, b⟩
      simp only [E, A, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨k, h2, h3⟩ => by rw [h2, h3]⟩
    rw [h1, measure_iUnion (fun k l hkl => ?_) fun k => (hA k).prod (hA _)]
    · simp only [Measure.prod_prod]
    · refine Set.disjoint_left.2 ?_
      rintro ⟨a, b⟩ ⟨h2, -⟩ ⟨h3, -⟩
      exact hkl (h2.symm.trans h3)
  have hsq : ∀ a b : ENNReal, 2 * (a * b) ≤ a * a + b * b := by
    have h1 : ∀ a c : ENNReal, 2 * (a * (a + c)) ≤ a * a + (a + c) * (a + c) := fun a c => by
      have h2 : a * a + (a + c) * (a + c) = 2 * (a * (a + c)) + c * c := by ring
      rw [h2]
      exact le_self_add
    intro a b
    rcases le_total a b with h | h
    · obtain ⟨c, rfl⟩ := exists_add_of_le h
      exact h1 a c
    · obtain ⟨c, rfl⟩ := exists_add_of_le h
      rw [mul_comm (b + c) b, add_comm ((b + c) * (b + c))]
      exact h1 b c
  have hle : ∀ j, (μ.prod μ) (E j) ≤ (μ.prod μ) (E 0) := by
    intro j
    have h0 : ∑' k, μ (A (k + j)) * μ (A (k + j)) = ∑' k, μ (A k) * μ (A k) :=
      (Equiv.addRight j).tsum_eq fun k => μ (A k) * μ (A k)
    have h1 : 2 * (μ.prod μ) (E j) ≤ 2 * (μ.prod μ) (E 0) := by
      rw [hE, hE, ← ENNReal.tsum_mul_left]
      refine (ENNReal.tsum_le_tsum fun k => hsq _ _).trans ?_
      rw [ENNReal.tsum_add, h0, two_mul]
      simp only [add_zero, le_refl]
    exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h1
  have hcover : {p : ℝ × ℝ | |p.2 - p.1| ≤ 2 * d} ⊆ ⋃ j ∈ Finset.Icc (-2 : ℤ) 2, E j := by
    rintro ⟨a, b⟩ hp
    have h0 : |b - a| ≤ 2 * d := hp
    have h1 := abs_le.1 h0
    have h2 : b / d ≤ a / d + (2 : ℤ) := by
      rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
      push_cast
      linarith
    have h3 : a / d ≤ b / d + (2 : ℤ) := by
      rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
      push_cast
      linarith
    have h4 := Int.floor_le_floor h2
    have h5 := Int.floor_le_floor h3
    rw [Int.floor_add_intCast] at h4 h5
    refine Set.mem_iUnion₂.2 ⟨⌊b / d⌋ - ⌊a / d⌋, Finset.mem_Icc.2 ⟨by linarith, by linarith⟩, ?_⟩
    simp only [E, Set.mem_ofPred_eq]
    ring
  have hE0 : E 0 ⊆ {p : ℝ × ℝ | |p.2 - p.1| < d} := by
    rintro ⟨a, b⟩ h
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor
      ((h : ⌊b / d⌋ = ⌊a / d⌋ + 0).trans (add_zero _))
    rwa [← sub_div, abs_div, abs_of_pos hd, div_lt_one hd] at h1
  have hmain : (μ.prod μ) {p | |p.2 - p.1| ≤ 2 * d} ≤ 5 * (μ.prod μ) {p | |p.2 - p.1| < d} := by
    refine (measure_mono hcover).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_sum fun j _ => (hle j).trans (measure_mono hE0)).trans ?_
    rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
    norm_num
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (measure_ne_top _ _))
    hmain
  rwa [ENNReal.toReal_mul] at h1

/-- In terms of the distribution function `F` of the difference of two i.i.d. shocks with a density:
`2 F(2d) - 1 ≤ 5 (2 F(d) - 1)`. -/
theorem differenceCDF_concentration {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ ≪ volume)
    {d : ℝ} (hd : 0 < d) :
    2 * differenceCDF μ (2 * d) - 1 ≤ 5 * (2 * differenceCDF μ d - 1) := by
  have h1 : ∀ t : ℝ, 0 < t → 2 * differenceCDF μ t - 1 =
      (μ.prod μ).real {p | -t < p.2 - p.1 ∧ p.2 - p.1 ≤ t} := fun t ht => by
    rw [← StochasticRisk.gap_sub_gap μ (by linarith : -t ≤ t), ← differenceCDF_eq_gap,
      claim_3_2_symmetric hμ]
    ring
  have h2 := difference_concentration μ hd
  rw [h1 _ (by linarith), h1 _ hd]
  refine (measureReal_mono fun p hp => abs_le.2 ⟨hp.1.le, hp.2⟩).trans (h2.trans ?_)
  exact mul_le_mul_of_nonneg_left
    (measureReal_mono fun p hp => ⟨(abs_lt.1 hp).1, (abs_lt.1 hp).2.le⟩) (by norm_num)

/-- **"When `X` is finite, all Fechnerian models can be written this way"** (as i.i.d. ARU models
with a positive density; Strzalecki, p. 37) **is false**: with three alternatives,
`ρ(x, y) = ρ(y, z) = 0.51` and `ρ(x, z) = 0.9` is Fechnerian, all probabilities are strictly between
zero and one, and no i.i.d. shocks with any density give these probabilities. -/
theorem claim_3_6_finite_printed_false : ∃ ρ : SCF (Fin 3), HasFechnerRep ρ ∧
    (∀ x y, 0 < ρ.binary x y ∧ ρ.binary x y < 1) ∧ ρ.binary 0 1 = 51 / 100 ∧
      ρ.binary 1 2 = 51 / 100 ∧ ρ.binary 0 2 = 9 / 10 ∧ ¬ HasIIDARU ρ := by
  let F : ℝ → ℝ := fun t =>
    1 / 2 + t / 100 + 38 / 100 * max (t - 1) 0 - 38 / 100 * max (-t - 1) 0
  have hF : StrictMono F := fun s t hst => by
    have h1 : max (s - 1) 0 ≤ max (t - 1) 0 := max_le_max (by linarith) le_rfl
    have h2 : max (-t - 1) 0 ≤ max (-s - 1) 0 := max_le_max (by linarith) le_rfl
    dsimp only [F]
    linarith
  have hsymm : ∀ t, F (-t) = 1 - F t := fun t => by
    dsimp only [F]
    rw [neg_neg]
    ring
  have h2 : F 2 = 9 / 10 := by norm_num [F]
  have h1 : F 1 = 51 / 100 := by norm_num [F]
  have h2' : F (-2) = 1 / 10 := by rw [hsymm, h2]; norm_num
  let v : Fin 3 → ℝ := ![2, 1, 0]
  have hv : ∀ x, 0 ≤ v x ∧ v x ≤ 2 := fun x => by fin_cases x <;> norm_num [v]
  have hpos : ∀ x y, 1 / 10 ≤ F (v x - v y) := fun x y => by
    rw [← h2']
    exact hF.monotone (by linarith [(hv x).1, (hv y).2])
  obtain ⟨ρ, hρ⟩ := exists_fechnerian v (hF.strictMonoOn _)
    (by rintro _ ⟨x, y, rfl⟩; linarith [hpos x y]) fun t _ => hsymm t
  have e1 : ρ.binary 0 1 = 51 / 100 := by rw [hρ.binary_eq, ← h1]; congr 1; norm_num [v]
  have e2 : ρ.binary 1 2 = 51 / 100 := by rw [hρ.binary_eq, ← h1]; congr 1; norm_num [v]
  have e3 : ρ.binary 0 2 = 9 / 10 := by rw [hρ.binary_eq, ← h2]; congr 1; norm_num [v]
  have hpos' : ∀ x y, 0 < ρ.binary x y := fun x y => by
    rw [hρ.binary_eq]
    linarith [hpos x y]
  refine ⟨ρ, ⟨v, F, hρ⟩, fun x y => ⟨hpos' x y, by linarith [hpos' y x, ρ.binary_add x y]⟩,
    e1, e2, e3, ?_⟩
  rintro ⟨Ω, m, P, μ, w, ε, h⟩
  have := h.iid.isProb
  have hμ := h.law_absolutelyContinuous 0
  rw [equation_3_3 h] at e1 e2 e3
  have hm := differenceCDF_mono μ
  -- the larger one of the two steps
  obtain ⟨d, hd1, hd2, hd3⟩ : ∃ d, differenceCDF μ d = 51 / 100 ∧ w 0 - w 1 ≤ d ∧
      w 1 - w 2 ≤ d := by
    rcases le_total (w 0 - w 1) (w 1 - w 2) with h3 | h3
    · exact ⟨_, e2, h3, le_rfl⟩
    · exact ⟨_, e1, le_rfl, h3⟩
  have hd : 0 < d := by
    by_contra! h3
    have h4 := hm h3
    rw [hd1, differenceCDF_zero hμ] at h4
    norm_num at h4
  have h5 := hm (by linarith : w 0 - w 2 ≤ 2 * d)
  have h6 := differenceCDF_concentration hμ hd
  rw [hd1] at h6
  rw [e3] at h5
  linarith

/-- **The claim of p. 37 is true for two alternatives**: if `X = {x, y}` and
`0 < ρ(x, y) < 1`, then `ρ` agrees on all pairs with an i.i.d. ARU model with normal shocks, which
have a positive density. -/
theorem claim_3_6_two_options {x y : X} (hX : ∀ z, z = x ∨ z = y) (h0 : 0 < ρ.binary x y)
    (h1 : ρ.binary x y < 1) : ∃ (v : X → ℝ) (τ : SCF X),
      IIDARURep (Measure.infinitePi fun _ : X => gaussianReal 0 1) (gaussianReal 0 1) v
        (fun e => e) τ ∧ PositiveDensity (gaussianReal 0 1) ∧
          ∀ a b, τ.binary a b = ρ.binary a b := by
  classical
  have hμ := positiveDensity_gaussian 0 (one_ne_zero (α := NNReal))
  have hsurj : ∀ q, 1 / 2 ≤ q → q < 1 → ∃ t, differenceCDF (gaussianReal 0 1) t = q := by
    intro q hq hq1
    obtain ⟨T, hT⟩ := ((tendsto_differenceCDF (gaussianReal 0 1)).eventually_const_le hq1).exists
    exact mem_range_of_exists_le_of_exists_ge (continuous_differenceCDF hμ.absolutelyContinuous)
      ⟨0, by rwa [differenceCDF_zero hμ.absolutelyContinuous]⟩ ⟨T, hT⟩
  obtain ⟨t, ht⟩ : ∃ t, differenceCDF (gaussianReal 0 1) t = ρ.binary x y := by
    rcases le_total (1 / 2) (ρ.binary x y) with h | h
    · exact hsurj _ h h1
    · obtain ⟨t, ht⟩ := hsurj (1 - ρ.binary x y) (by linarith) (by linarith)
      exact ⟨-t, by rw [claim_3_2_symmetric hμ.absolutelyContinuous, ht]; ring⟩
  by_cases hxy : x = y
  · have hall : ∀ a b : X, a = b := fun a b => by
      rcases hX a with rfl | rfl <;> rcases hX b with rfl | rfl <;> first | rfl | exact hxy |
        exact hxy.symm
    obtain ⟨τ, hτ, -⟩ := claim_3_6_iid_instance (fun _ : X => (0 : ℝ))
    exact ⟨_, τ, hτ, hμ, fun a b => by rw [hall a b, SCF.binary_self, SCF.binary_self]⟩
  · obtain ⟨τ, hτ, -⟩ := claim_3_6_iid_instance (fun z : X => if z = x then t else 0)
    have h2 : τ.binary x y = ρ.binary x y := by
      rw [equation_3_3 hτ, ← ht]
      simp only [Ne.symm hxy, ↓reduceIte, sub_zero]
    refine ⟨_, τ, hτ, hμ, fun a b => ?_⟩
    rcases hX a with rfl | rfl <;> rcases hX b with rfl | rfl
    · rw [SCF.binary_self, SCF.binary_self]
    · exact h2
    · rw [binary_swap τ b a, h2, binary_swap ρ b a]
    · rw [SCF.binary_self, SCF.binary_self]

/-- **The density has to be positive** in the claim that i.i.d. ARU is Fechnerian (Strzalecki,
p. 37): an i.i.d. ARU model whose shocks are bounded and have a density need not be Fechnerian. Here
the shocks are uniform on `[0, 1]` and the utilities are `10, 5, 0`, so that all choices are
deterministic. -/
theorem claim_3_6_positive_density_needed : ∃ ρ : SCF (Fin 3), HasIIDARU ρ ∧
    ¬ HasFechnerRep ρ := by
  let μ : Measure ℝ := volume.restrict (Set.Icc 0 1)
  have hμ : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  obtain ⟨ρ, h⟩ := exists_iidARU μ
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
    (![10, 5, 0] : Fin 3 → ℝ)
  refine ⟨ρ, ⟨_, _, _, _, _, _, h⟩, fun hF => ?_⟩
  have h1 : ∀ d : ℝ, 1 ≤ d → differenceCDF μ d = 1 := fun d hd =>
    StochasticRisk.gap_eq_one μ (a := 0) (b := 1) (by simp [μ]) (by linarith)
  have e1 : ρ.binary 0 1 = 1 := by rw [equation_3_3 h]; exact h1 _ (by norm_num)
  have e2 : ρ.binary 0 2 = 1 := by rw [equation_3_3 h]; exact h1 _ (by norm_num)
  have e3 : ρ.binary 1 2 = 1 := by rw [equation_3_3 h]; exact h1 _ (by norm_num)
  obtain ⟨v, hv⟩ := hasFechnerRep_iff.1 hF
  have h2 := hv.eq_iff.1 (e1.trans e2.symm)
  have h3 := hv.half_lt_iff.1 (by rw [e3]; norm_num : 1 / 2 < ρ.binary 1 2)
  linarith

end Strzalecki.FechnerTransitivity
