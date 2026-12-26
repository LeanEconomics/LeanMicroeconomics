/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEStochasticChoice.LogitModel
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.ProductMeasure
import StrzaleckiRandomUtility.IndependentShocks
import StrzaleckiRandomUtility.RandomUtilityForms

/-!
# Additive random utility

Strzalecki, *Stochastic Choice Theory*, Section 1.7 (pp. 15-17) and Appendix A.1 (p. 167):
Proposition 1.12, that random utility and additive random utility agree for a finite set `X`, with
shocks that have a density and all moments; logit (Definition 1.13); positivity (Axiom 1.14), which
follows from a positive density and cannot be refuted with finite data; and Example A.1, that
positivity does not imply a representation with a positive density.

In the proof of Proposition 1.12 the book takes a truncated normal distribution on each cone of
utilities with a given order. Here it is the uniform distribution on a unit cube inside the cone,
so that the shocks are even bounded.
-/

namespace Strzalecki.RandomUtility

open MeasureTheory ProbabilityTheory

universe u

variable {X : Type u}

/-! ### Proposition 1.12 -/

/-- An open unit cube of utility vectors that all have the order `o`. -/
def orderCube [Fintype X] (o : CE.StochasticChoice.StrictUtility X) : Set (X → ℝ) :=
  Set.univ.pi fun x => Set.Ioo ((o x : ℕ) : ℝ) ((o x : ℕ) + 1)

theorem measurableSet_orderCube [Fintype X] (o : CE.StochasticChoice.StrictUtility X) :
    MeasurableSet (orderCube o) := MeasurableSet.univ_pi fun _ => measurableSet_Ioo

theorem volume_orderCube [Fintype X] (o : CE.StochasticChoice.StrictUtility X) :
    volume (orderCube o) = 1 := by
  rw [orderCube, Real.volume_pi_Ioo]
  simp

/-- All utility vectors in the cube have the order `o`. -/
theorem le_iff_of_mem_orderCube [Fintype X] {o : CE.StochasticChoice.StrictUtility X}
    {e : X → ℝ} (he : e ∈ orderCube o) (x y : X) : e y ≤ e x ↔ o y ≤ o x := by
  have h : ∀ x, ((o x : ℕ) : ℝ) < e x ∧ e x < (o x : ℕ) + 1 := fun x => he x (Set.mem_univ x)
  have key : ∀ x y, o x < o y → e x < e y := by
    intro x y hxy
    have h1 : ((o x : ℕ) : ℝ) + 1 ≤ (o y : ℕ) := by exact_mod_cast hxy
    exact (h x).2.trans_le (h1.trans (h y).1.le)
  constructor
  · exact fun hle => not_lt.1 fun hlt => absurd hle (not_le.2 (key x y hlt))
  · intro hle
    rcases hle.lt_or_eq with hlt | heq
    · exact (key y x hlt).le
    · rw [o.injective heq]

/-- The mixture of the uniform distributions on the order cubes with weights `ν`. -/
noncomputable def cubeMixture [Fintype X] [DecidableEq X]
    (ν : CE.StochasticChoice.StrictUtility X → ℝ) : Measure (X → ℝ) :=
  ∑ o, ENNReal.ofReal (ν o) • volume.restrict (orderCube o)

theorem cubeMixture_apply [Fintype X] [DecidableEq X]
    (ν : CE.StochasticChoice.StrictUtility X → ℝ) (S : Set (X → ℝ)) :
    cubeMixture ν S = ∑ o, ENNReal.ofReal (ν o) * volume.restrict (orderCube o) S := by
  simp only [cubeMixture, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]

theorem cubeMixture_absolutelyContinuous [Fintype X] [DecidableEq X]
    (ν : CE.StochasticChoice.StrictUtility X → ℝ) : cubeMixture ν ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun S _ hS => ?_
  rw [cubeMixture_apply]
  refine Finset.sum_eq_zero fun o _ => ?_
  rw [Measure.absolutelyContinuous_restrict hS, mul_zero]

/-- The probability that `x` has the largest shock in `A`. -/
theorem cubeMixture_real [Fintype X] [DecidableEq X] {ν : CE.StochasticChoice.StrictUtility X → ℝ}
    (h0 : ∀ o, 0 ≤ ν o) (A : Finset X) (x : X) : (cubeMixture ν).real (utilityEvent A x) =
      ∑ o : CE.StochasticChoice.StrictUtility X with ∀ y ∈ A, o y ≤ o x, ν o := by
  have h1 : cubeMixture ν (utilityEvent A x) = ENNReal.ofReal
      (∑ o : CE.StochasticChoice.StrictUtility X with ∀ y ∈ A, o y ≤ o x, ν o) := by
    rw [cubeMixture_apply, ENNReal.ofReal_sum_of_nonneg fun o _ => h0 o, Finset.sum_filter]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [Measure.restrict_apply (measurableSet_utilityEvent A x)]
    by_cases hp : ∀ y ∈ A, o y ≤ o x
    · have h2 : utilityEvent A x ∩ orderCube o = orderCube o :=
        Set.inter_eq_right.2 fun e he y hy => (le_iff_of_mem_orderCube he x y).2 (hp y hy)
      rw [h2, volume_orderCube, mul_one, ite_eq_left hp]
    · have h2 : utilityEvent A x ∩ orderCube o = ∅ :=
        Set.eq_empty_of_forall_notMem fun e he =>
          hp fun y hy => (le_iff_of_mem_orderCube he.2 x y).1 (he.1 y hy)
      rw [h2, measure_empty, mul_zero, ite_eq_right hp]
  rw [measureReal_def, h1, ENNReal.toReal_ofReal (Finset.sum_nonneg fun o _ => h0 o)]

theorem isProbabilityMeasure_cubeMixture [Fintype X] [DecidableEq X]
    {ν : CE.StochasticChoice.StrictUtility X → ℝ}
    (h : CE.StochasticChoice.IsPreferenceDistribution ν) :
    IsProbabilityMeasure (cubeMixture ν) := by
  refine ⟨?_⟩
  rw [cubeMixture_apply]
  simp only [Measure.restrict_apply_univ, volume_orderCube, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun o _ => h.1 o, h.2, ENNReal.ofReal_one]

/-- **Proposition 1.12, the construction** (Strzalecki, p. 16). If `X` is finite and `ρ` has a
random utility representation, then `ρ` is represented by `v + ε` with `v = 0` and shocks `ε`
that have a joint density, are bounded, and so have all moments. -/
theorem proposition_1_12_moments [Fintype X] {ρ : SCF X} (h : HasRU ρ) :
    ∃ P : Measure (X → ℝ), ARURep P (fun _ => 0) (fun e => e) ρ ∧
      (∃ f : (X → ℝ) → ENNReal, Measurable f ∧ P = volume.withDensity f) ∧
      (∀ᵐ e ∂P, ∀ x, |e x| ≤ (Fintype.card X : ℝ)) ∧
      ∀ (x : X) (k : ℕ), Integrable (fun e => |e x| ^ k) P := by
  classical
  obtain ⟨ν, hν, hρ⟩ := (hasPreferenceRep_iff_hasRU ρ).2 h
  have := isProbabilityMeasure_cubeMixture hν
  have hac := cubeMixture_absolutelyContinuous ν
  have hbd : ∀ᵐ e ∂cubeMixture ν, ∀ x, |e x| ≤ (Fintype.card X : ℝ) := by
    rw [ae_iff, cubeMixture_apply]
    refine Finset.sum_eq_zero fun o _ => mul_eq_zero_of_right _ (ae_iff.1 ?_)
    filter_upwards [ae_restrict_mem (measurableSet_orderCube o)] with e he x
    have h1 : ((o x : ℕ) : ℝ) < e x ∧ e x < (o x : ℕ) + 1 := he x (Set.mem_univ x)
    have h2 : ((o x : ℕ) : ℝ) + 1 ≤ Fintype.card X := by exact_mod_cast (o x).isLt
    rw [abs_of_pos ((Nat.cast_nonneg _).trans_lt h1.1)]
    exact h1.2.le.trans h2
  refine ⟨cubeMixture ν, ⟨⟨this, ?_, fun A x hx => ?_⟩, ?_⟩, ?_, hbd, fun x k => ?_⟩
  · simp only [zero_add]
    exact measurable_id
  · rw [hρ A trivial x hx, ← cubeMixture_real hν.1]
    simp only [zero_add]
    rfl
  · rw [isSmooth_iff measurable_id', Measure.map_id']
    exact hac
  · exact ⟨_, Measure.measurable_rnDeriv _ _, (Measure.withDensity_rnDeriv_eq _ _ hac).symm⟩
  · refine Integrable.of_bound (C := (Fintype.card X : ℝ) ^ k)
      (by fun_prop : Measurable fun e : X → ℝ => |e x| ^ k).aestronglyMeasurable ?_
    filter_upwards [hbd] with e he
    rw [norm_pow, Real.norm_eq_abs, abs_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (he x) k

/-- **Proposition 1.12** (Strzalecki, p. 16): for a finite set `X`, `ρ` has a random utility
representation iff it has an additive random utility representation. -/
theorem proposition_1_12 [Finite X] (ρ : SCF X) : HasRU ρ ↔ HasARU ρ := by
  have := Fintype.ofFinite X
  refine ⟨fun h => ?_, HasARU.hasRU⟩
  obtain ⟨P, hP, -⟩ := proposition_1_12_moments h
  exact ⟨X → ℝ, inferInstance, P, _, _, hP⟩

/-- **A proper random utility `v + ε` need not have smooth shocks** (Strzalecki, p. 15): for a
nonempty finite set `X` every random utility model is represented by `v = 0` and shocks with
finitely many values. -/
theorem claim_1_7_discrete_shocks [Finite X] [Nonempty X] {ρ : SCF X} (h : HasRU ρ) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (ε : Ω → X → ℝ),
      RURep P (fun ω x => 0 + ε ω x) ρ ∧ IsProper P (fun ω x => 0 + ε ω x) ∧
        (Set.range ε).Finite ∧ ¬ IsSmooth P ε := by
  classical
  have := Fintype.ofFinite X
  obtain ⟨T, w, -, h0, h1, hρ⟩ := (claim_1_5_discrete ρ).1 h
  have h0' : ∀ s : T, 0 ≤ w s := fun s => h0 s s.2
  have hP := isProbabilityMeasure_finiteLaw h0' ((Finset.sum_coe_sort T w).trans h1)
  have hr : RURep (finiteLaw fun s : T => w s) (fun s x => 0 + s.1 x) ρ := by
    simp only [zero_add]
    refine ⟨hP, measurable_subtype_coe, fun A x hx => ?_⟩
    refine Eq.trans ?_ (finiteLaw_real_setOf h0' fun s : T => ∀ y ∈ A, s.1 y ≤ s.1 x).symm
    rw [hρ A x hx, Finset.sum_filter, Finset.sum_filter]
    exact (Finset.sum_coe_sort T fun u => if ∀ y ∈ A, u y ≤ u x then w u else 0).symm
  refine ⟨T, inferInstance, _, fun s => s.1, hr, hr.isProper, Set.finite_range _, fun hs => ?_⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  let F : T → ({x} : Finset X) → ℝ := fun s z => s.1 z
  have hF : Measurable F :=
    measurable_pi_iff.2 fun z => (measurable_pi_apply (z : X)).comp measurable_subtype_coe
  have hfin : (Set.range F).Finite := Set.finite_range F
  have : Nonempty ({x} : Finset X) := ⟨⟨x, Finset.mem_singleton_self x⟩⟩
  have h2 := hs {x} (hfin.measure_zero volume)
  rw [Measure.map_apply hF hfin.measurableSet, Set.preimage_range, measure_univ] at h2
  exact one_ne_zero h2

/-! ### Logit and probit -/

/-- **Definition 1.13** (Strzalecki, p. 16): `ρ` has a **logit** representation if it has an
additive random utility representation where the shocks `ε(x)` are independent with the type I
extreme value (Gumbel) distribution function `G(t) = exp(-exp(-t))`. -/
def HasLogitRep (ρ : SCF X) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (v : X → ℝ) (ε : Ω → X → ℝ),
    ARURep P v ε ρ ∧ iIndepFun (fun x ω => ε ω x) P ∧
      ∀ (x : X) (t : ℝ), P.real {ω | ε ω x ≤ t} = Real.exp (-Real.exp (-t))

/-- **Probit** (Strzalecki, p. 16): `ρ` has an additive random utility representation where the
joint distribution of the shocks on every finite set of alternatives is normal. -/
def HasProbitRep (ρ : SCF X) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (v : X → ℝ) (ε : Ω → X → ℝ),
    ARURep P v ε ρ ∧ ∀ A : Finset X, IsGaussian (P.map fun ω (x : A) => ε ω x)

/-- A shock with the distribution function of Definition 1.13 has the Gumbel distribution. -/
theorem map_eq_gumbel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {e : Ω → ℝ} (he : Measurable e)
    (h : ∀ t : ℝ, P.real {ω | e ω ≤ t} = Real.exp (-Real.exp (-t))) :
    P.map e = CE.StochasticChoice.gumbelMeasure 1 := by
  refine CE.StochasticChoice.eq_gumbel_of_cdf one_pos fun t => ?_
  rw [cdf_eq_real, map_measureReal_apply he measurableSet_Iic, neg_one_mul]
  exact h t

/-- **Independent Gumbel shocks are smooth**, so the requirement of a density in Definition 1.13 is
automatic; for a finite set `X` the density is everywhere positive. -/
theorem claim_1_7_gumbel_smooth {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ε : Ω → X → ℝ}
    (hind : iIndepFun (fun x ω => ε ω x) P) (hε : ∀ x, Measurable fun ω => ε ω x)
    (h : ∀ (x : X) (t : ℝ), P.real {ω | ε ω x ≤ t} = Real.exp (-Real.exp (-t))) :
    IsSmooth P ε ∧ ∀ _ : Fintype X, HasPositiveDensity P ε := by
  have := hind.isProbabilityMeasure
  have h1 : ∀ x, P.map (fun ω => ε ω x) = CE.StochasticChoice.gumbelMeasure 1 := fun x =>
    map_eq_gumbel (hε x) (h x)
  refine ⟨isSmooth_of_independent hind hε fun x => ?_, fun _ =>
    hasPositiveDensity_of_independent hind hε (fun x => ?_) fun x => ?_⟩
  · rw [h1]
    exact gumbel_absolutelyContinuous
  · rw [h1]
    exact gumbel_absolutelyContinuous
  · rw [h1]
    exact volume_absolutelyContinuous_gumbel

/-- **The logit formula** (Strzalecki, pp. 16, 29): in a logit representation with representative
utility `v`, `ρ(x, A) = e^{v(x)} / ∑_{y ∈ A} e^{v(y)}`. -/
theorem claim_1_7_logit_formula {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {v : X → ℝ}
    {ε : Ω → X → ℝ} {ρ : SCF X} (h : ARURep P v ε ρ) (hind : iIndepFun (fun x ω => ε ω x) P)
    (hG : ∀ (x : X) (t : ℝ), P.real {ω | ε ω x ≤ t} = Real.exp (-Real.exp (-t)))
    {A : Finset X} {x : X} (hx : x ∈ A) :
    ρ.P A x = Real.exp (v x) / ∑ y ∈ A, Real.exp (v y) := by
  have := h.ru.isProb
  have hε : ∀ x, Measurable fun ω => ε ω x := measurable_pi_iff.1 h.measurable
  rw [h.ru.prob_eq A x hx]
  exact CE.StochasticChoice.gumbel_choice_probability one_pos hind hε
    (fun x => map_eq_gumbel (hε x) (hG x)) v hx

/-- **Logit models exist** for every set `X` and every representative utility `v`. -/
theorem claim_1_7_logit_exists (v : X → ℝ) : ∃ ρ : SCF X, HasLogitRep ρ ∧
    ∀ A : Finset X, ∀ x ∈ A, ρ.P A x = Real.exp (v x) / ∑ y ∈ A, Real.exp (v y) := by
  have := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
  obtain ⟨hind, hlaw⟩ :=
    CE.StochasticChoice.canonical_shocks (X := X) (CE.StochasticChoice.gumbelMeasure 1)
  have hG : ∀ (x : X) (t : ℝ), (Measure.infinitePi fun _ : X =>
      CE.StochasticChoice.gumbelMeasure 1).real {e | e x ≤ t} = Real.exp (-Real.exp (-t)) := by
    intro x t
    have h1 := map_measureReal_apply (μ := Measure.infinitePi fun _ : X =>
      CE.StochasticChoice.gumbelMeasure 1) (measurable_pi_apply x) (measurableSet_Iic (a := t))
    rw [hlaw x, CE.StochasticChoice.gumbel_real_Iic one_pos, neg_one_mul] at h1
    exact h1.symm
  obtain ⟨ρ, hρ⟩ := exists_aruRep _ (ε := fun (e : X → ℝ) => e) measurable_id
    (claim_1_7_gumbel_smooth hind (fun x => measurable_pi_apply x) hG).1 v
  exact ⟨ρ, ⟨X → ℝ, inferInstance, _, v, _, hρ, hind, hG⟩, fun A x hx =>
    claim_1_7_logit_formula hρ hind hG hx⟩

/-! ### Positivity -/

/-- With a positive density every nonempty open set of shocks has positive probability. -/
theorem HasPositiveDensity.real_pos [Fintype X] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : Ω → X → ℝ} (h : HasPositiveDensity P ε) (hε : Measurable ε)
    {O : Set (X → ℝ)} (hO : IsOpen O) (hne : O.Nonempty) : 0 < P.real (ε ⁻¹' O) := by
  refine lt_of_le_of_ne measureReal_nonneg fun h0 => ?_
  rw [← map_measureReal_apply hε hO.measurableSet, eq_comm, measureReal_eq_zero_iff] at h0
  exact (hO.measure_pos volume hne).ne' ((hasPositiveDensity_iff.1 h).2 h0)

/-- **A positive density implies positivity** (Strzalecki, p. 16), for a finite set `X`. -/
theorem claim_1_7_positive_density [Fintype X] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : X → ℝ} {ε : Ω → X → ℝ} {ρ : SCF X} (h : ARURep P v ε ρ) (hd : HasPositiveDensity P ε) :
    Positivity ρ := by
  classical
  have := h.ru.isProb
  intro A x hx
  rw [h.ru.prob_eq A x hx]
  let O : Set (X → ℝ) := ⋂ y ∈ A.erase x, {e | v y + e y < v x + e x}
  have hO : IsOpen O := isOpen_biInter_finset fun y _ => isOpen_lt (by fun_prop) (by fun_prop)
  have hne : O.Nonempty := by
    refine ⟨fun z => (if z = x then 1 else 0) - v z, Set.mem_iInter₂.2 fun y hy => ?_⟩
    simp [Finset.ne_of_mem_erase hy]
  refine (hd.real_pos h.measurable hO hne).trans_le (measureReal_mono fun ω hω y hy => ?_)
  by_cases hyx : y = x
  · rw [hyx]
  · exact (Set.mem_iInter₂.1 hω y (Finset.mem_erase.2 ⟨hyx, hy⟩)).le

/-- **A positive density makes the choice probability strictly smaller in a larger menu**, the step
behind Example A.1 (Strzalecki, p. 167). -/
theorem claim_A_1_strict [Fintype X] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {v : X → ℝ}
    {ε : Ω → X → ℝ} {ρ : SCF X} (h : ARURep P v ε ρ) (hd : HasPositiveDensity P ε)
    {A B : Finset X} (hAB : A ⊂ B) {x : X} (hx : x ∈ A) : ρ.P B x < ρ.P A x := by
  classical
  have := h.ru.isProb
  have hsub := hAB.subset
  obtain ⟨w, hwB, hwA⟩ := Finset.exists_of_ssubset hAB
  have hwx : w ≠ x := fun he => hwA (he ▸ hx)
  have hU := h.ru.measurable
  let O : Set (X → ℝ) := (⋂ y ∈ A.erase x, {e | v y + e y < v x + e x}) ∩
    {e | v x + e x < v w + e w}
  have hO : IsOpen O := (isOpen_biInter_finset fun y _ =>
    isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))
  have hne : O.Nonempty := by
    refine ⟨fun z => (if z = x then 1 else if z = w then 2 else 0) - v z,
      Set.mem_iInter₂.2 fun y hy => ?_, ?_⟩
    · have h1 : y ≠ w := fun he => hwA (he ▸ Finset.mem_of_mem_erase hy)
      simp [Finset.ne_of_mem_erase hy, h1]
    · simp [hwx]
  have h1 := hd.real_pos h.measurable hO hne
  rw [h.ru.prob_eq A x hx, h.ru.prob_eq B x (hsub hx)]
  have hdis : Disjoint (argmaxEvent (fun ω x => v x + ε ω x) B x) (ε ⁻¹' O) :=
    Set.disjoint_left.2 fun ω hω hω' => absurd (hω w hwB) (not_le.2 hω'.2)
  have h2 := measureReal_union (μ := P) hdis (h.measurable hO.measurableSet)
  have h3 : argmaxEvent (fun ω x => v x + ε ω x) B x ∪ ε ⁻¹' O ⊆
      argmaxEvent (fun ω x => v x + ε ω x) A x := by
    rintro ω (hω | hω) y hy
    · exact hω y (hsub hy)
    · by_cases hyx : y = x
      · rw [hyx]
      · exact (Set.mem_iInter₂.1 hω.1 y (Finset.mem_erase.2 ⟨hyx, hy⟩)).le
  have h4 := measureReal_mono (μ := P) h3
  linarith

/-- **Positivity cannot be refuted by finite data** (Strzalecki, pp. 16-17; McFadden). Every
stochastic choice function is the uniform limit of functions that satisfy positivity. -/
theorem claim_1_7_positivity_approximation (ρ : SCF X) {η : ℝ} (hη : 0 < η) :
    ∃ τ : SCF X, Positivity τ ∧ ∀ (A : Finset X) (x : X), |τ.P A x - ρ.P A x| ≤ η := by
  let t : ℝ := min η 1
  have ht0 : 0 < t := lt_min hη one_pos
  have ht1 : t ≤ 1 := min_le_right _ _
  have hinv : ∀ (A : Finset X), 0 ≤ (A.card : ℝ)⁻¹ ∧ (A.card : ℝ)⁻¹ ≤ 1 := fun A =>
    ⟨inv_nonneg.2 (Nat.cast_nonneg _), Nat.cast_inv_le_one _⟩
  refine ⟨SCF.mk' (fun A x => (1 - t) * ρ.P A x + t * (A.card : ℝ)⁻¹)
    (fun A x _ => add_nonneg (mul_nonneg (by linarith) (ρ.nonneg A x))
      (mul_nonneg ht0.le (hinv A).1)) fun A hA => ?_, fun A x hx => ?_, fun A x => ?_⟩
  · have hc : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 hA).ne'
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ρ.sum_eq_one A hA, Finset.sum_const,
      nsmul_eq_mul]
    field_simp
    ring
  · rw [SCF.mk'_apply hx]
    have hc : 0 < (A.card : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (Finset.card_pos.2 ⟨x, hx⟩))
    have h1 : 0 ≤ (1 - t) * ρ.P A x := mul_nonneg (by linarith) (ρ.nonneg A x)
    have h2 := mul_pos ht0 hc
    linarith
  · by_cases hx : x ∈ A
    · rw [SCF.mk'_apply hx]
      have h1 : (1 - t) * ρ.P A x + t * (A.card : ℝ)⁻¹ - ρ.P A x =
          t * ((A.card : ℝ)⁻¹ - ρ.P A x) := by ring
      rw [h1, abs_mul, abs_of_pos ht0]
      have h2 : |(A.card : ℝ)⁻¹ - ρ.P A x| ≤ 1 := by
        rw [abs_le]
        have := ρ.nonneg A x
        have := ρ.le_one A x
        have := hinv A
        constructor <;> linarith
      calc t * |(A.card : ℝ)⁻¹ - ρ.P A x| ≤ t * 1 := mul_le_mul_of_nonneg_left h2 ht0.le
        _ ≤ η := by rw [mul_one]; exact min_le_left _ _
    · rw [CE.StochasticChoice.ChoiceProbabilities.eq_zero _ A x hx, ρ.eq_zero A x hx,
        sub_self, abs_zero]
      exact hη.le

/-- **Under positivity every finite sample has positive likelihood** (Strzalecki, p. 16): the
probability of the observations `x i ∈ A i`, `i = 1, …, n`, in independent choices is not zero. -/
theorem claim_1_7_likelihood_pos {ρ : SCF X} (h : Positivity ρ) {n : ℕ} (A : Fin n → Finset X)
    (x : Fin n → X) (hx : ∀ i, x i ∈ A i) : 0 < ∏ i, ρ.P (A i) (x i) :=
  Finset.prod_pos fun i _ => h (A i) (x i) (hx i)

/-- Conversely, if all samples of size one have positive likelihood, then positivity holds. -/
theorem claim_1_7_likelihood_iff (ρ : SCF X) : Positivity ρ ↔
    ∀ (n : ℕ) (A : Fin n → Finset X) (x : Fin n → X), (∀ i, x i ∈ A i) →
      0 < ∏ i, ρ.P (A i) (x i) := by
  refine ⟨fun h n A x hx => claim_1_7_likelihood_pos h A x hx, fun h A x hx => ?_⟩
  have h1 := h 1 (fun _ => A) (fun _ => x) fun _ => hx
  rwa [Fin.prod_univ_one] at h1

/-! ### Example A.1 -/

/-- The three strict preferences of **Example A.1** (Strzalecki, p. 167) on `{x, y, z} = {0, 1, 2}`:
`x ≻ y ≻ z`, `y ≻ x ≻ z` and `z ≻ x ≻ y`. -/
def exampleA1Order : Fin 3 → CE.StochasticChoice.StrictUtility (Fin 3) :=
  ![Equiv.swap 0 2, finRotate 3, Equiv.swap 0 1]

/-- The distribution of **Example A.1**: probability `1/3` for each of the three preferences. -/
noncomputable def exampleA1Law : CE.StochasticChoice.StrictUtility (Fin 3) → ℝ :=
  mixPreference (fun _ => 1 / 3) exampleA1Order

/-- The orders in **Example A.1**: `x ≻ y ≻ z`, `y ≻ x ≻ z` and `z ≻ x ≻ y`, each with probability
`1/3`; it is a distribution over strict preferences. -/
theorem example_A_1_law :
    (exampleA1Order 0 2 < exampleA1Order 0 1 ∧ exampleA1Order 0 1 < exampleA1Order 0 0) ∧
    (exampleA1Order 1 2 < exampleA1Order 1 0 ∧ exampleA1Order 1 0 < exampleA1Order 1 1) ∧
    (exampleA1Order 2 1 < exampleA1Order 2 0 ∧ exampleA1Order 2 0 < exampleA1Order 2 2) ∧
    (∀ i, exampleA1Law (exampleA1Order i) = 1 / 3) ∧
    CE.StochasticChoice.IsPreferenceDistribution exampleA1Law := by
  refine ⟨by decide, by decide, by decide, fun i => ?_,
    isPreferenceDistribution_mixPreference (fun _ => by norm_num) (by norm_num) _⟩
  have h : ∀ i j, exampleA1Order i = exampleA1Order j ↔ i = j := by decide
  simp only [exampleA1Law, mixPreference, h]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i)]

/-- The stochastic choice function of **Example A.1**. -/
noncomputable def exampleA1 : SCF (Fin 3) :=
  CE.StochasticChoice.inducedSystem exampleA1Law example_A_1_law.2.2.2.2

/-- **Example A.1** (Strzalecki, p. 167; Ricky Li). The stochastic choice function `exampleA1`
satisfies positivity and has an additive random utility representation, `z` is chosen from `{y, z}`
and from `{x, y, z}` with the same probability `1/3`, and there is no additive random utility
representation with an everywhere positive density. -/
theorem example_A_1 : Positivity exampleA1 ∧ HasARU exampleA1 ∧
    exampleA1.P {1, 2} 2 = 1 / 3 ∧ exampleA1.P {0, 1, 2} 2 = 1 / 3 ∧
    ¬ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (v : Fin 3 → ℝ)
        (ε : Ω → Fin 3 → ℝ), ARURep P v ε exampleA1 ∧ HasPositiveDensity P ε := by
  have hr := CE.StochasticChoice.inducedSystem_rationalizes exampleA1Law example_A_1_law.2.2.2.2
  have hP : ∀ A : Finset (Fin 3), ∀ x ∈ A, exampleA1.P A x =
      ∑ i with ∀ y ∈ A, exampleA1Order i y ≤ exampleA1Order i x, (1 / 3 : ℝ) := by
    intro A x hx
    refine (hr.2 A trivial x hx).trans ?_
    convert sum_mixPreference (fun _ => (1 / 3 : ℝ)) exampleA1Order fun o => ∀ y ∈ A, o y ≤ o x
    rfl
  have h1 : exampleA1.P {1, 2} 2 = 1 / 3 := by
    rw [hP _ _ (by decide), Finset.sum_const,
      show (Finset.univ.filter fun i : Fin 3 => ∀ y ∈ ({1, 2} : Finset (Fin 3)),
        exampleA1Order i y ≤ exampleA1Order i 2).card = 1 by decide, one_smul]
  have h2 : exampleA1.P {0, 1, 2} 2 = 1 / 3 := by
    rw [hP _ _ (by decide), Finset.sum_const,
      show (Finset.univ.filter fun i : Fin 3 => ∀ y ∈ ({0, 1, 2} : Finset (Fin 3)),
        exampleA1Order i y ≤ exampleA1Order i 2).card = 1 by decide, one_smul]
  refine ⟨fun A x hx => ?_, (proposition_1_12 _).1 ((hasPreferenceRep_iff_hasRU _).1 ⟨_, hr⟩),
    h1, h2, ?_⟩
  · have h3 : ∀ A : Finset (Fin 3), ∀ x ∈ A, ∃ i, ∀ y ∈ A,
        exampleA1Order i y ≤ exampleA1Order i x := by decide
    obtain ⟨i, hi⟩ := h3 A x hx
    rw [hP A x hx]
    exact Finset.sum_pos (fun _ _ => by norm_num) ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
  · rintro ⟨Ω, m, P, v, ε, h, hd⟩
    have h4 := claim_A_1_strict h hd (A := {1, 2}) (B := {0, 1, 2}) (by decide) (x := 2) (by decide)
    rw [h1, h2] at h4
    exact lt_irrefl _ h4

end Strzalecki.RandomUtility
