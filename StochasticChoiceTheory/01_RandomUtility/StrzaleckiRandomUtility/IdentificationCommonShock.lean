/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Covariance
import StrzaleckiRandomUtility.IdentificationAdditive

/-!
# A common shock does not change choice

Strzalecki, *Stochastic Choice Theory*, Section 2.4.2 (p. 28): Proposition 2.17, that adding a
random variable `η` that is the same for all alternatives to the shocks does not change the choice
probabilities, and the remark that independent shocks can in this way be made as correlated as we
want.

**Proposition 2.17 is false as printed**, because Definition 1.11 requires that the shocks have a
density and a common shock can destroy it: `η = -ε(x)` gives the shock zero to `x`
(`proposition_2_17_printed_false`). It is true for random utility without the requirement of a
density (`proposition_2_17_random_utility`), whenever the new shocks have a density
(`proposition_2_17_iff`), and in particular if `η` is independent of `ε` (`proposition_2_17`).
-/

namespace Strzalecki.RandomUtility

open MeasureTheory ProbabilityTheory

universe u

variable {X : Type u} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {v : X → ℝ} {ε : Ω → X → ℝ}
  {ρ : SCF X}

/-! ### Proposition 2.17 -/

/-- **Proposition 2.17 without the density** (Strzalecki, p. 28): if the random utility `v + ε`
represents `ρ`, then so does `v + ε'` with `ε'(x) = ε(x) + η`, for every random variable `η`. -/
theorem proposition_2_17_random_utility (h : RURep P (fun ω x => v x + ε ω x) ρ) {η : Ω → ℝ}
    (hη : Measurable η) : RURep P (fun ω x => v x + (ε ω x + η ω)) ρ := by
  have h1 := h.add_common hη
  have h2 : (fun ω x => v x + ε ω x + η ω) = fun ω x => v x + (ε ω x + η ω) := by
    funext ω x
    ring
  rwa [h2] at h1

/-- **Proposition 2.17, the exact condition** (Strzalecki, p. 28): if `ρ ∼ ARU(v, ε)`, then
`ρ ∼ ARU(v, ε + η)` iff the distribution of `ε + η` is smooth. -/
theorem proposition_2_17_iff (h : ARURep P v ε ρ) {η : Ω → ℝ} (hη : Measurable η) :
    ARURep P v (fun ω x => ε ω x + η ω) ρ ↔ IsSmooth P fun ω x => ε ω x + η ω :=
  ⟨fun h => h.smooth, fun hs => ⟨proposition_2_17_random_utility h.ru hη, hs⟩⟩

/-- **An independent common shock preserves smoothness.** -/
theorem IsSmooth.add_independent [IsProbabilityMeasure P] (hε : Measurable ε) (h : IsSmooth P ε)
    {η : Ω → ℝ} (hη : Measurable η) (hind : IndepFun ε η P) :
    IsSmooth P fun ω x => ε ω x + η ω := by
  intro A
  let r : (X → ℝ) → A → ℝ := fun e x => e x
  have hr : Measurable r := by fun_prop
  have h1 : Measurable fun ω => r (ε ω) := hr.comp hε
  have h2 : P.map (fun ω => (r (ε ω), η ω)) = (P.map fun ω => r (ε ω)).prod (P.map η) :=
    (indepFun_iff_map_prod_eq_prod_map_map h1.aemeasurable hη.aemeasurable).1
      (hind.comp hr measurable_id)
  let g : (A → ℝ) × ℝ → A → ℝ := fun p x => p.1 x + p.2
  have hg : Measurable g := by fun_prop
  have h3 : P.map (fun ω (x : A) => ε ω x + η ω) =
      ((P.map fun ω => r (ε ω)).prod (P.map η)).map g := by
    rw [← h2, Measure.map_map hg (h1.prodMk hη)]
    rfl
  rw [h3]
  refine Measure.AbsolutelyContinuous.mk fun S hS hS0 => ?_
  rw [Measure.map_apply hg hS, Measure.prod_apply_symm (hg hS)]
  refine (lintegral_congr fun t => ?_).trans lintegral_zero
  refine h A ?_
  exact (measure_preimage_add_right (volume : Measure (A → ℝ)) (fun _ => t) S).trans hS0

/-- **Proposition 2.17, corrected** (Strzalecki, p. 28): if `ρ ∼ ARU(v, ε)` and `η` is a random
variable that is independent of `ε`, then `ρ ∼ ARU(v, ε')` with `ε'(x) = ε(x) + η`. The set `X` is
arbitrary. -/
theorem proposition_2_17 (h : ARURep P v ε ρ) {η : Ω → ℝ} (hη : Measurable η)
    (hind : IndepFun ε η P) : ARURep P v (fun ω x => ε ω x + η ω) ρ := by
  have := h.ru.isProb
  exact (proposition_2_17_iff h hη).2 (h.smooth.add_independent h.measurable hη hind)

/-- **Proposition 2.17 is false as printed** (Strzalecki, p. 28), for every additive random utility
on a nonempty set `X`: there is a random variable `η` such that `ε + η` has no density, so that
`v + ε + η` is not an additive random utility in the sense of Definition 1.11. -/
theorem proposition_2_17_printed_false [Nonempty X] (h : ARURep P v ε ρ) :
    ∃ η : Ω → ℝ, Measurable η ∧ ¬ ARURep P v (fun ω x => ε ω x + η ω) ρ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have := h.ru.isProb
  refine ⟨fun ω => -ε ω x₀, (measurable_pi_iff.1 h.measurable x₀).neg, fun h' => ?_⟩
  have h1 : (fun ω (x : ({x₀} : Finset X)) => ε ω x + -ε ω x₀) = fun _ _ => 0 := by
    funext ω x
    rw [Finset.mem_singleton.1 x.2]
    ring
  have h2 := h'.smooth {x₀}
  rw [h1] at h2
  have : Nonempty ({x₀} : Finset X) := ⟨⟨x₀, Finset.mem_singleton_self x₀⟩⟩
  have h3 := h2 (measure_singleton (fun _ : ({x₀} : Finset X) => (0 : ℝ)))
  rw [Measure.map_apply measurable_const (measurableSet_singleton _)] at h3
  simp at h3

/-! ### Correlation -/

/-- **A common shock raises all covariances by its variance**: if `η` is independent of `ε`, then
`Cov(ε(x) + η, ε(y) + η) = Cov(ε(x), ε(y)) + Var(η)` for all `x`, `y`, also for `x = y`. -/
theorem claim_2_4_covariance [IsProbabilityMeasure P]
    (h2 : ∀ x, MemLp (fun ω => ε ω x) 2 P) {η : Ω → ℝ} (hη : Measurable η) (hη2 : MemLp η 2 P)
    (hind : IndepFun ε η P) (x y : X) :
    cov[fun ω => ε ω x + η ω, fun ω => ε ω y + η ω; P] =
      cov[fun ω => ε ω x, fun ω => ε ω y; P] + Var[η; P] := by
  have h3 : ∀ x, cov[fun ω => ε ω x, η; P] = 0 := fun x =>
    (hind.comp (measurable_pi_apply x) measurable_id).covariance_eq_zero (h2 x) hη2
  have h4 : ∀ x, (fun ω => ε ω x + η ω) = (fun ω => ε ω x) + η := fun _ => rfl
  rw [h4, h4, covariance_add_left (h2 x) hη2 ((h2 y).add hη2),
    covariance_add_right (h2 x) (h2 y) hη2, covariance_add_right hη2 (h2 y) hη2, h3,
    covariance_comm η, h3, covariance_self hη.aemeasurable]
  ring

/-- An additive random utility on a larger probability space. -/
theorem ARURep.prod (h : ARURep P v ε ρ) {Ω' : Type*} [MeasurableSpace Ω'] (Q : Measure Ω')
    [IsProbabilityMeasure Q] : ARURep (P.prod Q) v (fun ω x => ε ω.1 x) ρ := by
  have := h.ru.isProb
  have hm : MeasurePreserving (Prod.fst : Ω × Ω' → Ω) (P.prod Q) P := measurePreserving_fst
  refine ⟨⟨inferInstance, h.ru.measurable.comp measurable_fst, fun A x hx => ?_⟩, fun A => ?_⟩
  · rw [h.ru.prob_eq A x hx]
    exact (hm.measureReal_preimage
      (measurableSet_argmaxEvent h.ru.measurable A x).nullMeasurableSet).symm
  · have h1 : Measurable fun ω (x : A) => ε ω x :=
      measurable_pi_iff.2 fun x => measurable_pi_iff.1 h.measurable x
    have h2 : (P.prod Q).map (fun ω (x : A) => ε ω.1 x) = P.map fun ω (x : A) => ε ω x := by
      rw [← hm.map_eq, Measure.map_map h1 measurable_fst, hm.map_eq]
      rfl
    rw [h2]
    exact h.smooth A

/-- **Independent shocks can be made as correlated as we want** (Strzalecki, p. 28). Let
`ρ ∼ ARU(v, ε)` with independent shocks that have the same variance `σ² > 0`. For every
`r ∈ [0, 1)` there are a larger probability space and a common shock `η` such that
`ρ ∼ ARU(v, ε + η)` and any two of the new shocks have the correlation `r`. -/
theorem claim_2_4_common_shock (h : ARURep P v ε ρ) (hind : iIndepFun (fun x ω => ε ω x) P)
    (h2 : ∀ x, MemLp (fun ω => ε ω x) 2 P) {s : ℝ} (hs : 0 < s)
    (hvar : ∀ x, Var[fun ω => ε ω x; P] = s) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    ∃ (Q : Measure (Ω × ℝ)) (η : Ω × ℝ → ℝ), Measurable η ∧
      ARURep Q v (fun ω x => ε ω.1 x + η ω) ρ ∧
      (∀ x, 0 < Var[fun ω => ε ω.1 x + η ω; Q]) ∧
      ∀ x y, x ≠ y → cov[fun ω => ε ω.1 x + η ω, fun ω => ε ω.1 y + η ω; Q] /
        (√Var[fun ω => ε ω.1 x + η ω; Q] * √Var[fun ω => ε ω.1 y + η ω; Q]) = r := by
  have := h.ru.isProb
  have hr : 0 < 1 - r := by linarith
  have hw0 : 0 ≤ r * s / (1 - r) := by positivity
  let w : NNReal := ⟨r * s / (1 - r), hw0⟩
  let γ : Measure ℝ := gaussianReal 0 w
  let Q := P.prod γ
  have hA : ARURep Q v (fun ω x => ε ω.1 x) ρ := h.prod γ
  have hf : MeasurePreserving (Prod.fst : Ω × ℝ → Ω) Q P := measurePreserving_fst
  have hg : MeasurePreserving (Prod.snd : Ω × ℝ → ℝ) Q γ := measurePreserving_snd
  have hi : IndepFun (fun ω : Ω × ℝ => fun x => ε ω.1 x) Prod.snd Q :=
    indepFun_prod (X := ε) (Y := id) h.measurable measurable_id
  have hεx := fun x => measurable_pi_iff.1 h.measurable x
  have hL : ∀ x, MemLp (fun ω : Ω × ℝ => ε ω.1 x) 2 Q := fun x =>
    (h2 x).comp_measurePreserving hf
  have hLη : MemLp (Prod.snd : Ω × ℝ → ℝ) 2 Q :=
    (memLp_id_gaussianReal (μ := 0) (v := w) 2).comp_measurePreserving hg
  have hVη : Var[(Prod.snd : Ω × ℝ → ℝ); Q] = r * s / (1 - r) := by
    have h3 := variance_id_gaussianReal (μ := 0) (v := w)
    have h4 : Var[id; Q.map Prod.snd] = Var[id ∘ Prod.snd; Q] :=
      variance_map measurable_id.aemeasurable measurable_snd.aemeasurable
    rw [hg.map_eq] at h4
    exact h4.symm.trans h3
  have hVε : ∀ x, Var[fun ω : Ω × ℝ => ε ω.1 x; Q] = s := by
    intro x
    have h4 : Var[fun ω => ε ω x; Q.map Prod.fst] = Var[(fun ω => ε ω x) ∘ Prod.fst; Q] :=
      variance_map (hεx x).aemeasurable measurable_fst.aemeasurable
    rw [hf.map_eq, hvar] at h4
    exact h4.symm
  have hcov := claim_2_4_covariance (P := Q) (ε := fun ω x => ε ω.1 x) hL
    measurable_snd hLη hi
  have hV : ∀ x, Var[fun ω : Ω × ℝ => ε ω.1 x + ω.2; Q] = s / (1 - r) := by
    intro x
    have h3 := hcov x x
    have m1 : Measurable fun ω : Ω × ℝ => ε ω.1 x := (hεx x).comp measurable_fst
    have m2 : Measurable fun ω : Ω × ℝ => ε ω.1 x + ω.2 := m1.add measurable_snd
    rw [covariance_self m2.aemeasurable, covariance_self m1.aemeasurable, hVε, hVη] at h3
    rw [h3]
    field_simp
    ring
  have hpos : 0 < s / (1 - r) := div_pos hs hr
  refine ⟨Q, Prod.snd, measurable_snd, proposition_2_17 hA measurable_snd hi, fun x => ?_,
    fun x y hxy => ?_⟩
  · rw [hV]
    exact hpos
  · have h3 : cov[fun ω : Ω × ℝ => ε ω.1 x, fun ω => ε ω.1 y; Q] = 0 := by
      have h4 : IndepFun (fun ω : Ω × ℝ => ε ω.1 x) (fun ω : Ω × ℝ => ε ω.1 y) Q := by
        have h5 := hind.indepFun hxy
        rw [indepFun_iff_map_prod_eq_prod_map_map (hεx x).aemeasurable (hεx y).aemeasurable,
          ← hf.map_eq, Measure.map_map ((hεx x).prodMk (hεx y)) measurable_fst,
          Measure.map_map (hεx x) measurable_fst, Measure.map_map (hεx y) measurable_fst] at h5
        exact (indepFun_iff_map_prod_eq_prod_map_map
          ((hεx x).comp measurable_fst).aemeasurable
          ((hεx y).comp measurable_fst).aemeasurable).2 h5
      exact h4.covariance_eq_zero (hL x) (hL y)
    rw [hcov x y, h3, hVη, hV, hV, Real.mul_self_sqrt hpos.le]
    field_simp
    ring

/-- **The hypotheses of `claim_2_4_common_shock` hold for independent standard normal shocks**, on
every finite set `X` and for every `v`. -/
theorem claim_2_4_common_shock_instance [Finite X] (v : X → ℝ) :
    ∃ (P : Measure (X → ℝ)) (ρ : SCF X), ARURep P v (fun e => e) ρ ∧
      iIndepFun (fun (x : X) (e : X → ℝ) => e x) P ∧
      (∀ x, MemLp (fun e : X → ℝ => e x) 2 P) ∧ ∀ x, Var[fun e : X → ℝ => e x; P] = 1 := by
  have := Fintype.ofFinite X
  let γ : Measure ℝ := gaussianReal 0 1
  let P : Measure (X → ℝ) := Measure.pi fun _ => γ
  have hi : iIndepFun (fun (x : X) (e : X → ℝ) => e x) P :=
    iIndepFun_pi (X := fun _ => id) fun _ => measurable_id.aemeasurable
  have hm : ∀ x, MeasurePreserving (fun e : X → ℝ => e x) P γ := fun x =>
    measurePreserving_eval (fun _ => γ) x
  have hsm : IsSmooth P fun e : X → ℝ => e := by
    refine isSmooth_of_independent hi (fun x => measurable_pi_apply x) fun x => ?_
    rw [(hm x).map_eq]
    exact gaussianReal_absolutelyContinuous 0 one_ne_zero
  obtain ⟨ρ, hρ⟩ := exists_aruRep P (ε := fun e : X → ℝ => e) measurable_id hsm v
  refine ⟨P, ρ, hρ, hi, fun x => ?_, fun x => ?_⟩
  · exact (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving (hm x)
  · have h4 : Var[id; P.map fun e : X → ℝ => e x] = Var[id ∘ fun e : X → ℝ => e x; P] :=
      variance_map measurable_id.aemeasurable (measurable_pi_apply x).aemeasurable
    rw [(hm x).map_eq] at h4
    exact h4.symm.trans (variance_id_gaussianReal.trans NNReal.coe_one)

end Strzalecki.RandomUtility
