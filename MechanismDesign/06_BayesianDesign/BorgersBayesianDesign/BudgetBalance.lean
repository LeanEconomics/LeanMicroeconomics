/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianDesign.CommonPrior
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Ex ante and ex post budget balance with independent types

Börgers, *An Introduction to the Theory of Mechanism Design*, Proposition 6.3 (p. 118): if types are
independent, every ex ante budget balanced direct mechanism has an equivalent direct mechanism that
is ex post budget balanced. "Equivalent" has the meaning of p. 118: the same decision rule, and the
same expected payments for every type and every report.

* `proposition_6_3`: arbitrary type spaces, at least two agents. Independence is used in the form of
  Definition 6.1 only.
* `proposition_6_3_bic`: the new mechanism is Bayesian incentive-compatible if the old one is.
* `proposition_6_3_finite`: finitely many types, no assumption on the payments.
* `proposition_6_3_one_agent_false`: with one agent the claim is false.
-/

namespace Borgers.BayesianDesign

open MeasureTheory
open Krishna.InterdependentMechanisms (SignalLaw glue glue_self glue_ne)

variable {ι A : Type*} {Θ : ι → Type*} [Fintype ι] [DecidableEq ι]

/-- **Proposition 6.3** (Börgers, p. 118). Let types be independent and let there be at least two
agents. For every ex ante budget balanced direct mechanism there is an equivalent direct mechanism
that is ex post budget balanced. The payments are measurable and have the expectations that occur in
the definitions, and so do the new payments. -/
theorem proposition_6_3 [∀ i, MeasurableSpace (Θ i)] [Nontrivial ι]
    {μ : Measure ((i : ι) → Θ i)} [IsProbabilityMeasure μ]
    {β : (i : ι) → Θ i → Measure (Others Θ i)} (hμ : IsConditional μ β)
    (hI : TypesIndependent μ β) (q : ((i : ι) → Θ i) → A) {t : ι → ((i : ι) → Θ i) → ℝ}
    (htm : ∀ i, Measurable (t i)) (hti : ∀ i, Integrable (t i) μ) (ht : HasInterimPayments β t)
    (hBB : IsExAnteBB μ t) :
    ∃ t' : ι → ((i : ι) → Θ i) → ℝ, (∀ i, Measurable (t' i)) ∧ (∀ i, Integrable (t' i) μ) ∧
      HasInterimPayments β t' ∧ IsEquivalent β q t q t' ∧ IsExPostBB t' := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne ι
  let S : ((i : ι) → Θ i) → ℝ := fun θ => ∑ i, t i θ
  have hSm : Measurable S := Finset.measurable_fun_sum _ fun i _ => htm i
  have hSi : Integrable S μ := integrable_finsetSum _ fun i _ => hti i
  let Pa : Measure (Others Θ a) := μ.map (others a)
  let Pb : Measure (Others Θ b) := μ.map (others b)
  have hPa : IsProbabilityMeasure Pa :=
    (Measure.isProbabilityMeasure_map_iff (measurable_others a).aemeasurable).2 inferInstance
  have hPb : IsProbabilityMeasure Pb :=
    (Measure.isProbabilityMeasure_map_iff (measurable_others b).aemeasurable).2 inferInstance
  have hFm : StronglyMeasurable (Function.uncurry fun (r : Θ a) (o : Others Θ a) =>
      S (glue a r o)) := (hSm.comp (measurable_glue a)).stronglyMeasurable
  let D : Set (Θ a) := {r | Integrable (fun o => S (glue a r o)) Pa}
  have hD : MeasurableSet D := measurableSet_integrable hFm
  let g : Θ a → ℝ := fun r => ∫ o, S (glue a r o) ∂Pa
  have hgm : Measurable g := hFm.integral_prod_right.measurable
  -- the marginal distribution of the type of `a`
  let m : Measure (Θ a) := μ.map fun θ => θ a
  obtain ⟨h1, h2, h3⟩ := hμ.integral_eq a hSm hSi
  simp only [hI a] at h1 h2 h3
  have hDae : ∀ᵐ r ∂m, r ∈ D := h1
  have hgi : Integrable g m := h2
  have hg0 : ∫ r, g r ∂m = 0 := h3.symm.trans hBB
  let R : ((i : ι) → Θ i) → ℝ := {θ | θ a ∈ D}.indicator S
  have hDm : MeasurableSet {θ : (i : ι) → Θ i | θ a ∈ D} := measurable_pi_apply a hD
  have hRm : Measurable R := hSm.indicator hDm
  have hRi : Integrable R μ := hSi.indicator hDm
  have hga : Measurable fun θ : (i : ι) → Θ i => g (θ a) := hgm.comp (measurable_pi_apply a)
  have hgai : Integrable (fun θ : (i : ι) → Θ i => g (θ a)) μ :=
    (integrable_map_measure hgm.aestronglyMeasurable (measurable_pi_apply a).aemeasurable).1 hgi
  let c : ι → ((i : ι) → Θ i) → ℝ := fun i θ =>
    if i = a then g (θ a) - R θ else if i = b then R θ - S θ - g (θ a) else 0
  have hcm : ∀ i, Measurable (c i) := by
    intro i
    by_cases h : i = a
    · simp only [c, h, ↓reduceIte]; exact hga.sub hRm
    · by_cases h' : i = b
      · simp only [c, h', hab.symm, ↓reduceIte]; exact (hRm.sub hSm).sub hga
      · simp only [c, h, h', ↓reduceIte]; exact measurable_const
  have hci : ∀ i, Integrable (c i) μ := by
    intro i
    by_cases h : i = a
    · simp only [c, h, ↓reduceIte]; exact hgai.sub hRi
    · by_cases h' : i = b
      · simp only [c, h', hab.symm, ↓reduceIte]; exact (hRi.sub hSi).sub hgai
      · simp only [c, h, h', ↓reduceIte]; exact integrable_const _
  have hcs : ∀ θ, ∑ i, c i θ = -S θ := by
    intro θ
    have : ∀ i, c i θ = (if i = a then g (θ a) - R θ else 0) +
        if i = b then R θ - S θ - g (θ a) else 0 := by
      intro i
      by_cases h : i = a
      · subst h; simp [c, hab]
      · simp [c, h]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  -- the changes have interim expectation zero, for every type and every report
  have hc0 : ∀ i x r, Integrable (fun o => c i (glue i r o)) (β i x) ∧
      ∫ o, c i (glue i r o) ∂β i x = 0 := by
    intro i x r
    rw [hI i x]
    by_cases h : i = a
    · subst h
      by_cases hr : r ∈ D
      · have e : (fun o => c i (glue i r o)) = fun o => g r - S (glue i r o) := by
          funext o
          have : glue i r o ∈ {θ : (i : ι) → Θ i | θ i ∈ D} := by
            change glue i r o i ∈ D
            rwa [glue_self]
          simp only [c, ↓reduceIte, glue_self, R, Set.indicator_of_mem this]
        have hr' : Integrable (fun o => S (glue i r o)) Pa := hr
        rw [e]
        refine ⟨(integrable_const _).sub hr', ?_⟩
        rw [integral_sub (integrable_const _) hr', integral_const, probReal_univ, one_smul]
        exact sub_self _
      · have e : (fun o => c i (glue i r o)) = fun _ => 0 := by
          funext o
          have h4 : glue i r o ∉ {θ : (i : ι) → Θ i | θ i ∈ D} := by
            change glue i r o i ∉ D
            rwa [glue_self]
          have h5 : g r = 0 := integral_undef hr
          simp only [c, ↓reduceIte, glue_self, R, Set.indicator_of_notMem h4, h5, sub_zero]
        rw [e]
        exact ⟨integrable_const _, integral_zero _ _⟩
    · by_cases h' : i = b
      · subst h'
        have hev : Measurable fun o : Others Θ i => o ⟨a, hab⟩ :=
          measurable_pi_apply (⟨a, hab⟩ : {j // j ≠ i})
        have hm : Pb.map (fun o : Others Θ i => o ⟨a, hab⟩) = m := by
          rw [Measure.map_map hev (measurable_others i)]
          rfl
        have h4 : ∀ᵐ o ∂Pb, o ⟨a, hab⟩ ∈ D := by
          have : ∀ᵐ r ∂Pb.map (fun o : Others Θ i => o ⟨a, hab⟩), r ∈ D := hm ▸ hDae
          exact ae_of_ae_map hev.aemeasurable this
        have h5 : (fun o => c i (glue i r o)) =ᵐ[Pb] fun o => -g (o ⟨a, hab⟩) := by
          filter_upwards [h4] with o ho
          have e1 : glue i r o a = o ⟨a, hab⟩ := glue_ne i r o ⟨a, hab⟩
          have h6 : glue i r o ∈ {θ : (i : ι) → Θ i | θ a ∈ D} := by
            change glue i r o a ∈ D
            rwa [e1]
          simp only [c, h, ↓reduceIte, R, Set.indicator_of_mem h6, e1]
          ring
        have h6 : Integrable (fun o : Others Θ i => g (o ⟨a, hab⟩)) Pb := by
          have : Integrable g (Pb.map fun o : Others Θ i => o ⟨a, hab⟩) := hm ▸ hgi
          exact (integrable_map_measure hgm.aestronglyMeasurable hev.aemeasurable).1 this
        refine ⟨(integrable_congr h5).2 h6.neg, ?_⟩
        refine (integral_congr_ae h5).trans ?_
        rw [integral_neg, ← integral_map hev.aemeasurable hgm.aestronglyMeasurable, hm, hg0,
          neg_zero]
      · have e : (fun o => c i (glue i r o)) = fun _ => 0 := by
          funext o; simp [c, h, h']
        rw [e]
        exact ⟨integrable_const _, integral_zero _ _⟩
  refine ⟨fun i θ => t i θ + c i θ, fun i => (htm i).add (hcm i), fun i => (hti i).add (hci i),
    fun i x r => (ht i x r).add (hc0 i x r).1, ⟨rfl, fun i x r => ?_⟩, fun θ => ?_⟩
  · rw [interimPayment, integral_add (ht i x r) (hc0 i x r).1, (hc0 i x r).2, add_zero]
    rfl
  · rw [Finset.sum_add_distrib, hcs]
    exact add_neg_cancel _

/-- Proposition 6.3 for incentive-compatible mechanisms (Börgers, p. 118): with independent types an
ex ante budget balanced and Bayesian incentive-compatible mechanism has an equivalent one which is
ex post budget balanced, Bayesian incentive-compatible, and individually rational for the same
outside options. -/
theorem proposition_6_3_bic [∀ i, MeasurableSpace (Θ i)] [MeasurableSpace A] [Nontrivial ι]
    {μ : Measure ((i : ι) → Θ i)} [IsProbabilityMeasure μ]
    {β : (i : ι) → Θ i → Measure (Others Θ i)} (hμ : IsConditional μ β)
    (hI : TypesIndependent μ β) {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
    {t : ι → ((i : ι) → Θ i) → ℝ} (hu : HasInterimUtility β u q)
    (htm : ∀ i, Measurable (t i)) (hti : ∀ i, Integrable (t i) μ) (ht : HasInterimPayments β t)
    (hBB : IsExAnteBB μ t) (hB : IsBIC β u q t) :
    ∃ t' : ι → ((i : ι) → Θ i) → ℝ, IsEquivalent β q t q t' ∧ IsExPostBB t' ∧ IsBIC β u q t' ∧
      ∀ α : ι → ProbabilityMeasure A, IsIR β u q t α → IsIR β u q t' α := by
  obtain ⟨t', -, -, h3, h4, h5⟩ := proposition_6_3 hμ hI q htm hti ht hBB
  exact ⟨t', h4, h5, (h4.isBIC_iff hu ht h3).2 hB, fun α =>
    (h4.isInterimEquivalent.isIR_iff hu ht h3 α).2⟩

/-- **Proposition 6.3** (Börgers, p. 118) for finitely many types that all have positive
probability: nothing is assumed about the payments. -/
theorem proposition_6_3_finite [∀ i, Fintype (Θ i)] [Nontrivial ι] {P : SignalLaw Θ}
    (hP : ∀ i x, 0 < P.marginal i x) (hI : TypesIndependentFin P) (q : ((i : ι) → Θ i) → A)
    {t : ι → ((i : ι) → Θ i) → ℝ} (hBB : IsExAnteBBFin P t) :
    ∃ t' : ι → ((i : ι) → Θ i) → ℝ, IsEquivalentFin P q t q t' ∧ IsExPostBB t' := by
  let _ : ∀ i, MeasurableSpace (Θ i) := fun _ => ⊤
  have hs : ∀ i, MeasurableSingletonClass (Θ i) := fun _ => ⟨fun _ => trivial⟩
  have hc := isConditional_finite hP
  have hp : IsProbabilityMeasure (priorMeasure P) := by
    classical
    refine ⟨?_⟩
    rw [priorMeasure_apply]
    simp only [Set.mem_univ, ↓reduceIte]
    rw [← ENNReal.ofReal_sum_of_nonneg fun θ _ => P.nonneg θ, P.total, ENNReal.ofReal_one]
  obtain ⟨t', -, -, -, h4, h5⟩ := proposition_6_3 hc (typesIndependentFin_iff.1 hI) q
    (fun i => measurable_of_finite (t i))
    (fun i => integrable_finsetSum_measure.2 fun _ _ =>
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    (fun i x r => integrable_beliefMeasure i x _) (isExAnteBBFin_iff.1 hBB)
  exact ⟨t', isEquivalentFin_iff.2 h4, h5⟩

/-- One agent with two equally likely types. -/
noncomputable def soloLaw : SignalLaw fun _ : Unit => Bool where
  p := fun _ => 1 / 2
  nonneg := fun _ => by norm_num
  total := by simp

theorem soloLaw_marginal (x : Bool) : soloLaw.marginal () x ≠ 0 := by
  simp [SignalLaw.marginal, soloLaw]

/-- **Proposition 6.3 needs two agents** (Börgers, p. 118). A single agent with two equally likely
types pays `1` with one type and receives `1` with the other. The types are independent and the
mechanism is ex ante budget balanced, but no equivalent mechanism is ex post budget balanced. -/
theorem proposition_6_3_one_agent_false :
    TypesIndependentFin soloLaw ∧
      IsExAnteBBFin soloLaw (fun _ θ => if θ () = true then 1 else -1) ∧
      ¬ ∃ t' : Unit → (Unit → Bool) → ℝ, IsEquivalentFin soloLaw (fun _ => ())
        (fun _ θ => if θ () = true then 1 else -1) (fun _ => ()) t' ∧ IsExPostBB t' := by
  refine ⟨fun i x o => ?_, ?_, ?_⟩
  · have : soloLaw.beliefs i x o = soloLaw.p (glue i x o) / soloLaw.marginal i x := rfl
    rw [this]
    simp [SignalLaw.marginal, soloLaw]
  · have h1 : ∀ θ : Unit → Bool, soloLaw.p θ * ∑ _i : Unit, (if θ () = true then (1 : ℝ) else -1) =
        if θ () = true then 1 / 2 else -(1 / 2) := by
      intro θ
      simp only [soloLaw, Finset.univ_unique, Finset.sum_singleton]
      split_ifs <;> norm_num
    rw [IsExAnteBBFin, Finset.sum_congr rfl fun θ _ => h1 θ,
      ← (Equiv.funUnique Unit Bool).symm.sum_comp]
    simp
  · rintro ⟨t', h1, h2⟩
    have h3 := h1.2 () true true
    have h4 : ∀ θ, t' () θ = 0 := fun θ => by simpa using h2 θ
    simp only [h4, glue_self, ↓reduceIte] at h3
    rw [interimMean_const (soloLaw_marginal true), interimMean_const (soloLaw_marginal true)] at h3
    exact zero_ne_one h3

end Borgers.BayesianDesign
