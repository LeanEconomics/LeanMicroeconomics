/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianExamples.InterimMechanism

/-!
# Ex ante and ex post budget balance

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 3.3.3 (pp. 47-49).

* The payments have to cover a cost `C θ` that depends on the types. For the public good of Section
  3.3 the cost is `c q(θ)`, for bilateral trade (Section 3.4) it is `0`.
* `IsExPostBalanced` (Definition 3.5), `IsExAnteBalanced` (Definition 3.6), `IsEquivalent`
  (Definition 3.7); equivalent mechanisms are incentive compatible, or individually rational,
  together (`claim_3_3_equivalent_isIC`, `claim_3_3_equivalent_isIR`).
* `balancedMechanism K D C a b`: the construction (3.18), (3.19) of the book, in which agent `a`
  covers the unexpected part of the deficit and agent `b` insures her.
* `proposition_3_6`: every ex ante balanced mechanism with at least two agents has an equivalent ex
  post balanced one. `proposition_3_6_exact` gives the sum of the new payments at every `θ`.
* `proposition_3_6_one_agent_false`: with one agent the claim is false.

The conditional expectation of the deficit given agent `a`'s type exists for almost every type only.
At the remaining types agent `b` pays the whole deficit.
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Definitions 3.5-3.7 -/

omit [DecidableEq ι] in
/-- **Definition 3.5** (Börgers, p. 47), for a cost `C`: the payments cover the cost at every
profile of possible types. -/
def IsExPostBalanced (D : ι → TypeDensity) (K : DirectMechanism ι) (C : (ι → ℝ) → ℝ) : Prop :=
  ∀ θ, IsProfile D θ → C θ ≤ ∑ i, K.t θ i

omit [DecidableEq ι] in
/-- **Definition 3.6** (Börgers, p. 48), for a cost `C`: the expected payments cover the expected
cost. -/
def IsExAnteBalanced (D : ι → TypeDensity) (K : DirectMechanism ι) (C : (ι → ℝ) → ℝ) : Prop :=
  ∫ θ, C θ ∂prior D ≤ ∫ θ, ∑ i, K.t θ i ∂prior D

/-- **Definition 3.7** (Börgers, p. 48): the two mechanisms have the same decision rule and every
report of every agent leads to the same expected payment in both. Types are independent, so that the
expected payment does not depend on the true type of the agent. -/
def IsEquivalent (D : ι → TypeDensity) (K K' : DirectMechanism ι) : Prop :=
  K'.q = K.q ∧ ∀ i, ∀ z ∈ Set.Icc (D i).lo (D i).hi, K'.T D i z = K.T D i z

variable {K K' : DirectMechanism ι} {D : ι → TypeDensity} {C : (ι → ℝ) → ℝ}

/-- The expectation of the sum of the payments is `K.revenue D`. -/
theorem integral_sum_payments (hK : K.IsAdmissible D) : ∫ θ, ∑ i, K.t θ i ∂prior D = K.revenue D :=
  integral_finsetSum _ fun i _ => hK.integrable_t i

theorem isExAnteBalanced_iff (hK : K.IsAdmissible D) :
    IsExAnteBalanced D K C ↔ ∫ θ, C θ ∂prior D ≤ K.revenue D := by
  rw [IsExAnteBalanced, integral_sum_payments hK]

/-- "Clearly, ex post budget balance implies ex ante budget balance" (Börgers, p. 48). -/
theorem claim_3_3_expost_imp_exante (hK : K.IsAdmissible D) (hC : Integrable C (prior D))
    (h : IsExPostBalanced D K C) : IsExAnteBalanced D K C :=
  integral_mono_ae hC (integrable_finsetSum _ fun i _ => hK.integrable_t i)
    ((ae_isProfile D).mono fun θ hθ => h θ hθ)

theorem IsEquivalent.symm (h : IsEquivalent D K K') : IsEquivalent D K' K :=
  ⟨h.1.symm, fun i z hz => (h.2 i z hz).symm⟩

theorem IsEquivalent.Q_eq (h : IsEquivalent D K K') (i : ι) (z : ℝ) : K'.Q D i z = K.Q D i z := by
  rw [DirectMechanism.Q, DirectMechanism.Q, h.1]

theorem IsEquivalent.U_eq (h : IsEquivalent D K K') {i : ι} {z : ℝ}
    (hz : z ∈ Set.Icc (D i).lo (D i).hi) : K'.U D i z = K.U D i z := by
  rw [DirectMechanism.U, DirectMechanism.U, h.Q_eq, h.2 i z hz]

/-- Börgers, p. 48: a mechanism that is equivalent to an incentive compatible mechanism is incentive
compatible. -/
theorem claim_3_3_equivalent_isIC (h : IsEquivalent D K K') : K'.IsIC D ↔ K.IsIC D := by
  rw [DirectMechanism.isIC_iff_forall, DirectMechanism.isIC_iff_forall]
  refine forall_congr' fun i => forall₂_congr fun x hx => forall₂_congr fun z hz => ?_
  rw [h.Q_eq, h.2 i z hz, h.U_eq hx]

/-- Börgers, p. 48: a mechanism that is equivalent to an individually rational mechanism is
individually rational. -/
theorem claim_3_3_equivalent_isIR (h : IsEquivalent D K K') : K'.IsIR D ↔ K.IsIR D := by
  rw [DirectMechanism.isIR_iff_forall, DirectMechanism.isIR_iff_forall]
  refine forall_congr' fun i => forall₂_congr fun x hx => ?_
  rw [h.U_eq hx]

/-- Equivalent mechanisms have the same expected payments of every agent. -/
theorem IsEquivalent.integral_t_eq (h : IsEquivalent D K K') (hK : K.IsAdmissible D)
    (hK' : K'.IsAdmissible D) (i : ι) : ∫ θ, K'.t θ i ∂prior D = ∫ θ, K.t θ i ∂prior D := by
  rw [(DirectMechanism.integral_t_eq_interim hK i).2,
    (DirectMechanism.integral_t_eq_interim hK' i).2]
  refine integral_congr_ae ?_
  filter_upwards [ae_type_mem (D i)] with x hx using h.2 i x hx

theorem IsEquivalent.revenue_eq (h : IsEquivalent D K K') (hK : K.IsAdmissible D)
    (hK' : K'.IsAdmissible D) : K'.revenue D = K.revenue D :=
  Finset.sum_congr rfl fun i _ => h.integral_t_eq hK hK' i

/-! ### The construction -/

omit [DecidableEq ι] in
/-- The ex post deficit `C(θ) - ∑_i t_i(θ)`. -/
def deficit (K : DirectMechanism ι) (C : (ι → ℝ) → ℝ) (θ : ι → ℝ) : ℝ := C θ - ∑ i, K.t θ i

/-- The unexpected part of the deficit for agent `a`: the deficit minus its expectation conditional
on her type, wherever this expectation exists. -/
noncomputable def deficitNews (K : DirectMechanism ι) (D : ι → TypeDensity) (C : (ι → ℝ) → ℝ)
    (a : ι) : (ι → ℝ) → ℝ :=
  {θ | Integrable (fun y => deficit K C (Function.update y a (θ a))) (prior D)}.indicator
    fun θ => deficit K C θ - ∫ y, deficit K C (Function.update y a (θ a)) ∂prior D

/-- **(3.18)** and **(3.19)** (Börgers, pp. 48-49): agent `a` pays in addition the unexpected part
of the deficit, agent `b` the part that is expected given agent `a`'s type; an ex ante surplus stays
with the designer. -/
noncomputable def balancedMechanism (K : DirectMechanism ι) (D : ι → TypeDensity)
    (C : (ι → ℝ) → ℝ) (a b : ι) : DirectMechanism ι where
  q := K.q
  t θ i := K.t θ i + (if i = a then deficitNews K D C a θ else 0) +
    if i = b then deficit K C θ - deficitNews K D C a θ - ∫ y, deficit K C y ∂prior D else 0

variable {K : DirectMechanism ι} {D : ι → TypeDensity} {C : (ι → ℝ) → ℝ}

omit [DecidableEq ι] in
theorem measurable_deficit (hK : ∀ i, Measurable fun θ => K.t θ i) (hC : Measurable C) :
    Measurable (deficit K C) := hC.sub (Finset.measurable_fun_sum _ fun i _ => hK i)

theorem measurable_deficitNews (h : Measurable (deficit K C)) (a : ι) :
    Measurable (deficitNews K D C a) := by
  have := isProbabilityMeasure_prior D
  have h1 : StronglyMeasurable
      (Function.uncurry fun (z : ℝ) y => deficit K C (Function.update y a z)) :=
    (h.comp (measurable_replace a)).stronglyMeasurable
  refine Measurable.indicator (h.sub ?_) ?_
  · exact h1.integral_prod_right.measurable.comp (measurable_pi_apply a)
  · exact (measurableSet_integrable h1).preimage (measurable_pi_apply a)

/-- Agent `a` expects the news to be zero, whatever she reports. -/
theorem deficitNews_interim (K : DirectMechanism ι) (D : ι → TypeDensity) (C : (ι → ℝ) → ℝ)
    (a : ι) (z : ℝ) :
    Integrable (fun y => deficitNews K D C a (Function.update y a z)) (prior D) ∧
      ∫ y, deficitNews K D C a (Function.update y a z) ∂prior D = 0 := by
  have := isProbabilityMeasure_prior D
  by_cases h : Integrable (fun y => deficit K C (Function.update y a z)) (prior D)
  · have e : (fun y => deficitNews K D C a (Function.update y a z)) = fun y =>
        deficit K C (Function.update y a z) -
          ∫ y, deficit K C (Function.update y a z) ∂prior D := by
      funext y
      rw [deficitNews, Set.indicator_of_mem (by simpa using h)]
      simp
    rw [e]
    refine ⟨h.sub (integrable_const _), ?_⟩
    rw [integral_sub h (integrable_const _)]
    simp
  · have e : (fun y => deficitNews K D C a (Function.update y a z)) = fun _ => 0 := by
      funext y
      rw [deficitNews, Set.indicator_of_notMem (by simpa using h)]
    rw [e]
    simp

/-- The remaining part of the deficit is almost surely a function of agent `a`'s type. -/
theorem deficit_sub_news (h : Integrable (deficit K C) (prior D)) (a : ι) :
    ∀ᵐ z ∂(D a).measure, ∀ θ : ι → ℝ, θ a = z → deficit K C θ - deficitNews K D C a θ =
      ∫ y, deficit K C (Function.update y a z) ∂prior D := by
  have := isProbabilityMeasure_prior D
  have := (D a).isProbabilityMeasure
  have h1 : ∀ᵐ z ∂(D a).measure,
      Integrable (fun y => deficit K C (Function.update y a z)) (prior D) :=
    ((measurePreserving_replace D a).integrable_comp_of_integrable h).prod_right_ae
  filter_upwards [h1] with z hz θ hθ
  subst hθ
  rw [deficitNews, Set.indicator_of_mem (by simpa using hz)]
  ring

/-- Agent `b` expects to pay the ex ante deficit in addition, whatever he reports. -/
theorem deficit_sub_news_interim (h : Integrable (deficit K C) (prior D)) {a b : ι} (hab : a ≠ b)
    (z : ℝ) :
    Integrable (fun y => deficit K C (Function.update y b z) -
        deficitNews K D C a (Function.update y b z)) (prior D) ∧
      ∫ y, (deficit K C (Function.update y b z) -
        deficitNews K D C a (Function.update y b z)) ∂prior D = ∫ y, deficit K C y ∂prior D := by
  have h1 := integral_prior_eq_interim D a h
  have h2 : (fun y => deficit K C (Function.update y b z) -
      deficitNews K D C a (Function.update y b z)) =ᵐ[prior D]
        fun y => ∫ x, deficit K C (Function.update x a (y a)) ∂prior D := by
    filter_upwards [ae_prior_of_ae D (deficit_sub_news h a)] with y hy
    exact hy _ (Function.update_of_ne hab _ _)
  have h3 := (measurePreserving_type D a).integrable_comp_of_integrable h1.1
  refine ⟨h3.congr h2.symm, ?_⟩
  rw [integral_congr_ae h2, h1.2, ← (measurePreserving_type D a).map_eq, integral_map
    (measurable_pi_apply a).aemeasurable]
  rw [(measurePreserving_type D a).map_eq]
  exact h1.1.aestronglyMeasurable

/-- **Proposition 3.6, exact form** (Börgers, pp. 48-49). For two agents `a ≠ b` the mechanism
`balancedMechanism K D C a b` is admissible and equivalent to `K`; at every `θ` its payments add up
to the cost plus the ex ante surplus of `K`; and the payments of the other agents are unchanged. -/
theorem proposition_3_6_exact (hK : K.IsAdmissible D) (hCm : Measurable C)
    (hC : Integrable C (prior D)) {a b : ι} (hab : a ≠ b) :
    (balancedMechanism K D C a b).IsAdmissible D ∧
      IsEquivalent D K (balancedMechanism K D C a b) ∧
      (∀ θ, ∑ i, (balancedMechanism K D C a b).t θ i =
        C θ + (K.revenue D - ∫ θ, C θ ∂prior D)) ∧
      ∀ θ i, i ≠ a → i ≠ b → (balancedMechanism K D C a b).t θ i = K.t θ i := by
  have := isProbabilityMeasure_prior D
  have hdm := measurable_deficit hK.measurable_t hCm
  have hsum := integrable_finsetSum Finset.univ fun i _ => hK.integrable_t i
  have hdi : Integrable (deficit K C) (prior D) := hC.sub hsum
  have hm : ∫ y, deficit K C y ∂prior D = ∫ θ, C θ ∂prior D - K.revenue D := by
    simp only [deficit]
    rw [integral_sub hC hsum, integral_sum_payments hK]
  have hnm := measurable_deficitNews (D := D) hdm a
  have hni : Integrable (deficitNews K D C a) (prior D) := by
    have h1 := integral_prior_eq_interim D a hdi
    have h3 := (measurePreserving_type D a).integrable_comp_of_integrable h1.1
    refine (hdi.sub h3).congr ?_
    filter_upwards [ae_prior_of_ae D (deficit_sub_news hdi a)] with y hy
    have := hy y rfl
    simp only [Pi.sub_apply, Function.comp_apply]
    linarith
  have hT : ∀ i, ∀ z ∈ Set.Icc (D i).lo (D i).hi,
      Integrable (fun y => (balancedMechanism K D C a b).t (Function.update y i z) i) (prior D) ∧
        (balancedMechanism K D C a b).T D i z = K.T D i z := by
    intro i z hz
    have h0 := hK.interim_t i z hz
    by_cases h1 : i = a
    · subst h1
      obtain ⟨h2, h3⟩ := deficitNews_interim K D C i z
      simp only [DirectMechanism.T, balancedMechanism, ↓reduceIte, hab, add_zero]
      exact ⟨h0.add h2, by rw [integral_add h0 h2, h3, add_zero]⟩
    by_cases h2 : i = b
    · subst h2
      obtain ⟨h3, h4⟩ := deficit_sub_news_interim hdi hab z
      simp only [DirectMechanism.T, balancedMechanism, ↓reduceIte, h1, add_zero]
      have h5 : Integrable (fun y => deficit K C (Function.update y i z) -
          deficitNews K D C a (Function.update y i z) - ∫ y, deficit K C y ∂prior D) (prior D) :=
        h3.sub (integrable_const _)
      refine ⟨h0.add h5, ?_⟩
      rw [integral_add h0 h5, integral_sub h3 (integrable_const _), h4]
      simp
    · simp only [DirectMechanism.T, balancedMechanism, ↓reduceIte, h1, h2, add_zero]
      exact ⟨h0, trivial⟩
  refine ⟨⟨hK.rule, fun i => ?_, fun i => ?_, fun i z hz => (hT i z hz).1⟩,
    ⟨rfl, fun i z hz => (hT i z hz).2⟩, fun θ => ?_, fun θ i h1 h2 => ?_⟩
  · refine ((hK.measurable_t i).add ?_).add ?_
    · split_ifs
      · exact hnm
      · exact measurable_const
    · split_ifs
      · exact (hdm.sub hnm).sub_const _
      · exact measurable_const
  · refine ((hK.integrable_t i).add ?_).add ?_
    · split_ifs
      · exact hni
      · exact integrable_const _
    · split_ifs
      · exact (hdi.sub hni).sub (integrable_const _)
      · exact integrable_const _
  · simp only [balancedMechanism, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    rw [hm, deficit]
    ring
  · simp [balancedMechanism, h1, h2]

/-- **Proposition 3.6** (Börgers, p. 48). For every ex ante budget balanced direct mechanism there
is an equivalent direct mechanism that is ex post budget balanced; there are at least two agents.
The cost `C` is any random variable with an expectation; `C θ = c q(θ)` is the case of the book. -/
theorem proposition_3_6 [Nontrivial ι] (hK : K.IsAdmissible D) (hCm : Measurable C)
    (hC : Integrable C (prior D)) (hB : IsExAnteBalanced D K C) :
    ∃ K' : DirectMechanism ι, K'.IsAdmissible D ∧ IsEquivalent D K K' ∧
      IsExPostBalanced D K' C := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne ι
  obtain ⟨h1, h2, h3, -⟩ := proposition_3_6_exact hK hCm hC hab
  refine ⟨_, h1, h2, fun θ _ => ?_⟩
  rw [h3]
  have := (isExAnteBalanced_iff hK).1 hB
  linarith

/-- The first case of the proof (Börgers, p. 48): if the expected payments are equal to the expected
cost, the payments of the equivalent mechanism are equal to the cost at every `θ`. -/
theorem proposition_3_6_equality [Nontrivial ι] (hK : K.IsAdmissible D) (hCm : Measurable C)
    (hC : Integrable C (prior D)) (hB : K.revenue D = ∫ θ, C θ ∂prior D) :
    ∃ K' : DirectMechanism ι, K'.IsAdmissible D ∧ IsEquivalent D K K' ∧
      ∀ θ, ∑ i, K'.t θ i = C θ := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne ι
  obtain ⟨h1, h2, h3, -⟩ := proposition_3_6_exact hK hCm hC hab
  exact ⟨_, h1, h2, fun θ => by rw [h3, hB, sub_self, add_zero]⟩

/-- Proposition 3.6 needs two agents: a single agent with a type uniform on `[0, 1]` who always pays
`1/2` covers the cost `C θ = θ` ex ante, but no equivalent mechanism covers it ex post. -/
theorem proposition_3_6_one_agent_false :
    ∃ (D : Unit → TypeDensity) (K : DirectMechanism Unit) (C : (Unit → ℝ) → ℝ),
      K.IsAdmissible D ∧ Measurable C ∧ Integrable C (prior D) ∧ IsExAnteBalanced D K C ∧
        ¬∃ K' : DirectMechanism Unit, IsEquivalent D K K' ∧ IsExPostBalanced D K' C := by
  set D : Unit → TypeDensity := fun _ => MWG.MechanismDesign.uniform01
  have := isProbabilityMeasure_prior D
  have hi : Integrable (fun x : ℝ => x) (D ()).measure := by
    have := (D ()).isProbabilityMeasure
    exact Integrable.of_bound continuous_id.aestronglyMeasurable (|(D ()).lo| + |(D ()).hi|)
      ((ae_type_mem _).mono fun x hx => MWG.MechanismDesign.re_abs_le_of_mem hx)
  have hC := (measurePreserving_type D ()).integrable_comp_of_integrable hi
  have hE : ∫ θ : Unit → ℝ, θ () ∂prior D = 1 / 2 := by
    have h1 := integral_map (μ := prior D) (measurable_pi_apply ()).aemeasurable
      (f := fun x : ℝ => x) continuous_id.aestronglyMeasurable
    rw [(measurePreserving_type D ()).map_eq] at h1
    rw [← h1]
    change ∫ x, x ∂MWG.MechanismDesign.uniform01.measure = _
    rw [MWG.MechanismDesign.uniform01_integral]
    simp
  refine ⟨D, ⟨fun _ _ => 0, fun _ _ => 1 / 2⟩, fun θ => θ (), ⟨⟨fun _ => measurable_const,
    fun _ => ⟨0, fun _ _ => by simp⟩⟩, fun _ => measurable_const, fun _ => integrable_const _,
    fun _ _ _ => integrable_const _⟩, measurable_pi_apply (), hC, ?_, ?_⟩
  · rw [IsExAnteBalanced, hE]
    simp
  · rintro ⟨K', h1, h2⟩
    have h3 : (1 : ℝ) ∈ Set.Icc (D ()).lo (D ()).hi := hi_mem (D ())
    have h4 := h2 (fun _ => 1) fun _ => h3
    have h5 := h1.2 () 1 h3
    have e : ∀ y : Unit → ℝ, Function.update y () (1 : ℝ) = fun _ => 1 := fun y => by
      funext j; simp
    simp only [DirectMechanism.T, e, integral_const, probReal_univ, one_smul] at h5
    simp only [Finset.univ_unique, Finset.sum_singleton] at h4
    have h6 : K'.t (fun _ => 1) () = 1 / 2 := h5
    have h7 : (1 : ℝ) ≤ K'.t (fun _ => 1) () := h4
    rw [h6] at h7
    norm_num at h7

end Borgers.BayesianExamples
