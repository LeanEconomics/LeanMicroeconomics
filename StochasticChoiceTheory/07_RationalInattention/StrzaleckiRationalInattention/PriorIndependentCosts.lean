/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiRationalInattention.MutualInformation

/-!
# Prior-independent cost functions

Strzalecki, *Stochastic Choice Theory*, Sections 6.2.2 (p. 87) and 6.4 (p. 93).

* `costOfExperiments h` is the cost function `c_h` made from a cost function `h` on experiments;
  `claim_6_2_cost_of_experiments` shows that it is well defined (footnote 5) and prior-independent.
* `claim_6_4_channel_capacity`: channel capacity is a maximum, and it is prior-independent.
* `claim_6_4_likelihood_separable`: a PS cost function is prior-independent iff it is
  likelihood-separable, `c(μ) = ∫ φ(q / p_μ) μ(dq)` with `φ` continuous and sublinear. The condition
  `φ(1) = 0` is missing in the book (`claim_6_4_likelihood_separable_printed_false`).
-/

namespace Strzalecki.RationalInattention

open MeasureTheory Filter Topology BayesianChoice
open scoped ENNReal

variable {S : Type*} [Fintype S]

/-! ### Costs of experiments -/

/-- For a prior with full support, the law of `β` is more informative than the law of `β'` iff `β'`
is a garbling of `β`. -/
theorem moreInformative_iff_isGarbling {M M' : Type*} [Fintype M] [Fintype M'] {p : beliefSet S}
    (hp : FullSupport p) {β : S → M → ℝ} (hβ : IsExperiment β) {β' : S → M' → ℝ}
    (hβ' : IsExperiment β') :
    MoreInformative (experimentLaw p β hβ) (experimentLaw p β' hβ') ↔ IsGarbling β' β := by
  have hS : Nonempty S := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have h := p.2.2
    rw [Finset.univ_eq_empty, Finset.sum_empty] at h
    exact zero_ne_one h
  rw [moreInformative_iff_isDilation p hβ hβ']
  have h1 := (theorem_A_6_4_3 hβ hβ').out 2 1
  exact ⟨fun h => h1.1 ⟨p, p.2, hp, h⟩, fun h => h.isDilation hβ hβ' p.2⟩

/-- Experiments with the same law for one prior with full support have the same law for all
priors. -/
theorem experimentLaw_eq_of_eq {M M' : Type*} [Fintype M] [Fintype M'] {p : beliefSet S}
    (hp : FullSupport p) {β : S → M → ℝ} (hβ : IsExperiment β) {β' : S → M' → ℝ}
    (hβ' : IsExperiment β') (h : experimentLaw p β hβ = experimentLaw p β' hβ') :
    IsGarbling β' β ∧ IsGarbling β β' :=
  ⟨(moreInformative_iff_isGarbling hp hβ hβ').1 (h ▸ MoreInformative.refl _),
    (moreInformative_iff_isGarbling hp hβ' hβ).1 (h ▸ MoreInformative.refl _)⟩

/-- A cost function on experiments. The messages are `0, …, n - 1`. -/
abbrev ExperimentCost (S : Type*) := ∀ n : ℕ, (S → Fin n → ℝ) → ℝ≥0∞

/-- A cost function on experiments is **Blackwell-monotone** if a garbling is not more costly. -/
def GarblingMonotone (h : ExperimentCost S) : Prop :=
  ∀ (n n' : ℕ) (β : S → Fin n → ℝ) (β' : S → Fin n' → ℝ), IsExperiment β → IsExperiment β' →
    IsGarbling β' β → h n' β' ≤ h n β

/-- The cost function `c_h` (Strzalecki, p. 87): `c_h(μ)` is the cost `h(β)` of an experiment that
gives `μ`; it is infinite if no experiment with finitely many messages gives `μ`. -/
noncomputable def costOfExperiments (h : ExperimentCost S) : CostFunction S := fun μ =>
  ⨅ (n : ℕ) (β : S → Fin n → ℝ) (hβ : IsExperiment β)
    (_ : experimentLaw (meanBelief μ) β hβ = μ), h n β

/-- **It does not matter which experiment is chosen** (Strzalecki, p. 87, footnote 5). -/
theorem claim_6_2_choice_of_experiment {h : ExperimentCost S} (hh : GarblingMonotone h)
    {p : beliefSet S} (hp : FullSupport p) {n n' : ℕ} {β : S → Fin n → ℝ} (hβ : IsExperiment β)
    {β' : S → Fin n' → ℝ} (hβ' : IsExperiment β')
    (he : experimentLaw p β hβ = experimentLaw p β' hβ') : h n β = h n' β' := by
  obtain ⟨h1, h2⟩ := experimentLaw_eq_of_eq hp hβ hβ' he
  exact le_antisymm (hh _ _ _ _ hβ' hβ h2) (hh _ _ _ _ hβ hβ' h1)

theorem costOfExperiments_eq {h : ExperimentCost S} (hh : GarblingMonotone h) {p : beliefSet S}
    (hp : FullSupport p) {n : ℕ} {β : S → Fin n → ℝ} (hβ : IsExperiment β) :
    costOfExperiments h (experimentLaw p β hβ) = h n β := by
  have h1 : meanBelief (experimentLaw p β hβ) = p := meanBelief_eq (barycenter_experimentLaw p hβ)
  refine le_antisymm ?_
    (le_iInf fun n' => le_iInf fun β' => le_iInf fun hβ' => le_iInf fun he => ?_)
  · refine iInf_le_of_le n (iInf_le_of_le β (iInf_le_of_le hβ (iInf_le_of_le ?_ le_rfl)))
    rw [h1]
  · rw [h1] at he
    exact (claim_6_2_choice_of_experiment hh hp hβ hβ' he.symm).le

/-- To rename the messages does not change the law. -/
theorem experimentLaw_relabel {M M' : Type*} [Fintype M] [Fintype M'] (e : M ≃ M')
    (p : beliefSet S) {β : S → M → ℝ} (hβ : IsExperiment β)
    (hβ' : IsExperiment fun s m => β s (e.symm m)) :
    experimentLaw p (fun s m => β s (e.symm m)) hβ' = experimentLaw p β hβ := by
  refine law_ext fun φ hφ => ?_
  rw [expect_experimentLaw p _ hφ, expect_experimentLaw p _ hφ, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h1 : messageProb (p : S → ℝ) (fun s m => β s (e.symm m)) (e m) =
      messageProb (p : S → ℝ) β m := by simp [messageProb]
  have h2 : posterior (p : S → ℝ) (fun s m => β s (e.symm m)) (e m) =
      posterior (p : S → ℝ) β m := by
    funext s
    rw [posterior, posterior, h1, Equiv.symm_apply_apply]
  rw [h1, h2]

omit [Fintype S] in
theorem isExperiment_relabel {M M' : Type*} [Fintype M] [Fintype M'] (e : M ≃ M') {β : S → M → ℝ}
    (hβ : IsExperiment β) : IsExperiment fun s m => β s (e.symm m) := fun s =>
  ⟨fun _ => (hβ s).1 _, (Equiv.sum_comp e.symm (β s)).trans (hβ s).2⟩

/-- A cost function whose value at `p ⊕ β` is a function of the experiment is prior-independent. -/
theorem priorIndependent_of_eq {c : CostFunction S} {h : ExperimentCost S}
    (hc : ∀ p : beliefSet S, FullSupport p → ∀ (n : ℕ) (β : S → Fin n → ℝ) (hβ : IsExperiment β),
      c (experimentLaw p β hβ) = h n β) : PriorIndependent c := by
  intro M _ β hβ p p' hp hp'
  have h1 := isExperiment_relabel (Fintype.equivFin M) hβ
  rw [← experimentLaw_relabel (Fintype.equivFin M) p hβ h1,
    ← experimentLaw_relabel (Fintype.equivFin M) p' hβ h1, hc p hp, hc p' hp']

/-- **From costs of experiments to costs of laws** (Strzalecki, p. 87): if `h` is
Blackwell-monotone, then `c_h(p ⊕ β) = h(β)` for all priors `p` with full support, and `c_h` is
prior-independent. -/
theorem claim_6_2_cost_of_experiments {h : ExperimentCost S} (hh : GarblingMonotone h) :
    (∀ p : beliefSet S, FullSupport p → ∀ (n : ℕ) (β : S → Fin n → ℝ) (hβ : IsExperiment β),
      costOfExperiments h (experimentLaw p β hβ) = h n β) ∧
        PriorIndependent (costOfExperiments h) :=
  ⟨fun _ hp _ _ hβ => costOfExperiments_eq hh hp hβ,
    priorIndependent_of_eq fun _ hp _ _ hβ => costOfExperiments_eq hh hp hβ⟩

/-- **Not all cost functions come from costs of experiments** (Strzalecki, p. 87): mutual
information does not. -/
theorem claim_6_2_not_from_experiments {κ : ℝ} (hκ : 0 < κ) [Nontrivial S] :
    ¬ ∃ h : ExperimentCost S, ∀ p : beliefSet S, FullSupport p →
      ∀ (n : ℕ) (β : S → Fin n → ℝ) (hβ : IsExperiment β),
        miCost κ (experimentLaw p β hβ) = h n β := fun ⟨_, h⟩ =>
  proposition_6_11_mutual_information hκ (priorIndependent_of_eq h)

/-! ### Channel capacity -/

/-- Mutual information as the entropy of the message minus the mean entropy of the message given
the state. -/
theorem mutualInformation_eq_entropy {M : Type*} [Fintype M] (p : beliefSet S) {β : S → M → ℝ}
    (hβ : IsExperiment β) : mutualInformation (p : S → ℝ) β =
      entropy (messageProb (p : S → ℝ) β) - ∑ s, (p : S → ℝ) s * entropy (β s) := by
  have h1 : entropy (messageProb (p : S → ℝ) β) =
      -∑ s, ∑ m, (p : S → ℝ) s * β s m * Real.log (messageProb (p : S → ℝ) β m) := by
    rw [entropy, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_mul, Real.negMulLog, neg_mul]
    rfl
  rw [h1, mutualInformation, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [relEntropy, entropy, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Real.negMulLog]
  by_cases h : (p : S → ℝ) s * β s m = 0
  · rcases mul_eq_zero.1 h with h2 | h2 <;> simp [h2]
  · have h4 : messageProb (p : S → ℝ) β m ≠ 0 := by
      intro h5
      rw [messageProb_eq, Finset.sum_eq_zero_iff_of_nonneg fun t _ =>
        mul_nonneg (p.2.1 t) ((hβ t).1 m)] at h5
      exact h (h5 s (Finset.mem_univ s))
    rw [Real.log_div (right_ne_zero_of_mul h) h4]
    ring

/-- **Channel capacity** (Strzalecki, p. 93): the largest mutual information over all priors. -/
noncomputable def channelCapacity {M : Type*} [Fintype M] (β : S → M → ℝ) : ℝ :=
  ⨆ p : beliefSet S, mutualInformation (p : S → ℝ) β

theorem continuous_mutualInformation {M : Type*} [Fintype M] {β : S → M → ℝ}
    (hβ : IsExperiment β) :
    Continuous fun p : beliefSet S => mutualInformation (p : S → ℝ) β := by
  simp only [mutualInformation_eq_entropy _ hβ]
  have h1 : ∀ s, Continuous fun p : beliefSet S => (p : S → ℝ) s := fun s =>
    (continuous_apply s).comp continuous_subtype_val
  refine (continuous_entropy.comp (continuous_pi fun m => ?_)).sub
    (continuous_finsetSum _ fun s _ => (h1 s).mul continuous_const)
  exact continuous_finsetSum _ fun s _ => (h1 s).mul continuous_const

theorem bddAbove_mutualInformation {M : Type*} [Fintype M] {β : S → M → ℝ}
    (hβ : IsExperiment β) :
    BddAbove (Set.range fun p : beliefSet S => mutualInformation (p : S → ℝ) β) := by
  have := compactSpace_beliefSet S
  exact (isCompact_range (continuous_mutualInformation hβ)).bddAbove

theorem mutualInformation_le_of_isGarbling {M M' : Type*} [Fintype M] [Fintype M']
    (p : beliefSet S) {β : S → M → ℝ} (hβ : IsExperiment β) {β' : S → M' → ℝ}
    (hβ' : IsExperiment β') (h : IsGarbling β' β) :
    mutualInformation (p : S → ℝ) β' ≤ mutualInformation (p : S → ℝ) β := by
  have h1 := (isUPS_miCost (S := S) zero_le_one).isPS.properties.2.1 _ _
    (moreInformative_of_isGarbling p hβ hβ' h)
  have h2 := ENNReal.toReal_mono ((isUPS_miCost (S := S) zero_le_one).isPS.properties.1 _) h1
  rwa [toReal_miCost_experimentLaw zero_le_one, toReal_miCost_experimentLaw zero_le_one, one_mul,
    one_mul] at h2

theorem garblingMonotone_channelCapacity [Nonempty S] :
    GarblingMonotone fun (n : ℕ) (β : S → Fin n → ℝ) => ENNReal.ofReal (channelCapacity β) := by
  intro n n' β β' hβ hβ' h
  have : Nonempty (beliefSet S) := ⟨⟨_, (uniform_mem S).1⟩⟩
  exact ENNReal.ofReal_le_ofReal (ciSup_mono (bddAbove_mutualInformation hβ) fun p =>
    mutualInformation_le_of_isGarbling p hβ hβ' h)

/-- **Channel capacity is a prior-independent cost function** (Strzalecki, p. 93). The maximum over
the priors exists, a garbling has a smaller capacity, and the cost function that is made from the
capacity is prior-independent. -/
theorem claim_6_4_channel_capacity [Nonempty S] :
    (∀ (n : ℕ) (β : S → Fin n → ℝ), IsExperiment β → ∃ p : beliefSet S,
      mutualInformation (p : S → ℝ) β = channelCapacity β ∧
        ∀ p' : beliefSet S, mutualInformation (p' : S → ℝ) β ≤ channelCapacity β) ∧
    ∃ c : CostFunction S, PriorIndependent c ∧ ∀ p : beliefSet S, FullSupport p →
      ∀ (n : ℕ) (β : S → Fin n → ℝ) (hβ : IsExperiment β),
        c (experimentLaw p β hβ) = ENNReal.ofReal (channelCapacity β) := by
  constructor
  · intro n β hβ
    have := compactSpace_beliefSet S
    have : Nonempty (beliefSet S) := ⟨⟨_, (uniform_mem S).1⟩⟩
    obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (continuous_mutualInformation hβ).continuousOn
    have h1 : ∀ p' : beliefSet S, mutualInformation (p' : S → ℝ) β ≤ channelCapacity β :=
      le_ciSup (bddAbove_mutualInformation hβ)
    exact ⟨p, le_antisymm (h1 p) (ciSup_le fun p' => hp (Set.mem_univ p')), h1⟩
  · obtain ⟨h1, h2⟩ := claim_6_2_cost_of_experiments (S := S) garblingMonotone_channelCapacity
    exact ⟨_, h2, h1⟩

/-! ### Likelihood-separable costs -/

/-- `φ` is **continuous and sublinear** on the vectors with nonnegative coordinates: subadditive and
positively homogeneous. -/
def IsSublinear (φ : (S → ℝ) → ℝ) : Prop :=
  ContinuousOn φ {x | ∀ s, 0 ≤ x s} ∧
  (∀ x y : S → ℝ, (∀ s, 0 ≤ x s) → (∀ s, 0 ≤ y s) → φ (x + y) ≤ φ x + φ y) ∧
  ∀ (a : ℝ) (x : S → ℝ), 0 ≤ a → (∀ s, 0 ≤ x s) → φ (a • x) = a * φ x

/-- `c` is **likelihood-separable** (Strzalecki, p. 93): `c(μ) = ∫ φ(q / p_μ) μ(dq)`, where `φ` is
continuous and sublinear, for all `μ` whose mean has full support. The condition `φ(1) = 0`, which
says that no information is free, is not in the book. -/
def IsLikelihoodSeparable (c : CostFunction S) : Prop :=
  ∃ φ : (S → ℝ) → ℝ, IsSublinear φ ∧ φ 1 = 0 ∧ ∀ μ : Law S, (∀ s, 0 < barycenter μ s) →
    c μ ≠ ⊤ ∧ (c μ).toReal = expect μ fun q => φ (q / barycenter μ)

theorem IsSublinear.convexOn_likelihood {φ : (S → ℝ) → ℝ} (h : IsSublinear φ) {p : S → ℝ}
    (hp : ∀ s, 0 < p s) : ConvexOn ℝ (beliefSet S) (fun q => φ (q / p)) ∧
      ContinuousOn (fun q => φ (q / p)) (beliefSet S) := by
  have h0 : ∀ q ∈ beliefSet S, ∀ s, 0 ≤ (q / p) s := fun q hq s => div_nonneg (hq.1 s) (hp s).le
  refine ⟨⟨convex_beliefSet S, fun x hx y hy a b ha hb _ => ?_⟩, ?_⟩
  · have h1 : (a • x + b • y) / p = a • (x / p) + b • (y / p) := by
      funext s
      simp only [Pi.div_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    dsimp only
    rw [h1, smul_eq_mul, smul_eq_mul, ← h.2.2 a _ ha (h0 x hx), ← h.2.2 b _ hb (h0 y hy)]
    exact h.2.1 _ _ (fun s => mul_nonneg ha (h0 x hx s)) fun s => mul_nonneg hb (h0 y hy s)
  · refine h.1.comp (Continuous.continuousOn ?_) h0
    exact continuous_pi fun s => (continuous_apply s).div_const _

/-- For a sublinear function the integral depends only on the experiment. -/
theorem IsSublinear.expect_experimentLaw {φ : (S → ℝ) → ℝ} (h : IsSublinear φ) {p : beliefSet S}
    (hp : FullSupport p) {M : Type*} [Fintype M] {β : S → M → ℝ} (hβ : IsExperiment β) :
    expect (experimentLaw p β hβ) (fun q => φ (q / (p : S → ℝ))) = ∑ m, φ fun s => β s m := by
  rw [RationalInattention.expect_experimentLaw p hβ (h.convexOn_likelihood hp).2]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h1 := posterior_mem p.2 fun s => (hβ s).1 m
  have h2 : ∀ s, 0 ≤ (posterior (p : S → ℝ) β m / (p : S → ℝ)) s := fun s =>
    div_nonneg (h1.1 s) (hp s).le
  rw [← h.2.2 _ _ ((messageProb_mem p hβ).1 m) h2]
  congr 1
  funext s
  rw [Pi.smul_apply, Pi.div_apply, smul_eq_mul, ← mul_div_assoc,
    messageProb_mul_posterior p.2.1 fun s => (hβ s).1 m]
  exact mul_div_cancel_left₀ _ (hp s).ne'

/-- **A likelihood-separable cost function is prior-independent** (Strzalecki, p. 93), and it is
posterior-separable at all priors with full support, with `D(q, p) = φ(q / p)`. -/
theorem IsLikelihoodSeparable.priorIndependent {c : CostFunction S}
    (h : IsLikelihoodSeparable c) : PriorIndependent c ∧
      ∃ D : (S → ℝ) → (S → ℝ) → ℝ, ∀ p : beliefSet S, FullSupport p →
        ConvexOn ℝ (beliefSet S) (fun q => D q p) ∧ ContinuousOn (fun q => D q p) (beliefSet S) ∧
          ∀ μ, barycenter μ = p → c μ ≠ ⊤ ∧
            (c μ).toReal = expect μ fun q => D q p - D p p := by
  obtain ⟨φ, h1, h2, h3⟩ := h
  constructor
  · intro M _ β hβ p p' hp hp'
    have hb := barycenter_experimentLaw p hβ
    have hb' := barycenter_experimentLaw p' hβ
    obtain ⟨h4, h5⟩ := h3 (experimentLaw p β hβ) (hb ▸ hp)
    obtain ⟨h6, h7⟩ := h3 (experimentLaw p' β hβ) (hb' ▸ hp')
    rw [hb, h1.expect_experimentLaw hp hβ] at h5
    rw [hb', h1.expect_experimentLaw hp' hβ] at h7
    exact (ENNReal.toReal_eq_toReal_iff' h4 h6).1 (h5.trans h7.symm)
  · refine ⟨fun q p => φ (q / p), fun p hp => ⟨(h1.convexOn_likelihood hp).1,
      (h1.convexOn_likelihood hp).2, fun μ hμ => ?_⟩⟩
    have h4 : (p : S → ℝ) / (p : S → ℝ) = 1 := funext fun s => div_self (hp s).ne'
    have h5 := h3 μ (hμ ▸ hp)
    rw [hμ] at h5
    simpa only [h4, h2, sub_zero] using h5

/-- A law with finite support and a mean with full support is the law of an experiment. -/
theorem exists_experimentLaw_eq {n : ℕ} {w : Fin n → ℝ} (hw : w ∈ beliefSet (Fin n))
    (q : Fin n → beliefSet S) {p : beliefSet S} (hp : FullSupport p)
    (h : barycenter (finiteBeliefLaw w hw q) = p) :
    ∃ (β : S → Fin n → ℝ) (hβ : IsExperiment β),
      experimentLaw p β hβ = finiteBeliefLaw w hw q := by
  have h1 : ∀ s, ∑ i, w i * (q i : S → ℝ) s = (p : S → ℝ) s := fun s => by
    rw [← h]
    exact (expect_finiteBeliefLaw hw q (continuousOn_coord s)).symm
  let β : S → Fin n → ℝ := fun s i => w i * (q i : S → ℝ) s / (p : S → ℝ) s
  have hβ : IsExperiment β := fun s =>
    ⟨fun i => div_nonneg (mul_nonneg (hw.1 i) ((q i).2.1 s)) (hp s).le, by
      simp only [β]
      rw [← Finset.sum_div, h1, div_self (hp s).ne']⟩
  refine ⟨β, hβ, law_ext fun φ hφ => ?_⟩
  rw [expect_experimentLaw p hβ hφ, expect_finiteBeliefLaw hw q hφ]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : ∀ s, (p : S → ℝ) s * β s i = w i * (q i : S → ℝ) s := fun s =>
    mul_div_cancel₀ _ (hp s).ne'
  have h3 : messageProb (p : S → ℝ) β i = w i := by
    rw [messageProb_eq, Finset.sum_congr rfl fun s _ => h2 s, ← Finset.mul_sum, (q i).2.2, mul_one]
  by_cases h4 : w i = 0
  · rw [h3, h4, zero_mul, zero_mul]
  · have h5 : posterior (p : S → ℝ) β i = q i := by
      funext s
      rw [posterior_eq_div (h3.trans_ne h4), h2, h3, mul_div_cancel_left₀ _ h4]
    rw [h3, h5]

/-- The homogeneous extension of a function on beliefs, normalized at the uniform belief. -/
noncomputable def homogeneousExtension (ψ : (S → ℝ) → ℝ) (x : S → ℝ) : ℝ :=
  (∑ s, x s) / Fintype.card S * (ψ (fun s => x s / ∑ t, x t) - ψ fun _ => (Fintype.card S : ℝ)⁻¹)

theorem normalize_mem {x : S → ℝ} (h0 : ∀ s, 0 ≤ x s) (h : ∑ s, x s ≠ 0) :
    (fun s => x s / ∑ t, x t) ∈ beliefSet S :=
  ⟨fun s => div_nonneg (h0 s) (Finset.sum_nonneg fun t _ => h0 t), by
    rw [← Finset.sum_div, div_self h]⟩

theorem isSublinear_homogeneousExtension {ψ : (S → ℝ) → ℝ} (h1 : ConvexOn ℝ (beliefSet S) ψ)
    (h2 : ContinuousOn ψ (beliefSet S)) : IsSublinear (homogeneousExtension ψ) := by
  have hz : ∀ x : S → ℝ, ∑ s, x s = 0 → homogeneousExtension ψ x = 0 := fun x hx => by
    rw [homogeneousExtension, hx, zero_div, zero_mul]
  have hzero : ∀ x : S → ℝ, (∀ s, 0 ≤ x s) → ∑ s, x s = 0 → x = 0 := fun x h0 hx =>
    funext fun s => (Finset.sum_eq_zero_iff_of_nonneg fun t _ => h0 t).1 hx s (Finset.mem_univ s)
  have hsum : Continuous fun x : S → ℝ => ∑ s, x s :=
    continuous_finsetSum _ fun s _ => continuous_apply s
  refine ⟨fun x hx => ?_, fun x y hx hy => ?_, fun a x ha hx => ?_⟩
  · by_cases h3 : ∑ s, x s = 0
    · -- at zero: the function on beliefs is bounded
      obtain ⟨C, hC⟩ := (isCompact_beliefSet S).exists_bound_of_continuousOn
        (h2.sub (continuousOn_const (c := ψ fun _ => (Fintype.card S : ℝ)⁻¹)))
      rw [ContinuousWithinAt, hz x h3]
      have h4 : Tendsto (fun y : S → ℝ => (∑ s, y s) / Fintype.card S * |C|)
          (𝓝[{x | ∀ s, 0 ≤ x s}] x) (𝓝 0) := by
        have h5 := (((hsum.div_const (Fintype.card S : ℝ)).mul_const |C|).tendsto x).mono_left
          (nhdsWithin_le_nhds (s := {x | ∀ s, 0 ≤ x s}))
        rwa [h3, zero_div, zero_mul] at h5
      refine squeeze_zero_norm' ?_ h4
      filter_upwards [self_mem_nhdsWithin] with y hy
      have h5 : 0 ≤ (∑ s, y s) / Fintype.card S :=
        div_nonneg (Finset.sum_nonneg fun s _ => hy s) (Nat.cast_nonneg _)
      by_cases h6 : ∑ s, y s = 0
      · rw [hz y h6, h6, zero_div, zero_mul, norm_zero]
      · rw [homogeneousExtension, norm_mul, Real.norm_eq_abs, abs_of_nonneg h5]
        exact mul_le_mul_of_nonneg_left ((hC _ (normalize_mem hy h6)).trans (le_abs_self C)) h5
    · have h4 : ContinuousWithinAt (fun y : S → ℝ => fun s => y s / ∑ t, y t)
          {x | ∀ s, 0 ≤ x s} x := by
        refine continuousWithinAt_pi.2 fun s => ?_
        exact ((continuous_apply s).continuousAt.div hsum.continuousAt h3).continuousWithinAt
      have h5 : Tendsto (fun y : S → ℝ => fun s => y s / ∑ t, y t)
          (𝓝[{x | ∀ s, 0 ≤ x s}] x) (𝓝[beliefSet S] fun s => x s / ∑ t, x t) := by
        refine tendsto_nhdsWithin_iff.2 ⟨h4, ?_⟩
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (hsum.continuousAt.eventually_ne h3)] with y hy hy'
        exact normalize_mem hy hy'
      exact ((hsum.div_const _).continuousAt.continuousWithinAt).mul
        (((h2 _ (normalize_mem hx h3)).tendsto.comp h5).sub tendsto_const_nhds)
  · by_cases h3 : ∑ s, x s = 0
    · rw [hzero x hx h3, zero_add, hz 0 (by simp), zero_add]
    by_cases h4 : ∑ s, y s = 0
    · rw [hzero y hy h4, add_zero, hz 0 (by simp), add_zero]
    have h5 : 0 < ∑ s, x s := lt_of_le_of_ne (Finset.sum_nonneg fun s _ => hx s) (Ne.symm h3)
    have h6 : 0 < ∑ s, y s := lt_of_le_of_ne (Finset.sum_nonneg fun s _ => hy s) (Ne.symm h4)
    have h7 : ∑ s, (x + y) s = ∑ s, x s + ∑ s, y s := by
      simp only [Pi.add_apply, Finset.sum_add_distrib]
    set a := ∑ s, x s
    set b := ∑ s, y s
    have hab : 0 < a + b := add_pos h5 h6
    have h8 := h1.2 (normalize_mem hx h3) (normalize_mem hy h4) (div_nonneg h5.le hab.le)
      (div_nonneg h6.le hab.le) (by rw [← add_div, div_self hab.ne'])
    have h9 : (a / (a + b)) • (fun s => x s / ∑ t, x t) +
        (b / (a + b)) • (fun s => y s / ∑ t, y t) = fun s => (x + y) s / ∑ t, (x + y) t := by
      funext s
      rw [h7]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      change a / (a + b) * (x s / a) + b / (a + b) * (y s / b) = _
      field_simp
    rw [h9, smul_eq_mul, smul_eq_mul] at h8
    have h10 := mul_le_mul_of_nonneg_left h8 (div_nonneg hab.le
      (Nat.cast_nonneg (Fintype.card S) : (0 : ℝ) ≤ _))
    simp only [homogeneousExtension]
    rw [h7]
    rw [h7] at h10
    have h11 : ∀ u v n : ℝ, (a + b) / n * (a / (a + b) * u + b / (a + b) * v) =
        a / n * u + b / n * v := fun u v n => by
      field_simp
    rw [h11] at h10
    change (a + b) / _ * _ ≤ a / _ * _ + b / _ * _
    have h12 : ∀ n k : ℝ, (a + b) / n * k = a / n * k + b / n * k := fun n k => by ring
    rw [mul_sub, mul_sub, mul_sub, h12 _ (ψ fun _ => (Fintype.card S : ℝ)⁻¹)]
    linarith
  · rcases ha.eq_or_lt with h3 | h3
    · rw [← h3, zero_smul, hz 0 (by simp), zero_mul]
    · have h4 : ∑ s, (a • x) s = a * ∑ s, x s := by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      have h5 : (fun s => (a • x) s / ∑ t, (a • x) t) = fun s => x s / ∑ t, x t := by
        funext s
        rw [h4, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ h3.ne']
      rw [homogeneousExtension, homogeneousExtension, h5, h4]
      ring

/-- **Prior independence and posterior separability** (Strzalecki, p. 93; Denti, Marinacci and
Rustichini): a PS cost function is prior-independent iff it is likelihood-separable. -/
theorem claim_6_4_likelihood_separable {c : CostFunction S} (hc : IsPS c) :
    PriorIndependent c ↔ IsLikelihoodSeparable c := by
  refine ⟨fun hpi => ?_, fun h => h.priorIndependent.1⟩
  obtain ⟨D, hD, hcD⟩ := hc
  by_cases hS : Nonempty S
  swap
  · refine ⟨0, ⟨continuousOn_const, fun _ _ _ _ => by simp, fun _ _ _ _ => by simp⟩, rfl,
      fun μ _ => ?_⟩
    rw [not_nonempty_iff] at hS
    have h4 := (barycenter_mem μ).2
    rw [Finset.univ_eq_empty, Finset.sum_empty] at h4
    exact absurd h4 zero_ne_one
  let u : beliefSet S := ⟨_, (uniform_mem S).1⟩
  have hu : FullSupport u := fun _ => (uniform_mem S).2
  have hn : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set φ := homogeneousExtension fun q => D q u with hφ
  have h1 : IsSublinear φ := isSublinear_homogeneousExtension (hD u u.2).1 (hD u u.2).2
  -- the formula for experiments
  have key : ∀ (p : beliefSet S), FullSupport p → ∀ (n : ℕ) (β : S → Fin n → ℝ)
      (hβ : IsExperiment β), (c (experimentLaw p β hβ)).toReal =
        expect (experimentLaw p β hβ) fun q => φ (q / (p : S → ℝ)) := by
    intro p hp n β hβ
    rw [hpi _ inferInstance β hβ p u hp hu, (hcD _).2, barycenter_experimentLaw,
      expect_sub_const _ (hD u u.2).2, h1.expect_experimentLaw hp hβ,
      expect_experimentLaw u hβ (hD u u.2).2]
    have h2 : ∀ m, messageProb (u : S → ℝ) β m = (∑ s, β s m) / Fintype.card S := fun m => by
      rw [messageProb_eq, Finset.sum_div]
      exact Finset.sum_congr rfl fun s _ => inv_mul_eq_div _ _
    have h3 : ∀ m, φ (fun s => β s m) = messageProb (u : S → ℝ) β m *
        D (posterior (u : S → ℝ) β m) u - messageProb (u : S → ℝ) β m * D u u := by
      intro m
      rw [← mul_sub, hφ, homogeneousExtension, h2]
      by_cases h4 : ∑ s, β s m = 0
      · rw [h4, zero_div, zero_mul, zero_mul]
      · have h5 : (fun s => β s m / ∑ t, β t m) = posterior (u : S → ℝ) β m := by
          funext s
          rw [posterior_eq_div (by rw [h2]; exact div_ne_zero h4 hn), h2]
          change _ = (Fintype.card S : ℝ)⁻¹ * β s m / _
          field_simp
        rw [h5]
    simp only [h3]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, (messageProb_mem u hβ).2, one_mul]
  refine ⟨φ, h1, ?_, fun μ hμ => ⟨(hcD μ).1, ?_⟩⟩
  · rw [hφ, homogeneousExtension]
    have h2 : (fun s : S => (1 : S → ℝ) s / ∑ t, (1 : S → ℝ) t) =
        fun _ => (Fintype.card S : ℝ)⁻¹ := by
      funext s
      simp
    rw [h2, sub_self, mul_zero]
  · -- approximation of `μ` by laws of experiments
    let p : beliefSet S := meanBelief μ
    have hp : FullSupport p := hμ
    obtain ⟨n, w, hw, q, h2, h3⟩ := exists_finite_approximation μ
    have hb : ∀ k, barycenter (finiteBeliefLaw (w k) (hw k) (q k)) = p := fun k =>
      ((h2 k).barycenter_eq).symm
    have h4 : ∀ k, expect (finiteBeliefLaw (w k) (hw k) (q k)) (fun q => D q p) - D p p =
        expect (finiteBeliefLaw (w k) (hw k) (q k)) fun q => φ (q / (p : S → ℝ)) := by
      intro k
      obtain ⟨β, hβ, h5⟩ := exists_experimentLaw_eq (hw k) (q k) hp (hb k)
      rw [← h5, ← key p hp _ β hβ, (hcD _).2, barycenter_experimentLaw,
        expect_sub_const _ (hD p p.2).2]
    have h5 := (tendsto_law_iff.1 h3 _ (hD p p.2).2).sub_const (D p p)
    simp only [h4] at h5
    have h6 := tendsto_law_iff.1 h3 _ (h1.convexOn_likelihood hp).2
    rw [(hcD μ).2, expect_sub_const μ (hD _ (barycenter_mem μ)).2]
    exact tendsto_nhds_unique h5 h6

/-- **The condition `φ(1) = 0` is needed** (Strzalecki, p. 93): the sum of the coordinates is
continuous and sublinear, but `∫ φ(q / p_μ) μ(dq)` is then the number of states, also for no
information, and a constant positive cost is not PS. -/
theorem claim_6_4_likelihood_separable_printed_false : ∃ (φ : (Fin 2 → ℝ) → ℝ)
    (c : CostFunction (Fin 2)), IsSublinear φ ∧
      (∀ μ : Law (Fin 2), (∀ s, 0 < barycenter μ s) → c μ ≠ ⊤ ∧
        (c μ).toReal = expect μ fun q => φ (q / barycenter μ)) ∧ PriorIndependent c ∧
          ¬ IsPS c := by
  refine ⟨fun x => ∑ s, x s, fun _ => 2, ⟨(continuous_finsetSum _ fun s _ =>
    continuous_apply s).continuousOn, fun x y _ _ => ?_, fun a x _ _ => ?_⟩, fun μ hμ =>
      ⟨ENNReal.ofNat_ne_top, ?_⟩, fun _ _ _ _ _ _ _ _ => rfl, fun h => ?_⟩
  · simp only [Pi.add_apply, Finset.sum_add_distrib]
    exact le_rfl
  · simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  · simp only [Pi.div_apply, div_eq_mul_inv]
    rw [expect_linear, Finset.sum_congr rfl fun s _ => mul_inv_cancel₀ (hμ s).ne']
    simp
  · exact two_ne_zero (h.properties.2.2.1 halfBelief)

end Strzalecki.RationalInattention
