/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianExamples.PublicSecondBest

/-!
# Second best and profit maximising mechanisms for a public good

Börgers, *An Introduction to the Theory of Mechanism Design*, Sections 3.3.4-3.3.5 (pp. 54-58).

* `proposition_3_8`: a mechanism maximises expected welfare among all incentive compatible,
  individually rational, ex ante budget balanced mechanisms (random decisions included) iff every
  `Q_i` is increasing and for some `l > 0` (i) the decision rule is (3.34) with probability one,
  (ii) the budget is balanced, (iii) the interim payments are those of the book.
* `proposition_3_8_if`: the "if" part as printed, with (i) at every type vector.
* `proposition_3_8_exists`: a solution exists, with a deterministic rule and exact ex post budget
  balance. `proposition_3_8_unique`: two solutions have the same rule with probability one and the
  same interim payments with probability one.
* `proposition_3_9`, `proposition_3_9_if`, `proposition_3_9_exists`: the same for expected profit,
  without a condition on the cost.
* `claim_3_3_undersupply`, `claim_3_3_profit_undersupply`: the profit maximiser produces less often
  than the second best mechanism, which produces less often than the first best.

**Correction.** The printed "only if (i) for all `θ`" is false in every environment: the decision
can be changed at the vector of the highest types without any effect on interim expectations
(`proposition_3_8_printed_false`, `proposition_3_9_printed_false`).
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → TypeDensity} {c l : ℝ}

/-- For a mechanism with increasing `Q_i` and the payments (iii), the expected budget surplus is
the left-hand side of (3.30), and the mechanism is incentive compatible and individually
rational. -/
theorem implementable_of_payments {M : PublicMechanism ι} (hg : IsDecisionRule D M.q)
    (hA : M.toDirect.IsAdmissible D)
    (hmono : ∀ i, MonotoneOn (M.toDirect.Q D i) (Set.Icc (D i).lo (D i).hi))
    (hT : ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, M.toDirect.T D i x =
      x * M.toDirect.Q D i x - ∫ s in (D i).lo..x, M.toDirect.Q D i s) (c : ℝ) :
    M.IsImplementable D ∧
      M.profit D c = ∫ θ, M.q θ * virtualSurplus D c θ ∂prior D := by
  obtain ⟨h1, h2⟩ := isIC_and_lowest_zero_iff.2 ⟨hmono, hT⟩
  refine ⟨⟨hg, hA, h1, isIR_of_lowest_nonneg hg h1 fun i => (h2 i).ge⟩, ?_⟩
  rw [PublicMechanism.equation_3_20 hg hA h1]
  simp only [h2, Finset.sum_const_zero, sub_zero]

/-- If the surplus of an implementable mechanism is all of `E[q (∑ ψ_i - c)]`, its payments are
those of (iii). -/
theorem payments_of_profit {M : PublicMechanism ι} (hM : M.IsImplementable D)
    (h : M.profit D c = ∫ θ, M.q θ * virtualSurplus D c θ ∂prior D) :
    (∀ i, MonotoneOn (M.toDirect.Q D i) (Set.Icc (D i).lo (D i).hi)) ∧
      ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, M.toDirect.T D i x =
        x * M.toDirect.Q D i x - ∫ s in (D i).lo..x, M.toDirect.Q D i s := by
  rw [PublicMechanism.equation_3_20 hM.rule hM.admissible hM.isIC] at h
  have h1 : ∀ i ∈ Finset.univ, 0 ≤ M.toDirect.U D i (D i).lo := fun i _ =>
    hM.isIR i _ (lo_mem (D i))
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg h1).1 (by linarith)
  exact isIC_and_lowest_zero_iff.1 ⟨hM.isIC, fun i => h2 i (Finset.mem_univ i)⟩

/-! ### Proposition 3.8 -/

/-- The bound in the proof of Proposition 3.8: if the budget constraint binds at rule (3.34), no
feasible mechanism has a higher welfare than the social surplus of this rule, and equality requires
this rule (with probability one) and exact budget balance. -/
theorem welfare_le_secondBest [Nonempty ι]
    (hreg : ∀ i, StrictMonoOn (D i).virtualValue (Set.Icc (D i).lo (D i).hi)) (hl : 0 < l)
    (hbind : ∫ θ, secondBestRule D c l θ * virtualSurplus D c θ ∂prior D = 0)
    {M : PublicMechanism ι} (hM : M.IsFeasible D c) :
    M.welfare D ≤ ∫ θ, secondBestRule D c l θ * socialSurplus c θ ∂prior D ∧
      (M.welfare D = ∫ θ, secondBestRule D c l θ * socialSurplus c θ ∂prior D →
        M.q =ᵐ[prior D] secondBestRule D c l ∧ M.profit D c = 0) := by
  obtain ⟨h1, h2⟩ := PublicMechanism.welfare_le hM
  have h3 := (PublicMechanism.isExAnteBalanced_iff_profit hM.implementable.admissible).1
    hM.balanced
  have h4 := h3.trans (PublicMechanism.profit_le hM.implementable)
  rw [secondBestRule_eq D c hl.le] at hbind ⊢
  obtain ⟨h5, h6⟩ := lagrangeRule_optimal (measurable_socialSurplus c)
    (measurable_virtualSurplus D c) (integrable_socialSurplus D c)
    (integrable_virtualSurplus D c) hl hbind hM.implementable.rule.isUnitRule h4
  refine ⟨h1.trans h5, fun h => ⟨?_, h2.1 (le_antisymm h1 (h5.trans_eq h.symm))⟩⟩
  filter_upwards [h6 (le_antisymm h5 (h.symm.trans_le h1)), lagrange_ne hreg c hl.le]
    with θ h7 h8 using h7 h8

/-- **Existence of the second best mechanism.** If the budget constraint binds at rule (3.34),
there is a second best mechanism with this deterministic rule whose payments are equal to the cost
at every type vector. -/
theorem secondBest_attained [Nontrivial ι]
    (hreg : ∀ i, StrictMonoOn (D i).virtualValue (Set.Icc (D i).lo (D i).hi)) (hl : 0 < l)
    (hbind : ∫ θ, secondBestRule D c l θ * virtualSurplus D c θ ∂prior D = 0) :
    ∃ M : PublicMechanism ι, M.q = secondBestRule D c l ∧ IsSecondBest D c M ∧
      (∀ θ, ∑ i, M.t θ i = c * M.q θ) ∧
      M.welfare D = ∫ θ, secondBestRule D c l θ * socialSurplus c θ ∂prior D := by
  have hr := (secondBestRule_isDecisionRule D c l).1
  obtain ⟨M, h1, h2, h3, h4, h5, h6⟩ := exists_balanced_mechanism (c := c) hr
    (secondBestRule_monotone hreg c hl.le) (u := fun _ => 0) (by simp [hbind])
  have hg : IsDecisionRule D M.q := h1 ▸ hr
  have h7 : M.profit D c = 0 := by
    rw [PublicMechanism.equation_3_20 hg h2 h3, h1, hbind]
    simp [h5]
  have hF : M.IsFeasible D c := ⟨⟨hg, h2, h3, h4 fun _ => le_rfl⟩,
    (PublicMechanism.isExAnteBalanced_iff_profit h2).2 h7.ge⟩
  have h8 : M.welfare D = ∫ θ, secondBestRule D c l θ * socialSurplus c θ ∂prior D := by
    rw [(PublicMechanism.welfare_le hF).2.2 h7, h1]
  refine ⟨M, h1, ⟨hF, fun M' hM' => ?_⟩, fun θ => by rw [h6, h1], h8⟩
  rw [h8]
  exact (welfare_le_secondBest hreg hl hbind hM').1

/-- Proposition 3.8 for a given multiplier at which the budget constraint binds. -/
theorem isSecondBest_iff [Nontrivial ι]
    (hreg : ∀ i, StrictMonoOn (D i).virtualValue (Set.Icc (D i).lo (D i).hi)) (hl : 0 < l)
    (hbind : ∫ θ, secondBestRule D c l θ * virtualSurplus D c θ ∂prior D = 0)
    {M : PublicMechanism ι} (hg : IsDecisionRule D M.q) (hA : M.toDirect.IsAdmissible D) :
    IsSecondBest D c M ↔
      (∀ i, MonotoneOn (M.toDirect.Q D i) (Set.Icc (D i).lo (D i).hi)) ∧
      M.q =ᵐ[prior D] secondBestRule D c l ∧
      ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, M.toDirect.T D i x =
        x * M.toDirect.Q D i x - ∫ s in (D i).lo..x, M.toDirect.Q D i s := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨M₀, -, h3, -, h4⟩ := secondBest_attained hreg hl hbind
    obtain ⟨h5, h6⟩ := welfare_le_secondBest hreg hl hbind h1
    obtain ⟨h7, h8⟩ := h6 (le_antisymm h5 (h4 ▸ h2 M₀ h3.1))
    have h9 : ∫ θ, M.q θ * virtualSurplus D c θ ∂prior D = 0 := by
      rw [← hbind]
      refine integral_congr_ae ?_
      filter_upwards [h7] with θ hθ
      rw [hθ]
    obtain ⟨h10, h11⟩ := payments_of_profit h1.implementable (h8.trans h9.symm)
    exact ⟨h10, h7, h11⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨h4, h5⟩ := implementable_of_payments hg hA h1 h3 c
    have h6 : M.profit D c = 0 := by
      rw [h5, ← hbind]
      refine integral_congr_ae ?_
      filter_upwards [h2] with θ hθ
      rw [hθ]
    have hF : M.IsFeasible D c :=
      ⟨h4, (PublicMechanism.isExAnteBalanced_iff_profit hA).2 h6.ge⟩
    refine ⟨hF, fun M' hM' => ((welfare_le_secondBest hreg hl hbind hM').1).trans_eq ?_⟩
    rw [(PublicMechanism.welfare_le hF).2.2 h6]
    refine integral_congr_ae ?_
    filter_upwards [h2] with θ hθ
    rw [hθ]

/-- **Proposition 3.8** (Börgers, pp. 56-57), corrected. Suppose `∑ lo_i < c < ∑ hi_i` and that
Assumption 3.2 holds. A direct mechanism is incentive compatible, individually rational and ex ante
budget balanced, and maximises expected welfare among all such mechanisms, iff every `Q_i` is
increasing and for some `l > 0`
(i) with probability one the good is produced iff
`∑ θ_i > c + ∑ (l / (1 + l)) (1 - F_i(θ_i)) / f_i(θ_i)`,
(ii) `E[q (∑ (θ_i - (1 - F_i) / f_i) - c)] = 0`, and
(iii) `T_i(θ_i) = θ_i Q_i(θ_i) - ∫_{lo_i}^{θ_i} Q_i(x) dx` for all `i` and `θ_i`.
The competing mechanisms may use random decisions. -/
theorem proposition_3_8 [Nontrivial ι] (h1 : ∑ i, (D i).lo < c) (h2 : c < ∑ i, (D i).hi)
    (hreg : ∀ i, StrictMonoOn (D i).virtualValue (Set.Icc (D i).lo (D i).hi))
    {M : PublicMechanism ι} (hg : IsDecisionRule D M.q) (hA : M.toDirect.IsAdmissible D) :
    IsSecondBest D c M ↔
      (∀ i, MonotoneOn (M.toDirect.Q D i) (Set.Icc (D i).lo (D i).hi)) ∧
      (∃ l : ℝ, 0 < l ∧ ∀ᵐ θ ∂prior D, M.q θ = secondBestRule D c l θ) ∧
      ∫ θ, M.q θ * virtualSurplus D c θ ∂prior D = 0 ∧
      ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, M.toDirect.T D i x =
        x * M.toDirect.Q D i x - ∫ s in (D i).lo..x, M.toDirect.Q D i s := by
  have key : ∀ {l : ℝ}, (∀ᵐ θ ∂prior D, M.q θ = secondBestRule D c l θ) →
      ∫ θ, M.q θ * virtualSurplus D c θ ∂prior D =
        ∫ θ, secondBestRule D c l θ * virtualSurplus D c θ ∂prior D := fun {l} h => by
    refine integral_congr_ae ?_
    filter_upwards [h] with θ hθ
    rw [hθ]
  constructor
  · intro h
    obtain ⟨l, hl, hbind⟩ := claim_3_3_multiplier h1 h2 hreg
    obtain ⟨h3, h4, h5⟩ := (isSecondBest_iff hreg hl hbind hg hA).1 h
    exact ⟨h3, ⟨l, hl, h4⟩, (key h4).trans hbind, h5⟩
  · rintro ⟨h3, ⟨l, hl, h4⟩, h5, h6⟩
    exact (isSecondBest_iff hreg hl ((key h4).symm.trans h5) hg hA).2 ⟨h3, h4, h6⟩

/-- **Proposition 3.8, "if"** (Börgers, pp. 56-57), as printed: a mechanism that satisfies (i) at
every possible type vector, (ii) and (iii) is second best. -/
theorem proposition_3_8_if [Nontrivial ι]
    (hreg : ∀ i, StrictMonoOn (D i).virtualValue (Set.Icc (D i).lo (D i).hi))
    {M : PublicMechanism ι} (hg : IsDecisionRule D M.q) (hA : M.toDirect.IsAdmissible D)
    (hl : 0 < l) (hi : ∀ θ, IsProfile D θ → M.q θ = secondBestRule D c l θ)
    (hii : ∫ θ, M.q θ * virtualSurplus D c θ ∂prior D = 0)
    (hiii : ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, M.toDirect.T D i x =
      x * M.toDirect.Q D i x - ∫ s in (D i).lo..x, M.toDirect.Q D i s) :
    IsSecondBest D c M := by
  have h1 : M.q =ᵐ[prior D] secondBestRule D c l :=
    (ae_isProfile D).mono fun θ hθ => hi θ hθ
  have hbind : ∫ θ, secondBestRule D c l θ * virtualSurplus D c θ ∂prior D = 0 := by
    rw [← hii]
    refine integral_congr_ae ?_
    filter_upwards [h1] with θ hθ
    rw [hθ]
  refine (isSecondBest_iff hreg hl hbind hg hA).2 ⟨fun i => ?_, h1, hiii⟩
  refine (secondBestRule_monotone hreg c hl.le i).congr fun x hx => ?_
  refine integral_congr_ae ?_
  filter_upwards [ae_isProfile_update D hx] with y hy using (hi _ hy).symm

/-- A second best mechanism exists in the nontrivial case. Its rule is deterministic and equal to
(3.34) at every type vector, and its payments are equal to the cost at every type vector; it is
therefore second best also among the ex post budget balanced mechanisms with values in `{0, 1}`. -/
theorem proposition_3_8_exists [Nontrivial ι] (h1 : ∑ i, (D i).lo < c) (h2 : c < ∑ i, (D i).hi)
    (hreg : ∀ i, StrictMonoOn (D i).virtualValue (Set.Icc (D i).lo (D i).hi)) :
    ∃ l : ℝ, 0 < l ∧ ∃ M : PublicMechanism ι, M.q = secondBestRule D c l ∧
      IsDeterministic D M.q ∧ IsSecondBest D c M ∧ ∀ θ, ∑ i, M.t θ i = c * M.q θ := by
  obtain ⟨l, hl, hbind⟩ := claim_3_3_multiplier h1 h2 hreg
  obtain ⟨M, h3, h4, h5, -⟩ := secondBest_attained hreg hl hbind
  exact ⟨l, hl, M, h3, h3 ▸ (secondBestRule_isDecisionRule D c l).2, h4, h5⟩

/-- Uniqueness: two second best mechanisms have the same decision rule outside a set of probability
zero, and each agent's interim payments agree at almost every type. -/
theorem proposition_3_8_unique [Nontrivial ι] (h1 : ∑ i, (D i).lo < c) (h2 : c < ∑ i, (D i).hi)
    (hreg : ∀ i, StrictMonoOn (D i).virtualValue (Set.Icc (D i).lo (D i).hi))
    {M M' : PublicMechanism ι} (hM : IsSecondBest D c M) (hM' : IsSecondBest D c M') :
    M.q =ᵐ[prior D] M'.q ∧
      ∀ i, ∀ᵐ x ∂(D i).measure, M.toDirect.T D i x = M'.toDirect.T D i x := by
  obtain ⟨l, hl, hbind⟩ := claim_3_3_multiplier h1 h2 hreg
  obtain ⟨-, h3, h4⟩ := (isSecondBest_iff hreg hl hbind hM.1.implementable.rule
    hM.1.implementable.admissible).1 hM
  obtain ⟨-, h5, h6⟩ := (isSecondBest_iff hreg hl hbind hM'.1.implementable.rule
    hM'.1.implementable.admissible).1 hM'
  have h7 : M.q =ᵐ[prior D] M'.q := h3.trans h5.symm
  refine ⟨h7, fun i => ?_⟩
  have h8 : ∀ᵐ z ∂(D i).measure, M.toDirect.Q D i z = M'.toDirect.Q D i z :=
    interimAlloc_ae_eq hM.1.implementable.rule.measurable hM'.1.implementable.rule.measurable h7
  have h9 : ∀ᵐ z ∂volume, z ∈ Set.Icc (D i).lo (D i).hi →
      M.toDirect.Q D i z = M'.toDirect.Q D i z := by
    rw [TypeDensity.measure,
      ae_withDensity_iff (D i).measurable_dens.real_toNNReal.coe_nnreal_ennreal] at h8
    filter_upwards [h8] with z hz hz'
    refine hz ?_
    simpa using (D i).dens_pos z hz'
  filter_upwards [h8, ae_type_mem (D i)] with x hx hx'
  rw [h4 i x hx', h6 i x hx', hx]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [h9] with z hz hz'
  rw [Set.uIoc_of_le hx'.1] at hz'
  exact hz ⟨hz'.1.le, hz'.2.trans hx'.2⟩

/-! ### Changing the decision at one type vector -/

/-- With at least two agents, changing a rule at a single vector `p` changes no interim
probability. -/
theorem interimAlloc_change_at [Nontrivial ι] (p : ι → ℝ) {g g' : (ι → ℝ) → ℝ}
    (h : ∀ θ, θ ≠ p → g' θ = g θ) (i : ι) (z : ℝ) :
    interimAlloc D (fun θ (_ : ι) => g' θ) i z = interimAlloc D (fun θ (_ : ι) => g θ) i z := by
  obtain ⟨j, hj⟩ := exists_ne i
  refine integral_congr_ae ?_
  filter_upwards [ae_type_ne D j (g := fun _ => p j) measurable_const fun _ _ => rfl] with y hy
  refine h _ fun h1 => hy ?_
  rw [← h1, Function.update_of_ne hj]

omit [DecidableEq ι] in
theorem ae_ne_point [Nonempty ι] (D : ι → TypeDensity) (p : ι → ℝ) : ∀ᵐ θ ∂prior D, θ ≠ p := by
  classical
  obtain ⟨j⟩ := ‹Nonempty ι›
  filter_upwards [ae_type_ne D j (g := fun _ => p j) measurable_const fun _ _ => rfl] with y hy h
  exact hy (congrFun h j)

/-- The mechanism with the decision `v` at the type vector `p`. -/
noncomputable def changeAt (M : PublicMechanism ι) (p : ι → ℝ) (v : ℝ) : PublicMechanism ι :=
  ⟨Function.update M.q p v, M.t⟩

theorem changeAt_facts [Nontrivial ι] {M : PublicMechanism ι} (hg : IsDecisionRule D M.q)
    (hA : M.toDirect.IsAdmissible D) (p : ι → ℝ) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    IsDecisionRule D (changeAt M p v).q ∧ (changeAt M p v).toDirect.IsAdmissible D ∧
      (changeAt M p v).q =ᵐ[prior D] M.q ∧
      (∀ i, (changeAt M p v).toDirect.Q D i = M.toDirect.Q D i) ∧
      (∀ i, (changeAt M p v).toDirect.T D i = M.toDirect.T D i) ∧ (changeAt M p v).q p = v := by
  have h0 : ∀ θ, θ ≠ p → (changeAt M p v).q θ = M.q θ := fun θ hθ => Function.update_of_ne hθ _ _
  have hp : (changeAt M p v).q p = v := Function.update_self _ _ _
  have hg' : IsDecisionRule D (changeAt M p v).q := by
    refine ⟨?_, fun θ hθ => ?_⟩
    · have e : (changeAt M p v).q = ({p} : Set (ι → ℝ)).piecewise (fun _ => v) M.q := by
        funext θ
        by_cases h : θ = p
        · subst h; rw [hp]; simp
        · rw [h0 θ h, Set.piecewise_eq_of_notMem _ _ _ (by simpa using h)]
      rw [e]
      exact Measurable.piecewise (measurableSet_singleton p) measurable_const hg.measurable
    · by_cases h : θ = p
      · subst h; rw [hp]; exact hv
      · rw [h0 θ h]; exact hg.mem_Icc θ hθ
  exact ⟨hg', ⟨hg'.isAdmissibleRule, hA.measurable_t, hA.integrable_t, hA.interim_t⟩,
    (ae_ne_point D p).mono h0, fun i => funext fun z => interimAlloc_change_at p h0 i z,
    fun _ => rfl, hp⟩

/-- **Proposition 3.8 is false as printed** (Börgers, p. 56): in every environment that satisfies
its hypotheses there is a second best mechanism, with decisions in `{0, 1}`, for which no `l > 0`
satisfies (i) for all `θ ∈ Θ`. -/
theorem proposition_3_8_printed_false [Nontrivial ι] (h1 : ∑ i, (D i).lo < c)
    (h2 : c < ∑ i, (D i).hi)
    (hreg : ∀ i, StrictMonoOn (D i).virtualValue (Set.Icc (D i).lo (D i).hi)) :
    ∃ M : PublicMechanism ι, IsDeterministic D M.q ∧ IsSecondBest D c M ∧
      ¬∃ l : ℝ, 0 < l ∧ ∀ θ, IsProfile D θ → M.q θ = secondBestRule D c l θ := by
  obtain ⟨l, hl, hbind⟩ := claim_3_3_multiplier h1 h2 hreg
  obtain ⟨M, h3, h4, -, -⟩ := secondBest_attained hreg hl hbind
  set p : ι → ℝ := fun i => (D i).hi
  obtain ⟨h5, h6, h7⟩ := (isSecondBest_iff hreg hl hbind h4.1.implementable.rule
    h4.1.implementable.admissible).1 h4
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := changeAt_facts h4.1.implementable.rule
    h4.1.implementable.admissible p (v := 0) ⟨le_rfl, zero_le_one⟩
  refine ⟨changeAt M p 0, fun θ hθ => ?_, (isSecondBest_iff hreg hl hbind f1 f2).2
    ⟨fun i => by rw [f4]; exact h5 i, f3.trans h6, fun i => by rw [f4, f5]; exact h7 i⟩, ?_⟩
  · by_cases h : θ = p
    · subst h; exact Or.inl f6
    · have : (changeAt M p 0).q θ = M.q θ := Function.update_of_ne h _ _
      rw [this, h3]
      exact (secondBestRule_isDecisionRule D c l).2 θ hθ
  · rintro ⟨l', hl', h8⟩
    have h9 := h8 p fun i => hi_mem (D i)
    rw [f6] at h9
    have h10 : secondBestRule D c l' p = 1 := by
      refine Set.indicator_of_mem (s := {θ : ι → ℝ | c + ∑ i, l' / (1 + l') *
        ((1 - (D i).cdf (θ i)) / (D i).dens (θ i)) < ∑ i, θ i}) ?_ 1
      have h11 : ∀ i, (1 - (D i).cdf (p i)) / (D i).dens (p i) = 0 := fun i =>
        (inverseHazard_nonneg (D i) (hi_mem (D i))).2.2
      simpa [h11] using h2
    rw [h10] at h9
    exact zero_ne_one h9

omit [DecidableEq ι] in
/-- Börgers, p. 57: the second best mechanism undersupplies the public good. At every type vector
other than that of the highest types the good is produced only if the sum of the valuations exceeds
a bound that is larger than `c`; it is never produced when the first best rule does not produce; and
the probability of production is smaller than in the first best. -/
theorem claim_3_3_undersupply [Nontrivial ι] (h1 : ∑ i, (D i).lo < c) (h2 : c < ∑ i, (D i).hi)
    (hl : 0 < l) (hbind : ∫ θ, secondBestRule D c l θ * virtualSurplus D c θ ∂prior D = 0) :
    (∀ θ, IsProfile D θ → (∃ i, θ i ≠ (D i).hi) →
      c < c + ∑ i, l / (1 + l) * ((1 - (D i).cdf (θ i)) / (D i).dens (θ i))) ∧
    (∀ θ, IsProfile D θ → secondBestRule D c l θ ≤ firstBestRule c θ) ∧
    ∫ θ, secondBestRule D c l θ ∂prior D < ∫ θ, firstBestRule c θ ∂prior D := by
  have hw : 0 < l / (1 + l) := by positivity
  have h3 : ∀ θ, IsProfile D θ →
      ∀ i, 0 ≤ l / (1 + l) * ((1 - (D i).cdf (θ i)) / (D i).dens (θ i)) := fun θ hθ i =>
    mul_nonneg hw.le (inverseHazard_nonneg (D i) (hθ i)).1
  have hle : ∀ θ, IsProfile D θ → secondBestRule D c l θ ≤ firstBestRule c θ := fun θ hθ => by
    have h4 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h3 θ hθ i
    by_cases h : c + ∑ i, l / (1 + l) * ((1 - (D i).cdf (θ i)) / (D i).dens (θ i)) < ∑ i, θ i
    · rw [firstBestRule_of_le (by linarith)]
      exact ((secondBestRule_isDecisionRule D c l).1.mem_Icc θ hθ).2
    · have : secondBestRule D c l θ = 0 := Set.indicator_of_notMem h 1
      rw [this]
      exact ((firstBestRule_isDecisionRule D c).1.mem_Icc θ hθ).1
  refine ⟨fun θ hθ ⟨i, hi⟩ => ?_, hle, ?_⟩
  · refine lt_add_of_pos_right c (Finset.sum_pos' (fun j _ => h3 θ hθ j) ⟨i, Finset.mem_univ i, ?_⟩)
    exact mul_pos hw ((inverseHazard_nonneg (D i) (hθ i)).2.1 (lt_of_le_of_ne (hθ i).2 hi))
  · have hs := (secondBestRule_isDecisionRule D c l).1.integrable
    have hf := (firstBestRule_isDecisionRule D c).1.integrable
    have hae : ∀ᵐ θ ∂prior D, secondBestRule D c l θ ≤ firstBestRule c θ :=
      (ae_isProfile D).mono hle
    refine lt_of_le_of_ne (integral_mono_ae hs hf hae) fun h => ?_
    have h4 := (integral_eq_iff_of_ae_le hs hf hae).1 h
    refine (firstBest_virtual_neg h1 h2).ne ?_
    rw [← hbind]
    refine integral_congr_ae ?_
    filter_upwards [h4] with θ hθ
    rw [hθ]

/-! ### Profit maximisation: Proposition 3.9 -/

/-- A profit maximising mechanism (Börgers, p. 57): it maximises the expected profit among all
incentive compatible and individually rational mechanisms. -/
def IsProfitMaximizing (D : ι → TypeDensity) (c : ℝ) (M : PublicMechanism ι) : Prop :=
  M.IsImplementable D ∧
    ∀ M' : PublicMechanism ι, M'.IsImplementable D → M'.profit D c ≤ M.profit D c

omit [DecidableEq ι] in
/-- **(3.36)** and its pointwise maximisation: no mechanism has a higher profit than
`E[q (∑ ψ_i - c)]` at the profit maximising rule, and equality requires this rule with probability
one. -/
theorem profit_le_max [Nonempty ι]
    (hreg : ∀ i, StrictMonoOn (D i).virtualValue (Set.Icc (D i).lo (D i).hi))
    {g : (ι → ℝ) → ℝ} (hg : IsUnitRule (prior D) g) :
    ∫ θ, g θ * virtualSurplus D c θ ∂prior D ≤
        ∫ θ, profitRule D c θ * virtualSurplus D c θ ∂prior D ∧
      (∫ θ, g θ * virtualSurplus D c θ ∂prior D =
        ∫ θ, profitRule D c θ * virtualSurplus D c θ ∂prior D →
        g =ᵐ[prior D] profitRule D c) := by
  obtain ⟨h1, h2⟩ := lagrangeRule_max (measurable_virtualSurplus D c)
    (measurable_virtualSurplus D c) (integrable_virtualSurplus D c)
    (integrable_virtualSurplus D c) 0 hg
  rw [zero_mul, zero_mul, add_zero, add_zero, ← profitRule_eq] at h1 h2
  refine ⟨h1, fun h => ?_⟩
  filter_upwards [h2 h, weighted_ne hreg c (m := 1) ⟨zero_le_one, le_rfl⟩] with θ h3 h4
  refine h3 ?_
  simpa using h4

/-- A profit maximising mechanism exists. Its decisions are in `{0, 1}`, and every agent's payment
depends on her own report only. -/
theorem proposition_3_9_exists [Nonempty ι]
    (hreg : ∀ i, StrictMonoOn (D i).virtualValue (Set.Icc (D i).lo (D i).hi)) (c : ℝ) :
    ∃ M : PublicMechanism ι, M.q = profitRule D c ∧ IsDeterministic D M.q ∧
      IsProfitMaximizing D c M ∧
      M.profit D c = ∫ θ, profitRule D c θ * virtualSurplus D c θ ∂prior D := by
  have hr := (profitRule_isDecisionRule D c).1
  set K := canonical D (fun θ (_ : ι) => profitRule D c θ) fun _ => 0
  have hA : K.IsAdmissible D := hr.isAdmissibleRule.canonical_isAdmissible _
  have hC : K.IsIC D := canonical_isIC D (profitRule_monotone hreg c) _
  have hI : (⟨profitRule D c, K.t⟩ : PublicMechanism ι).IsImplementable D :=
    ⟨hr, hA, hC, canonical_isIR (interimAlloc_public_nonneg hr) fun _ => le_rfl⟩
  have hp : (⟨profitRule D c, K.t⟩ : PublicMechanism ι).profit D c =
      ∫ θ, profitRule D c θ * virtualSurplus D c θ ∂prior D := by
    rw [PublicMechanism.equation_3_20 (M := ⟨profitRule D c, K.t⟩) hr hA hC]
    have : ∀ i, (PublicMechanism.toDirect ⟨profitRule D c, K.t⟩).U D i (D i).lo = 0 := fun i =>
      canonical_U_lowest D _ (fun _ => 0) i
    simp [this]
  refine ⟨_, rfl, (profitRule_isDecisionRule D c).2, ⟨hI, fun M' hM' => ?_⟩, hp⟩
  rw [hp]
  exact (PublicMechanism.profit_le hM').trans (profit_le_max hreg hM'.rule.isUnitRule).1

/-- **Proposition 3.9** (Börgers, pp. 57-58), corrected. Under Assumption 3.2 a direct mechanism is
incentive compatible and individually rational and maximises expected profit among all such
mechanisms iff every `Q_i` is increasing,
(i) with probability one the good is produced iff `∑ θ_i > c + ∑ (1 - F_i(θ_i)) / f_i(θ_i)`, and
(ii) `T_i(θ_i) = θ_i Q_i(θ_i) - ∫_{lo_i}^{θ_i} Q_i(x) dx` for all `i` and `θ_i`. -/
theorem proposition_3_9 [Nonempty ι]
    (hreg : ∀ i, StrictMonoOn (D i).virtualValue (Set.Icc (D i).lo (D i).hi))
    {M : PublicMechanism ι} (hg : IsDecisionRule D M.q) (hA : M.toDirect.IsAdmissible D) :
    IsProfitMaximizing D c M ↔
      (∀ i, MonotoneOn (M.toDirect.Q D i) (Set.Icc (D i).lo (D i).hi)) ∧
      (∀ᵐ θ ∂prior D, M.q θ = profitRule D c θ) ∧
      ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, M.toDirect.T D i x =
        x * M.toDirect.Q D i x - ∫ s in (D i).lo..x, M.toDirect.Q D i s := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨M₀, -, -, h3, h4⟩ := proposition_3_9_exists hreg c
    obtain ⟨h5, h6⟩ := profit_le_max (c := c) hreg h1.rule.isUnitRule
    have h7 := PublicMechanism.profit_le (c := c) h1
    have h8 := h4 ▸ h2 M₀ h3.1
    obtain ⟨h9, h10⟩ := payments_of_profit h1 (le_antisymm h7 (h5.trans h8))
    exact ⟨h9, h6 (le_antisymm h5 (h8.trans h7)), h10⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨h4, h5⟩ := implementable_of_payments hg hA h1 h3 c
    refine ⟨h4, fun M' hM' => (PublicMechanism.profit_le hM').trans
      ((profit_le_max hreg hM'.rule.isUnitRule).1.trans_eq ?_)⟩
    rw [h5]
    refine integral_congr_ae ?_
    filter_upwards [h2] with θ hθ
    rw [hθ]

/-- **Proposition 3.9, "if"** (Börgers, p. 57), as printed, with (i) at every possible type
vector. -/
theorem proposition_3_9_if [Nonempty ι]
    (hreg : ∀ i, StrictMonoOn (D i).virtualValue (Set.Icc (D i).lo (D i).hi))
    {M : PublicMechanism ι} (hg : IsDecisionRule D M.q) (hA : M.toDirect.IsAdmissible D)
    (hi : ∀ θ, IsProfile D θ → M.q θ = profitRule D c θ)
    (hii : ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, M.toDirect.T D i x =
      x * M.toDirect.Q D i x - ∫ s in (D i).lo..x, M.toDirect.Q D i s) :
    IsProfitMaximizing D c M := by
  refine (proposition_3_9 hreg hg hA).2 ⟨fun i => ?_, (ae_isProfile D).mono hi, hii⟩
  refine (profitRule_monotone hreg c i).congr fun x hx => ?_
  refine integral_congr_ae ?_
  filter_upwards [ae_isProfile_update D hx] with y hy using (hi _ hy).symm

/-- **Proposition 3.9 is false as printed** (Börgers, p. 57): in every environment with at least two
agents that satisfies Assumption 3.2 there is a profit maximising mechanism, with decisions in
`{0, 1}`, that violates (i) at some type vector. -/
theorem proposition_3_9_printed_false [Nontrivial ι]
    (hreg : ∀ i, StrictMonoOn (D i).virtualValue (Set.Icc (D i).lo (D i).hi)) (c : ℝ) :
    ∃ M : PublicMechanism ι, IsDeterministic D M.q ∧ IsProfitMaximizing D c M ∧
      ¬∀ θ, IsProfile D θ → M.q θ = profitRule D c θ := by
  obtain ⟨M, h3, h3', h4, -⟩ := proposition_3_9_exists hreg c
  set p : ι → ℝ := fun i => (D i).hi
  have hpp : IsProfile D p := fun i => hi_mem (D i)
  have hpv := (profitRule_isDecisionRule D c).2 p hpp
  have hv : 1 - profitRule D c p ∈ Set.Icc (0 : ℝ) 1 := by
    rcases hpv with h | h <;> rw [h] <;> norm_num
  obtain ⟨h5, h6, h7⟩ := (proposition_3_9 hreg h4.1.rule h4.1.admissible).1 h4
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := changeAt_facts h4.1.rule h4.1.admissible p hv
  refine ⟨changeAt M p (1 - profitRule D c p), fun θ hθ => ?_, (proposition_3_9 hreg f1 f2).2
    ⟨fun i => by rw [f4]; exact h5 i, f3.trans h6, fun i => by rw [f4, f5]; exact h7 i⟩, ?_⟩
  · by_cases h : θ = p
    · subst h
      rw [f6]
      rcases hpv with h | h <;> rw [h] <;> norm_num
    · have : (changeAt M p (1 - profitRule D c p)).q θ = M.q θ := Function.update_of_ne h _ _
      rw [this]
      exact h3' θ hθ
  · intro h
    have h8 := h p hpp
    rw [f6] at h8
    rcases hpv with h | h <;> rw [h] at h8 <;> norm_num at h8

omit [DecidableEq ι] in
/-- Börgers, p. 58, comparing Propositions 3.8 and 3.9: the profit maximising supplier produces the
public good only if the second best mechanism does, and with a smaller probability. -/
theorem claim_3_3_profit_undersupply [Nonempty ι] (h2 : c < ∑ i, (D i).hi) (hl : 0 < l)
    (hreg : ∀ i, StrictMonoOn (D i).virtualValue (Set.Icc (D i).lo (D i).hi))
    (hbind : ∫ θ, secondBestRule D c l θ * virtualSurplus D c θ ∂prior D = 0) :
    (∀ θ, IsProfile D θ → profitRule D c θ ≤ secondBestRule D c l θ) ∧
      ∫ θ, profitRule D c θ ∂prior D < ∫ θ, secondBestRule D c l θ ∂prior D := by
  have hp : 0 < 1 + l := by linarith
  have hw : l / (1 + l) ≤ 1 := (div_le_one hp).2 (by linarith)
  have hle : ∀ θ, IsProfile D θ → profitRule D c θ ≤ secondBestRule D c l θ := fun θ hθ => by
    by_cases h : c + ∑ i, (1 - (D i).cdf (θ i)) / (D i).dens (θ i) < ∑ i, θ i
    · have h4 : c + ∑ i, l / (1 + l) * ((1 - (D i).cdf (θ i)) / (D i).dens (θ i)) <
          ∑ i, θ i := lt_of_le_of_lt (add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
        mul_le_of_le_one_left (inverseHazard_nonneg (D i) (hθ i)).1 hw)) h
      have h5 : secondBestRule D c l θ = 1 := Set.indicator_of_mem (s := {θ : ι → ℝ | c + ∑ i,
        l / (1 + l) * ((1 - (D i).cdf (θ i)) / (D i).dens (θ i)) < ∑ i, θ i}) h4 1
      rw [h5]
      exact ((profitRule_isDecisionRule D c).1.mem_Icc θ hθ).2
    · have : profitRule D c θ = 0 := Set.indicator_of_notMem h 1
      rw [this]
      exact ((secondBestRule_isDecisionRule D c l).1.mem_Icc θ hθ).1
  refine ⟨hle, ?_⟩
  have hs := (secondBestRule_isDecisionRule D c l).1.integrable
  have hf := (profitRule_isDecisionRule D c).1.integrable
  have hae : ∀ᵐ θ ∂prior D, profitRule D c θ ≤ secondBestRule D c l θ :=
    (ae_isProfile D).mono hle
  refine lt_of_le_of_ne (integral_mono_ae hf hs hae) fun h => ?_
  have h4 := (integral_eq_iff_of_ae_le hf hs hae).1 h
  obtain ⟨g, hg, h5⟩ := slater_public h2
  have h6 := h5.trans_le (profit_le_max hreg hg).1
  refine h6.ne' ?_
  rw [← hbind]
  refine integral_congr_ae ?_
  filter_upwards [h4] with θ hθ
  rw [hθ]

end Borgers.BayesianExamples
