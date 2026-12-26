/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersDynamicDesign.SeqAuctionModel

/-!
# The optimal mechanism with several buyers

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 11.2.3 (pp. 226-227).

* `strictAlloc`: the allocation rule of p. 226, which keeps the good if two buyers have the same
  largest virtual valuation; `topAlloc`: the same rule with ties broken in favour of the buyer
  with the smaller number. Both are increasing in the buyer's own virtual valuation.
* `Assumption112`: Assumption 11.2.
* `SeqAuction.IsFeasible.revenue_le`: an upper bound for the revenue of all feasible mechanisms,
  and when it is attained. It needs no regularity.
* `claim_11_2_many_Q_monotone`, `claim_11_2_many_implementable`: under Assumption 11.2 the expected
  winning probabilities are increasing, so the rule can be implemented.
* `proposition_11_11_iff`: the exact form of Proposition 11.11. A mechanism is optimal iff it is
  feasible, maximises `∑ ψ_i q_i` with probability one, and has the interim payments (ii).
* `proposition_11_11`: if `ψ_i(τ_i, ·)` is strictly increasing, then ties have probability zero and
  a mechanism is optimal iff (i) holds with probability one and (ii) holds.

The book states (i) for all profiles of types, and has only weak monotonicity in Assumption 11.2.
Counterexamples to both directions of the printed statement are in `SeqAuctionExamples`.
-/

namespace Borgers.DynamicDesign

open MeasureTheory Function MWG.MechanismDesign

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### The allocation rules -/

open Classical in
/-- **The allocation rule of p. 226** (Börgers), as a function of the virtual valuations: buyer `i`
gets the good iff `ψ_i > 0` and `ψ_i > ψ_j` for all `j ≠ i`. -/
noncomputable def strictAlloc (J : ι → ℝ) (i : ι) : ℝ :=
  if 0 < J i ∧ ∀ j, j ≠ i → J j < J i then 1 else 0

open Classical in
/-- The allocation rule of p. 226 with ties broken in favour of the buyer with the smaller
number. -/
noncomputable def topAlloc (J : ι → ℝ) (i : ι) : ℝ :=
  if 0 < J i ∧ ∀ j, j ≠ i → J j < J i ∨ (J j = J i ∧ i < j) then 1 else 0

omit [Fintype ι] in
theorem topAlloc_winner_unique {J : ι → ℝ} {i k : ι}
    (hi : 0 < J i ∧ ∀ j, j ≠ i → J j < J i ∨ (J j = J i ∧ i < j))
    (hk : 0 < J k ∧ ∀ j, j ≠ k → J j < J k ∨ (J j = J k ∧ k < j)) : i = k := by
  by_contra hne
  rcases hi.2 k (Ne.symm hne) with h1 | ⟨h1, h2⟩ <;> rcases hk.2 i hne with h3 | ⟨h3, h4⟩
  · linarith
  · linarith
  · linarith
  · exact absurd h2 (not_lt.2 h4.le)

/-- If some virtual valuation is positive, then `topAlloc` gives the good to a buyer with the
largest one. -/
theorem topAlloc_cases (J : ι → ℝ) :
    (∃ i, 0 < J i ∧ (∀ j, J j ≤ J i) ∧ ∀ j, topAlloc J j = if j = i then 1 else 0) ∨
      ((∀ i, J i ≤ 0) ∧ ∀ i, topAlloc J i = 0) := by
  classical
  by_cases h : ∃ i, 0 < J i
  · left
    obtain ⟨i₀, hi₀⟩ := h
    obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ J ⟨i₀, Finset.mem_univ _⟩
    set s := Finset.univ.filter fun i => J i = J m with hs
    have hne : s.Nonempty := ⟨m, by simp [hs]⟩
    set i := s.min' hne with hi
    have hiJ : J i = J m := (Finset.mem_filter.1 (s.min'_mem hne)).2
    have hwin : 0 < J i ∧ ∀ j, j ≠ i → J j < J i ∨ (J j = J i ∧ i < j) := by
      refine ⟨hiJ ▸ hi₀.trans_le (hm i₀ (Finset.mem_univ _)), fun j hj => ?_⟩
      rcases (hm j (Finset.mem_univ _)).lt_or_eq with h1 | h1
      · exact Or.inl (hiJ ▸ h1)
      · refine Or.inr ⟨h1.trans hiJ.symm, lt_of_le_of_ne (s.min'_le j ?_) (Ne.symm hj)⟩
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩
    refine ⟨i, hwin.1, fun j => hiJ ▸ hm j (Finset.mem_univ _), fun j => ?_⟩
    unfold topAlloc
    by_cases hj : j = i
    · subst hj
      rw [ite_eq_left hwin, ite_eq_left rfl]
    · rw [ite_eq_right fun h1 => hj (topAlloc_winner_unique h1 hwin), ite_eq_right hj]
  · right
    push Not at h
    exact ⟨h, fun i => ite_eq_right fun h1 => absurd h1.1 (not_lt.2 (h i))⟩

/-- "The seller's objective is maximized when full weight is placed on the maximal virtual
valuation, provided that it is positive" (Börgers, p. 226). -/
theorem topAlloc_optimal (J : ι → ℝ) : PointwiseOptAlloc J (topAlloc J) := by
  rcases topAlloc_cases J with ⟨i, hi, hmax, htop⟩ | ⟨hneg, htop⟩
  · have hsum : ∑ j, topAlloc J j = 1 := by simp [htop]
    have hval : ∑ j, topAlloc J j * J j = J i := by simp [htop]
    refine ⟨⟨fun j => ?_, hsum.le⟩, fun w hw => ?_⟩
    · rw [htop]
      split_ifs <;> norm_num
    · rw [hval]
      calc ∑ j, w j * J j ≤ ∑ j, w j * J i :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hmax j) (hw.1 j)
        _ = (∑ j, w j) * J i := (Finset.sum_mul _ _ _).symm
        _ ≤ J i := mul_le_of_le_one_left hi.le hw.2
  · refine ⟨⟨fun j => (htop j).ge, by simp [htop]⟩, fun w hw => ?_⟩
    have : ∑ j, topAlloc J j * J j = 0 := by simp [htop]
    rw [this]
    exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hw.1 j) (hneg j)

/-- Without ties at the top the two rules coincide. -/
theorem strictAlloc_eq_topAlloc {J : ι → ℝ} (h : ∀ i j, i ≠ j → 0 < J i → J i ≠ J j) :
    strictAlloc J = topAlloc J := by
  funext i
  unfold strictAlloc topAlloc
  congr 1
  refine propext (and_congr_right fun h0 => forall₂_congr fun j hj => ?_)
  exact ⟨Or.inl, fun h1 => h1.resolve_right fun h2 => h i j (Ne.symm hj) h0 h2.1.symm⟩

/-- The rule of p. 226 gives the good to at most one buyer. -/
theorem strictAlloc_feas (J : ι → ℝ) : FeasAlloc (strictAlloc J) := by
  have hle : ∀ i, strictAlloc J i ≤ topAlloc J i := fun i => by
    unfold strictAlloc topAlloc
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ⟨h1.1, fun j hj => Or.inl (h1.2 j hj)⟩ h2
    · exact zero_le_one
    · exact le_rfl
  refine ⟨fun i => ?_, (Finset.sum_le_sum fun i _ => hle i).trans (topAlloc_optimal J).1.2⟩
  unfold strictAlloc
  split_ifs <;> norm_num

/-- **The maximiser is unique without ties** (Börgers, p. 226). If the virtual valuations are
different from each other and from zero, then the only feasible allocation that maximises
`∑ ψ_i q_i` is the rule of p. 226. -/
theorem pointwiseOpt_unique {J w : ι → ℝ} (h1 : ∀ i j, i ≠ j → J i ≠ J j) (h0 : ∀ i, J i ≠ 0) :
    PointwiseOptAlloc J w ↔ w = strictAlloc J := by
  have htop := strictAlloc_eq_topAlloc (J := J) fun i j hij _ => h1 i j hij
  refine ⟨fun hw => ?_, fun h => h ▸ htop ▸ topAlloc_optimal J⟩
  have hval : ∑ i, w i * J i = ∑ i, topAlloc J i * J i :=
    le_antisymm ((topAlloc_optimal J).2 w hw.1) (hw.2 _ (topAlloc_optimal J).1)
  rw [htop]
  rcases topAlloc_cases J with ⟨i, hi, hmax, ht⟩ | ⟨hneg, ht⟩
  · have hv : ∑ j, w j * J j = J i := by simp [hval, ht]
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ w j * (J i - J j) := fun j _ =>
      mul_nonneg (hw.1.1 j) (sub_nonneg.2 (hmax j))
    have e : ∑ j, w j * (J i - J j) + (1 - ∑ j, w j) * J i = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [hv]
      ring
    have h2 := Finset.sum_nonneg hnn
    have h3 : 0 ≤ (1 - ∑ j, w j) * J i := mul_nonneg (sub_nonneg.2 hw.1.2) hi.le
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (by linarith)
    have h5 : ∑ j, w j = 1 := by
      have := (mul_eq_zero.1 (by linarith : (1 - ∑ j, w j) * J i = 0)).resolve_right hi.ne'
      linarith
    have h6 : ∀ j, j ≠ i → w j = 0 := fun j hj =>
      (mul_eq_zero.1 (h4 j (Finset.mem_univ _))).resolve_right
        (sub_ne_zero.2 (h1 i j (Ne.symm hj)))
    funext j
    rw [ht]
    split_ifs with hj
    · subst hj
      rwa [Finset.sum_eq_single j (fun k _ hk => h6 k hk)
        (fun h => absurd (Finset.mem_univ _) h)] at h5
    · exact h6 j hj
  · have hv : ∑ j, w j * J j = 0 := by simp [hval, ht]
    have h4 := (Finset.sum_eq_zero_iff_of_nonpos fun j _ =>
      mul_nonpos_of_nonneg_of_nonpos (hw.1.1 j) (hneg j)).1 hv
    funext j
    rw [ht]
    exact (mul_eq_zero.1 (h4 j (Finset.mem_univ _))).resolve_right (h0 j)

/-- What the proofs below need of an allocation rule `w`, a function of the virtual valuations. -/
structure IsAuctionRule (w : (ι → ℝ) → ι → ℝ) : Prop where
  feas : ∀ J, FeasAlloc (w J)
  meas : ∀ i, Measurable fun J => w J i
  mono : ∀ J i x y, x ≤ y → w (update J i x) i ≤ w (update J i y) i

theorem topAlloc_isRule : IsAuctionRule (topAlloc (ι := ι)) := by
  refine ⟨fun J => (topAlloc_optimal J).1, fun i => ?_, fun J i x y hxy => ?_⟩
  · refine Measurable.ite ?_ measurable_const measurable_const
    refine (measurableSet_lt measurable_const (measurable_pi_apply i)).inter ?_
    refine MeasurableSet.congr (s := ⋂ j, {J : ι → ℝ | j ≠ i →
      J j < J i ∨ (J j = J i ∧ i < j)}) (MeasurableSet.iInter fun j => ?_)
      (Set.ext fun J => Set.mem_iInter)
    by_cases hj : j = i
    · simp [hj]
    · simp only [ne_eq, hj, not_false_eq_true, true_implies]
      exact (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)).union
        ((measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply i)).inter
          (MeasurableSet.const _))
  · unfold topAlloc
    simp only [update_self]
    split_ifs with h1 h2
    · exact le_rfl
    · refine absurd ⟨h1.1.trans_le hxy, fun j hj => ?_⟩ h2
      have := h1.2 j hj
      rw [update_of_ne hj] at this ⊢
      rcases this with h3 | ⟨h3, h4⟩
      · exact Or.inl (h3.trans_le hxy)
      · rcases hxy.lt_or_eq with h5 | h5
        · exact Or.inl (h3 ▸ h5)
        · exact Or.inr ⟨h3.trans h5, h4⟩
    · exact zero_le_one
    · exact le_rfl

theorem strictAlloc_isRule : IsAuctionRule (strictAlloc (ι := ι)) := by
  refine ⟨strictAlloc_feas, fun i => ?_, fun J i x y hxy => ?_⟩
  · refine Measurable.ite ?_ measurable_const measurable_const
    refine (measurableSet_lt measurable_const (measurable_pi_apply i)).inter ?_
    refine MeasurableSet.congr (s := ⋂ j, {J : ι → ℝ | j ≠ i → J j < J i})
      (MeasurableSet.iInter fun j => ?_) (Set.ext fun J => Set.mem_iInter)
    by_cases hj : j = i
    · simp [hj]
    · simp only [ne_eq, hj, not_false_eq_true, true_implies]
      exact measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
  · unfold strictAlloc
    simp only [update_self]
    split_ifs with h1 h2
    · exact le_rfl
    · refine absurd ⟨h1.1.trans_le hxy, fun j hj => ?_⟩ h2
      have := h1.2 j hj
      rw [update_of_ne hj] at this ⊢
      exact this.trans_le hxy
    · exact zero_le_one
    · exact le_rfl

/-! ### An upper bound for the revenue -/

/-- **Assumption 11.2** (Börgers, p. 226): `ψ_i(τ_i, θ_i)` is increasing in `τ_i` and `θ_i`. -/
def Assumption112 (M : ι → SeqModel) : Prop := ∀ i, (M i).IsRegular

/-- `E[∑ ψ_i q_i]` for the rule that gives the good to a buyer with the largest virtual valuation,
if it is positive: the expected value of the largest positive virtual valuation. -/
noncomputable def maxRevenue (M : ι → SeqModel) : ℝ :=
  ∫ z, ∑ i, topAlloc (SeqAuction.virtual M z) i * SeqAuction.virtual M z i ∂profileLaw M

namespace SeqAuction

variable {A : SeqAuction ι} {M : ι → SeqModel} {C : ι → ℝ}

omit [LinearOrder ι] in
theorem aemeasurable_virtual (hM : ∀ i, (M i).IsSmooth (C i)) :
    AEMeasurable (virtual M) (profileLaw M) := by
  have hp := fun j => (M j).isProbabilityMeasure_law
  refine AEMeasurable.of_eval fun i => ?_
  exact (((hM i).aestronglyMeasurable_virt.mono_ac
    (M i).law_absolutelyContinuous).comp_measurePreserving
      (measurePreserving_eval (fun j => (M j).law) i)).aemeasurable

theorem integrable_rule {w : (ι → ℝ) → ι → ℝ} (hw : IsAuctionRule w)
    (hM : ∀ i, (M i).IsSmooth (C i)) :
    Integrable (fun z => ∑ i, w (virtual M z) i * virtual M z i) (profileLaw M) := by
  refine integrable_finsetSum _ fun i _ => ?_
  refine (integrable_virtual hM i).2.bdd_mul (c := 1)
    ((hw.meas i).comp_aemeasurable (aemeasurable_virtual hM)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  have := unit_of_feas (hw.feas (virtual M z)) i
  rw [Real.norm_eq_abs, abs_of_nonneg this.1]
  exact this.2

/-- **The largest revenue** (Börgers, p. 226). Every incentive compatible and individually rational
mechanism has at most the expected revenue `maxRevenue M`. It has exactly this revenue iff the
lowest ex ante type of every buyer gets the expected utility zero and, with probability one, the
allocation maximises `∑ ψ_i q_i`. No regularity is needed. -/
theorem IsFeasible.revenue_le (hA : A.IsFeasible M) (hM : ∀ i, (M i).IsSmooth (C i)) :
    A.revenue M ≤ maxRevenue M ∧ (A.revenue M = maxRevenue M ↔
      (∀ i, (A.interim M i).U (M i) (M i).ante.lo = 0) ∧
        ∀ᵐ z ∂profileLaw M, PointwiseOptAlloc (virtual M z) (A.q z)) := by
  obtain ⟨i1, e1⟩ := claim_11_2_many_revenue hA hM
  have i2 := integrable_rule topAlloc_isRule hM
  have hU : ∀ i ∈ Finset.univ, 0 ≤ (A.interim M i).U (M i) (M i).ante.lo := fun i _ =>
    hA.ir i _ (M i).ante_lo_mem
  have hUs := Finset.sum_nonneg hU
  have hle : ∀ᵐ z ∂profileLaw M, 0 ≤ ∑ i, topAlloc (virtual M z) i * virtual M z i -
      ∑ i, A.q z i * virtual M z i := by
    filter_upwards [ae_profileLaw_mem M] with z hz
    exact sub_nonneg.2 ((topAlloc_optimal _).2 _ (hA.alloc z hz))
  have hint := integral_nonneg_of_ae hle
  have hiff : ∫ z, (∑ i, topAlloc (virtual M z) i * virtual M z i -
      ∑ i, A.q z i * virtual M z i) ∂profileLaw M = 0 ↔
        ∀ᵐ z ∂profileLaw M, PointwiseOptAlloc (virtual M z) (A.q z) := by
    rw [integral_eq_zero_iff_of_nonneg_ae hle (i2.sub i1)]
    refine Filter.eventually_congr ?_
    filter_upwards [ae_profileLaw_mem M] with z hz
    change _ - _ = (0 : ℝ) ↔ _
    rw [sub_eq_zero]
    exact ⟨fun h => ⟨hA.alloc z hz, fun w hw => ((topAlloc_optimal _).2 w hw).trans h.le⟩,
      fun h => le_antisymm (h.2 _ (topAlloc_optimal _).1)
        ((topAlloc_optimal _).2 _ (hA.alloc z hz))⟩
  rw [integral_sub i2 i1] at hint hiff
  change 0 ≤ maxRevenue M - _ at hint
  change maxRevenue M - _ = 0 ↔ _ at hiff
  refine ⟨by linarith, ?_⟩
  have hs0 : (∀ i, (A.interim M i).U (M i) (M i).ante.lo = 0) ↔
      ∑ i, (A.interim M i).U (M i) (M i).ante.lo = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg hU]
    simp
  rw [← hiff, hs0]
  constructor
  · intro h
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    linarith

/-! ### Implementation -/

/-- The expected winning probabilities `Q_i(τ_i, θ_i)` under the rule `w`. -/
noncomputable def ruleQ (M : ι → SeqModel) (w : (ι → ℝ) → ι → ℝ) (i : ι) (τ θ : ℝ) : ℝ :=
  ∫ z, w (virtual M (update z i (τ, θ))) i ∂profileLaw M

/-- The mechanism with the allocation rule `w` in which buyer `i` pays `T_i(τ_i, θ_i)`, given by
the formula of Proposition 11.11(ii), whatever the types of the others are. -/
noncomputable def implementRule (M : ι → SeqModel) (w : (ι → ℝ) → ι → ℝ) : SeqAuction ι where
  q z := w (virtual M z)
  t z i := (M i).transfer (ruleQ M w i) ((M i).zeroRent (ruleQ M w i)) (z i).1 (z i).2

omit [Fintype ι] in
theorem virtual_update (M : ι → SeqModel) (z : ι → ℝ × ℝ) (i : ι) (x : ℝ × ℝ) :
    virtual M (update z i x) = update (virtual M z) i ((M i).virt x.1 x.2) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [virtual, update_self]
  · simp only [virtual, update_of_ne hj]

theorem implementRule_interim (M : ι → SeqModel) (w : (ι → ℝ) → ι → ℝ) (i : ι) :
    (implementRule M w).interim M i =
      (M i).implement (ruleQ M w i) ((M i).zeroRent (ruleQ M w i)) := by
  have := isProbabilityMeasure_profileLaw M
  have h : ((implementRule M w).interim M i).t =
      (M i).transfer (ruleQ M w i) ((M i).zeroRent (ruleQ M w i)) := by
    funext τ θ
    change ∫ z, (M i).transfer (ruleQ M w i) ((M i).zeroRent (ruleQ M w i))
      (update z i (τ, θ) i).1 (update z i (τ, θ) i).2 ∂profileLaw M = _
    simp only [update_self]
    rw [integral_const, probReal_univ, one_smul]
  change (⟨((implementRule M w).interim M i).q, ((implementRule M w).interim M i).t⟩ :
    SeqMechanism) = _
  rw [h]
  rfl

/-- **The expected winning probabilities are increasing** (Börgers, p. 226): under Assumption 11.2
the expected winning probability `Q_i(τ_i, θ_i)` is increasing in both arguments. This holds for
`strictAlloc`, `topAlloc` and every other rule that is increasing in the buyer's own virtual
valuation. -/
theorem claim_11_2_many_Q_monotone {w : (ι → ℝ) → ι → ℝ} (hw : IsAuctionRule w)
    (hM : ∀ i, (M i).IsSmooth (C i)) (hr : Assumption112 M) (i : ι) :
    (∀ τ θ, AEStronglyMeasurable (fun z => w (virtual M (update z i (τ, θ))) i) (profileLaw M)) ∧
    (∀ τ θ, ruleQ M w i τ θ ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ τ ∈ (M i).anteSet, MonotoneOn (ruleQ M w i τ) (M i).postSet) ∧
    ∀ θ ∈ (M i).postSet, MonotoneOn (fun τ => ruleQ M w i τ θ) (M i).anteSet := by
  have := isProbabilityMeasure_profileLaw M
  have hm : ∀ τ θ, AEStronglyMeasurable (fun z => w (virtual M (update z i (τ, θ))) i)
      (profileLaw M) := fun τ θ => by
    simp only [virtual_update]
    have h1 : Measurable fun J : ι → ℝ => update J i ((M i).virt τ θ) :=
      measurable_update'.comp (measurable_id.prodMk measurable_const)
    exact (((hw.meas i).comp h1).comp_aemeasurable (aemeasurable_virtual hM)).aestronglyMeasurable
  have hu : ∀ τ θ z, w (virtual M (update z i (τ, θ))) i ∈ Set.Icc (0 : ℝ) 1 := fun τ θ z =>
    unit_of_feas (hw.feas _) i
  have hi : ∀ τ θ, Integrable (fun z => w (virtual M (update z i (τ, θ))) i) (profileLaw M) :=
    fun τ θ => Integrable.of_bound (hm τ θ) 1 (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hu τ θ z).1]
      exact (hu τ θ z).2)
  have hmono : ∀ τ θ τ' θ', (M i).virt τ θ ≤ (M i).virt τ' θ' →
      ruleQ M w i τ θ ≤ ruleQ M w i τ' θ' := fun τ θ τ' θ' h => by
    refine integral_mono (hi _ _) (hi _ _) fun z => ?_
    simp only [virtual_update]
    exact hw.mono _ i _ _ h
  refine ⟨hm, fun τ θ => ⟨integral_nonneg fun z => (hu τ θ z).1, ?_⟩,
    fun τ hτ θ hθ θ' hθ' h => hmono _ _ _ _ ((hr i).1 τ hτ hθ hθ' h),
    fun θ hθ τ hτ τ' hτ' h => hmono _ _ _ _ ((hr i).2 θ hθ hτ hτ' h)⟩
  have h4 := integral_mono (hi τ θ) (integrable_const (1 : ℝ)) fun z => (hu τ θ z).2
  rwa [integral_const, probReal_univ, one_smul] at h4

/-- **The rule can be implemented** (Börgers, p. 226): under Assumption 11.2 the rules `strictAlloc`
and `topAlloc` are part of an incentive compatible and individually rational mechanism in which the
lowest ex ante type of every buyer gets the expected utility zero. -/
theorem claim_11_2_many_implementable {w : (ι → ℝ) → ι → ℝ} (hw : IsAuctionRule w)
    (hM : ∀ i, (M i).IsSmooth (C i)) (hr : Assumption112 M) :
    (implementRule M w).IsFeasible M ∧
      ∀ i, ((implementRule M w).interim M i).U (M i) (M i).ante.lo = 0 := by
  have hp := fun j => (M j).isProbabilityMeasure_law
  have := isProbabilityMeasure_profileLaw M
  have hQ := claim_11_2_many_Q_monotone hw hM hr
  have hrule : ∀ i, ∀ τ ∈ (M i).anteSet, (M i).IsRule (ruleQ M w i τ) := fun i τ hτ =>
    ⟨(hQ i).2.2.1 τ hτ, fun θ _ => (hQ i).2.1 τ θ⟩
  have hU : ∀ i, ((implementRule M w).interim M i).U (M i) (M i).ante.lo = 0 := fun i => by
    rw [implementRule_interim, (M i).implement_U_lowest (hrule i), SeqModel.zeroRent]
    ring
  have hic : ∀ i, ((implementRule M w).interim M i).IsIC (M i) := fun i => by
    rw [implementRule_interim]
    exact (proposition_11_6_transfer (hM i) (fun τ _ θ _ => (hQ i).2.1 τ θ) (hQ i).2.2.1
      (hQ i).2.2.2 _).1
  have hunit : ∀ i, ((implementRule M w).interim M i).IsUnitAlloc (M i) := fun i τ _ θ _ =>
    (hQ i).2.1 τ θ
  refine ⟨⟨fun z _ => hw.feas _, fun i => ?_, fun i => ?_, fun i τ _ θ _ => (hQ i).1 τ θ,
    fun i τ _ θ _ => ?_, hic, fun i => (proposition_11_7 (hM i) (hunit i) (hic i)).2 (hU i).ge⟩, hU⟩
  · exact ((hw.meas i).comp_aemeasurable (aemeasurable_virtual hM)).aestronglyMeasurable
  · have h1 := (hic i).integrable_pay (hM i) (hunit i) (by
      rw [implementRule_interim]
      exact (M i).aestronglyMeasurable_of_monotone (hQ i).2.2.1 (hQ i).2.2.2)
    have h2 : (fun x : ℝ × ℝ => ((implementRule M w).interim M i).t x.1 x.2) = fun x =>
        (M i).transfer (ruleQ M w i) ((M i).zeroRent (ruleQ M w i)) x.1 x.2 := by
      rw [implementRule_interim]
      rfl
    rw [h2] at h1
    exact integrable_eval_profile M i h1
  · have e : (fun z => (implementRule M w).t (update z i (τ, θ)) i) = fun _ =>
        (M i).transfer (ruleQ M w i) ((M i).zeroRent (ruleQ M w i)) τ θ := by
      funext z
      simp only [implementRule, update_self]
    rw [e]
    exact integrable_const _

/-- The payment (ii) of Proposition 11.11 with `T_i(τ̲, θ̲)` such that the lowest ex ante type has
the expected utility zero. -/
def HasOptimalPayments (A : SeqAuction ι) (M : ι → SeqModel) : Prop :=
  ∀ i, ∀ τ ∈ (M i).anteSet, ∀ θ ∈ (M i).postSet, (A.interim M i).t τ θ =
    (M i).fee (A.interim M i).q ((M i).zeroRent (A.interim M i).q) τ +
      θ * (A.interim M i).q τ θ - ∫ x in (M i).lo..θ, (A.interim M i).q τ x

/-- "`T_i(τ̲, θ̲)` is pinned down by the condition that the expected utility of the lowest type is
zero" (Börgers, p. 227). -/
theorem claim_11_2_many_pinned_down (hA : A.IsFeasible M) (hM : ∀ i, (M i).IsSmooth (C i)) :
    (∀ i, (A.interim M i).U (M i) (M i).ante.lo = 0) ↔ A.HasOptimalPayments M := by
  refine forall_congr' fun i => ?_
  obtain ⟨h1, -, -⟩ := interim_unit hA.alloc hA.meas i
  have h2 := proposition_11_5 (hM i) h1 (hA.ic i)
  have hlo := (M i).ante_lo_mem
  have hU := (hA.ic i).1.Uhat_eq h1 hlo (M i).ante.lo
  change (A.interim M i).U (M i) (M i).ante.lo = _ at hU
  have hz : (A.interim M i).U (M i) (M i).ante.lo = (M i).zeroRent (A.interim M i).q -
      (A.interim M i).t (M i).ante.lo (M i).lo := by
    rw [hU, SeqModel.zeroRent, SeqMechanism.u]
    ring
  constructor
  · intro h τ hτ θ hθ
    rw [h2 τ hτ θ hθ, show (A.interim M i).t (M i).ante.lo (M i).lo =
      (M i).zeroRent (A.interim M i).q by linarith]
  · intro h
    have h3 := h _ hlo _ (M i).lo_mem
    have h4 : ((M i).implement (A.interim M i).q ((M i).zeroRent (A.interim M i).q)).t
      (M i).ante.lo (M i).lo = _ := SeqModel.implement_t_lowest _ _
    rw [hz, h3]
    exact sub_eq_zero.2 h4.symm

/-- **An optimal mechanism** (Börgers, pp. 226-227). Under Assumption 11.2 the rule of p. 226 with
ties broken in favour of the smaller number, with the payments (ii), is optimal. -/
theorem claim_11_2_many_optimal_exists (hM : ∀ i, (M i).IsSmooth (C i)) (hr : Assumption112 M) :
    (implementRule M topAlloc).IsOptimal M ∧
      (implementRule M topAlloc).revenue M = maxRevenue M := by
  obtain ⟨h1, h2⟩ := claim_11_2_many_implementable topAlloc_isRule hM hr
  have h3 := ((h1.revenue_le hM).2).2
    ⟨h2, Filter.Eventually.of_forall fun z => topAlloc_optimal _⟩
  exact ⟨⟨h1, fun A' hA' => h3 ▸ (hA'.revenue_le hM).1⟩, h3⟩

/-- **Proposition 11.11, the exact form** (Börgers, pp. 226-227, corrected). Under Assumption 11.2 a
mechanism is optimal among all incentive compatible and individually rational mechanisms iff it is
one of them, with probability one it maximises `∑ ψ_i(τ_i, θ_i) q_i(τ, θ)` over `Δ`, and the
expected payments are given by (ii). -/
theorem proposition_11_11_iff (hM : ∀ i, (M i).IsSmooth (C i)) (hr : Assumption112 M) :
    A.IsOptimal M ↔ A.IsFeasible M ∧
      (∀ᵐ z ∂profileLaw M, PointwiseOptAlloc (virtual M z) (A.q z)) ∧ A.HasOptimalPayments M := by
  refine and_congr_right fun hA => ?_
  obtain ⟨h1, h2⟩ := claim_11_2_many_optimal_exists hM hr
  rw [and_comm, ← claim_11_2_many_pinned_down hA hM, ← (hA.revenue_le hM).2]
  refine ⟨fun h => le_antisymm (hA.revenue_le hM).1 (h2 ▸ h _ h1.1), fun h A' hA' => ?_⟩
  rw [h]
  exact (hA'.revenue_le hM).1

/-! ### Ties have probability zero under strict monotonicity -/

/-- If `ψ(τ, ·)` is strictly increasing, then `ψ` takes every value with probability zero. -/
theorem ae_virt_ne_of_strict {M : SeqModel} {C : ℝ}
    (hs : M.IsStrictRegular) (hM : M.IsSmooth C) (v : ℝ) :
    ∀ᵐ x ∂M.law, M.virt x.1 x.2 ≠ v := by
  rw [M.ae_law_iff]
  have hn : NullMeasurableSet {x : ℝ × ℝ | M.virt x.1 x.2 = v} M.rect :=
    nullMeasurableSet_eq_fun hM.aestronglyMeasurable_virt.aemeasurable aemeasurable_const
  obtain ⟨t, hts, htm, hte⟩ := hn.exists_measurable_subset_ae_eq
  refine measure_eq_zero_iff_ae_notMem.1 ((measure_congr hte).symm.trans ?_)
  rw [SeqModel.rect, Measure.measure_prod_null htm]
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  change (volume.restrict M.postSet) (Prod.mk τ ⁻¹' t) = 0
  rw [Measure.restrict_apply (measurable_prodMk_left htm)]
  refine Set.Subsingleton.measure_zero (fun x hx y hy => ?_) _
  exact (hs τ hτ).injOn hx.2 hy.2 ((hts hx.1).trans (hts hy.1).symm)

/-- **Ties have probability zero** if every `ψ_i(τ_i, ·)` is strictly increasing. -/
theorem claim_11_2_many_no_ties (hM : ∀ i, (M i).IsSmooth (C i))
    (hs : ∀ i, (M i).IsStrictRegular) : ∀ᵐ z ∂profileLaw M,
      (∀ i j, i ≠ j → virtual M z i ≠ virtual M z j) ∧ ∀ i, virtual M z i ≠ 0 := by
  have hp := fun j => (M j).isProbabilityMeasure_law
  have := isProbabilityMeasure_profileLaw M
  refine Filter.Eventually.and (ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_)
    (ae_all_iff.2 fun i => ?_)
  · by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun z h => absurd hij h
    have hn : NullMeasurableSet {z | virtual M z i = virtual M z j} (profileLaw M) :=
      nullMeasurableSet_eq_fun (integrable_virtual hM i).2.aemeasurable
        (integrable_virtual hM j).2.aemeasurable
    obtain ⟨t, hts, htm, hte⟩ := hn.exists_measurable_subset_ae_eq
    have h0 : profileLaw M t = 0 := by
      have h1 := (measurePreserving_update_pi (fun j => (M j).law) i).comp
        (Measure.measurePreserving_swap (μ := profileLaw M) (ν := (M i).law))
      change MeasurePreserving _ _ (profileLaw M) at h1
      rw [← h1.measure_preimage htm.nullMeasurableSet,
        Measure.measure_prod_null (h1.measurable htm)]
      refine Filter.Eventually.of_forall fun z => ?_
      refine measure_mono_null (fun x hx => ?_)
        (measure_eq_zero_iff_ae_notMem.2 ((ae_virt_ne_of_strict (hs i) (hM i) (virtual M z j))))
      have h2 : virtual M (update z i x) i = virtual M (update z i x) j := hts hx
      rw [virtual_update, update_self, update_of_ne (Ne.symm hij)] at h2
      exact h2
    have h3 := measure_eq_zero_iff_ae_notMem.1 ((measure_congr hte).symm.trans h0)
    filter_upwards [h3] with z hz _ using hz
  · exact (measurePreserving_eval (fun j => (M j).law) i).quasiMeasurePreserving.ae
      (ae_virt_ne_of_strict (hs i) (hM i) 0)

/-- **Proposition 11.11** (Börgers, pp. 226-227). Suppose that Assumption 11.2 holds and that every
`ψ_i(τ_i, ·)` is strictly increasing. An incentive compatible and individually rational mechanism is
optimal iff
(i) with probability one `q_i(τ, θ) = 1` if `ψ_i > 0` and `ψ_i > ψ_j` for all `j ≠ i`, and
`q_i(τ, θ) = 0` otherwise, and
(ii) the expected payments are `T_i(τ_i, θ_i) = T_i0(τ_i) + θ_i Q_i(τ_i, θ_i) - ∫ Q_i(τ_i, x) dx`,
with the lowest type's expected utility equal to zero. -/
theorem proposition_11_11 (hM : ∀ i, (M i).IsSmooth (C i)) (hr : Assumption112 M)
    (hs : ∀ i, (M i).IsStrictRegular) (hA : A.IsFeasible M) :
    A.IsOptimal M ↔ (∀ᵐ z ∂profileLaw M, ∀ i, A.q z i = strictAlloc (virtual M z) i) ∧
      A.HasOptimalPayments M := by
  rw [proposition_11_11_iff hM hr, and_iff_right hA]
  refine and_congr_left fun _ => Filter.eventually_congr ?_
  filter_upwards [claim_11_2_many_no_ties hM hs] with z hz
  rw [pointwiseOpt_unique hz.1 hz.2, funext_iff]

end SeqAuction

end Borgers.DynamicDesign
