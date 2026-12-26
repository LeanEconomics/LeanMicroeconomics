/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianExamples.RevenueMaximization

/-!
# The auction that maximises expected welfare

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 3.2.5 (pp. 42-43).

* `DirectMechanism.welfare D K`: the expectation of (3.8), `∑_i q_i(θ) θ_i`; `IsWelfareOptimal D K`:
  the feasible auction `K` maximises it among all feasible auctions.
* `welfareRule`: the good goes to the buyer whose value exceeds the values of all others.
* `proposition_3_5`: a feasible auction maximises welfare iff its rule agrees with `welfareRule`
  almost surely; the inequality (ii) of the book holds in every feasible auction.
  `proposition_3_5_sufficient` is the "if" part as printed.
* `proposition_3_5_printed_false`: the "only if" part for all `θ` is false. With two buyers whose
  values are uniform on `[0, 1]`, giving the good to buyer 1 when the values are equal is optimal
  too.

No regularity assumption is used.
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity)
open Krishna.MechanismDesign (saleAlloc)

variable {ι : Type*}

open Classical in
/-- Part (i) of Proposition 3.5 (Börgers, p. 42): buyer `i` gets the good iff `θ_i > θ_j` for all
`j ≠ i`. -/
noncomputable def welfareRule (θ : ι → ℝ) (i : ι) : ℝ := if ∀ j, j ≠ i → θ j < θ i then 1 else 0

theorem welfareRule_eq_one {θ : ι → ℝ} {i : ι} (h : ∀ j, j ≠ i → θ j < θ i) :
    welfareRule θ i = 1 := by
  classical exact ite_eq_left_iff.2 fun h' => absurd h h'

theorem welfareRule_eq_zero {θ : ι → ℝ} {i : ι} (h : ¬∀ j, j ≠ i → θ j < θ i) :
    welfareRule θ i = 0 := by
  classical exact ite_eq_right_iff.2 fun h' => absurd h' h

theorem welfareRule_nonneg (θ : ι → ℝ) (i : ι) : 0 ≤ welfareRule θ i := by
  by_cases h : ∀ j, j ≠ i → θ j < θ i
  · rw [welfareRule_eq_one h]; exact zero_le_one
  · rw [welfareRule_eq_zero h]

/-- If the values are nonnegative and there are at least two buyers, or if all values are positive,
`welfareRule` is `winnerRule` with `v_i(x) = x`. -/
theorem welfareRule_eq_winnerRule {θ : ι → ℝ}
    (h : ∀ i, (∀ j, j ≠ i → θ j < θ i) → 0 < θ i) :
    welfareRule θ = winnerRule (fun _ x => x) θ := by
  funext i
  by_cases h' : ∀ j, j ≠ i → θ j < θ i
  · rw [welfareRule_eq_one h', winnerRule_eq_one (h i h') h']
  · rw [welfareRule_eq_zero h', winnerRule_eq_zero fun h'' => h' h''.2]

variable [Fintype ι]

/-- Expected welfare, the expectation of **(3.8)** (Börgers, p. 42), `∑_i q_i(θ) θ_i`. -/
noncomputable def DirectMechanism.welfare (D : ι → TypeDensity) (K : DirectMechanism ι) : ℝ :=
  ∫ θ, ∑ i, θ i * K.q θ i ∂prior D

variable [DecidableEq ι]

/-- The mechanism maximises expected welfare among all feasible auctions. -/
def IsWelfareOptimal (D : ι → TypeDensity) (K : DirectMechanism ι) : Prop :=
  IsFeasibleAuction D K ∧
    ∀ K' : DirectMechanism ι, IsFeasibleAuction D K' → K'.welfare D ≤ K.welfare D

variable {D : ι → TypeDensity} {K : DirectMechanism ι}

omit [DecidableEq ι] in
/-- Almost surely all values are positive and different. -/
theorem ae_pos_noTie (h0 : ∀ i, 0 ≤ (D i).lo) :
    ∀ᵐ θ ∂prior D, (∀ i, 0 < θ i) ∧ NoTie (fun _ x => x) θ := by
  have h1 : ∀ᵐ θ ∂prior D, NoTie (fun _ x => x) θ :=
    noTie_ae D (fun _ => measurable_id) fun i c => by simpa using (D i).measure_singleton c
  filter_upwards [h1, ae_isProfile D] with θ h h' using
    ⟨fun i => lt_of_le_of_ne ((h0 i).trans (h' i).1) (h.1 i).symm, h⟩

omit [Fintype ι] [DecidableEq ι] in
theorem integrable_id_type (D : TypeDensity) : Integrable (fun x : ℝ => x) D.measure := by
  have := D.isProbabilityMeasure
  exact Integrable.of_bound continuous_id.aestronglyMeasurable (|D.lo| + |D.hi|)
    ((ae_type_mem D).mono fun x hx => MWG.MechanismDesign.re_abs_le_of_mem hx)

omit [DecidableEq ι] in
/-- Among all sale rules `welfareRule` maximises expected welfare; a rule attains the maximum iff
it agrees with it almost surely. -/
theorem welfare_bound (h0 : ∀ i, 0 ≤ (D i).lo) (hK : IsSaleRule D K.q) :
    K.welfare D ≤ ∫ θ, ∑ i, θ i * welfareRule θ i ∂prior D ∧
      (K.welfare D = ∫ θ, ∑ i, θ i * welfareRule θ i ∂prior D ↔
        ∀ᵐ θ ∂prior D, K.q θ = welfareRule θ) := by
  have hae := ae_pos_noTie h0
  have h1 := winnerRule_optimal D (v := fun _ x => x) (fun _ => measurable_id)
    (fun i => integrable_id_type (D i)) (hae.mono fun _ h => h.2) hK
  have h2 : ∀ᵐ θ ∂prior D, welfareRule θ = winnerRule (fun _ x => x) θ :=
    hae.mono fun _ h => welfareRule_eq_winnerRule fun i _ => h.1 i
  have h3 : ∫ θ, ∑ i, θ i * welfareRule θ i ∂prior D =
      ∫ θ, ∑ i, θ i * winnerRule (fun _ x => x) θ i ∂prior D := integral_congr_ae (by
    filter_upwards [h2] with θ h
    simp only [h])
  rw [h3]
  refine ⟨h1.1, h1.2.trans ⟨fun h => ?_, fun h => ?_⟩⟩ <;>
    filter_upwards [h, h2] with θ a b <;> rw [a, b]

omit [DecidableEq ι] in
theorem welfareRule_isSaleRule [Nontrivial ι] (h0 : ∀ i, 0 ≤ (D i).lo) :
    IsSaleRule D welfareRule := by
  constructor
  · intro i
    have h2 : MeasurableSet {θ : ι → ℝ | ∀ j, j ≠ i → θ j < θ i} := by
      have : {θ : ι → ℝ | ∀ j, j ≠ i → θ j < θ i} =
          ⋂ j, ⋂ (_ : j ≠ i), {θ : ι → ℝ | θ j < θ i} := by
        ext; simp
      rw [this]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
    classical
    exact Measurable.ite h2 measurable_const measurable_const
  · intro θ hθ
    have : welfareRule θ = winnerRule (fun _ x => x) θ := welfareRule_eq_winnerRule fun i h => by
      obtain ⟨j, hj⟩ := exists_ne i
      exact ((h0 j).trans (hθ j).1).trans_lt (h j hj)
    rw [this]
    exact winnerRule_mem _ θ

/-- Börgers, p. 42: giving the good to the buyer with the highest value makes the `Q_i`
increasing. -/
theorem claim_3_2_welfare_monotone [Nontrivial ι] (h0 : ∀ i, 0 ≤ (D i).lo) (i : ι) :
    MonotoneOn (interimAlloc D welfareRule i) (Set.Icc (D i).lo (D i).hi) := by
  refine (welfareRule_isSaleRule h0).admissible.monotoneOn_interimAlloc fun y _ a _ b _ hab => ?_
  change welfareRule _ i ≤ welfareRule _ i
  by_cases h : ∀ j, j ≠ i → Function.update y i a j < Function.update y i a i
  · have h' : ∀ j, j ≠ i → Function.update y i b j < Function.update y i b i := fun j hj => by
      have := h j hj
      rw [Function.update_of_ne hj, Function.update_self] at this ⊢
      exact this.trans_le hab
    rw [welfareRule_eq_one h, welfareRule_eq_one h']
  · rw [welfareRule_eq_zero h]
    exact welfareRule_nonneg _ i

/-- There is a feasible auction with the rule `welfareRule`, and it maximises welfare. -/
theorem proposition_3_5_exists [Nontrivial ι] (h0 : ∀ i, 0 ≤ (D i).lo) :
    IsWelfareOptimal D (canonical D welfareRule 0) :=
  ⟨canonical_isFeasibleAuction (welfareRule_isSaleRule h0) (claim_3_2_welfare_monotone h0)
    fun _ => le_rfl, fun _ hK' => (welfare_bound h0 hK'.saleRule).1⟩

/-- Börgers, p. 43: the welfare-maximising mechanism always sells the good, almost surely. -/
theorem claim_3_2_welfare_sells [Nontrivial ι] (h0 : ∀ i, 0 ≤ (D i).lo)
    (hK : IsWelfareOptimal D K) : ∀ᵐ θ ∂prior D, ∑ i, K.q θ i = 1 := by
  have hq := (welfare_bound h0 hK.1.saleRule).2.1
    (le_antisymm (welfare_bound h0 hK.1.saleRule).1 (hK.2 _ (proposition_3_5_exists h0).1))
  filter_upwards [hq, ae_pos_noTie h0] with θ h1 h2
  obtain ⟨i, hi⟩ := Finite.exists_max θ
  have h3 : ∀ j, j ≠ i → θ j < θ i := fun j hj => lt_of_le_of_ne (hi j) (h2.2.2 j i hj)
  rw [h1, Finset.sum_eq_single i (fun j _ hj => welfareRule_eq_zero fun h =>
    absurd (h i hj.symm) (h3 j hj).not_gt) (by simp), welfareRule_eq_one h3]

/-- **Proposition 3.5** (Börgers, p. 42), corrected. Let there be at least two buyers with
nonnegative values. A feasible auction maximises expected welfare among all feasible auctions iff
(i) its rule gives the good to the buyer with the highest value, outside a set of probability zero.
Part (ii) of the book, `T_i(θ_i) ≤ θ_i Q_i(θ_i) - ∫ Q_i(x) dx`, holds in every feasible auction. -/
theorem proposition_3_5 [Nontrivial ι] (h0 : ∀ i, 0 ≤ (D i).lo) (hK : IsFeasibleAuction D K) :
    (IsWelfareOptimal D K ↔ ∀ᵐ θ ∂prior D, K.q θ = welfareRule θ) ∧
      ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi,
        K.T D i x ≤ x * K.Q D i x - ∫ s in (D i).lo..x, K.Q D i s := by
  have hb := welfare_bound h0 hK.saleRule
  refine ⟨⟨fun h => hb.2.1 (le_antisymm hb.1 (h.2 _ (proposition_3_5_exists h0).1)), fun h =>
    ⟨hK, fun K' hK' => (welfare_bound h0 hK'.saleRule).1.trans (hb.2.2 h).ge⟩⟩, fun i x hx => ?_⟩
  rw [hK.payment_le i hx]
  linarith [hK.U_lowest_nonneg i]

/-- **Proposition 3.5**, the "if" part as printed (Börgers, p. 42): an incentive compatible
mechanism that satisfies (i) and (ii) for all types is individually rational and maximises expected
welfare. -/
theorem proposition_3_5_sufficient [Nontrivial ι] (h0 : ∀ i, 0 ≤ (D i).lo)
    (hA : K.IsAdmissible D) (hIC : K.IsIC D)
    (hi : ∀ θ, IsProfile D θ → K.q θ = welfareRule θ)
    (hii : ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi,
      K.T D i x ≤ x * K.Q D i x - ∫ s in (D i).lo..x, K.Q D i s) : IsWelfareOptimal D K := by
  have hs : ∀ θ, IsProfile D θ → K.q θ ∈ saleAlloc ι := fun θ hθ => by
    rw [hi θ hθ]; exact (welfareRule_isSaleRule h0).alloc θ hθ
  have hq : IsSaleRule D K.q := ⟨hA.rule.measurable, hs⟩
  have hK : IsFeasibleAuction D K := ⟨hA, hs, hIC,
    (DirectMechanism.proposition_3_3 hIC fun i _ hz => (hq.interim_mem i hz).1).2 fun i => by
      simpa using hii i _ (lo_mem _)⟩
  exact (proposition_3_5 h0 hK).1.2 ((ae_isProfile D).mono hi)

/-! ### The printed "only if" part -/

/-- Two buyers with values uniform on `[0, 1]` (Example 3.1). -/
noncomputable def twoUniform : Fin 2 → TypeDensity := fun _ => MWG.MechanismDesign.uniform01

theorem twoUniform_profile {θ : Fin 2 → ℝ} :
    IsProfile twoUniform θ ↔ ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- The good goes to the buyer with the higher value, and to buyer `0` if the values are equal. -/
noncomputable def tieToFirst (θ : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then (if θ 1 ≤ θ 0 then 1 else 0) else (if θ 1 ≤ θ 0 then 0 else 1)

/-- **Proposition 3.5 as printed is false** (Börgers, p. 42). With two buyers whose values are
uniform on `[0, 1]`, there is a feasible auction that maximises expected welfare but gives the good
to the first buyer at the profile `(1/2, 1/2)`, where (i) requires that nobody gets it. -/
theorem proposition_3_5_printed_false : ∃ K : DirectMechanism (Fin 2),
    IsWelfareOptimal twoUniform K ∧ ∃ θ, IsProfile twoUniform θ ∧ K.q θ 0 = 1 ∧
      welfareRule θ 0 = 0 := by
  have h0 : ∀ i, 0 ≤ (twoUniform i).lo := fun _ => le_rfl
  have hs : MeasurableSet {θ : Fin 2 → ℝ | θ 1 ≤ θ 0} :=
    measurableSet_le (measurable_pi_apply 1) (measurable_pi_apply 0)
  have hq : IsSaleRule twoUniform tieToFirst := by
    refine ⟨fun i => ?_, fun θ _ => ⟨fun i => ?_, ?_⟩⟩
    · by_cases hi : i = 0 <;> simp only [tieToFirst, hi, ↓reduceIte]
      · exact Measurable.ite hs measurable_const measurable_const
      · exact Measurable.ite hs measurable_const measurable_const
    · simp only [tieToFirst]; split_ifs <;> norm_num
    · rw [Fin.sum_univ_two]
      simp only [tieToFirst]
      split_ifs <;> simp_all
  have hm : ∀ i, MonotoneOn (interimAlloc twoUniform tieToFirst i)
      (Set.Icc (twoUniform i).lo (twoUniform i).hi) := by
    intro i
    refine hq.admissible.monotoneOn_interimAlloc fun y _ a _ b _ hab => ?_
    fin_cases i
    · simp only [tieToFirst, Fin.zero_eta, Function.update_self, ne_eq, one_ne_zero,
        not_false_eq_true, Function.update_of_ne, ↓reduceIte]
      split_ifs <;> linarith
    · simp only [tieToFirst, Fin.mk_one, Function.update_self, ne_eq, zero_ne_one,
        not_false_eq_true, Function.update_of_ne, one_ne_zero, ↓reduceIte]
      split_ifs <;> linarith
  have hK := canonical_isFeasibleAuction (u := 0) hq hm fun _ => le_rfl
  refine ⟨canonical twoUniform tieToFirst 0, (proposition_3_5 h0 hK).1.2 ?_, fun _ => 1 / 2,
    twoUniform_profile.2 fun _ => by constructor <;> norm_num, by simp [canonical, tieToFirst], ?_⟩
  · filter_upwards [ae_pos_noTie h0] with θ hθ
    have h1 := hθ.2.2 0 1 (by decide)
    change tieToFirst θ = _
    funext i
    fin_cases i
    · rcases lt_or_gt_of_ne h1 with h | h
      · rw [Fin.zero_eta, welfareRule_eq_zero fun h' => absurd (h' 1 (by decide)) h.not_gt]
        simp [tieToFirst, h.not_ge]
      · rw [Fin.zero_eta, welfareRule_eq_one fun j hj => by
          rw [Fin.eq_one_of_ne_zero j hj]; exact h]
        simp [tieToFirst, h.le]
    · rcases lt_or_gt_of_ne h1 with h | h
      · rw [Fin.mk_one, welfareRule_eq_one fun j hj => by
          have : j = 0 := by fin_cases j <;> simp_all
          rw [this]; exact h]
        simp [tieToFirst, h.not_ge]
      · rw [Fin.mk_one, welfareRule_eq_zero fun h' => absurd (h' 0 (by decide)) h.not_gt]
        simp [tieToFirst, h.le]
  · exact welfareRule_eq_zero fun h => lt_irrefl _ (h 1 (by decide))

end Borgers.BayesianExamples
