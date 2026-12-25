/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianExamples.InterimMechanism
import MWGMechanismDesign.EnvelopeCompletion

/-!
# The auction that maximises expected revenue

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 3.2.4 (pp. 39-42).

* `IsFeasibleAuction D K`: the direct mechanism `K` sells one good (its allocations lie in the set
  `Δ` of the book), is incentive compatible and individually rational. `IsRevenueOptimal D K`: it
  maximises expected revenue among all such mechanisms.
* `winnerRule v`: the good goes to the agent with the highest value `v_i(θ_i)` if it is positive,
  and to nobody in a tie. `winnerRule_optimal`: when ties are null it maximises
  `E[∑ v_i(θ_i) q_i(θ)]`, and every other maximiser agrees with it almost surely. This serves
  revenue maximisation (`v_i = ψ_i`) and welfare maximisation (`v_i(x) = x`).
* `lemma_3_5_auction`, `equation_3_3`, `equation_3_4`, `equation_3_5`.
* `Assumption31`: every virtual valuation is strictly increasing on `[lo, hi]`. `IsRegular`: the
  same on `(lo, hi]` only, which is all that is needed for the characterisation.
* `proposition_3_4`: a mechanism with the rule (3.7) and the payments (3.3) maximises expected
  revenue. `proposition_3_4_exists`: there is such a mechanism. `proposition_3_4_iff`: a feasible
  mechanism is optimal iff its rule agrees with (3.7) almost surely and its interim payments are
  (3.3).
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity)
open Krishna.MechanismDesign (saleAlloc)

variable {ι : Type*}

/-! ### The rule that gives the good to the highest positive value -/

/-- No tie: the values `v_i(θ_i)` are different from zero and from each other. -/
def NoTie (v : ι → ℝ → ℝ) (θ : ι → ℝ) : Prop :=
  (∀ i, v i (θ i) ≠ 0) ∧ ∀ i j, i ≠ j → v i (θ i) ≠ v j (θ j)

open Classical in
/-- The good goes to agent `i` if `v_i(θ_i)` is positive and larger than the values of all other
agents; otherwise agent `i` does not get it. With `v_i = ψ_i` this is (3.7) (Börgers, p. 40). -/
noncomputable def winnerRule (v : ι → ℝ → ℝ) (θ : ι → ℝ) (i : ι) : ℝ :=
  if 0 < v i (θ i) ∧ ∀ j, j ≠ i → v j (θ j) < v i (θ i) then 1 else 0

theorem winnerRule_eq_one {v : ι → ℝ → ℝ} {θ : ι → ℝ} {i : ι} (h0 : 0 < v i (θ i))
    (h : ∀ j, j ≠ i → v j (θ j) < v i (θ i)) : winnerRule v θ i = 1 := by
  classical exact ite_eq_left_iff.2 fun h' => absurd ⟨h0, h⟩ h'

theorem winnerRule_eq_zero {v : ι → ℝ → ℝ} {θ : ι → ℝ} {i : ι}
    (h : ¬(0 < v i (θ i) ∧ ∀ j, j ≠ i → v j (θ j) < v i (θ i))) : winnerRule v θ i = 0 := by
  classical exact ite_eq_right_iff.2 fun h' => absurd h' h

theorem winnerRule_congr {v w : ι → ℝ → ℝ} {θ : ι → ℝ} (h : ∀ j, v j (θ j) = w j (θ j)) :
    winnerRule v θ = winnerRule w θ := by
  funext i
  by_cases h' : 0 < w i (θ i) ∧ ∀ j, j ≠ i → w j (θ j) < w i (θ i)
  · rw [winnerRule_eq_one h'.1 h'.2, winnerRule_eq_one (by rw [h]; exact h'.1) fun j hj => by
      rw [h, h]; exact h'.2 j hj]
  · rw [winnerRule_eq_zero h', winnerRule_eq_zero (by simpa only [h] using h')]

variable [Fintype ι]

/-! ### Auctions -/

/-- A rule for the sale of one good: `q(θ) ∈ Δ` for every profile of types (Börgers, p. 34), with
measurable components. -/
structure IsSaleRule (D : ι → TypeDensity) (q : (ι → ℝ) → ι → ℝ) : Prop where
  measurable : ∀ i, Measurable fun θ => q θ i
  alloc : ∀ θ, IsProfile D θ → q θ ∈ saleAlloc ι

theorem saleAlloc_mem {a : ι → ℝ} (ha : a ∈ saleAlloc ι) (i : ι) : a i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨ha.1 i, (Finset.single_le_sum (fun j _ => ha.1 j) (Finset.mem_univ i)).trans ha.2⟩

theorem IsSaleRule.admissible {D : ι → TypeDensity} {q : (ι → ℝ) → ι → ℝ} (hq : IsSaleRule D q) :
    IsAdmissibleRule D q :=
  ⟨hq.measurable, fun i => ⟨1, fun θ hθ => by
    have := saleAlloc_mem (hq.alloc θ hθ) i
    exact abs_le.2 ⟨by linarith [this.1], this.2⟩⟩⟩

/-- `∑_i v_i(θ_i) q_i(θ)` has an expectation. -/
theorem IsSaleRule.integrable_sum {D : ι → TypeDensity} {q : (ι → ℝ) → ι → ℝ}
    (hq : IsSaleRule D q) {v : ι → ℝ → ℝ} (hv : ∀ i, Integrable (v i) (D i).measure) :
    Integrable (fun θ => ∑ i, v i (θ i) * q θ i) (prior D) := by
  classical
  exact integrable_finsetSum _ fun i _ => (hq.admissible.integral_mul_eq_interim (hv i)).1

variable [DecidableEq ι]

theorem IsSaleRule.interim_mem {D : ι → TypeDensity} {q : (ι → ℝ) → ι → ℝ} (hq : IsSaleRule D q)
    (i : ι) {z : ℝ} (hz : z ∈ Set.Icc (D i).lo (D i).hi) :
    interimAlloc D q i z ∈ Set.Icc (0 : ℝ) 1 :=
  hq.admissible.interimAlloc_mem (fun θ hθ => saleAlloc_mem (hq.alloc θ hθ) i) hz

/-- The mechanisms among which the seller chooses (Börgers, pp. 35, 39): direct mechanisms for the
sale of one good that are incentive compatible and individually rational. -/
structure IsFeasibleAuction (D : ι → TypeDensity) (K : DirectMechanism ι) : Prop where
  admissible : K.IsAdmissible D
  alloc : ∀ θ, IsProfile D θ → K.q θ ∈ saleAlloc ι
  ic : K.IsIC D
  ir : K.IsIR D

/-- The mechanism maximises expected revenue among all feasible auctions. -/
def IsRevenueOptimal (D : ι → TypeDensity) (K : DirectMechanism ι) : Prop :=
  IsFeasibleAuction D K ∧
    ∀ K' : DirectMechanism ι, IsFeasibleAuction D K' → K'.revenue D ≤ K.revenue D

namespace IsFeasibleAuction

variable {D : ι → TypeDensity} {K : DirectMechanism ι}

theorem saleRule (h : IsFeasibleAuction D K) : IsSaleRule D K.q :=
  ⟨h.admissible.rule.measurable, h.alloc⟩

theorem Q_mem (h : IsFeasibleAuction D K) (i : ι) {z : ℝ} (hz : z ∈ Set.Icc (D i).lo (D i).hi) :
    K.Q D i z ∈ Set.Icc (0 : ℝ) 1 := h.saleRule.interim_mem i hz

theorem U_lowest_nonneg (h : IsFeasibleAuction D K) (i : ι) : 0 ≤ K.U D i (D i).lo :=
  h.ir i _ (lo_mem _)

/-- The interim payments are at most (3.3), with equality for all types iff the lowest type has
utility zero. -/
theorem payment_le (h : IsFeasibleAuction D K) (i : ι) {x : ℝ}
    (hx : x ∈ Set.Icc (D i).lo (D i).hi) :
    K.T D i x = x * K.Q D i x - (∫ s in (D i).lo..x, K.Q D i s) - K.U D i (D i).lo := by
  have := DirectMechanism.lemma_3_3 h.ic i x hx
  simp only [DirectMechanism.U] at this ⊢
  linarith

end IsFeasibleAuction

/-- A sale rule with increasing interim probabilities gives a feasible auction if the payments are
those of `canonical D q u` with `u ≥ 0`. -/
theorem canonical_isFeasibleAuction {D : ι → TypeDensity} {q : (ι → ℝ) → ι → ℝ}
    (hq : IsSaleRule D q)
    (hm : ∀ i, MonotoneOn (interimAlloc D q i) (Set.Icc (D i).lo (D i).hi)) {u : ι → ℝ}
    (hu : ∀ i, 0 ≤ u i) : IsFeasibleAuction D (canonical D q u) :=
  ⟨hq.admissible.canonical_isAdmissible u, hq.alloc, canonical_isIC D hm u,
    canonical_isIR (fun i _ hz => (hq.interim_mem i hz).1) hu⟩

/-! ### Optimality of the rule `winnerRule` -/

omit [DecidableEq ι] in
theorem winnerRule_mem (v : ι → ℝ → ℝ) (θ : ι → ℝ) : winnerRule v θ ∈ saleAlloc ι := by
  refine ⟨fun i => by simp only [winnerRule]; split_ifs <;> norm_num, ?_⟩
  by_cases h : ∃ i, 0 < v i (θ i) ∧ ∀ j, j ≠ i → v j (θ j) < v i (θ i)
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single i (fun j _ hj => winnerRule_eq_zero fun h' =>
      absurd (h'.2 i hj.symm) (hi.2 j hj).not_gt) (by simp), winnerRule_eq_one hi.1 hi.2]
  · push Not at h
    have h0 : ∀ i ∈ Finset.univ, winnerRule v θ i = 0 := fun i _ => winnerRule_eq_zero fun h' => by
      obtain ⟨j, hj, hj'⟩ := h i h'.1
      exact absurd (h'.2 j hj) hj'.not_gt
    rw [Finset.sum_eq_zero h0]
    exact zero_le_one

omit [Fintype ι] [DecidableEq ι] in
theorem winnerRule_measurable [Finite ι] {v : ι → ℝ → ℝ} (hv : ∀ i, Measurable (v i)) (i : ι) :
    Measurable fun θ : ι → ℝ => winnerRule v θ i := by
  have h1 : ∀ k, Measurable fun θ : ι → ℝ => v k (θ k) := fun k =>
    (hv k).comp (measurable_pi_apply k)
  have h2 : MeasurableSet {θ : ι → ℝ | 0 < v i (θ i) ∧ ∀ j, j ≠ i → v j (θ j) < v i (θ i)} := by
    have h3 : {θ : ι → ℝ | ∀ j, j ≠ i → v j (θ j) < v i (θ i)} =
        ⋂ j, ⋂ (_ : j ≠ i), {θ : ι → ℝ | v j (θ j) < v i (θ i)} := by ext; simp
    have h4 : MeasurableSet {θ : ι → ℝ | ∀ j, j ≠ i → v j (θ j) < v i (θ i)} := by
      rw [h3]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_lt (h1 j) (h1 i)
    exact (measurableSet_lt measurable_const (h1 i)).inter h4
  classical
  exact Measurable.ite h2 measurable_const measurable_const

omit [DecidableEq ι] in
theorem winnerRule_isSaleRule (D : ι → TypeDensity) {v : ι → ℝ → ℝ} (hv : ∀ i, Measurable (v i)) :
    IsSaleRule D (winnerRule v) := ⟨winnerRule_measurable hv, fun θ _ => winnerRule_mem v θ⟩

omit [DecidableEq ι] in
/-- Without a tie `winnerRule v` maximises `∑ v_i(θ_i) a_i` over the allocations `a ∈ Δ`, and it is
the only maximiser. -/
theorem winnerRule_pointwise {v : ι → ℝ → ℝ} {θ : ι → ℝ} (hθ : NoTie v θ) {a : ι → ℝ}
    (ha : a ∈ saleAlloc ι) :
    ∑ i, v i (θ i) * a i ≤ ∑ i, v i (θ i) * winnerRule v θ i ∧
      (∑ i, v i (θ i) * a i = ∑ i, v i (θ i) * winnerRule v θ i → a = winnerRule v θ) := by
  classical
  set J : ι → ℝ := fun i => v i (θ i)
  have hnt : (∃ i, 0 < J i ∧ ∀ k ≠ i, J k < J i) ∨ ∀ i, J i < 0 := by
    by_cases h : ∃ i, 0 < J i
    · obtain ⟨i₀, hi₀⟩ := h
      have : Nonempty ι := ⟨i₀⟩
      obtain ⟨i, hi⟩ := Finite.exists_max J
      exact Or.inl ⟨i, hi₀.trans_le (hi i₀), fun k hk => lt_of_le_of_ne (hi k) (hθ.2 k i hk)⟩
    · push Not at h
      exact Or.inr fun i => lt_of_le_of_ne (h i) (hθ.1 i)
  have hopt : MWG.MechanismDesign.PointwiseOptAlloc J (winnerRule v θ) := by
    refine MWG.MechanismDesign.eq_23_F_9_converse (winnerRule_mem v θ) (fun i => ⟨fun h =>
      winnerRule_eq_one h.1 h.2, fun h => winnerRule_eq_zero fun h' => ?_⟩) hnt
    rcases h with h | ⟨k, hk, hlt⟩
    · exact absurd h'.1 h.not_gt
    · exact absurd (h'.2 k hk) hlt.not_gt
  have h1 : ∑ i, a i * J i ≤ ∑ i, winnerRule v θ i * J i := hopt.2 a ha
  simp only [mul_comm (a _), mul_comm (winnerRule v θ _)] at h1
  refine ⟨h1, fun he => ?_⟩
  have hopt' : MWG.MechanismDesign.PointwiseOptAlloc J a := by
    refine ⟨ha, fun w' hw' => (hopt.2 w' hw').trans (le_of_eq ?_)⟩
    simp only [mul_comm (a _), mul_comm (winnerRule v θ _)]
    exact he.symm
  funext i
  have h2 := MWG.MechanismDesign.eq_23_F_9 hopt' i
  by_cases hw : 0 < v i (θ i) ∧ ∀ j, j ≠ i → v j (θ j) < v i (θ i)
  · rw [winnerRule_eq_one hw.1 hw.2]
    exact h2.1 hw
  · rw [winnerRule_eq_zero hw]
    refine h2.2 ?_
    by_cases h0 : 0 < v i (θ i)
    · have : ∃ k, k ≠ i ∧ v i (θ i) ≤ v k (θ k) := by
        by_contra hc
        push Not at hc
        exact hw ⟨h0, hc⟩
      obtain ⟨k, hk, hle⟩ := this
      exact Or.inr ⟨k, hk, lt_of_le_of_ne hle (hθ.2 i k hk.symm)⟩
    · exact Or.inl (lt_of_le_of_ne (not_lt.1 h0) (hθ.1 i))

omit [DecidableEq ι] in
/-- Ties have probability zero if no value `v_i(θ_i)` has an atom. -/
theorem noTie_ae (D : ι → TypeDensity) {v : ι → ℝ → ℝ} (hv : ∀ i, Measurable (v i))
    (hlev : ∀ i c, (D i).measure {x | v i x = c} = 0) : ∀ᵐ θ ∂prior D, NoTie v θ := by
  classical
  have h1 : ∀ᵐ θ ∂prior D, ∀ i, v i (θ i) ≠ 0 := ae_all_iff.2 fun i =>
    ae_prior_of_ae D (p := fun x => v i x ≠ 0) (ae_iff.2 (by simpa using hlev i 0))
  have h2 : ∀ᵐ θ ∂prior D, ∀ i j, i ≠ j → v i (θ i) ≠ v j (θ j) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => absurd hij h
    have := ae_notMem_of_sections D i (S := {θ | v i (θ i) = v j (θ j)})
      (measurableSet_eq_fun ((hv i).comp (measurable_pi_apply i))
        ((hv j).comp (measurable_pi_apply j))) (Eventually.of_forall fun y => ?_)
    · filter_upwards [this] with θ hθ _ using hθ
    · simpa [Function.update_of_ne (Ne.symm hij)] using hlev i (v j (y j))
  filter_upwards [h1, h2] with θ h h' using ⟨h, h'⟩

omit [Fintype ι] [DecidableEq ι] in
theorem level_null_of_strictMonoOn {D : TypeDensity} {f : ℝ → ℝ}
    (hf : StrictMonoOn f (Set.Ioc D.lo D.hi)) (c : ℝ) : D.measure {x | f x = c} = 0 := by
  have h1 : {x | f x = c} ⊆
      ({x | f x = c} ∩ Set.Ioc D.lo D.hi) ∪ ({D.lo} ∪ (Set.Icc D.lo D.hi)ᶜ) := by
    intro x hx
    by_cases h : x ∈ Set.Icc D.lo D.hi
    · rcases h.1.eq_or_lt with h' | h'
      · exact Or.inr (Or.inl h'.symm)
      · exact Or.inl ⟨hx, h', h.2⟩
    · exact Or.inr (Or.inr h)
  have h2 : ({x | f x = c} ∩ Set.Ioc D.lo D.hi).Subsingleton := fun x hx y hy =>
    hf.injOn hx.2 hy.2 (hx.1.trans hy.1.symm)
  refine measure_mono_null h1 (measure_union_null ?_
    (measure_union_null (D.measure_singleton _) D.measure_compl_Icc))
  rcases h2.eq_empty_or_singleton with h | ⟨x, h⟩
  · rw [h, measure_empty]
  · rw [h, D.measure_singleton]

omit [DecidableEq ι] in
/-- When ties are null, `winnerRule v` maximises `E[∑ v_i(θ_i) q_i(θ)]` over all sale rules, and a
sale rule attains the maximum iff it agrees with `winnerRule v` almost surely. -/
theorem winnerRule_optimal (D : ι → TypeDensity) {v : ι → ℝ → ℝ} (hv : ∀ i, Measurable (v i))
    (hvi : ∀ i, Integrable (v i) (D i).measure) (hnt : ∀ᵐ θ ∂prior D, NoTie v θ)
    {q : (ι → ℝ) → ι → ℝ} (hq : IsSaleRule D q) :
    ∫ θ, ∑ i, v i (θ i) * q θ i ∂prior D ≤ ∫ θ, ∑ i, v i (θ i) * winnerRule v θ i ∂prior D ∧
      (∫ θ, ∑ i, v i (θ i) * q θ i ∂prior D = ∫ θ, ∑ i, v i (θ i) * winnerRule v θ i ∂prior D ↔
        ∀ᵐ θ ∂prior D, q θ = winnerRule v θ) := by
  have i1 := hq.integrable_sum hvi
  have i2 : Integrable (fun θ => ∑ i, v i (θ i) * winnerRule v θ i) (prior D) :=
    (winnerRule_isSaleRule D hv).integrable_sum hvi
  have hle : ∀ᵐ θ ∂prior D, ∑ i, v i (θ i) * q θ i ≤ ∑ i, v i (θ i) * winnerRule v θ i := by
    filter_upwards [hnt, ae_isProfile D] with θ h h' using
      (winnerRule_pointwise h (hq.alloc θ h')).1
  refine ⟨integral_mono_ae i1 i2 hle, ?_⟩
  rw [integral_eq_iff_of_ae_le i1 i2 hle]
  constructor
  · intro h
    filter_upwards [h, hnt, ae_isProfile D] with θ h1 h2 h3 using
      (winnerRule_pointwise h2 (hq.alloc θ h3)).2 h1
  · intro h
    filter_upwards [h] with θ h1
    simp only [h1]

/-- The interim probabilities of `winnerRule v` are increasing if positive values `v_i` do not fall
when the type rises. -/
theorem winnerRule_monotoneOn (D : ι → TypeDensity) {v : ι → ℝ → ℝ} (hv : ∀ i, Measurable (v i))
    {i : ι} (hi : ∀ a ∈ Set.Icc (D i).lo (D i).hi, ∀ b ∈ Set.Icc (D i).lo (D i).hi, a ≤ b →
      0 < v i a → v i a ≤ v i b) :
    MonotoneOn (interimAlloc D (winnerRule v) i) (Set.Icc (D i).lo (D i).hi) := by
  refine (winnerRule_isSaleRule D hv).admissible.monotoneOn_interimAlloc
    fun y _ a ha b hb hab => ?_
  change winnerRule v _ i ≤ winnerRule v _ i
  by_cases h : 0 < v i (Function.update y i a i) ∧
      ∀ j, j ≠ i → v j (Function.update y i a j) < v i (Function.update y i a i)
  · rw [Function.update_self] at h
    have h1 := hi a ha b hb hab h.1
    rw [winnerRule_eq_one (θ := Function.update y i b) (by rw [Function.update_self]; linarith)
      fun j hj => ?_]
    · exact (saleAlloc_mem (winnerRule_mem v _) i).2
    · have h2 := h.2 j hj
      rw [Function.update_of_ne hj] at h2
      rw [Function.update_self, Function.update_of_ne hj]
      exact h2.trans_le h1
  · rw [winnerRule_eq_zero h]
    exact (winnerRule_mem v _).1 i

/-! ### Lemma 3.5 and the formulas (3.3)-(3.5) -/

variable {D : ι → TypeDensity} {K : DirectMechanism ι}

/-- **Lemma 3.5** (Börgers, p. 39) for auctions: if a feasible auction maximises expected revenue,
then `T_i(lo_i) = lo_i Q_i(lo_i)` for every buyer. -/
theorem lemma_3_5_auction (h : IsRevenueOptimal D K) (i : ι) :
    K.T D i (D i).lo = (D i).lo * K.Q D i (D i).lo :=
  DirectMechanism.lemma_3_5 h.1.admissible h.1.ic h.1.ir (fun i _ hz => (h.1.Q_mem i hz).1)
    (fun K' he hA hC hR => h.2 K' ⟨hA, fun θ hθ => he ▸ h.1.alloc θ hθ, hC, hR⟩) i

/-- **(3.3)** (Börgers, p. 39): in an optimal auction `T_i(θ_i) = θ_i Q_i(θ_i) - ∫ Q_i(x) dx`, the
integral being over `[lo_i, θ_i]`. -/
theorem equation_3_3 (h : IsRevenueOptimal D K) (i : ι) {x : ℝ}
    (hx : x ∈ Set.Icc (D i).lo (D i).hi) :
    K.T D i x = x * K.Q D i x - ∫ s in (D i).lo..x, K.Q D i s := by
  rw [h.1.payment_le i hx, DirectMechanism.U, lemma_3_5_auction h i]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- **(3.6)** (Börgers, p. 40): the virtual valuation `ψ(x) = x - (1 - F(x)) / f(x)`. -/
theorem equation_3_6 (D : TypeDensity) (x : ℝ) :
    D.virtualValue x = x - (1 - D.cdf x) / D.dens x := rfl

/-- **(3.4)** (Börgers, p. 40): if the lowest type of buyer `i` has utility zero, the expected
revenue from buyer `i` is `∫ Q_i(θ_i) (θ_i - (1 - F_i(θ_i)) / f_i(θ_i)) f_i(θ_i) dθ_i`. -/
theorem equation_3_4 (hK : IsFeasibleAuction D K) {i : ι} (h0 : K.U D i (D i).lo = 0) :
    ∫ θ, K.t θ i ∂prior D = ∫ x in (D i).lo..(D i).hi,
      K.Q D i x * (x - (1 - (D i).cdf x) / (D i).dens x) * (D i).dens x := by
  rw [(DirectMechanism.expected_payment_virtualValue hK.admissible hK.ic i).1, h0, sub_zero,
    (D i).integral_eq]
  simp only [TypeDensity.virtualValue, mul_comm (K.Q D i _)]

/-- **(3.5)** (Börgers, p. 40): if the lowest types have utility zero, expected revenue is
`∑_i E[Q_i(θ_i) ψ_i(θ_i)] = ∑_i E[q_i(θ) ψ_i(θ_i)]`. -/
theorem equation_3_5 (hK : IsFeasibleAuction D K) (h0 : ∀ i, K.U D i (D i).lo = 0) :
    K.revenue D = ∑ i, ∫ x, K.Q D i x * (D i).virtualValue x ∂(D i).measure ∧
      K.revenue D = ∑ i, ∫ θ, K.q θ i * (D i).virtualValue (θ i) ∂prior D := by
  constructor <;> refine Finset.sum_congr rfl fun i _ => ?_
  · have := (DirectMechanism.expected_payment_virtualValue hK.admissible hK.ic i).1
    rw [h0, sub_zero] at this
    simpa only [mul_comm (K.Q D i _)] using this
  · have := (DirectMechanism.expected_payment_virtualValue hK.admissible hK.ic i).2
    rw [h0, sub_zero] at this
    simpa only [mul_comm (K.q _ i)] using this

/-! ### Assumption 3.1 and Proposition 3.4 -/

omit [Fintype ι] [DecidableEq ι] in
/-- **Assumption 3.1** (Börgers, p. 41): for every buyer the virtual valuation is strictly
increasing on `[lo, hi]`. -/
def Assumption31 (D : ι → TypeDensity) : Prop :=
  ∀ i, StrictMonoOn (D i).virtualValue (Set.Icc (D i).lo (D i).hi)

omit [Fintype ι] [DecidableEq ι] in
/-- Assumption 3.1 without a condition on the lowest type, whose density can be changed without
changing the distribution. Example 3.2 satisfies this condition, but not Assumption 3.1. -/
def IsRegular (D : ι → TypeDensity) : Prop :=
  ∀ i, StrictMonoOn (D i).virtualValue (Set.Ioc (D i).lo (D i).hi)

omit [Fintype ι] [DecidableEq ι] in
theorem Assumption31.isRegular {D : ι → TypeDensity} (h : Assumption31 D) : IsRegular D :=
  fun i => (h i).mono Set.Ioc_subset_Icc_self

omit [Fintype ι] [DecidableEq ι] in
/-- **(3.7)** (Börgers, p. 40): the good goes to buyer `i` if `ψ_i(θ_i) > 0` and
`ψ_i(θ_i) > ψ_j(θ_j)` for all `j ≠ i`. -/
noncomputable def revenueRule (D : ι → TypeDensity) : (ι → ℝ) → ι → ℝ :=
  winnerRule fun i => (D i).virtualValue

omit [DecidableEq ι] in
theorem revenueRule_isSaleRule (D : ι → TypeDensity) : IsSaleRule D (revenueRule D) :=
  winnerRule_isSaleRule D fun i => MWG.MechanismDesign.mss_measurable_virtualValue (D i)

omit [DecidableEq ι] in
/-- Börgers, p. 40: a tie `ψ_i(θ_i) = ψ_j(θ_j)` has probability zero, and so has
`ψ_i(θ_i) = 0`. -/
theorem claim_3_2_ties_null (hD : IsRegular D) :
    ∀ᵐ θ ∂prior D, NoTie (fun i => (D i).virtualValue) θ :=
  noTie_ae D (fun i => MWG.MechanismDesign.mss_measurable_virtualValue (D i))
    fun i => level_null_of_strictMonoOn (hD i)

/-- Börgers, p. 41: under Assumption 3.1 the rule (3.7) has increasing `Q_i`. -/
theorem claim_3_2_monotone (hD : Assumption31 D) (i : ι) :
    MonotoneOn (interimAlloc D (revenueRule D) i) (Set.Icc (D i).lo (D i).hi) :=
  winnerRule_monotoneOn D (fun i => MWG.MechanismDesign.mss_measurable_virtualValue (D i))
    fun _ ha _ hb hab _ => (hD i).monotoneOn ha hb hab

/-- Upper bound: no feasible auction raises more than `E[∑_i ψ_i(θ_i) q*_i(θ)]` with the rule (3.7);
the bound is attained iff the rule agrees with (3.7) almost surely and the lowest types have utility
zero. -/
theorem revenue_bound (hD : IsRegular D) (hK : IsFeasibleAuction D K) :
    K.revenue D ≤ ∫ θ, ∑ i, (D i).virtualValue (θ i) * revenueRule D θ i ∂prior D ∧
      (K.revenue D = ∫ θ, ∑ i, (D i).virtualValue (θ i) * revenueRule D θ i ∂prior D ↔
        (∀ᵐ θ ∂prior D, K.q θ = revenueRule D θ) ∧ ∀ i, K.U D i (D i).lo = 0) := by
  have h1 := winnerRule_optimal D
    (fun i => MWG.MechanismDesign.mss_measurable_virtualValue (D i))
    (fun i => MWG.MechanismDesign.mss_integrable_virtualValue (D i)) (claim_3_2_ties_null hD)
    hK.saleRule
  have h2 := DirectMechanism.revenue_eq hK.admissible hK.ic
  have h3 : 0 ≤ ∑ i, K.U D i (D i).lo := Finset.sum_nonneg fun i _ => hK.U_lowest_nonneg i
  change _ ≤ ∫ θ, ∑ i, (D i).virtualValue (θ i) * revenueRule D θ i ∂prior D ∧
    (_ = ∫ θ, ∑ i, (D i).virtualValue (θ i) * revenueRule D θ i ∂prior D ↔ _) at h1
  refine ⟨by linarith [h1.1], ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h4 : ∑ i, K.U D i (D i).lo = 0 := by linarith [h1.1]
    refine ⟨h1.2.1 (by linarith), fun i => ?_⟩
    exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hK.U_lowest_nonneg i).1 h4 i
      (Finset.mem_univ i)
  · rw [h2, Finset.sum_eq_zero fun i _ => h.2 i, sub_zero]
    exact h1.2.2 h.1

/-- The virtual valuation, set to zero at the lowest type. -/
noncomputable def trimmedVirtual (D : ι → TypeDensity) (i : ι) (x : ℝ) : ℝ :=
  (Set.Ioi (D i).lo).indicator (D i).virtualValue x

/-- **Proposition 3.4**, existence: a feasible auction attains the bound of `revenue_bound`. Its
rule is (3.7), except that a buyer with the lowest type never wins. -/
theorem proposition_3_4_exists (hD : IsRegular D) :
    ∃ K : DirectMechanism ι, IsRevenueOptimal D K ∧
      K.revenue D = ∫ θ, ∑ i, (D i).virtualValue (θ i) * revenueRule D θ i ∂prior D := by
  have hv : ∀ i, Measurable (trimmedVirtual D i) := fun i =>
    (MWG.MechanismDesign.mss_measurable_virtualValue (D i)).indicator measurableSet_Ioi
  have hf : IsFeasibleAuction D (canonical D (winnerRule (trimmedVirtual D)) 0) := by
    refine canonical_isFeasibleAuction (winnerRule_isSaleRule D hv) (fun i => ?_) fun i => le_rfl
    refine winnerRule_monotoneOn D hv fun a ha b hb hab h0 => ?_
    rcases ha.1.eq_or_lt with h | h
    · simp [trimmedVirtual, ← h] at h0
    · simp only [trimmedVirtual, Set.indicator_of_mem (Set.mem_Ioi.2 h),
        Set.indicator_of_mem (Set.mem_Ioi.2 (h.trans_le hab))]
      exact (hD i).monotoneOn ⟨h, ha.2⟩ ⟨h.trans_le hab, hb.2⟩ hab
  have he : (canonical D (winnerRule (trimmedVirtual D)) 0).revenue D =
      ∫ θ, ∑ i, (D i).virtualValue (θ i) * revenueRule D θ i ∂prior D := by
    refine (revenue_bound hD hf).2.2 ⟨?_, fun i => canonical_U_lowest D _ _ i⟩
    have h1 : ∀ᵐ θ ∂prior D, ∀ i, (D i).lo < θ i := by
      have h2 : ∀ᵐ θ ∂prior D, ∀ i, θ i ≠ (D i).lo := ae_all_iff.2 fun i =>
        ae_type_ne D i measurable_const fun _ _ => rfl
      filter_upwards [h2, ae_isProfile D] with θ h h' i
      exact lt_of_le_of_ne (h' i).1 (h i).symm
    filter_upwards [h1] with θ hθ
    have h3 : ∀ j, trimmedVirtual D j (θ j) = (D j).virtualValue (θ j) := fun j =>
      Set.indicator_of_mem (Set.mem_Ioi.2 (hθ j)) _
    exact winnerRule_congr h3
  exact ⟨_, ⟨hf, fun K' hK' => he ▸ (revenue_bound hD hK').1⟩, he⟩

/-- **Proposition 3.4** (Börgers, p. 41), characterisation. If the virtual valuations are strictly
increasing on `(lo, hi]`, a feasible auction maximises expected revenue among all feasible auctions
iff (i) its rule agrees with (3.7) outside a set of probability zero and (ii) its interim payments
are `T_i(θ_i) = θ_i Q_i(θ_i) - ∫ Q_i(x) dx` for all types. -/
theorem proposition_3_4_iff (hD : IsRegular D) (hK : IsFeasibleAuction D K) :
    IsRevenueOptimal D K ↔ (∀ᵐ θ ∂prior D, K.q θ = revenueRule D θ) ∧
      ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi,
        K.T D i x = x * K.Q D i x - ∫ s in (D i).lo..x, K.Q D i s := by
  obtain ⟨K₀, h0, he⟩ := proposition_3_4_exists hD
  have hb := revenue_bound hD hK
  constructor
  · intro h
    exact ⟨(hb.2.1 (le_antisymm hb.1 (he ▸ h.2 K₀ h0.1))).1, fun i x hx => equation_3_3 h i hx⟩
  · rintro ⟨h1, h2⟩
    have h3 := hb.2.2 ⟨h1, fun i => by
      rw [DirectMechanism.U, h2 i _ (lo_mem _)]; simp⟩
    exact ⟨hK, fun K' hK' => h3 ▸ (revenue_bound hD hK').1⟩

/-- A direct mechanism with a sale rule, increasing `Q_i` and the payments (3.3) is feasible. -/
theorem isFeasibleAuction_of_payments (hA : K.IsAdmissible D)
    (hs : ∀ θ, IsProfile D θ → K.q θ ∈ saleAlloc ι)
    (hm : ∀ i, MonotoneOn (K.Q D i) (Set.Icc (D i).lo (D i).hi))
    (hT : ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi,
      K.T D i x = x * K.Q D i x - ∫ s in (D i).lo..x, K.Q D i s) : IsFeasibleAuction D K := by
  have h0 : ∀ i, K.T D i (D i).lo = (D i).lo * K.Q D i (D i).lo := fun i => by
    rw [hT i _ (lo_mem _)]; simp
  have hq : IsSaleRule D K.q := ⟨hA.rule.measurable, hs⟩
  have hic : K.IsIC D := DirectMechanism.proposition_3_2.2 fun i => ⟨hm i, fun x hx => by
    rw [hT i x hx, h0 i]; ring⟩
  exact ⟨hA, hs, hic, (DirectMechanism.proposition_3_3 hic fun i _ hz =>
    (hq.interim_mem i hz).1).2 fun i => (h0 i).le⟩

/-- **Proposition 3.4 (Myerson, 1981)** (Börgers, p. 41), as printed. Under Assumption 3.1 every
direct mechanism with (i) the rule (3.7) at all profiles of types and (ii) the interim payments
`T_i(θ_i) = θ_i Q_i(θ_i) - ∫ Q_i(x) dx` is incentive compatible and individually rational and
maximises expected revenue among all incentive compatible and individually rational mechanisms. -/
theorem proposition_3_4 (hD : Assumption31 D) (hA : K.IsAdmissible D)
    (hi : ∀ θ, IsProfile D θ → K.q θ = revenueRule D θ)
    (hii : ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi,
      K.T D i x = x * K.Q D i x - ∫ s in (D i).lo..x, K.Q D i s) : IsRevenueOptimal D K := by
  have hQ : ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, interimAlloc D (revenueRule D) i x =
      K.Q D i x := fun i x hx => integral_congr_ae (by
    filter_upwards [ae_isProfile_update D hx] with y hy using by rw [hi _ hy])
  have hK : IsFeasibleAuction D K := isFeasibleAuction_of_payments hA
    (fun θ hθ => by rw [hi θ hθ]; exact winnerRule_mem _ θ)
    (fun i => (claim_3_2_monotone hD i).congr (hQ i)) hii
  exact (proposition_3_4_iff hD.isRegular hK).2 ⟨(ae_isProfile D).mono hi, hii⟩

/-- Börgers, p. 41: transfers for Proposition 3.4 can be found by setting `t_i(θ) = T_i(θ_i)`. -/
theorem claim_3_2_transfers (hD : Assumption31 D) :
    IsRevenueOptimal D (canonical D (revenueRule D) 0) ∧
      ∀ θ, IsProfile D θ → ∀ i, (canonical D (revenueRule D) 0).t θ i =
        (canonical D (revenueRule D) 0).T D i (θ i) := by
  have h1 : ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, (canonical D (revenueRule D) 0).T D i x =
      x * interimAlloc D (revenueRule D) i x -
        ∫ s in (D i).lo..x, interimAlloc D (revenueRule D) i s := fun i x hx => by
    rw [(canonical_interim D _ _ i hx).1]; simp
  refine ⟨proposition_3_4 hD ((revenueRule_isSaleRule D).admissible.canonical_isAdmissible 0)
    (fun _ _ => rfl) h1, fun θ hθ i => ?_⟩
  rw [h1 i _ (hθ i)]
  change interimPayment D (revenueRule D) 0 i (θ i) = _
  rw [interimPayment_of_mem _ _ (hθ i)]
  simp

omit [Fintype ι] [DecidableEq ι] in
/-- Börgers, p. 41: with symmetric buyers `ψ_i(θ_i) > ψ_j(θ_j)` iff `θ_i > θ_j`, so that the optimal
auction gives the good, if it is sold, to the buyer with the highest value. -/
theorem claim_3_2_symmetric {D₀ : TypeDensity}
    (hD : StrictMonoOn D₀.virtualValue (Set.Icc D₀.lo D₀.hi)) {θ : ι → ℝ}
    (hθ : IsProfile (fun _ => D₀) θ) (i j : ι) :
    (D₀.virtualValue (θ j) < D₀.virtualValue (θ i) ↔ θ j < θ i) ∧
      (revenueRule (fun _ => D₀) θ i = 1 ↔
        0 < D₀.virtualValue (θ i) ∧ ∀ k, k ≠ i → θ k < θ i) := by
  have h : ∀ k, D₀.virtualValue (θ k) < D₀.virtualValue (θ i) ↔ θ k < θ i := fun k =>
    hD.lt_iff_lt (hθ k) (hθ i)
  refine ⟨h j, ?_⟩
  simp only [← h]
  by_cases h' : 0 < D₀.virtualValue (θ i) ∧
      ∀ k, k ≠ i → D₀.virtualValue (θ k) < D₀.virtualValue (θ i)
  · exact ⟨fun _ => h', fun _ => winnerRule_eq_one h'.1 h'.2⟩
  · refine ⟨fun h1 => ?_, fun h1 => absurd h1 h'⟩
    rw [revenueRule, winnerRule_eq_zero h'] at h1
    exact absurd h1 zero_ne_one

end Borgers.BayesianExamples
