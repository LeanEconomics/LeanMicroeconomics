/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianExamples.ThresholdAuction
import BorgersDominantExamples.BayesianComparison
import BorgersDominantExamples.CanonicalAuctions

/-!
# Dominant strategy auctions that maximise revenue or welfare

Börgers, *An Introduction to the Theory of Mechanism Design*, Sections 4.1 (p. 78) and 4.2.4
(p. 84).

* `canonicalAuction_isFeasible`: for measurable scores a canonical auction is a feasible auction of
  Chapter 3, for every distribution of the types, and the lowest types have utility zero.
* `claim_4_2_revenue`: under Assumption 3.1 one of the auctions that maximise expected revenue among
  all Bayesian incentive compatible, interim individually rational auctions is dominant strategy
  incentive-compatible and ex post individually rational. No continuity of the virtual valuations
  is used. `claim_4_2_revenue_canonical`: if they are continuous, the canonical auction with the
  scores `ψ_i` of (4.1) is such an auction.
* `claim_4_2_second_price`: with `ψ_i(x) = x` and a common interval of nonnegative types the
  canonical auction is the second-price auction. `claim_4_2_welfare_expost`,
  `claim_4_2_welfare`: it maximises welfare at every type vector and in expectation.
* `claim_4_1_weakly_dominant`, `claim_4_1_not_strictly_dominant`: the remark on terminology of
  p. 78, for the second-price auction with two buyers.
-/

namespace Borgers.DominantExamples

open MeasureTheory Filter Topology
open Borgers.BayesianExamples (DirectMechanism prior IsProfile)
open MWG.MechanismDesign (TypeDensity)
open Krishna.MechanismDesign (saleAlloc)
open Krishna.PrivateValues (winProb highestRival secondPrice)

variable {ι : Type*}

/-! ### The price as a function of the score to beat -/

/-- The smallest type in `[a, b]` whose value `f` is at least `y`, and `b` if there is none. -/
noncomputable def lowestReaching (a b : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  sInf (insert b {x | x ∈ Set.Icc a b ∧ y ≤ f x})

theorem lowestReaching_bdd {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) (y : ℝ) :
    a ∈ lowerBounds (insert b {x | x ∈ Set.Icc a b ∧ y ≤ f x}) := by
  rintro x (rfl | hx)
  · exact hab
  · exact hx.1.1

theorem lowestReaching_mem {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) (y : ℝ) :
    lowestReaching a b f y ∈ Set.Icc a b :=
  ⟨le_csInf (Set.insert_nonempty _ _) (lowestReaching_bdd hab f y),
    csInf_le ⟨a, lowestReaching_bdd hab f y⟩ (Set.mem_insert _ _)⟩

theorem lowestReaching_mono {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    Monotone (lowestReaching a b f) := fun _ _ h =>
  csInf_le_csInf ⟨a, lowestReaching_bdd hab f _⟩ (Set.insert_nonempty _ _)
    (Set.insert_subset_insert fun _ hx => ⟨hx.1, h.trans hx.2⟩)

variable [Fintype ι] [DecidableEq ι] {D : ι → TypeDensity}

/-! ### Canonical auctions are feasible auctions of Chapter 3 -/

theorem canonicalAuction_t_eq {lo hi : ι → ℝ} {ψ : ι → ℝ → ℝ} (hψ : IsScore lo hi ψ)
    (hle : ∀ i, lo i ≤ hi i) (θ : ι → ℝ) (i : ι) : (canonicalAuction lo hi ψ).t θ i =
      (canonicalAuction lo hi ψ).q θ i * if scoreToBeat ψ θ i ≤ ψ i (hi i) then
        lowestReaching (lo i) (hi i) (ψ i) (scoreToBeat ψ θ i) else 0 := by
  rw [canonicalAuction_t]
  have hh : hi i ∈ Set.Icc (lo i) (hi i) := ⟨hle i, le_rfl⟩
  congr 1
  split_ifs with h
  · have h1 : hi i ∈ winningTypes lo hi ψ θ i := ⟨hh, h⟩
    exact congrArg sInf (Set.insert_eq_of_mem h1).symm
  · have : winningTypes lo hi ψ θ i = ∅ := Set.eq_empty_of_forall_notMem fun x hx =>
      h (hx.2.trans ((hψ.strictMono i).monotoneOn hx.1 hh hx.1.2))
    rw [this, Real.sInf_empty]

/-- For measurable scores a canonical auction is a feasible auction of Chapter 3, whatever the
distributions of the types, and the lowest types have interim utility zero. -/
theorem canonicalAuction_isFeasible {ψ : ι → ℝ → ℝ}
    (hψ : IsScore (fun i => (D i).lo) (fun i => (D i).hi) ψ) (hm : ∀ i, Measurable (ψ i)) :
    BayesianExamples.IsFeasibleAuction D
        (canonicalAuction (fun i => (D i).lo) (fun i => (D i).hi) ψ) ∧
      ∀ i, (canonicalAuction (fun i => (D i).lo) (fun i => (D i).hi) ψ).U D i (D i).lo = 0 := by
  set lo : ι → ℝ := fun i => (D i).lo
  set hi : ι → ℝ := fun i => (D i).hi
  have hle : ∀ i, lo i ≤ hi i := fun i => (D i).lo_lt_hi.le
  have hq : ∀ i, Measurable fun θ => (canonicalAuction lo hi ψ).q θ i := fun i =>
    (Krishna.PrivateValues.measurable_winProb 0 i).comp
      (measurable_pi_iff.2 fun j => (hm j).comp (measurable_pi_apply j))
  have hb := scoreToBeat_measurable hm
  have ht : ∀ i, Measurable fun θ => (canonicalAuction lo hi ψ).t θ i := fun i => by
    simp only [canonicalAuction_t_eq hψ hle]
    refine (hq i).mul (Measurable.ite (measurableSet_le (hb i) measurable_const) ?_
      measurable_const)
    exact (lowestReaching_mono (hle i) (ψ i)).measurable.comp (hb i)
  have hA : (canonicalAuction lo hi ψ).IsAdmissible D := by
    refine BayesianExamples.admissible_of_bounded ⟨hq, fun i => ⟨1, fun θ _ => ?_⟩⟩ ht
      fun i => ⟨|lo i| + |hi i|, fun θ _ => ?_⟩
    · have := canonicalAuction_q_mem lo hi ψ θ i
      rw [abs_of_nonneg this.1]; exact this.2
    · have h1 := canonicalAuction_q_mem lo hi ψ θ i
      rw [canonicalAuction_t_eq hψ hle, abs_mul, abs_of_nonneg h1.1]
      refine (mul_le_of_le_one_left (abs_nonneg _) h1.2).trans ?_
      split_ifs
      · exact MWG.MechanismDesign.re_abs_le_of_mem (lowestReaching_mem (hle i) _ _)
      · rw [abs_zero]; positivity
  have h2 := canonicalAuction_isDSIC hψ
  exact ⟨⟨hA, fun θ _ => BayesianExamples.winProb_mem_saleAlloc _ _, isIC_of_isDSIC hA h2.1,
    isIR_of_isExPostIR hA h2.2⟩, fun i => U_lowest_eq_zero hA fun θ hθ =>
      canonicalAuction_lowest hθ i⟩

/-- A buyer wins without a tie iff his score is positive and above all other scores. -/
theorem scoreToBeat_lt_iff {ψ : ι → ℝ → ℝ} {θ : ι → ℝ} {i : ι} {y : ℝ} :
    scoreToBeat ψ θ i < y ↔ 0 < y ∧ ∀ j, j ≠ i → ψ j (θ j) < y := by
  have h1 := scoreToBeat_le_iff.1 (le_refl (scoreToBeat ψ θ i))
  refine ⟨fun h => ⟨h1.1.trans_lt h, fun j hj => (h1.2 j hj).trans_lt h⟩, fun h => ?_⟩
  rcases scoreToBeat_eq ψ θ i with h2 | ⟨j, hj, h2⟩
  · rw [h2]; exact h.1
  · rw [h2]; exact h.2 j hj

/-- Without ties the good goes to the buyer with the highest positive score. -/
theorem canonicalAuction_eq_winnerRule {lo hi : ι → ℝ} {ψ : ι → ℝ → ℝ} {θ : ι → ℝ}
    (h : BayesianExamples.NoTie ψ θ) :
    (canonicalAuction lo hi ψ).q θ = BayesianExamples.winnerRule ψ θ := by
  funext i
  by_cases h1 : 0 < ψ i (θ i) ∧ ∀ j, j ≠ i → ψ j (θ j) < ψ i (θ i)
  · rw [BayesianExamples.winnerRule_eq_one h1.1 h1.2,
      canonicalAuction_eq_one (scoreToBeat_lt_iff.2 h1)]
  · rw [BayesianExamples.winnerRule_eq_zero h1]
    refine canonicalAuction_eq_zero (lt_of_le_of_ne (not_lt.1 fun h2 =>
      h1 (scoreToBeat_lt_iff.1 h2)) fun h2 => ?_)
    rcases scoreToBeat_eq ψ θ i with h3 | ⟨j, hj, h3⟩
    · exact h.1 i (h2.trans h3)
    · exact h.2 i j hj.symm (h2.trans h3)

/-! ### Expected revenue -/

/-- Börgers, p. 84: the canonical auction with the scores (4.1). If the virtual valuations are
strictly increasing (Assumption 3.1) and continuous, it is dominant strategy incentive-compatible
and ex post individually rational, and it maximises expected revenue among all auctions that are
Bayesian incentive compatible and interim individually rational. -/
theorem claim_4_2_revenue_canonical
    (hψ : IsScore (fun i => (D i).lo) (fun i => (D i).hi) fun i => (D i).virtualValue) :
    BayesianExamples.IsRevenueOptimal D (canonicalAuction (fun i => (D i).lo) (fun i => (D i).hi)
        fun i => (D i).virtualValue) ∧
      IsDSIC (fun i => (D i).lo) (fun i => (D i).hi) (canonicalAuction (fun i => (D i).lo)
        (fun i => (D i).hi) fun i => (D i).virtualValue) ∧
      IsExPostIR (fun i => (D i).lo) (fun i => (D i).hi) (canonicalAuction (fun i => (D i).lo)
        (fun i => (D i).hi) fun i => (D i).virtualValue) := by
  obtain ⟨hK, h0⟩ := canonicalAuction_isFeasible hψ fun i =>
    MWG.MechanismDesign.mss_measurable_virtualValue (D i)
  have hD : BayesianExamples.Assumption31 D := hψ.strictMono
  refine ⟨(BayesianExamples.proposition_3_4_iff hD.isRegular hK).2 ⟨?_, fun i x hx => ?_⟩,
    canonicalAuction_isDSIC hψ⟩
  · filter_upwards [BayesianExamples.claim_3_2_ties_null hD.isRegular] with θ hθ using
      canonicalAuction_eq_winnerRule hθ
  · rw [hK.payment_le i hx, h0 i, sub_zero]

/-- Börgers, p. 84: the seller does not lose any expected revenue if he insists on dominant
strategies. Under Assumption 3.1 there is a dominant strategy incentive-compatible, ex post
individually rational auction, in which the lowest types have utility zero, that maximises expected
revenue among all auctions that are Bayesian incentive compatible and interim individually
rational. The virtual valuations need not be continuous. -/
theorem claim_4_2_revenue (hD : BayesianExamples.Assumption31 D) : ∃ K : DirectMechanism ι,
    BayesianExamples.IsRevenueOptimal D K ∧
      IsDSIC (fun i => (D i).lo) (fun i => (D i).hi) K ∧
      IsExPostIR (fun i => (D i).lo) (fun i => (D i).hi) K ∧
      ∀ i θ, IsTypeProfile (fun i => (D i).lo) (fun i => (D i).hi) θ →
        expostUtility K (Function.update θ i (D i).lo) i = 0 := by
  set v : ι → ℝ → ℝ := fun i => (D i).virtualValue
  have hle : ∀ i, (D i).lo ≤ (D i).hi := fun i => (D i).lo_lt_hi.le
  set p : (ι → ℝ) → ι → ℝ := fun θ i =>
    lowestReaching (D i).lo (D i).hi (v i) (scoreToBeat v θ i) with hpdef
  have hmem : ∀ θ i, p θ i ∈ Set.Icc (D i).lo (D i).hi := fun θ i =>
    lowestReaching_mem (hle i) _ _
  have hwin : ∀ θ, IsProfile D θ → ∀ i, p θ i < θ i → scoreToBeat v θ i < v i (θ i) := by
    intro θ hθ i h
    obtain ⟨x, hx, hxlt⟩ := exists_lt_of_csInf_lt (Set.insert_nonempty _ _) h
    rcases hx with rfl | hx
    · exact absurd hxlt (hθ i).2.not_gt
    · exact hx.2.trans_lt (hD i hx.1 (hθ i) hxlt)
  have hp : BayesianExamples.IsThreshold D p := by
    refine ⟨fun i => ?_, fun θ i z => ?_, fun θ _ i => (hmem θ i).1, fun i =>
      ⟨_, fun θ _ => MWG.MechanismDesign.re_abs_le_of_mem (hmem θ i)⟩, fun θ hθ i j hij h1 h2 => ?_⟩
    · exact (lowestReaching_mono (hle i) (v i)).measurable.comp (scoreToBeat_measurable
        (fun i => MWG.MechanismDesign.mss_measurable_virtualValue (D i)) i)
    · simp only [hpdef, scoreToBeat_update]
    · have h3 := (scoreToBeat_lt_iff.1 (hwin θ hθ i h1)).2 j hij.symm
      have h4 := (scoreToBeat_lt_iff.1 (hwin θ hθ j h2)).2 i hij
      exact lt_asymm h3 h4
  have hq : ∀ᵐ θ ∂prior D, (BayesianExamples.thresholdMechanism p).q θ =
      BayesianExamples.revenueRule D θ := by
    have h1 : ∀ᵐ θ ∂prior D, ∀ i, θ i ≠ p θ i := ae_all_iff.2 fun i =>
      BayesianExamples.ae_type_ne D i (hp.measurable i) fun θ z => hp.own θ i z
    filter_upwards [h1, BayesianExamples.ae_isProfile D] with θ hne hθ
    funext i
    simp only [BayesianExamples.thresholdMechanism]
    split_ifs with h
    · have h2 := scoreToBeat_lt_iff.1 (hwin θ hθ i h)
      exact (BayesianExamples.winnerRule_eq_one h2.1 h2.2).symm
    · refine (BayesianExamples.winnerRule_eq_zero fun h2 => h ?_).symm
      refine lt_of_le_of_ne (csInf_le ⟨_, lowestReaching_bdd (hle i) _ _⟩
        (Set.mem_insert_of_mem _ ⟨hθ i, ?_⟩)) (hne i).symm
      exact (scoreToBeat_lt_iff.2 h2).le
  refine ⟨BayesianExamples.thresholdMechanism p,
    BayesianExamples.thresholdMechanism_isRevenueOptimal hD.isRegular hp hq,
    fun i θ _ x _ z _ => (BayesianExamples.thresholdMechanism_dominant hp θ i x z).1,
    fun θ _ i => ?_, fun i θ _ => ?_⟩
  · have := (BayesianExamples.thresholdMechanism_dominant hp θ i (θ i) (θ i)).2
    rwa [Function.update_eq_self] at this
  · rw [expostUtility, Function.update_self, BayesianExamples.thresholdMechanism_utility hp]
    have := (hmem θ i).1.not_gt
    simp only [this, ↓reduceIte]

/-- Example 3.1 satisfies the assumptions of `claim_4_2_revenue_canonical`: with values uniform on
`[0, 1]` the virtual valuations are `2 x - 1`. -/
theorem uniform_isScore : IsScore (fun i => (BayesianExamples.twoUniform i).lo)
    (fun i => (BayesianExamples.twoUniform i).hi)
    fun i => (BayesianExamples.twoUniform i).virtualValue := by
  have e : ∀ i, Set.EqOn (BayesianExamples.twoUniform i).virtualValue (fun x => 2 * x - 1)
      (Set.Icc (0 : ℝ) 1) := fun i x hx => MWG.MechanismDesign.oa_uniform01_virtualValue hx
  constructor
  · intro i x hx y hy hxy
    rw [e i hx, e i hy]; linarith
  · intro i
    exact ((continuous_const.mul continuous_id).sub continuous_const).continuousOn.congr (e i)

/-! ### Welfare -/

omit [Fintype ι] [DecidableEq ι] in
/-- The scores `ψ_i(x) = x` (Börgers, p. 84). -/
theorem id_isScore (lo hi : ι → ℝ) : IsScore lo hi fun _ x => x :=
  ⟨fun _ _ _ _ _ h => h, fun _ => continuousOn_id⟩

/-- Börgers, p. 84: with `ψ_i(x) = x` and a common interval `[a, b]` of nonnegative types the
canonical auction is the second-price auction with truthful bids: a highest bidder wins, with equal
probabilities in a tie, and pays the highest bid of the others. -/
theorem claim_4_2_second_price [Nontrivial ι] {a b : ℝ} (ha : 0 ≤ a) {θ : ι → ℝ}
    (hθ : IsTypeProfile (fun _ => a) (fun _ => b) θ) (i : ι) :
    (canonicalAuction (fun _ => a) (fun _ => b) fun _ x => x).q θ i = winProb 0 θ i ∧
      (canonicalAuction (fun _ => a) (fun _ => b) fun _ x => x).t θ i =
        winProb 0 θ i * highestRival θ i ∧
      (canonicalAuction (fun _ => a) (fun _ => b) fun _ x => x).t θ i =
        (secondPrice ι 0).payment θ i := by
  have h0 : a ≤ highestRival θ i := by
    obtain ⟨j, hj⟩ := exists_ne i
    exact (hθ j).1.trans (Krishna.PrivateValues.le_highestRival θ hj)
  have hs : scoreToBeat (fun _ x => x) θ i = highestRival θ i := by
    refine le_antisymm (scoreToBeat_le_iff.2 ⟨ha.trans h0, fun j hj =>
      Krishna.PrivateValues.le_highestRival θ hj⟩) ?_
    exact (Krishna.PrivateValues.highestRival_le_iff θ i _).2
      (scoreToBeat_le_iff.1 (le_refl (scoreToBeat (fun _ x => x) θ i))).2
  have h1 : (canonicalAuction (fun _ => a) (fun _ => b) fun _ x => x).t θ i =
      winProb 0 θ i * highestRival θ i := by
    rw [canonicalAuction_t]
    change winProb 0 θ i * _ = _
    by_cases h : 0 < (canonicalAuction (fun _ => a) (fun _ => b) fun _ x => x).q θ i
    · have h2 := canonicalAuction_pos_iff.1 h
      rw [hs] at h2
      congr 1
      refine IsLeast.csInf_eq ⟨⟨⟨h0, h2.trans (hθ i).2⟩, hs.le⟩, fun x hx => ?_⟩
      rw [← hs]; exact hx.2
    · have h2 : winProb 0 θ i = 0 := le_antisymm (not_lt.1 h)
        (Krishna.PrivateValues.winProb_nonneg _ _ _)
      rw [h2, zero_mul, zero_mul]
  refine ⟨rfl, h1, h1.trans ?_⟩
  simp [Krishna.PrivateValues.Format.payment, secondPrice, max_eq_right (ha.trans h0)]

/-- Börgers, p. 84: the canonical auction with `ψ_i(x) = x` maximises welfare at every type vector
with nonnegative types, among all allocations of the good. -/
theorem claim_4_2_welfare_expost [Nonempty ι] (lo hi : ι → ℝ) {θ : ι → ℝ} (h0 : ∀ i, 0 ≤ θ i)
    {a : ι → ℝ} (ha : a ∈ saleAlloc ι) :
    ∑ i, θ i * a i ≤ ∑ i, θ i * (canonicalAuction lo hi fun _ x => x).q θ i := by
  obtain ⟨m, hm⟩ := Finite.exists_max θ
  have h1 : ∑ i, θ i * (canonicalAuction lo hi fun _ x => x).q θ i = θ m := by
    have h2 : ∀ i, θ i * (canonicalAuction lo hi fun _ x => x).q θ i =
        θ m * winProb 0 θ i := fun i => by
      by_cases h : 0 < (canonicalAuction lo hi fun _ x => x).q θ i
      · have h3 := (Krishna.PrivateValues.mem_winners.1
          (Krishna.PrivateValues.winProb_pos_iff.1 h)).2 m
        rw [le_antisymm (hm i) h3]; rfl
      · have h3 : winProb 0 θ i = 0 := le_antisymm (not_lt.1 h)
          (Krishna.PrivateValues.winProb_nonneg _ _ _)
        change θ i * winProb 0 θ i = _
        rw [h3, mul_zero, mul_zero]
    simp only [h2]
    rw [← Finset.mul_sum, Krishna.PrivateValues.sum_winProb ⟨m, h0 m⟩, mul_one]
  rw [h1]
  calc ∑ i, θ i * a i ≤ ∑ i, θ m * a i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hm i) (ha.1 i)
    _ = θ m * ∑ i, a i := (Finset.mul_sum _ _ _).symm
    _ ≤ θ m := mul_le_of_le_one_right (h0 m) ha.2

/-- Börgers, p. 84: with at least two buyers and nonnegative values the canonical auction with
`ψ_i(x) = x` maximises expected welfare among all auctions that are Bayesian incentive compatible
and interim individually rational, for every distribution of the types. -/
theorem claim_4_2_welfare [Nontrivial ι] (h0 : ∀ i, 0 ≤ (D i).lo) :
    BayesianExamples.IsWelfareOptimal D
        (canonicalAuction (fun i => (D i).lo) (fun i => (D i).hi) fun _ x => x) ∧
      IsDSIC (fun i => (D i).lo) (fun i => (D i).hi)
        (canonicalAuction (fun i => (D i).lo) (fun i => (D i).hi) fun _ x => x) ∧
      IsExPostIR (fun i => (D i).lo) (fun i => (D i).hi)
        (canonicalAuction (fun i => (D i).lo) (fun i => (D i).hi) fun _ x => x) := by
  have hψ := id_isScore (fun i => (D i).lo) fun i => (D i).hi
  obtain ⟨hK, -⟩ := canonicalAuction_isFeasible hψ fun _ => measurable_id
  refine ⟨(BayesianExamples.proposition_3_5 h0 hK).1.2 ?_, canonicalAuction_isDSIC hψ⟩
  filter_upwards [BayesianExamples.ae_pos_noTie h0] with θ hθ
  rw [canonicalAuction_eq_winnerRule hθ.2]
  exact (BayesianExamples.welfareRule_eq_winnerRule fun i _ => hθ.1 i).symm

/-! ### The word "dominant" -/

/-- The utility of type `x` of buyer `0` who reports `z` against the report `y`, in the second-price
auction with two buyers and types in `[0, 1]`. -/
noncomputable def secondPriceUtility (x z y : ℝ) : ℝ :=
  x * (canonicalAuction (fun _ : Fin 2 => 0) (fun _ => 1) fun _ x => x).q ![z, y] 0 -
    (canonicalAuction (fun _ : Fin 2 => 0) (fun _ => 1) fun _ x => x).t ![z, y] 0

theorem secondPriceUtility_eq {z y : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (x : ℝ) : (y < z → secondPriceUtility x z y = x - y) ∧
      (z < y → secondPriceUtility x z y = 0) := by
  have hθ : IsTypeProfile (fun _ => (0 : ℝ)) (fun _ => 1) ![z, y] := fun j => by
    fin_cases j
    · simpa using hz
    · simpa using hy
  obtain ⟨h1, h2, -⟩ := claim_4_2_second_price le_rfl hθ 0
  have h3 : highestRival ![z, y] 0 = y := by
    obtain ⟨j, hj, h⟩ := Krishna.PrivateValues.exists_highestRival_eq ![z, y] 0
    rw [h, Fin.eq_one_of_ne_zero j hj]; simp
  rw [secondPriceUtility, h1, h2, h3]
  constructor
  · intro h
    have : winProb 0 ![z, y] 0 = 1 := Krishna.PrivateValues.winProb_of_forall_lt
      (by simpa using hz.1) fun j hj => by rw [Fin.eq_one_of_ne_zero j hj]; simpa using h
    rw [this]; ring
  · intro h
    have : winProb 0 ![z, y] 0 = 0 := Krishna.PrivateValues.winProb_of_lt (j := 1)
      (by simpa using h)
    rw [this]; ring

/-- Börgers, p. 78: the conclusions often remain true if "dominant" means "weakly dominant" in the
sense of game theory. In the second-price auction with two buyers and types in `[0, 1]` the true
type `x` is at least as good as every other report `z` against all reports of the other buyer, and
strictly better against some report. -/
theorem claim_4_1_weakly_dominant {x z : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (hne : z ≠ x) :
    (∀ y ∈ Set.Icc (0 : ℝ) 1, secondPriceUtility x z y ≤ secondPriceUtility x x y) ∧
      ∃ y ∈ Set.Icc (0 : ℝ) 1, secondPriceUtility x z y < secondPriceUtility x x y := by
  constructor
  · intro y _
    have := (canonicalAuction_dominant (i := 0) (θ := ![x, y])
      (id_isScore (fun _ : Fin 2 => 0) fun _ => 1) hx hz).1
    have e : ∀ w : ℝ, Function.update ![x, y] 0 w = ![w, y] := fun w => by
      funext j; fin_cases j <;> simp
    rwa [e, e] at this
  · have hy : (x + z) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [hx.1, hz.1], by linarith [hx.2, hz.2]⟩
    refine ⟨_, hy, ?_⟩
    rcases lt_or_gt_of_ne hne with h | h
    · rw [(secondPriceUtility_eq hz hy x).2 (by linarith),
        (secondPriceUtility_eq hx hy x).1 (by linarith)]
      linarith
    · rw [(secondPriceUtility_eq hz hy x).1 (by linarith),
        (secondPriceUtility_eq hx hy x).2 (by linarith)]
      linarith

/-- Börgers, p. 78: the conclusions do not remain true if "dominant" means "strictly dominant". In
the second-price auction the type `1` and the report `3/4` lead to the same utility if the other
buyer reports `0`. -/
theorem claim_4_1_not_strictly_dominant :
    ¬∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1, z ≠ x → ∀ y ∈ Set.Icc (0 : ℝ) 1,
      secondPriceUtility x z y < secondPriceUtility x x y := by
  intro h
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h2 : (3 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have := h 1 h1 _ h2 (by norm_num) 0 h0
  rw [(secondPriceUtility_eq h2 h0 1).1 (by norm_num),
    (secondPriceUtility_eq h1 h0 1).1 one_pos] at this
  exact lt_irrefl _ this

end Borgers.DominantExamples
