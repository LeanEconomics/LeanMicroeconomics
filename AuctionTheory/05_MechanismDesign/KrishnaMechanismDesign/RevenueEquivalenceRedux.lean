/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMechanismDesign.OptimalSymmetric

/-!
# Revenue equivalence for standard auctions

Krishna, *Auction Theory*, §5.1.2 (p. 66): Proposition 5.2 contains the revenue equivalence
principle of Chapter 3.

* `claim_5_same_allocation`: in every auction without a reserve price in which the highest bid wins,
  strictly increasing symmetric strategies give the object to the buyer with the highest value.
* `claim_5_revenue_equivalence`: so any two such auctions have the same expected payments `m_i(x)`
  if a buyer with the value `0` expects to pay `0`. The payments are
  `m_i(x) = q_i(x) x - ∫₀ˣ q_i(t) dt`, where `q_i` belongs to the allocation to the highest value.
* `claim_5_first_second`: the first- and second-price auctions satisfy all the conditions.
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ValueDist} {β : ℝ → ℝ} {A : Format ι}

omit [DecidableEq ι] in
/-- **p. 66** (Krishna): if the bids are given by the same strictly increasing nonnegative strategy,
the highest value wins, whatever the payment rule of the auction is. Ties between values are broken
with equal chances. -/
theorem claim_5_same_allocation (hA : A.reserve = 0) (hβ : StrictMonoOn β (closedSupport D.ω))
    (hβ0 : ∀ x ∈ closedSupport D.ω, 0 ≤ β x) {x : ι → ℝ} (hx : ∀ i, x i ∈ closedSupport D.ω) :
    ((ofFormat A).direct fun _ => β).Q x = fun i => winProb 0 x i := by
  have hw : winners 0 (fun j => β (x j)) = winners 0 x := by
    ext i
    simp only [mem_winners, hβ0 _ (hx i), (hx i).1, true_and]
    exact forall_congr' fun j => hβ.le_iff_le (hx j) (hx i)
  funext i
  change winProb A.reserve (fun j => β (x j)) i = _
  rw [hA, winProb, winProb, hw]

/-- **p. 66** (Krishna): revenue equivalence as in Proposition 3.1, from Proposition 5.2. Take two
auctions without a reserve price in which the highest bid wins, and a strictly increasing symmetric
equilibrium of each. If a buyer with the value `0` has the expected payment `0`, the expected
payments of all values are the same. -/
theorem claim_5_revenue_equivalence {A' : Format ι} {β' : ℝ → ℝ} (hA : A.reserve = 0)
    (hA' : A'.reserve = 0) (hβ : StrictMonoOn β (closedSupport D.ω))
    (hβ' : StrictMonoOn β' (closedSupport D.ω)) (hβ0 : ∀ x ∈ closedSupport D.ω, 0 ≤ β x)
    (hβ0' : ∀ x ∈ closedSupport D.ω, 0 ≤ β' x)
    (heq : (ofFormat A).IsEquilibrium (Env.ofDists fun _ => D) fun _ => β)
    (heq' : (ofFormat A').IsEquilibrium (Env.ofDists fun _ => D) fun _ => β')
    (hreg : ((ofFormat A).direct fun _ => β).IsRegular (Env.ofDists fun _ => D))
    (hreg' : ((ofFormat A').direct fun _ => β').IsRegular (Env.ofDists fun _ => D))
    (i : ι) (h0 : ((ofFormat A).direct fun _ => β).m (Env.ofDists fun _ => D) i 0 = 0)
    (h0' : ((ofFormat A').direct fun _ => β').m (Env.ofDists fun _ => D) i 0 = 0) :
    ∀ x ∈ closedSupport D.ω,
      ((ofFormat A).direct fun _ => β).m (Env.ofDists fun _ => D) i x =
        ((ofFormat A').direct fun _ => β').m (Env.ofDists fun _ => D) i x := by
  have hIC : ((ofFormat A).direct fun _ => β).IsIC (Env.ofDists fun _ => D) :=
    fun i x hx z _ => by
      rw [DirectMechanism.payoff, Mechanism.direct_interimPayoff, Mechanism.direct_interimPayoff]
      exact heq i x hx _
  have hIC' : ((ofFormat A').direct fun _ => β').IsIC (Env.ofDists fun _ => D) :=
    fun i x hx z _ => by
      rw [DirectMechanism.payoff, Mechanism.direct_interimPayoff, Mechanism.direct_interimPayoff]
      exact heq' i x hx _
  obtain ⟨c, hc⟩ := (DirectMechanism.proposition_5_2 hreg hIC fun _ => rfl).2 _ hreg' hIC'
    (fun x hx => (claim_5_same_allocation hA hβ hβ0 hx).trans
      (claim_5_same_allocation hA' hβ' hβ0' hx).symm) i
  have hz : (0 : ℝ) ∈ closedSupport D.ω := (Env.ofDists fun _ : ι => D).lo_mem i
  have h1 := hc 0 hz
  rw [h0, h0'] at h1
  intro x hx
  rw [hc x hx]
  linarith

/-- **p. 66** (Krishna): the first- and second-price auctions with symmetric buyers have the same
expected payments at every value, as an instance of `claim_5_revenue_equivalence`. -/
theorem claim_5_first_second [Nontrivial ι] (i : ι) :
    ∀ x ∈ closedSupport D.ω,
      ((ofFormat (firstPrice ι 0)).direct fun _ => firstPriceBid D (Fintype.card ι)).m
          (Env.ofDists fun _ => D) i x =
        (secondPriceDirect ι 0).m (Env.ofDists fun _ => D) i x := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hmeas := (firstPriceBid_monotone D hN).measurable
  have := (Env.ofDists fun _ : ι => D).isProbabilityMeasure_prior
  have hw : ∀ i z, Integrable (fun y : ι → ℝ => winProb 0
      (fun j => firstPriceBid D (Fintype.card ι) (Function.update y i z j)) i)
        (Env.ofDists fun _ => D).prior := fun i z => by
    have hm : Measurable fun y : ι → ℝ =>
        fun j => firstPriceBid D (Fintype.card ι) (Function.update y i z j) :=
      Measurable.of_eval fun j => hmeas.comp ((measurable_pi_apply j).comp measurable_update_left)
    refine Integrable.of_bound (C := 1) ((measurable_winProb 0 i).comp hm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs]
    exact abs_le.2 ⟨by linarith [winProb_nonneg 0 (fun j => firstPriceBid D (Fintype.card ι)
      (Function.update y i z j)) i], winProb_le_one _ _ _⟩
  have hM : ∀ (y : ι → ℝ) i z,
      ((ofFormat (firstPrice ι 0)).direct fun _ => firstPriceBid D (Fintype.card ι)).M
        (Function.update y i z) i = winProb 0
          (fun j => firstPriceBid D (Fintype.card ι) (Function.update y i z j)) i *
            firstPriceBid D (Fintype.card ι) z := fun y i z => by
    change winProb 0 _ i * firstPriceBid D (Fintype.card ι) (Function.update y i z i) +
      (1 - winProb 0 _ i) * 0 = _
    rw [Function.update_self]
    ring
  have hreg : ((ofFormat (firstPrice ι 0)).direct fun _ =>
      firstPriceBid D (Fintype.card ι)).IsRegular (Env.ofDists fun _ => D) := by
    refine ⟨fun i z _ => hw i z, fun i z _ => ?_⟩
    simp only [hM]
    exact (hw i z).mul_const _
  refine claim_5_revenue_equivalence (A' := secondPrice ι 0) (β' := fun x => x) rfl rfl
    (firstPriceBid_strictMonoOn D hN) strictMonoOn_id (fun x _ => firstPriceBid_nonneg D hN x)
    (fun x hx => hx.1)
    ((isEquilibrium_ofFormat_iff (firstPrice_isMeasurable 0) hmeas.aemeasurable).2
      (proposition_2_2 D))
    ((isEquilibrium_ofFormat_iff (secondPrice_isMeasurable 0) aemeasurable_id').2
      (proposition_2_1_symmetricEq 0 D))
    hreg (secondPriceDirect_admissible (fun _ : ι => D) le_rfl).regular i ?_ ?_
  · refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
    beta_reduce
    rw [hM, firstPriceBid_of_nonpos D hN le_rfl, mul_zero]
    rfl
  · refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
    have h := secondPriceDirect_M_mem le_rfl (Function.update y i 0) i
    rw [Function.update_self, mul_zero] at h
    exact le_antisymm h.2 h.1

end Krishna.MechanismDesign
