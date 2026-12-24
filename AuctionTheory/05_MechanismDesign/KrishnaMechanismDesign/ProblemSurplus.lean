/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMechanismDesign.EfficientMechanisms
import KrishnaMechanismDesign.OptimalDiscussion

/-!
# Problem 5.1: surplus extraction

Krishna, *Auction Theory*, Problem 5.1 (p. 80): with independent values no incentive compatible and
individually rational mechanism extracts the whole surplus from the buyers.

The whole surplus is `E[max {X₁, …, X_N}]`, the largest expected surplus that the sale can create.
`problem_5_1` shows that the expected revenue of every such mechanism is smaller. As the problem
asks, only the results of §5.1 are used: the payoff formula (5.5) and the identity "revenue equals
welfare of the allocation minus payoffs of the buyers", which follows from (5.3). The virtual
valuations of §5.2 do not appear. The buyers may be asymmetric, and no regularity is assumed.
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ValueDist} {K : DirectMechanism ι}

/-- If a buyer's expected payoff is zero almost surely, he almost never gets the object. -/
theorem q_eq_zero_of_payoff (hK : Admissible D K) {i : ι}
    (h0 : ∀ᵐ x ∂(D i).law, K.payoff (Env.ofDists D) i x = 0) {x : ℝ}
    (hx : x ∈ openSupport (D i).ω) : K.q (Env.ofDists D) i x = 0 := by
  obtain ⟨y, hxy, hy⟩ := exists_real_between hx.2
  have hxX : x ∈ (Env.ofDists D).X i := openSupport_subset_closedSupport _ hx
  have hyX : y ∈ (Env.ofDists D).X i := ⟨hx.1.le.trans hxy.le, hy.le⟩
  have hpos := law_Ioo_pos (D i) hxy hxX hyX
  obtain ⟨t, ht, ht0⟩ : ∃ t ∈ Set.Ioo x y, K.payoff (Env.ofDists D) i t = 0 := by
    by_contra hn
    push Not at hn
    exact hpos.ne' (measure_mono_null (fun t ht => hn t ht) (ae_iff.1 h0))
  have htX := (Env.ofDists D).Icc_subset hxX hyX ⟨ht.1.le, ht.2.le⟩
  have h1 := (DirectMechanism.equation_5_5 hK.regular).1 hK.ic i x hxX t htX
  have h2 := hK.ir i x hxX
  have h3 := (q_mem_Icc hK.regular hK.feasible hxX).1
  rw [ht0] at h1
  refine le_antisymm ?_ h3
  by_contra hlt
  have := mul_pos (not_le.1 hlt) (sub_pos.2 ht.1)
  linarith

/-- **Problem 5.1** (Krishna, p. 80): if the values are independent, the expected revenue of every
incentive compatible and individually rational mechanism is less than the whole surplus
`E[max {X₁, …, X_N}]`. -/
theorem problem_5_1 [Nonempty ι] (hD : ∀ i, Integrable (fun x => x) (D i).law)
    (hK : Admissible D K) :
    K.revenue (Env.ofDists D) < ∫ x, orderStat 1 x ∂(Env.ofDists D).prior := by
  set E := Env.ofDists D with hE
  have := E.prob
  have hEf : E.FiniteMeans := hD
  have hb : ∀ x, E.IsProfile x → ∀ i, |K.Q x i| ≤ 1 := fun x hx i =>
    saleAlloc_bounded _ (hK.feasible x hx) i
  obtain ⟨hUi, hrev⟩ := revenue_eq_welfare hEf hK.regular hK.measurable hb hK.ic
  have hQx := fun i => integrable_alloc_mul hEf hK.measurable hb i
  have hWi : Integrable (welfare K.Q) E.prior := integrable_finsetSum _ fun i _ => hQx i
  -- the surplus of the allocation is at most the whole surplus
  have hmax0 : ∀ x, E.IsProfile x → ∀ i, 0 ≤ x i := fun x hx i => (hx i).1
  have hmaxi : Integrable (fun x : ι → ℝ => orderStat 1 x) E.prior := by
    refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ =>
      (Env.integrable_eval hEf i).abs) (measurable_orderStat 1).aestronglyMeasurable ?_
    filter_upwards [E.ae_isProfile] with x hx
    have h0 := (hmax0 x hx (Classical.arbitrary ι)).trans (le_orderStat_one x _)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact (orderStat_one_le_iff _ _).2 fun i => (le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |x i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
  have hWle : ∫ x, welfare K.Q x ∂E.prior ≤ ∫ x, orderStat 1 x ∂E.prior := by
    refine integral_mono_ae hWi hmaxi ?_
    filter_upwards [E.ae_isProfile] with x hx
    have hf := hK.feasible x hx
    have h0 := (hmax0 x hx (Classical.arbitrary ι)).trans (le_orderStat_one x _)
    calc welfare K.Q x ≤ ∑ i, K.Q x i * orderStat 1 x := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (le_orderStat_one x i) (hf.1 i)
      _ = (∑ i, K.Q x i) * orderStat 1 x := by rw [Finset.sum_mul]
      _ ≤ orderStat 1 x := mul_le_of_le_one_left h0 hf.2
  have hUnn : ∀ i, 0 ≤ᵐ[E.μ i] K.payoff E i := fun i => (E.carried i).mono fun x hx => hK.ir i x hx
  have hU0 : ∀ i, 0 ≤ ∫ z, K.payoff E i z ∂(E.μ i) := fun i => integral_nonneg_of_ae (hUnn i)
  by_contra hge
  push Not at hge
  -- otherwise all payoffs vanish
  have hsum : ∑ i, ∫ z, K.payoff E i z ∂(E.μ i) = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun i _ => hU0 i)
  have hzero : ∀ i, ∀ᵐ z ∂(D i).law, K.payoff E i z = 0 := fun i =>
    (integral_eq_zero_iff_of_nonneg_ae (hUnn i) (hUi i)).1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => hU0 i).1 hsum i (Finset.mem_univ i))
  -- so that the object is almost never sold
  have hW0 : ∫ x, welfare K.Q x ∂E.prior = 0 := by
    change ∫ x, ∑ i, K.Q x i * x i ∂E.prior = 0
    rw [integral_finsetSum _ fun i _ => hQx i]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [(E.integral_update i (hQx i)).2]
    refine integral_eq_zero_of_ae ((D i).ae_mem_openSupport.mono fun z hz => ?_)
    simp only [Function.update_self, integral_mul_const]
    have := q_eq_zero_of_payoff hK (hzero i) hz
    rw [DirectMechanism.q] at this
    rw [this, zero_mul]
    rfl
  -- but the whole surplus is positive
  have hpos : 0 < ∫ x, orderStat 1 x ∂E.prior := by
    have hnn : 0 ≤ᵐ[E.prior] fun x => orderStat 1 x := E.ae_isProfile.mono fun x hx =>
      (hmax0 x hx (Classical.arbitrary ι)).trans (le_orderStat_one x _)
    refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) fun h => ?_
    have h1 := (integral_eq_zero_iff_of_nonneg_ae hnn hmaxi).1 h.symm
    have := E.isProbabilityMeasure_prior
    obtain ⟨x, hx1, hx2⟩ := (h1.and (ae_posSupport D)).exists
    have := (hx2 (Classical.arbitrary ι)).1.trans_le (le_orderStat_one x _)
    exact this.ne' hx1
  linarith

end Krishna.MechanismDesign
