/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaBiddingRings.RingGains
import KrishnaMechanismDesign.TwoAgents

/-!
# Efficient collusion: Proposition 11.1

Krishna, *Auction Theory*, §11.1.1 (pp. 160-161).

A ring that collects an internal payment `τ_i(x)` from its members and colludes efficiently is the
mechanism `withInternal C r τ`: the object goes to whom it goes in `collusive C r`, and member `i`
pays the seller and the ring's centre.

* `proposition_11_1`: if this mechanism is incentive compatible, then each member's expected *total*
  payment is lower than without the ring by a constant `t_i` that does not depend on his value;
  `t_j = 0` for the outsiders. `t_i ≥ 0` is equivalent to participation.
* `proposition_11_1_printed_false`: with the payments `m̂_i` of (11.1), those made to the seller,
  the difference (11.2) is *not* constant. With two bidders whose values are uniform on `[0, 1]`, no
  reserve price and both in the ring it is `x² / 2`.

The revenue equivalence principle compares incentive compatible mechanisms. If the members make no
internal payments, the ring's mechanism is not incentive compatible (`collusive_not_isIC`): with the
representative chosen by reports, everyone would exaggerate.
-/

namespace Krishna.BiddingRings

open MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.MechanismDesign

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Finset ι} {r : ℝ}

/-- Krishna, p. 160: efficient collusion with an internal mechanism. The members' values are
reported to the centre, the member with the highest value represents the ring, and member `i` makes
the payment `τ x i` to the centre (it may be negative) in addition to what he pays the seller. -/
noncomputable def withInternal (C : Finset ι) (r : ℝ) (τ : (ι → ℝ) → ι → ℝ) :
    DirectMechanism ι where
  Q := (collusive C r).Q
  M x i := (collusive C r).M x i + τ x i

/-- **p. 161** (Krishna): the allocation rule `Q^r` is the same with and without the ring,
neglecting ties: bidder `i` gets the object iff `X_i > max {Y₁^{N∖i}, r}`. -/
theorem claim_11_same_allocation [Nontrivial ι] (hC : C.Nonempty) (r : ℝ) (D : ι → ValueDist) :
    ∀ᵐ x ∂(Env.ofDists D).prior, ∀ i, x i ≠ r →
      (collusive C r).Q x i = (secondPriceDirect ι r).Q x i ∧
      (secondPriceDirect ι r).Q x i =
        if topOr r (Finset.univ.erase i) x < x i then 1 else 0 := by
  refine (ae_no_ties D).mono fun x hx i hir =>
    ⟨(collusive_of_no_tie hC r fun j hj => hx j i hj).1, ?_⟩
  change winProb r x i = _
  split_ifs with h
  · exact winProb_of_forall_lt (topOr_lt_iff.1 h).1.le fun j hj =>
      (topOr_lt_iff.1 h).2 j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
  · refine winProb_of_notMem fun hw => h (topOr_lt_iff.2 ?_)
    obtain ⟨h1, h2⟩ := mem_winners.1 hw
    exact ⟨lt_of_le_of_ne h1 hir.symm, fun j hj =>
      lt_of_le_of_ne (h2 j) (hx j i (Finset.ne_of_mem_erase hj))⟩

/-- The profit of a bidder with value `0` in the noncollusive auction is `0`. -/
theorem noncollusive_payoff_zero (hr : 0 ≤ r) (D : ι → ValueDist) (i : ι) :
    (secondPriceDirect ι r).payoff (Env.ofDists D) i 0 = 0 := by
  rw [DirectMechanism.payoff_eq (x := 0) (secondPriceDirect_admissible D hr).regular
    ((Env.ofDists D).lo_mem i), secondPriceDirect_m_zero _ hr]
  simp

/-- **(11.2)** and **Proposition 11.1** (Krishna, p. 161), for the total payments. Let the ring `C`
collude efficiently in a second-price auction with reserve price `r ≥ 0`, with internal payments `τ`
such that the whole mechanism is incentive compatible, and let the outsiders make no internal
payments. Then there are constants `t_i` such that for *every* value `x_i`

* the expected total payment is `m_i(x_i) - t_i`, and the expected profit `U_i(x_i) + t_i`;
* `t_j = 0` for `j ∉ I`: the ring does not affect any bidder outside the ring;
* every bidder is, at every value, at least as well off as without the ring iff `t_i ≥ 0` for all
  members, and this is also equivalent to individual rationality.

So the expected gains of a member depend on his identity but not on his value. -/
theorem proposition_11_1 [Nontrivial ι] (hC : C.Nonempty) (hr : 0 ≤ r) (D : ι → ValueDist)
    {τ : (ι → ℝ) → ι → ℝ} (hτ : ∀ j, j ∉ C → ∀ x, τ x j = 0)
    (hreg : (withInternal C r τ).IsRegular (Env.ofDists D))
    (hIC : (withInternal C r τ).IsIC (Env.ofDists D)) :
    ∃ t : ι → ℝ, (∀ i, ∀ x ∈ closedSupport (D i).ω,
        (secondPriceDirect ι r).m (Env.ofDists D) i x -
          (withInternal C r τ).m (Env.ofDists D) i x = t i ∧
        (withInternal C r τ).payoff (Env.ofDists D) i x =
          (secondPriceDirect ι r).payoff (Env.ofDists D) i x + t i) ∧
      (∀ j, j ∉ C → t j = 0) ∧
      ((∀ i, ∀ x ∈ closedSupport (D i).ω, (secondPriceDirect ι r).payoff (Env.ofDists D) i x ≤
          (withInternal C r τ).payoff (Env.ofDists D) i x) ↔ ∀ i ∈ C, 0 ≤ t i) ∧
      ((withInternal C r τ).IsIR (Env.ofDists D) ↔ ∀ i ∈ C, 0 ≤ t i) := by
  have hadm := secondPriceDirect_admissible (ι := ι) D hr
  have h1 := fun i => DirectMechanism.payoff_equivalence hadm.regular hreg hadm.ic hIC (i := i)
    fun z _ => (q_collusive hC r D i z).symm
  choose t ht using h1
  have h0 : ∀ i, (0 : ℝ) ∈ closedSupport (D i).ω := fun i => (Env.ofDists D).lo_mem i
  have hout : ∀ j, j ∉ C → t j = 0 := fun j hj => by
    have h2 := (ht j 0 (h0 j)).2
    have h3 : (withInternal C r τ).m (Env.ofDists D) j 0 =
        (collusive C r).m (Env.ofDists D) j 0 := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      change _ + _ = _
      rw [hτ j hj, add_zero]
    rw [h3, (claim_11_k hC r D hj 0).2.1] at h2
    linarith
  refine ⟨t, fun i x hx => ⟨by linarith [(ht i x hx).2], (ht i x hx).1⟩, hout, ⟨fun h i _ => ?_,
    fun h i x hx => ?_⟩, ⟨fun h i _ => ?_, fun h i x hx => ?_⟩⟩
  · have := h i 0 (h0 i)
    rw [(ht i 0 (h0 i)).1] at this
    linarith
  · rw [(ht i x hx).1]
    by_cases hi : i ∈ C
    · linarith [h i hi]
    · rw [hout i hi, add_zero]
  · have := h i 0 (h0 i)
    rw [(ht i 0 (h0 i)).1, noncollusive_payoff_zero hr, zero_add] at this
    exact this
  · rw [(ht i x hx).1]
    have h2 := hadm.ir i x hx
    by_cases hi : i ∈ C
    · linarith [h i hi]
    · rw [hout i hi, add_zero]; exact h2

/-- If the internal payments of an incentive compatible ring mechanism add up to zero in
expectation, the constant gains `t_i` of the members add up to the spoils of collusion
`t_I = ∑ E[m_i(X_i) - m̂_i(X_i)]`. -/
theorem proposition_11_1_sum [Nontrivial ι] (hC : C.Nonempty) (hr : 0 ≤ r) {D : ι → ValueDist}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) {τ : (ι → ℝ) → ι → ℝ}
    (hτi : ∀ i, Integrable (fun x => τ x i) (Env.ofDists D).prior) {t : ι → ℝ}
    (ht : ∀ i ∈ C, ∀ x ∈ closedSupport (D i).ω, (secondPriceDirect ι r).m (Env.ofDists D) i x -
      (withInternal C r τ).m (Env.ofDists D) i x = t i)
    (hreg : (withInternal C r τ).IsRegular (Env.ofDists D)) :
    ∑ i ∈ C, t i = spoils D C r - ∫ x, ∑ i ∈ C, τ x i ∂(Env.ofDists D).prior := by
  have := fun i => (D i).isProbabilityMeasure_law
  rw [integral_finsetSum _ fun i _ => hτi i, spoils, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨h1, h2⟩ := (Env.ofDists D).integral_update i (hτi i)
  rw [h2]
  change t i = ∫ x, ringGain D C r i x ∂(D i).law - ∫ z, _ ∂(D i).law
  rw [← integral_sub (integrable_ringGain hC hr hD i) h1]
  have h3 : ∀ᵐ x ∂(D i).law, ringGain D C r i x -
      ∫ y, τ (Function.update y i x) i ∂(Env.ofDists D).prior = t i := by
    refine ((Env.ofDists D).carried i).mono fun x hx => ?_
    rw [← ht i hi x hx, ringGain, sub_sub]
    congr 1
    have h4 := (collusive_isRegular (C := C) hC hr D).payInt i x hx
    have h5 : Integrable (fun y => τ (Function.update y i x) i) (Env.ofDists D).prior :=
      ((hreg.payInt i x hx).sub h4).congr (Filter.Eventually.of_forall fun y => by
        change (collusive C r).M (Function.update y i x) i + τ (Function.update y i x) i -
          (collusive C r).M (Function.update y i x) i = τ (Function.update y i x) i
        ring)
    exact (integral_add h4 h5).symm
  rw [integral_congr_ae h3]
  simp

/-! ### The statement as printed -/

/-- Two bidders with values uniform on `[0, 1]` who both belong to the ring, without a reserve
price: the difference (11.1) of the expected payments is `x² / 2`. (Without the ring the expected
payment is `x² / 2`, and with it nothing is ever paid to the seller.) -/
theorem ringGain_uniformPair (i : Fin 2) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ringGain (fun _ : Fin 2 => ValueDist.uniformDist 1 one_pos) Finset.univ 0 i x =
      x ^ 2 / 2 := by
  have hna := (ValueDist.uniformDist 1 one_pos).noAtoms_law
  rw [equation_11_1 (Finset.mem_univ i) le_rfl]
  have h1 : ∀ᵐ y ∂(Env.ofDists fun _ : Fin 2 => ValueDist.uniformDist 1 one_pos).prior,
      (if topOr 0 (Finset.univ.erase i) y ≤ x then
        topOr 0 (Finset.univ.erase i) y - topOr 0 (Finset.univ \ Finset.univ) y else 0) =
      if y i.rev < x then 0 + 1 * y i.rev else 0 + 0 * y i.rev := by
    filter_upwards [ae_ne_value (fun _ : Fin 2 => ValueDist.uniformDist 1 one_pos) x,
      ae_open_values fun _ : Fin 2 => ValueDist.uniformDist 1 one_pos] with y hy h0
    have h2 : topOr 0 (Finset.univ.erase i) y = y i.rev := by
      rw [erase_two]
      refine le_antisymm (topOr_le_iff.2 ⟨(h0 _).1.le, by simp⟩) (le_topOr_of_mem (by simp))
    rw [h2, Finset.sdiff_self, topOr_empty]
    by_cases h : y i.rev < x
    · simp only [h, h.le, ↓reduceIte]; ring
    · have h3 : ¬ y i.rev ≤ x := fun h' => h (lt_of_le_of_ne h' (hy _))
      simp only [h, h3, ↓reduceIte]; ring
  rw [integral_congr_ae h1]
  have h3 := integral_uniformPair i.rev (g := fun t => if t < x then 0 + 1 * t else 0 + 0 * t)
    (Measurable.ite measurableSet_Iio (by fun_prop) (by fun_prop)).aestronglyMeasurable
  refine h3.trans ((integral_two_pieces hx 0 1 0 0).trans ?_)
  ring

/-- **(11.2)** and **Proposition 11.1** (Krishna, p. 161), as printed, are false. By (11.1)
`m̂_i(x)` is the expected payment in the auction when there is a ring. With this meaning there is no
constant `t_i` with `m_i(x) - m̂_i(x) = t_i` for all `x`: the expected gains from efficient
collusion do depend on the member's value. Example: two bidders, uniform values, both in the ring,
`r = 0`. -/
theorem proposition_11_1_printed_false :
    ¬ ∃ t : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (secondPriceDirect (Fin 2) 0).m
          (Env.ofDists fun _ => ValueDist.uniformDist 1 one_pos) 0 x -
        (collusive (Finset.univ : Finset (Fin 2)) 0).m
          (Env.ofDists fun _ => ValueDist.uniformDist 1 one_pos) 0 x = t := by
  rintro ⟨t, ht⟩
  have h0 := ht 0 (by simp)
  have h1 := ht 1 (by simp)
  have e0 := ringGain_uniformPair 0 (x := 0) (by simp)
  have e1 := ringGain_uniformPair 0 (x := 1) (by simp)
  rw [ringGain] at e0 e1
  rw [e0] at h0
  rw [e1] at h1
  norm_num at h0 h1
  linarith

/-- The same for every ring: whenever another member's value can exceed the reserve price, the gain
(11.1) is zero for `x ≤ r` and positive for `x > r`. -/
theorem ringGain_not_constant [Nontrivial ι] {i j : ι} (hi : i ∈ C) (hj : j ∈ C) (hij : j ≠ i)
    (hr : 0 ≤ r) (D : ι → ValueDist) (hω : (r : EReal) < (D j).ω) (hωi : (r : EReal) < (D i).ω) :
    ¬ ∃ t : ℝ, ∀ x ∈ closedSupport (D i).ω, ringGain D C r i x = t := by
  rintro ⟨t, ht⟩
  obtain ⟨c, hc1, hc2⟩ := exists_real_between hωi
  have h0 := ht 0 ((Env.ofDists D).lo_mem i)
  have h1 := ht c (mem_closedSupport.2 ⟨hr.trans hc1.le, hc2.le⟩)
  have h2 := (ringGain_sign hi hr D c).2.2 ⟨j, hj, hij, hω⟩ hc1
  rw [(ringGain_sign hi hr D 0).2.1 hr] at h0
  linarith

/-- Without internal payments efficient collusion is not incentive compatible: a member gains from
exaggerating his value to the centre. -/
theorem collusive_not_isIC [Nontrivial ι] {i j : ι} (hi : i ∈ C) (hj : j ∈ C) (hij : j ≠ i)
    (hr : 0 ≤ r) (D : ι → ValueDist) (hω : (r : EReal) < (D j).ω) (hωi : (r : EReal) < (D i).ω) :
    ¬ (collusive C r).IsIC (Env.ofDists D) := by
  intro hIC
  have h0 : withInternal C r (fun _ _ => 0) = collusive C r := by simp [withInternal]
  obtain ⟨t, ht, -⟩ := proposition_11_1 ⟨i, hi⟩ hr D (τ := fun _ _ => 0) (fun _ _ _ => rfl)
    (h0 ▸ collusive_isRegular ⟨i, hi⟩ hr D) (h0 ▸ hIC)
  rw [h0] at ht
  exact ringGain_not_constant hi hj hij hr D hω hωi ⟨t i, fun x hx => (ht i x hx).1⟩

end Krishna.BiddingRings
