/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMechanismDesign.BudgetBalance
import KrishnaMechanismDesign.OptimalSymmetric

/-!
# The VCG mechanism for the sale of one object

Krishna, *Auction Theory*, §5.3.1 (pp. 75-76).

* `winProb_isEfficientRule`: giving the object to a highest bidder with a nonnegative value is an
  efficient rule, so that efficient rules exist in every environment.
  `claim_5_efficient_unique`: without ties an efficient rule gives the object to the agent who
  values it the most.
* `welfare_eq_max`: `W(x) = max {x₁, …, x_N, 0}`.
* `claim_5_vcg_secondPrice`: with nonnegative values the VCG payment is
  `Q_i(x) max_{j ≠ i} x_j`, so that the VCG mechanism is the second-price auction.
  `vcg_positive_printed_false`: it is not positive whenever `x_i ≥ max_{j ≠ i} x_j`.
* `claim_5_auction_balanced`: an object can be allocated efficiently with a balanced budget.
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

variable {ι : Type*} [Fintype ι]

/-- The object goes to a highest bidder with a nonnegative value, with equal chances in a tie. This
is an efficient rule in every environment. -/
theorem winProb_isEfficientRule (E : Env ι) :
    IsEfficientRule E (saleAlloc ι) fun x i => winProb 0 x i := by
  refine ⟨fun i => measurable_winProb 0 i, fun x _ => winProb_mem_saleAlloc 0 x,
    fun x _ a ha => ?_⟩
  by_cases h : ∃ i, 0 ≤ x i
  · have h1 : ∀ i, winProb 0 x i * x i = winProb 0 x i * orderStat 1 x := fun i => by
      by_cases hi : i ∈ winners 0 x
      · rw [orderStat_one_eq_of_forall_le (mem_winners.1 hi).2]
      · rw [winProb_of_notMem hi, zero_mul, zero_mul]
    have h2 : welfare (fun x i => winProb 0 x i) x = orderStat 1 x := by
      simp only [welfare, h1]
      rw [← Finset.sum_mul, sum_winProb h, one_mul]
    obtain ⟨i, hi⟩ := h
    have h3 : 0 ≤ orderStat 1 x := hi.trans (le_orderStat_one x i)
    rw [h2]
    calc ∑ j, a j * x j ≤ ∑ j, a j * orderStat 1 x := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (le_orderStat_one x j) (ha.1 j)
      _ = (∑ j, a j) * orderStat 1 x := by rw [Finset.sum_mul]
      _ ≤ orderStat 1 x := mul_le_of_le_one_left h3 ha.2
  · push Not at h
    have h2 : welfare (fun x i => winProb 0 x i) x = 0 :=
      Finset.sum_eq_zero fun i _ =>
        mul_eq_zero_of_left (winProb_eq_zero_of_forall_lt h i) _
    rw [h2]
    exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (ha.1 j) (h j).le

variable {E : Env ι} {Q : (ι → ℝ) → ι → ℝ}

/-- The maximal welfare from one object is `max {x₁, …, x_N, 0}`. -/
theorem welfare_eq_max (hQ : IsEfficientRule E (saleAlloc ι) Q) {x : ι → ℝ}
    (hx : E.IsProfile x) :
    0 ≤ welfare Q x ∧ (∀ i, x i ≤ welfare Q x) ∧
      ∀ c, 0 ≤ c → (∀ i, x i ≤ c) → welfare Q x ≤ c := by
  classical
  refine ⟨?_, fun i => ?_, fun c hc h => ?_⟩
  · have := hQ.opt x hx 0 ⟨fun _ => le_rfl, by simp⟩
    simpa using this
  · have := hQ.opt x hx (Pi.single i 1)
      ⟨fun j => by
        by_cases h : j = i
        · subst h; simp
        · simp [h], by simp⟩
    simpa [Pi.single_apply] using this
  · have ha := hQ.mem x hx
    calc welfare Q x ≤ ∑ j, Q x j * c := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (h j) (ha.1 j)
      _ = (∑ j, Q x j) * c := by rw [Finset.sum_mul]
      _ ≤ c := mul_le_of_le_one_left hc ha.2

/-- **p. 75** (Krishna): when there are no ties, an efficient rule allocates the object to the
person who values it the most (if this value is positive). -/
theorem claim_5_efficient_unique (hQ : IsEfficientRule E (saleAlloc ι) Q) {x : ι → ℝ}
    (hx : E.IsProfile x) {i : ι} (h0 : 0 < x i) (hi : ∀ j, j ≠ i → x j < x i) :
    Q x i = 1 ∧ ∀ j, j ≠ i → Q x j = 0 := by
  classical
  have ha := hQ.mem x hx
  have h1 := (welfare_eq_max hQ hx).2.1 i
  have key : ∀ j, j ≠ i → Q x j = 0 := fun j hj => by
    by_contra hne
    have hpos := lt_of_le_of_ne (ha.1 j) (Ne.symm hne)
    have h2 : welfare Q x < ∑ k, Q x k * x i := by
      refine Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left ?_ (ha.1 k))
        ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left (hi j hj) hpos⟩
      by_cases hk : k = i
      · rw [hk]
      · exact (hi k hk).le
    rw [← Finset.sum_mul] at h2
    have h3 := mul_le_of_le_one_left h0.le ha.2
    linarith
  refine ⟨?_, key⟩
  have h2 : welfare Q x = Q x i * x i :=
    Finset.sum_eq_single i (fun j _ hj => by rw [key j hj, zero_mul]) (by simp)
  rw [h2] at h1
  exact le_antisymm (saleAlloc_le_one ha i) (by
    by_contra hlt
    exact absurd h1 (not_le.2 (mul_lt_of_lt_one_left h0 (not_le.1 hlt))))

variable [DecidableEq ι]

/-- **p. 76** (Krishna): in the auction context, `α_i = 0`, the VCG payment is
`M_i^V(x) = W_{-i}(0, x_{-i}) - W_{-i}(x)`. -/
theorem claim_5_vcg_others (h0 : ∀ i, E.lo i = 0) (x : ι → ℝ) (i : ι) :
    (vcg E Q).M x i = welfareOthers Q i (Function.update x i 0) - welfareOthers Q i x := by
  rw [equation_5_22, h0 i, welfare_eq_add Q i, Function.update_self, mul_zero, zero_add]

/-- **p. 76** (Krishna): in the auction context the VCG mechanism is the second-price auction: the
payment is the highest competing value `max_{j ≠ i} x_j` if agent `i` gets the object, and `0` if
he does not. With random tie-breaking it is `Q_i(x) max_{j ≠ i} x_j`. This holds for every
efficient rule. For a single agent the highest competing value is `0`. -/
theorem claim_5_vcg_secondPrice (hQ : IsEfficientRule E (saleAlloc ι) Q)
    (h0 : ∀ i, E.lo i = 0) {x : ι → ℝ} (hx : E.IsProfile x) (i : ι) :
    (vcg E Q).M x i = Q x i * highestRival x i := by
  have hpos : ∀ j, 0 ≤ x j := fun j => h0 j ▸ E.lo_le (hx j)
  set H := highestRival x i with hH
  have hrival : ∀ j, j ≠ i → x j ≤ H := fun j hj => le_highestRival x hj
  have hH0 : 0 ≤ H := by
    rcases subsingleton_or_nontrivial ι with h | h
    · have : IsEmpty {j // j ≠ i} := ⟨fun j => j.2 (Subsingleton.elim _ _)⟩
      rw [hH]; unfold highestRival orderStat; simp
    · obtain ⟨j, -, hj⟩ := exists_highestRival_eq x i
      rw [hH, hj]; exact hpos j
  have hup : E.IsProfile (Function.update x i 0) :=
    Env.isProfile_update hx (h0 i ▸ E.lo_mem i)
  -- the welfare without agent `i`
  have hW0 : welfare Q (Function.update x i 0) = H := by
    obtain ⟨h1, h2, h3⟩ := welfare_eq_max hQ hup
    refine le_antisymm (h3 H hH0 fun j => ?_) ((highestRival_le_iff_of_nonneg h1).2 fun j hj => ?_)
    · by_cases hj : j = i
      · subst hj; simpa using hH0
      · rw [Function.update_of_ne hj]; exact hrival j hj
    · have := h2 j
      rwa [Function.update_of_ne hj] at this
  obtain ⟨h1, h2, -⟩ := welfare_eq_max hQ hx
  have ha := hQ.mem x hx
  have hge : H ≤ welfare Q x := (highestRival_le_iff_of_nonneg h1).2 fun j _ => h2 j
  -- the welfare with agent `i` is the average of `x_i` and `H`
  have hothers : welfareOthers Q i x ≤ (1 - Q x i) * H := by
    calc welfareOthers Q i x ≤ ∑ j ∈ Finset.univ.erase i, Q x j * H :=
          Finset.sum_le_sum fun j hj =>
            mul_le_mul_of_nonneg_left (hrival j (Finset.ne_of_mem_erase hj)) (ha.1 j)
      _ = (∑ j ∈ Finset.univ.erase i, Q x j) * H := by rw [Finset.sum_mul]
      _ ≤ (1 - Q x i) * H := by
          refine mul_le_mul_of_nonneg_right ?_ hH0
          have := Finset.add_sum_erase _ (Q x) (Finset.mem_univ i)
          linarith [ha.2]
  have hsplit := welfare_eq_add Q i x
  have h4 := mul_le_mul_of_nonneg_left (h2 i) (ha.1 i)
  have h5 := mul_le_mul_of_nonneg_left hge (sub_nonneg.2 (saleAlloc_le_one ha i))
  rw [equation_5_22, h0 i, hW0]
  linarith

/-- With uniform tie-breaking the VCG mechanism and the second-price auction without a reserve
price, in which the buyers bid their values, have the same outcome at every profile. -/
theorem claim_5_vcg_secondPriceDirect (h0 : ∀ i, E.lo i = 0) {x : ι → ℝ} (hx : E.IsProfile x)
    (i : ι) : (vcg E fun x i => winProb 0 x i).Q x i = (secondPriceDirect ι 0).Q x i ∧
      (vcg E fun x i => winProb 0 x i).M x i = (secondPriceDirect ι 0).M x i := by
  refine ⟨rfl, ?_⟩
  rw [claim_5_vcg_secondPrice (winProb_isEfficientRule E) h0 hx, secondPriceDirect_M]
  have hH : 0 ≤ highestRival x i := by
    rcases subsingleton_or_nontrivial ι with h | h
    · have : IsEmpty {j // j ≠ i} := ⟨fun j => j.2 (Subsingleton.elim _ _)⟩
      unfold highestRival orderStat; simp
    · obtain ⟨j, -, hj⟩ := exists_highestRival_eq x i
      rw [hj]; exact h0 j ▸ E.lo_le (hx j)
  rw [max_eq_right hH]

/-- **p. 76** (Krishna), as printed, is false: `M_i^V(x)` need not be positive when
`x_i ≥ max_{j ≠ i} x_j`. If the other buyer's value is `0`, the winner pays nothing. (The payment
is positive iff agent `i` gets the object with positive probability and the highest competing value
is positive.) -/
theorem vcg_positive_printed_false :
    ∃ (E : Env (Fin 2)) (Q : (Fin 2 → ℝ) → Fin 2 → ℝ), IsEfficientRule E (saleAlloc (Fin 2)) Q ∧
      (∀ i, E.lo i = 0) ∧ ∃ x, E.IsProfile x ∧ highestRival x 0 < x 0 ∧ (vcg E Q).M x 0 = 0 := by
  let E : Env (Fin 2) := Env.ofDists fun _ => ValueDist.uniformDist 1 one_pos
  have hX : ∀ i, ∀ t, t ∈ Set.Icc (0 : ℝ) 1 → t ∈ E.X i := fun i t ht => by
    change t ∈ closedSupport (ValueDist.uniformDist 1 one_pos).ω
    rw [ValueDist.uniformDist_ω, closedSupport_coe]; exact ht
  have hx : E.IsProfile ![1, 0] := fun i => by
    fin_cases i
    · exact hX 0 1 (by simp)
    · exact hX 1 0 (by simp)
  have hr : highestRival ![(1 : ℝ), 0] 0 = 0 := by
    refine le_antisymm ((highestRival_le_iff_of_nonneg le_rfl).2 fun j hj => ?_)
      (le_highestRival ![(1 : ℝ), 0] (j := 1) (by simp))
    have : j = 1 := by fin_cases j <;> simp_all
    subst this
    simp
  refine ⟨E, _, winProb_isEfficientRule E, fun _ => rfl, ![1, 0], hx, ?_, ?_⟩
  · rw [hr]; simp
  · rw [claim_5_vcg_secondPrice (winProb_isEfficientRule E) (fun _ => rfl) hx, hr, mul_zero]

/-- For the sale of an object to agents with nonnegative values the VCG mechanism never runs a
deficit. By Proposition 5.6 there is an efficient, incentive compatible and individually rational
mechanism that balances the budget. -/
theorem claim_5_auction_balanced [Nonempty ι] (hE : E.FiniteMeans) (h0 : ∀ i, E.lo i = 0) :
    ∃ K, IsBalancedMechanism E (saleAlloc ι) K := by
  have hQ := winProb_isEfficientRule E
  refine (proposition_5_6 hE saleAlloc_bounded saleAlloc_nonneg hQ).2 (integral_nonneg_of_ae ?_)
  filter_upwards [E.ae_isProfile] with x hx
  refine Finset.sum_nonneg fun i _ => ?_
  rw [(claim_5_vcg_secondPriceDirect h0 hx i).2]
  exact (secondPriceDirect_M_mem le_rfl x i).1

end Krishna.MechanismDesign
