/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.OpenAuctions

/-!
# Other auction formats

Krishna, *Auction Theory*, p. 179 (a variant of the uniform pricing rule) and p. 184 (voucher
auctions).

* `averagePrice`: all units are sold at the average of all winning bids. `claim_12_average_revenue`:
  for given bids the revenue is that of the discriminatory auction.
* `voucherShare`: `θ_i = b_i / ∑ b_j`. `claim_12_voucher`: every bidder with a positive bid gets a
  positive share, and the shares add up to one. `claim_12_lottery`: `θ_i` is the probability of
  winning a lottery in which bidder `i` has `b_i` tickets.
* `claim_12_voucher_inefficient`: if the bids are the values, a bidder with a lower value than
  others gets a positive share, which is not efficient.
-/

namespace Krishna.MultiunitPrivate

open Krishna.Foundations

variable {ι : Type*} {K : ℕ} [Fintype ι]

/-! ### The average of the winning bids as the price -/

/-- **p. 179** (Krishna): the average of all winning bids. (The sum of the winning bids does not
depend on how ties are broken, see `averageBid_mul`.) -/
noncomputable def averageBid (b : ι → Fin K → ℝ) : ℝ :=
  tieAverage b (fun S => ∑ c ∈ S, b c.1 c.2) / K

variable (ι K) in
/-- **p. 179** (Krishna): the variant of the uniform-price auction in which all units are sold at
the average of all winning bids. -/
noncomputable def averagePrice : MultiunitFormat ι K where
  pay b _ n := n * averageBid b

variable [DecidableEq ι] [Nontrivial ι]

omit [DecidableEq ι] in
theorem averageBid_mul (hK : 0 < K) {b : ι → Fin K → ℝ} {S : Finset (ι × Fin K)}
    (hS : IsWinning b S) : averageBid b * K = ∑ c ∈ S, b c.1 c.2 := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  rw [averageBid, div_mul_cancel₀ _ hK']
  refine tieAverage_eq fun T hT => ?_
  have h1 := isTop_sum_eq (x := fun c : ι × Fin K => b c.1 c.2) hS.2
  have h2 := isTop_sum_eq (x := fun c : ι × Fin K => b c.1 c.2) hT.2
  rw [h1, h2, hT.1, hS.1]

/-- For given bids, the auction in which the price is the average of the winning bids has the same
revenue as the discriminatory auction: the sum of all winning bids. -/
theorem claim_12_average_revenue (hK : 0 < K) {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j)) :
    (averagePrice ι K).revenueAt b = averageBid b * K ∧
      (discriminatory ι K).revenueAt b = averageBid b * K := by
  constructor
  · rw [MultiunitFormat.revenueAt]
    simp only [MultiunitFormat.payment]
    rw [← tieAverage_sum]
    refine tieAverage_eq fun S hS => ?_
    change ∑ i, (units S i : ℝ) * averageBid b = _
    rw [← Finset.sum_mul, ← Nat.cast_sum, sum_units, hS.1, mul_comm]
  · rw [MultiunitFormat.revenueAt]
    simp only [MultiunitFormat.payment]
    rw [← tieAverage_sum]
    refine tieAverage_eq fun S hS => ?_
    rw [averageBid_mul hK hS, ← Finset.sum_fiberwise S (fun c => c.1)]
    exact Finset.sum_congr rfl fun i _ => (hS.sum_own hb i).symm

/-! ### Voucher auctions -/

omit [Nontrivial ι] [DecidableEq ι]

/-- **p. 184** (Krishna): the share `θ_i = b_i / ∑_j b_j` of bidder `i` in a voucher auction. -/
noncomputable def voucherShare (b : ι → ℝ) (i : ι) : ℝ := b i / ∑ j, b j

/-- **p. 184** (Krishna): "everybody wins": every bidder with a positive bid gets a positive share.
The shares add up to one if at least one bid is positive. -/
theorem claim_12_voucher {b : ι → ℝ} (h0 : ∀ j, 0 ≤ b j) {i : ι} (hi : 0 < b i) :
    0 < voucherShare b i ∧ ∑ j, voucherShare b j = 1 := by
  have h : 0 < ∑ j, b j := Finset.sum_pos' (fun j _ => h0 j) ⟨i, Finset.mem_univ i, hi⟩
  refine ⟨div_pos hi h, ?_⟩
  simp only [voucherShare]
  rw [← Finset.sum_div, div_self h.ne']

/-- **p. 184** (Krishna): voucher auctions are equivalent to a lottery. If bidder `j` has `b j`
tickets and each ticket is drawn with the same probability, the probability that bidder `i` has the
winning ticket is `θ_i`. -/
theorem claim_12_lottery [DecidableEq ι] (b : ι → ℕ) (i : ι) :
    ((Finset.univ.filter fun c : (j : ι) × Fin (b j) => c.1 = i).card : ℝ) /
        Fintype.card ((j : ι) × Fin (b j)) = voucherShare (fun j => (b j : ℝ)) i := by
  have h : (Finset.univ.filter fun c : (j : ι) × Fin (b j) => c.1 = i).card = b i := by
    rw [Finset.card_filter, Fintype.sum_sigma, Finset.sum_eq_single i]
    · simp
    · exact fun j _ hj => Finset.sum_eq_zero fun k _ => ite_eq_right_iff.2 fun h => absurd h hj
    · exact fun h => absurd (Finset.mem_univ i) h
  rw [h, Fintype.card_sigma, voucherShare]
  simp

/-- **p. 184** (Krishna): voucher auctions are inefficient. If everybody bids his value per share,
not all values are equal and all are positive, then the value that is realised, `∑ θ_j x_j`, is
lower than the highest value `x_i`. -/
theorem claim_12_voucher_inefficient {x : ι → ℝ} (h0 : ∀ j, 0 < x j) {i l : ι}
    (hi : ∀ j, x j ≤ x i) (hl : x l < x i) : ∑ j, voucherShare x j * x j < x i := by
  obtain ⟨-, hsum⟩ := claim_12_voucher (fun j => (h0 j).le) (h0 i)
  calc ∑ j, voucherShare x j * x j < ∑ j, voucherShare x j * x i :=
        Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hi j)
          (claim_12_voucher (fun j => (h0 j).le) (h0 j)).1.le)
          ⟨l, Finset.mem_univ l, mul_lt_mul_of_pos_left hl
            (claim_12_voucher (fun j => (h0 j).le) (h0 l)).1⟩
    _ = x i := by rw [← Finset.sum_mul, hsum, one_mul]

end Krishna.MultiunitPrivate
