/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.FirstUnitBids

/-!
# Ties and weakly dominated bids

Krishna, *Auction Theory*, §13.4 (p. 191) says that in a uniform-price auction bids above the
marginal values, and first bids below the value of the first unit, are weakly dominated. The modules
`BidDominance` and `FirstUnitBids` prove this unless an excessive bid is equal to a bid that is
below the value of its unit.

This proviso is needed. `claim_13_dominated_printed_false`: with three units and two bidders, the
bids `(5, 5, 5)` of a bidder with the values `(10, 10, 4)` are not weakly dominated, although the
first bid is below and the third bid above the marginal value. The reason is the lottery among tied
bids: if the rival bids `5` as well, the third bid of `5` makes it more likely that the bidder wins
two units.
-/

namespace Krishna.MultiunitPrivate

open Krishna.Foundations

/-- The sets of three bids that contain `U` and are contained in `V`. -/
def tiedSets (U V : Finset (Fin 2 × Fin 3)) : Finset (Finset (Fin 2 × Fin 3)) :=
  (Finset.univ.powersetCard 3).filter fun S => U ⊆ S ∧ S ⊆ V

/-- The payoff of the first of two bidders if the clearing price is `p`, `U` is the set of the
bids above `p` and `V` the set of the bids that are at least `p`. -/
theorem tied_payoff {B : Fin 2 → Fin 3 → ℝ} {p : ℝ} {U V : Finset (Fin 2 × Fin 3)}
    (hU : ∀ c, c ∈ U ↔ p < B c.1 c.2) (hV : ∀ c, c ∈ V ↔ p ≤ B c.1 c.2) (h1 : U.card ≤ 3)
    (h2 : 4 ≤ V.card) (x : Fin 3 → ℝ) :
    (uniformPrice (Fin 2) 3).payoff B 0 (totalValue x) =
      ∑ n ∈ Finset.range 4, ((tiedSets U V).card : ℝ)⁻¹ *
        (((tiedSets U V).filter fun S => units S 0 = n).card : ℝ) * (totalValue x n - n * p) := by
  have e1 : (Finset.univ.filter fun c : Fin 2 × Fin 3 => p < B c.1 c.2) = U := by
    ext c; simp [hU]
  have e2 : (Finset.univ.filter fun c : Fin 2 × Fin 3 => p ≤ B c.1 c.2) = V := by
    ext c; simp [hV]
  have hp : clearingPrice B = p :=
    orderStat_eq_of_card (by omega) (succ_le_card_bids (by omega)) (by rw [e2]; exact h2)
      (by rw [e1]; omega)
  have hw : winningSets B = tiedSets U V := by
    ext S
    rw [mem_winningSets, isWinning_iff_of_threshold (q := p) (by rw [e1]; exact h1)
      (by rw [e2]; omega), tiedSets, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨h3, h4, h5⟩
      exact ⟨⟨Finset.subset_univ _, h3⟩, fun c hc => h4 c ((hU c).1 hc),
        fun c hc => (hV c).2 (h5 c hc)⟩
    · rintro ⟨⟨-, h3⟩, h4, h5⟩
      exact ⟨h3, fun c hc => h4 ((hU c).2 hc), fun c hc => (hV c).1 (h5 hc)⟩
  rw [MultiunitFormat.payoff_eq_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [unitProb, tieAverage, hw]
  have h3 : (∑ S ∈ tiedSets U V, if units S 0 = n then (1 : ℝ) else 0) =
      (((tiedSets U V).filter fun S => units S 0 = n).card : ℝ) := by
    rw [Finset.sum_boole]
  rw [h3]
  change _ * (_ - (n : ℝ) * clearingPrice B) = _
  rw [hp]

theorem totalValue_three (x : Fin 3 → ℝ) : totalValue x 0 = 0 ∧ totalValue x 1 = x 0 ∧
    totalValue x 2 = x 0 + x 1 ∧ totalValue x 3 = x 0 + x 1 + x 2 := by
  simp [totalValue, Fin.sum_univ_three]

/-- The three bids of the first bidder. -/
def ownBids : Finset (Fin 2 × Fin 3) := {(0, 0), (0, 1), (0, 2)}

/-- The values `(10, 10, 4)`. -/
noncomputable def tieValue : BidVec 3 :=
  ⟨![10, 10, 4], Fin.antitone_iff_succ_le.2 fun k => by fin_cases k <;> norm_num,
    fun k => by fin_cases k <;> norm_num⟩

/-- The profile in which the first bidder bids `a` and the second one bids `5` for `n` units. -/
noncomputable def tieProfile (n : ℕ) (a : BidVec 3) : Fin 2 → Fin 3 → ℝ :=
  bidsWith (fun _ => stepBid 3 n 5 (by norm_num)) 0 a

theorem tieProfile_apply (n : ℕ) (a : BidVec 3) (k : Fin 3) :
    tieProfile n a 0 k = a.1 k ∧ tieProfile n a 1 k = if (k : ℕ) < n then 5 else 0 :=
  ⟨by rw [tieProfile, bidsWith_self], by rw [tieProfile, bidsWith_of_ne _ (by decide)]; rfl⟩

/-- The payoff at the values `(10, 10, 4)`, with the numbers of winning sets in which the first
bidder has one, two or three bids. -/
theorem tied_payoff_eq {B : Fin 2 → Fin 3 → ℝ} {p : ℝ} {U V : Finset (Fin 2 × Fin 3)}
    (hU : ∀ c, c ∈ U ↔ p < B c.1 c.2) (hV : ∀ c, c ∈ V ↔ p ≤ B c.1 c.2) (h1 : U.card ≤ 3)
    (h2 : 4 ≤ V.card) {N n₁ n₂ n₃ : ℕ} (hN : (tiedSets U V).card = N)
    (hn₁ : ((tiedSets U V).filter fun S => units S 0 = 1).card = n₁)
    (hn₂ : ((tiedSets U V).filter fun S => units S 0 = 2).card = n₂)
    (hn₃ : ((tiedSets U V).filter fun S => units S 0 = 3).card = n₃) :
    (uniformPrice (Fin 2) 3).payoff B 0 (totalValue tieValue.1) =
      (N : ℝ)⁻¹ * (n₁ * (10 - p) + n₂ * (20 - 2 * p) + n₃ * (24 - 3 * p)) := by
  obtain ⟨t0, t1, t2, t3⟩ := totalValue_three tieValue.1
  have hv : tieValue.1 0 = 10 ∧ tieValue.1 1 = 10 ∧ tieValue.1 2 = 4 := ⟨rfl, rfl, rfl⟩
  rw [hv.1] at t1 t2 t3
  rw [hv.2.1] at t2 t3
  rw [hv.2.2] at t3
  rw [tied_payoff hU hV h1 h2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hN, hn₁, hn₂, hn₃, t0, t1, t2, t3]
  push_cast
  ring

/-- **p. 191** (Krishna), as printed, is false for three units: the bids `(5, 5, 5)` of a bidder
with the values `(10, 10, 4)` are not weakly dominated, although the first bid is less than the
value of the first unit and the third bid exceeds the value of the third unit. -/
theorem claim_13_dominated_printed_false :
    ∃ x b : BidVec 3, BidUndominated (uniformPrice (Fin 2) 3) 0 x.1 b ∧
      b.1 0 < x.1 0 ∧ x.1 2 < b.1 2 := by
  have h5 : (0 : ℝ) ≤ 5 := by norm_num
  refine ⟨tieValue, flatBid 3 5 h5, ?_, by norm_num [tieValue, flatBid],
    by norm_num [tieValue, flatBid]⟩
  rintro ⟨a, hweak, c, hc⟩
  have hv : tieValue.1 0 = 10 ∧ tieValue.1 1 = 10 ∧ tieValue.1 2 = 4 := ⟨rfl, rfl, rfl⟩
  have hij : (1 : Fin 2) ≠ 0 := by decide
  have hab : ∀ k, (flatBid 3 5 h5).1 k = 5 := fun _ => rfl
  -- the later bids are at most 5
  have hstep : ∀ k : Fin 3, (k : ℕ) ≠ 0 → a.1 k ≤ 5 := fun k hk => not_lt.1 fun h => by
    have hM : 0 ≤ a.1 k + 1 := by linarith
    have h1 := hweak fun l => if l = 1 then stepBid 3 (3 - k) (a.1 k + 1) hM else
      flatBid 3 0 le_rfl
    rw [stepRival_payoff hij hM _ hk (fun _ _ => by rw [hab]; norm_num) (by rw [hab]; linarith),
      stepRival_payoff hij hM _ hk (fun l hl => lt_of_lt_of_le (by linarith) (a.2.1 hl.le))
        (by linarith), hab] at h1
    refine absurd h1 (not_le.2 (Finset.sum_lt_sum (fun l _ => ?_) ⟨0, Finset.mem_univ _, ?_⟩))
    · split_ifs
      · linarith
      · exact le_rfl
    · have h2 : (0 : Fin 3) < k := Nat.pos_of_ne_zero hk
      simp only [h2, ↓reduceIte]
      linarith
  have ha01 : a.1 1 ≤ a.1 0 := a.2.1 (by decide)
  have ha12 : a.1 2 ≤ a.1 1 := a.2.1 (by decide)
  -- the second bid is 5
  have ha1 : a.1 1 = 5 := by
    refine le_antisymm (hstep 1 (by decide)) (not_lt.1 fun h => ?_)
    obtain ⟨q, hq1, hq2, hq3⟩ := exists_between_ne a.1 h
    have hq0 : 0 ≤ q := (a.2.2 1).trans hq1.le
    have h1 := hweak (oneRival 1 q hq0)
    rw [oneRival_payoff hij _ _ fun k => by rw [hab]; exact hq2.ne', oneRival_payoff hij _ _ hq3,
      Fin.sum_univ_three, Fin.sum_univ_three, hv.1, hv.2.1, hv.2.2] at h1
    simp only [hab, hq2, not_lt.2 hq1.le, not_lt.2 (ha12.trans hq1.le), ↓reduceIte] at h1
    split_ifs at h1 <;> linarith
  have ha2 := hstep 2 (by decide)
  have ha0 : 5 ≤ a.1 0 := ha1 ▸ ha01
  rcases ha2.eq_or_lt with h2 | h2
  · rcases ha0.eq_or_lt with h0 | h0
    · -- nothing has changed
      have : a = flatBid 3 5 h5 := Subtype.ext (funext fun k => by
        rw [hab]
        fin_cases k
        · exact h0.symm
        · exact ha1
        · exact h2)
      rw [this] at hc
      exact lt_irrefl _ hc
    · -- only the first bid is higher: against `(5, 0, 0)` the third unit is won more often
      have h1 := hweak fun _ => stepBid 3 1 5 h5
      have e1 := tied_payoff_eq (B := tieProfile 1 (flatBid 3 5 h5)) (p := 5) (U := ∅)
        (V := insert (1, 0) ownBids)
        (fun c => by
          obtain ⟨i, k⟩ := c
          fin_cases i <;> fin_cases k <;> simp [tieProfile_apply, hab])
        (fun c => by
          obtain ⟨i, k⟩ := c
          fin_cases i <;> fin_cases k <;> simp [tieProfile_apply, hab, ownBids])
        (by decide) (by decide) (N := 4) (n₁ := 0) (n₂ := 3) (n₃ := 1) (by decide) (by decide)
        (by decide) (by decide)
      have e2 := tied_payoff_eq (B := tieProfile 1 a) (p := 5) (U := {(0, 0)})
        (V := insert (1, 0) ownBids)
        (fun c => by
          obtain ⟨i, k⟩ := c
          fin_cases i <;> fin_cases k <;> simp [tieProfile_apply, h0, ha1, h2])
        (fun c => by
          obtain ⟨i, k⟩ := c
          fin_cases i <;> fin_cases k <;> simp [tieProfile_apply, h0.le, ha1, h2, ownBids])
        (by decide) (by decide) (N := 3) (n₁ := 0) (n₂ := 2) (n₃ := 1) (by decide) (by decide)
        (by decide) (by decide)
      have h1' := e1.symm.trans_le (h1.trans_eq e2)
      norm_num at h1'
  · -- without the third bid, two units are won less often against `(5, 5, 0)`
    have h1 := hweak fun _ => stepBid 3 2 5 h5
    have e1 := tied_payoff_eq (B := tieProfile 2 (flatBid 3 5 h5)) (p := 5) (U := ∅)
      (V := insert (1, 0) (insert (1, 1) ownBids))
      (fun c => by
        obtain ⟨i, k⟩ := c
        fin_cases i <;> fin_cases k <;> simp [tieProfile_apply, hab])
      (fun c => by
        obtain ⟨i, k⟩ := c
        fin_cases i <;> fin_cases k <;> simp [tieProfile_apply, hab, ownBids])
      (by decide) (by decide) (N := 10) (n₁ := 3) (n₂ := 6) (n₃ := 1) (by decide) (by decide)
      (by decide) (by decide)
    rcases ha0.eq_or_lt with h0 | h0
    · have e2 := tied_payoff_eq (B := tieProfile 2 a) (p := 5) (U := ∅)
        (V := {(0, 0), (0, 1), (1, 0), (1, 1)})
        (fun c => by
          obtain ⟨i, k⟩ := c
          fin_cases i <;> fin_cases k <;> simp [tieProfile_apply, h0.symm, ha1, h2.le])
        (fun c => by
          obtain ⟨i, k⟩ := c
          fin_cases i <;> fin_cases k <;> simp [tieProfile_apply, h0.symm, ha1, h2])
        (by decide) (by decide) (N := 4) (n₁ := 2) (n₂ := 2) (n₃ := 0) (by decide) (by decide)
        (by decide) (by decide)
      have h1' := e1.symm.trans_le (h1.trans_eq e2)
      norm_num at h1'
    · have e2 := tied_payoff_eq (B := tieProfile 2 a) (p := 5) (U := {(0, 0)})
        (V := {(0, 0), (0, 1), (1, 0), (1, 1)})
        (fun c => by
          obtain ⟨i, k⟩ := c
          fin_cases i <;> fin_cases k <;> simp [tieProfile_apply, h0, ha1, h2.le])
        (fun c => by
          obtain ⟨i, k⟩ := c
          fin_cases i <;> fin_cases k <;> simp [tieProfile_apply, h0.le, ha1, h2])
        (by decide) (by decide) (N := 3) (n₁ := 1) (n₂ := 2) (n₃ := 0) (by decide) (by decide)
        (by decide) (by decide)
      have h1' := e1.symm.trans_le (h1.trans_eq e2)
      norm_num at h1'

end Krishna.MultiunitPrivate
