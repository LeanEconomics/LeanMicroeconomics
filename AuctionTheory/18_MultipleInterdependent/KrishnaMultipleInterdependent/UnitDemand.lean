/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultipleInterdependent.CompetingBids
import KrishnaMultiunitPrivate.AusubelEquilibrium

/-!
# Open auctions with unit demand

Krishna, *Auction Theory*, §18.1.2, pp. 258-259: the auction rules of Example 18.1.

* `unitDemand p`: the bid vector `(p, 0, …, 0)` of a bidder who wants one unit and drops out at the
  price `p`.
* `claim_18_unit_demand`: with such bidders the Ausubel auction and the multiunit English auction
  have the same payoffs, whatever the units are worth.
* `claim_18_unit_demand_end`: with three bidders and two units the auction ends at the lowest of the
  three drop-out prices, and only bidders who drop out last win.
* `claim_18_unit_demand_optimal`: a bidder with a private value for one unit cannot do better than
  to drop out at this value, whatever the others do.
* `clockStep_congr`: two auctions run in the same way as long as the plans differ only in claims
  that are to be closed later.
-/

namespace Krishna.MultipleInterdependent

open Krishna.Foundations Krishna.EnglishEfficiency Krishna.MultiunitPrivate

variable {ι : Type*} [Fintype ι] {K : ℕ}

/-- A bidder with **unit demand** (Krishna, p. 258) who drops out at the price `p`: the first bid is
`p`, all others are `0`. -/
def unitDemand (K : ℕ) (p : ℝ) (hp : 0 ≤ p) : BidVec K :=
  ⟨fun k => if (k : ℕ) = 0 then p else 0, fun k l hkl => by
    have : (k : ℕ) ≤ l := hkl
    simp only
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · exact hp
    · exact le_rfl, fun k => ite_nonneg hp le_rfl⟩

theorem unitDemand_apply (p : ℝ) (hp : 0 ≤ p) (k : Fin K) :
    (unitDemand K p hp).1 k = if (k : ℕ) = 0 then p else 0 := rfl

variable [DecidableEq ι] [Nontrivial ι]

/-- **p. 259** (Krishna): "since each bidder wants at most one unit of the goods, the workings of
the Ausubel auction are the same as the workings of the multiunit English auction". For any drop-out
prices `d` the two auctions have the same possible outcomes, and in each of them everybody pays the
same: a winner pays the price at which the auction ends. -/
theorem claim_18_unit_demand (hK : 0 < K) (d : ι → ℝ) (hd : ∀ j, 0 ≤ d j) :
    (∀ S ∈ ascendingSales (fun j => constStrategy (unitDemand K (d j) (hd j))), ∀ i,
      ausubelPay (fun j => constStrategy (unitDemand K (d j) (hd j))) i (units S i) =
        units S i * endPrice fun j => constStrategy (unitDemand K (d j) (hd j))) ∧
    ∀ i v, ausubelPayoff (fun j => constStrategy (unitDemand K (d j) (hd j))) i v =
      englishPayoff (fun j => constStrategy (unitDemand K (d j) (hd j))) i v := by
  set b : ι → Fin K → ℝ := fun j => (unitDemand K (d j) (hd j)).1 with hbdef
  have hb : ∀ j, Antitone (b j) := fun j => (unitDemand K (d j) (hd j)).2.1
  have h0 : ∀ j k, 0 ≤ b j k := fun j => (unitDemand K (d j) (hd j)).2.2
  obtain ⟨h1, h2⟩ := ascending_const hK fun j => unitDemand K (d j) (hd j)
  have key : ∀ S ∈ ascendingSales (fun j => constStrategy (unitDemand K (d j) (hd j))), ∀ i,
      ausubelPay (fun j => constStrategy (unitDemand K (d j) (hd j))) i (units S i) =
        units S i * endPrice fun j => constStrategy (unitDemand K (d j) (hd j)) := by
    intro S hS i
    rw [ausubelPay_eq (y := fun j => unitDemand K (d j) (hd j)) (fun _ _ => rfl) hS hK, h2]
    have hW : IsWinning b S := mem_winningSets.1 (h1 ▸ hS)
    change totalValue (fun k => competing b i (Fin.rev k)) (units S i) = _ * clearingPrice b
    -- every unit that is won costs the clearing price
    have hprice : ∀ m : Fin K, (m : ℕ) < units S i →
        competing b i (Fin.rev m) = clearingPrice b := by
      intro m hm
      have hu := units_le S i
      set k : Fin K := ⟨units S i - 1, by omega⟩ with hk
      have hki : units S i = k + 1 := by simp only [hk]; omega
      have hmk : m ≤ k := Fin.le_def.2 (by simp only [hk]; omega)
      have hcl : clearingPrice b = competing b i (Fin.rev k) := by
        obtain ⟨h3, h4⟩ := claim_12_price_a hb hW hki
        by_cases hlast : (k : ℕ) + 1 = K
        · exact h4 hlast
        · have hlt : (k : ℕ) + 1 < K := by omega
          rw [h3 ⟨k + 1, hlt⟩ rfl]
          refine max_eq_right (le_trans (le_of_eq ?_) (competing_nonneg h0 i _))
          simp [hbdef, unitDemand_apply]
      rcases Nat.eq_zero_or_pos (k : ℕ) with h | h
      · have : m = k := Fin.ext (by have : (m : ℕ) ≤ k := hmk; omega)
        rw [this, hcl]
      · have h5 := hW.competing_le hb (i := i) (k := k) (by omega)
        have h6 : b i k = 0 := by simp [hbdef, unitDemand_apply, h.ne']
        have h7 := claim_13_prices_monotone b i hmk
        have h8 := competing_nonneg h0 i (Fin.rev m)
        have h9 := competing_nonneg h0 i (Fin.rev k)
        simp only at h7
        linarith
    have : totalValue (fun k => competing b i (Fin.rev k)) (units S i) =
        totalValue (fun _ : Fin K => clearingPrice b) (units S i) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs with hm
      exacts [hprice m hm, rfl]
    rw [this, totalValue_eq_sum_fin _ (units_le S i), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  exact ⟨key, fun i v => saleAverage_congr fun S hS => by rw [key S hS i]⟩

/-- **p. 259** (Krishna): a bidder with private values who wants one unit cannot do better than to
drop out when the price reaches the value `v`. Here `d` are arbitrary drop-out prices of the
others, and `p` is another drop-out price of bidder `i`. -/
theorem claim_18_unit_demand_optimal (hK : 0 < K) (d : ι → ℝ) (hd : ∀ j, 0 ≤ d j) (i : ι) {v p : ℝ}
    (hv : 0 ≤ v) (hp : 0 ≤ p) :
    ausubelPayoff (fun j => constStrategy (Function.update (fun j => unitDemand K (d j) (hd j)) i
        (unitDemand K p hp) j)) i (totalValue (unitDemand K v hv).1) ≤
      ausubelPayoff (fun j => constStrategy (Function.update (fun j => unitDemand K (d j) (hd j)) i
        (unitDemand K v hv) j)) i (totalValue (unitDemand K v hv).1) := by
  rw [claim_12_ausubel hK (Function.update (fun j => unitDemand K (d j) (hd j)) i
    (unitDemand K v hv))]
  have := ausubelPayoff_le hK (i := i)
    (y := Function.update (fun j => unitDemand K (d j) (hd j)) i (unitDemand K v hv))
    (σ := fun j => constStrategy (Function.update (fun j => unitDemand K (d j) (hd j)) i
      (unitDemand K p hp) j)) fun j hj => by
        rw [Function.update_of_ne hj, Function.update_of_ne hj]
  simpa only [Function.update_self] using this

omit [DecidableEq ι] [Nontrivial ι] in
/-- **p. 259** (Krishna): with three bidders and two units "the price rises until one of the bidders
drops out. At that stage the auction is over", and the two units go to the two others. The auction
ends at the lowest drop-out price, and if bidder `i` drops out before both others, `i` gets
nothing. -/
theorem claim_18_unit_demand_end (d : Fin 3 → ℝ) (hd : ∀ j, 0 ≤ d j) (i : Fin 3)
    (hi : ∀ j, d i ≤ d j) :
    endPrice (fun j => constStrategy (unitDemand 2 (d j) (hd j))) = d i ∧
      ((∀ j, j ≠ i → d i < d j) →
        ∀ S ∈ ascendingSales (fun j => constStrategy (unitDemand 2 (d j) (hd j))),
          ∀ j, units S j = if j = i then 0 else 1) := by
  obtain ⟨h1, h2⟩ := ascending_const two_pos fun j => unitDemand 2 (d j) (hd j)
  set b : Fin 3 → Fin 2 → ℝ := fun j => (unitDemand 2 (d j) (hd j)).1 with hbdef
  have hb : ∀ j, Antitone (b j) := fun j => (unitDemand 2 (d j) (hd j)).2.1
  have hb0 : ∀ j, b j 0 = d j := fun j => by simp [hbdef, unitDemand_apply]
  have hb1 : ∀ j, b j 1 = 0 := fun j => by simp [hbdef, unitDemand_apply]
  have hge : (Finset.univ.image fun j : Fin 3 => (j, (0 : Fin 2))).card = 3 := by decide
  constructor
  · rw [h2]
    refine orderStat_eq_of_card (by norm_num) (by simp) ?_ ?_
    · refine hge.ge.trans (Finset.card_le_card fun c hc => ?_)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by change _ ≤ b j 0; rw [hb0]; exact hi j⟩
    · have hsub : (Finset.univ.filter fun c : Fin 3 × Fin 2 => d i < b c.1 c.2) ⊆
          (Finset.univ.image fun j : Fin 3 => (j, (0 : Fin 2))).erase (i, 0) := by
        rintro ⟨j, k⟩ hc
        have hc := (Finset.mem_filter.1 hc).2
        have hk : k = 0 := by
          by_contra hk
          obtain rfl : k = 1 := by omega
          simp only [hb1] at hc
          exact absurd hc (not_lt.2 (hd i))
        subst hk
        simp only [hb0] at hc
        refine Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩⟩
        have hji : j = i := (Prod.ext_iff.1 h).1
        rw [hji] at hc
        exact lt_irrefl _ hc
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩), hge] at this
      omega
  · intro hlt S hS
    have hW : IsWinning b S := mem_winningSets.1 (h1 ▸ hS)
    have hone : ∀ j, j ≠ i → 1 ≤ units S j := by
      intro j hj
      by_contra hn
      have h3 := hW.le_competing hb (i := j) (k := 0) (by simp; omega)
      rw [hb0] at h3
      -- at most one other bid is at least `d j`
      have h4 : competing b j (Fin.rev 0) < d j := by
        rw [competing, ← not_le, le_orderStat_iff (by omega) (by simp), not_le]
        obtain ⟨m, hmi, hmj⟩ : ∃ m : Fin 3, m ≠ i ∧ m ≠ j :=
          (by decide : ∀ i j : Fin 3, ∃ m : Fin 3, m ≠ i ∧ m ≠ j) i j
        have hsub : (Finset.univ.filter fun c : {l // l ≠ j} × Fin 2 => d j ≤ b c.1 c.2) ⊆
            {(⟨m, hmj⟩, 0)} := by
          rintro ⟨⟨l, hl⟩, k⟩ hc
          have hc := (Finset.mem_filter.1 hc).2
          have hpos : 0 < d j := (hd i).trans_lt (hlt j hj)
          have hk : k = 0 := by
            by_contra hk
            obtain rfl : k = 1 := by omega
            simp only [hb1] at hc
            linarith
          subst hk
          simp only [hb0] at hc
          have hli : l ≠ i := fun h => absurd (h ▸ hc) (not_le.2 (hlt j hj))
          have : l = m := by omega
          subst this
          exact Finset.mem_singleton_self _
        have := Finset.card_le_card hsub
        rw [Finset.card_singleton] at this
        exact this.trans_lt (by decide)
      exact absurd h3 (not_le.2 h4)
    have hsum := (sum_units S).trans hW.card
    rw [Fin.sum_univ_three] at hsum
    intro j
    have h0 := hone 0
    have h1' := hone 1
    have h2' := hone 2
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hi3 with rfl | rfl | rfl <;> rcases hj3 with rfl | rfl | rfl <;> simp at * <;> omega

/-! ### Auctions that differ only at higher prices -/

omit [DecidableEq ι] [Nontrivial ι] in
/-- If the next event under `plan` takes place at a price below `m`, and in the present state the
plans `plan` and `plan'` differ only for claims that both close at prices of at least `m`, then the
next event is the same under `plan'`. -/
theorem clockStep_congr {plan plan' : UnitClock ι K → ι × Fin K → ℝ} {s : UnitClock ι K} {m : ℝ}
    (h : ∀ c ∈ openClaims s, closingPlan plan s c = closingPlan plan' s c ∨
      (m ≤ closingPlan plan s c ∧ m ≤ closingPlan plan' s c)) (hq : nextPrice plan s < m) :
    clockStep plan' s = clockStep plan s := by
  have hprice : nextPrice plan' s = nextPrice plan s := by
    rcases (openClaims s).eq_empty_or_nonempty with he | hne
    · simp [nextPrice, he]
    · obtain ⟨c, hc, hcq⟩ := exists_nextPrice plan hne
      have hc' : closingPlan plan' s c = nextPrice plan s := by
        rcases h c hc with h1 | h1
        · rw [← h1, hcq]
        · exact absurd (hcq ▸ h1.1) (not_le.2 hq)
      refine nextPrice_eq plan' hc hc' fun e he => ?_
      rcases h e he with h1 | h1
      · exact h1 ▸ nextPrice_le plan he
      · exact hq.le.trans h1.2
  have hiff : ∀ c ∈ openClaims s, (closingPlan plan' s c = nextPrice plan s ↔
      closingPlan plan s c = nextPrice plan s) := by
    intro c hc
    rcases h c hc with h1 | h1
    · rw [h1]
    · exact ⟨fun h2 => absurd (h2 ▸ h1.2) (not_le.2 hq), fun h2 => absurd (h2 ▸ h1.1) (not_le.2 hq)⟩
  unfold MultiunitPrivate.clockStep
  rw [hprice]
  congr 1
  funext c
  by_cases hc : c ∈ openClaims s
  · simp only [hc, true_and, hiff c hc]
  · simp only [hc, false_and]

end Krishna.MultipleInterdependent
