/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaSequentialSales.SecondPriceSequential
import Mathlib.Data.Fin.VecNotation

/-!
# Dominant strategies and the option value

Krishna, *Auction Theory*, pp. 222-224. In the last of the second-price auctions it is weakly
dominant to bid the value; in earlier auctions no bid is dominant, because losing has the option
value of winning later.

* `second_price_step`: one second-price auction against arbitrary plans of the others.
* `last_second_price`: the payoff in the last auction.
* `claim_15_last_dominant`: there, bidding the value is optimal against all plans of the others, and
  `claim_15_last_dominant_strict`: every other bid is worse against some plans.
* `claim_15_none_dominant`: with two auctions and three bidders, for every plan there are plans of
  the others against which it is not optimal; this includes bidding the value and the equilibrium
  strategy (`claim_15_equilibrium_not_dominant`).
-/

namespace Krishna.SequentialSales

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One second-price auction in which the active rival `j` bids more than all other active rivals of
`i`: bidder `i` wins at `j`'s bid with probability `winWeight`, and otherwise `j` wins. -/
theorem second_price_step {s : ι → List ℝ → ℝ} {i j : ι} {m : ℕ} {r : List (ι × ℝ)} {x : ℝ}
    (hi : i ∈ active r) (hm : m + 1 ≤ (active r).card) (hj : j ∈ (active r).erase i)
    (hlt : ∀ l ∈ (active r).erase i, l ≠ j → s l (announced r) < s j (announced r)) :
    expect (secondRule ι) s (profit i x) (m + 1) r =
      winWeight (s i (announced r)) (s j (announced r)) * (x - s j (announced r)) +
        (1 - winWeight (s i (announced r)) (s j (announced r))) *
          expect (secondRule ι) s (profit i x) m
            (r ++ [(j, secondRule ι (active r) (fun l => s l (announced r)) j)]) := by
  obtain ⟨hji, hjr⟩ := Finset.mem_erase.1 hj
  have hsl : ∀ l ∈ active r, l ≠ i → l ≠ j → s l (announced r) < s j (announced r) :=
    fun l hl hli hlj => hlt l (Finset.mem_erase.2 ⟨hli, hl⟩) hlj
  have hle : ∀ l ∈ (active r).erase i, s l (announced r) ≤ s j (announced r) := by
    intro l hl
    by_cases hlj : l = j
    · rw [hlj]
    · exact (hlt l hl hlj).le
  have hpi : secondRule ι (active r) (fun l => s l (announced r)) i = s j (announced r) :=
    secondRule_eq hj hle
  have hwin : expect (secondRule ι) s (profit i x) m (r ++ [(i,
      secondRule ι (active r) (fun l => s l (announced r)) i)]) = x - s j (announced r) := by
    rw [expect_profit_win x hi hm, hpi]
  rcases lt_trichotomy (s i (announced r)) (s j (announced r)) with h | h | h
  · rw [expect_succ_of_lt hjr fun l hl hlj => ?_]
    · simp [winWeight, h.not_gt, h.ne]
    · by_cases hli : l = i
      · rw [hli]; exact h
      · exact hsl l hl hli hlj
  · have htop : topBidders (active r) (fun l => s l (announced r)) = {i, j} := by
      ext l
      rw [mem_topBidders, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hl, hmax⟩
        by_contra hne
        push Not at hne
        exact absurd (hmax j hjr) (not_le.2 (hsl l hl hne.1 hne.2))
      · have hall : ∀ u ∈ active r, s u (announced r) ≤ s j (announced r) := fun u hu => by
          by_cases hui : u = i
          · rw [hui, h]
          · exact hle u (Finset.mem_erase.2 ⟨hui, hu⟩)
        rintro (rfl | rfl)
        · exact ⟨hi, fun u hu => by rw [h]; exact hall u hu⟩
        · exact ⟨hjr, hall⟩
    rw [expect_succ, htop, Finset.card_pair (Ne.symm hji), Finset.sum_pair (Ne.symm hji), hwin]
    simp only [winWeight, h, lt_irrefl, ↓reduceIte]
    push_cast
    ring
  · rw [expect_succ_of_lt hi fun l hl hli => ?_, hwin]
    · simp [winWeight, h]
    · exact (hle l (Finset.mem_erase.2 ⟨hli, hl⟩)).trans_lt h

/-! ### The last auction -/

/-- The highest bid of the active rivals of `i` after the record `r`. -/
noncomputable def rivalBid (s : ι → List ℝ → ℝ) (r : List (ι × ℝ)) (i : ι) : ℝ :=
  secondRule ι (active r) (fun l => s l (announced r)) i

/-- The payoff of the last second-price auction, for arbitrary plans: if `i` bids more than the
highest rival bid `M` he gets `x - M`, if he bids less he gets nothing, and in a tie he gets a share
of `x - M`. -/
theorem last_second_price {s : ι → List ℝ → ℝ} {i : ι} {r : List (ι × ℝ)} (x : ℝ)
    (hi : i ∈ active r) (h2 : 2 ≤ (active r).card) :
    (rivalBid s r i < s i (announced r) →
      expect (secondRule ι) s (profit i x) 1 r = x - rivalBid s r i) ∧
    (s i (announced r) < rivalBid s r i → expect (secondRule ι) s (profit i x) 1 r = 0) ∧
    ∃ q ∈ Set.Icc (0 : ℝ) 1, expect (secondRule ι) s (profit i x) 1 r =
      q * (x - rivalBid s r i) := by
  have hne : ((active r).erase i).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hi]; omega
  obtain ⟨j, hj, hmax⟩ := ((active r).erase i).exists_max_image (fun l => s l (announced r)) hne
  have hM : rivalBid s r i = s j (announced r) := secondRule_eq hj hmax
  have hgen : expect (secondRule ι) s (profit i x) 1 r =
      ((topBidders (active r) fun l => s l (announced r)).card : ℝ)⁻¹ *
        if i ∈ topBidders (active r) (fun l => s l (announced r)) then x - rivalBid s r i
          else 0 := by
    rw [expect_succ]
    congr 1
    have : ∀ w ∈ topBidders (active r) (fun l => s l (announced r)),
        expect (secondRule ι) s (profit i x) 0 (r ++ [(w, secondRule ι (active r)
          (fun l => s l (announced r)) w)]) = if w = i then x - rivalBid s r i else 0 := by
      intro w _
      rw [expect_zero, profit_append, profit_of_mem_active hi, zero_add]
      by_cases hw : w = i
      · subst hw; simp [rivalBid]
      · simp [hw]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
  have hcard : 0 < (topBidders (active r) fun l => s l (announced r)).card :=
    (topBidders_nonempty ⟨i, hi⟩ _).card_pos
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · rw [expect_succ_of_lt hi fun l hl hli => ?_, expect_profit_win x hi (by omega)]
    · rfl
    · exact (hmax l (Finset.mem_erase.2 ⟨hli, hl⟩)).trans_lt (hM ▸ h)
  · rw [hgen, ite_eq_right fun h' => ?_, mul_zero]
    exact absurd ((mem_topBidders.1 h').2 j (Finset.mem_of_mem_erase hj))
      (not_le.2 (hM ▸ h))
  · by_cases h : i ∈ topBidders (active r) fun l => s l (announced r)
    · refine ⟨((topBidders (active r) fun l => s l (announced r)).card : ℝ)⁻¹,
        ⟨by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast hcard)⟩, ?_⟩
      rw [hgen, ite_eq_left h]
    · exact ⟨0, by simp, by rw [hgen, ite_eq_right h]; simp⟩

/-- Changing the plan of `i` does not change the highest rival bid. -/
theorem rivalBid_update (s : ι → List ℝ → ℝ) (r : List (ι × ℝ)) (i : ι) (a : List ℝ → ℝ) :
    rivalBid (Function.update s i a) r i = rivalBid s r i := by
  unfold rivalBid secondRule
  congr 1
  funext l
  simp only [Function.update_of_ne (Finset.ne_of_mem_erase l.2)]

/-- **pp. 222-224** (Krishna). In the last auction of the sequential second-price format it is
weakly dominant to bid the value: after every record, whatever plans the others use, no plan is
better than one that bids the value now. -/
theorem claim_15_last_dominant (s : ι → List ℝ → ℝ) {i : ι} {r : List (ι × ℝ)} {x : ℝ}
    (hi : i ∈ active r) (h2 : 2 ≤ (active r).card) (a : List ℝ → ℝ) :
    expect (secondRule ι) (Function.update s i a) (profit i x) 1 r ≤
      expect (secondRule ι) (Function.update s i fun _ => x) (profit i x) 1 r := by
  obtain ⟨-, -, q, hq, h1⟩ := last_second_price (s := Function.update s i a) x hi h2
  obtain ⟨t1, t2, q', hq', t3⟩ := last_second_price (s := Function.update s i fun _ => x) x hi h2
  rw [rivalBid_update] at h1 t1 t2 t3
  rw [Function.update_self] at t1 t2
  rcases lt_trichotomy (rivalBid s r i) x with h | h | h
  · rw [h1, t1 h]
    exact mul_le_of_le_one_left (by linarith) hq.2
  · rw [h1, t3, h]; simp
  · rw [h1, t2 h]
    exact mul_nonpos_of_nonneg_of_nonpos hq.1 (by linarith)

/-- **pp. 222-224** (Krishna). Every bid other than the value is worse than the value against some
plans of the others, so that bidding the value is the only weakly dominant bid. -/
theorem claim_15_last_dominant_strict {i : ι} {r : List (ι × ℝ)} {x : ℝ} (hi : i ∈ active r)
    (h2 : 2 ≤ (active r).card) {a : List ℝ → ℝ} (ha : a (announced r) ≠ x) :
    ∃ s : ι → List ℝ → ℝ, expect (secondRule ι) (Function.update s i a) (profit i x) 1 r <
      expect (secondRule ι) (Function.update s i fun _ => x) (profit i x) 1 r := by
  set c := (a (announced r) + x) / 2 with hc
  have hne : ((active r).erase i).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hi]; omega
  obtain ⟨j, hj⟩ := hne
  have hr : rivalBid (fun (_ : ι) (_ : List ℝ) => c) r i = c :=
    secondRule_eq hj fun _ _ => le_rfl
  refine ⟨fun _ _ => c, ?_⟩
  obtain ⟨a1, a2, -⟩ := last_second_price (s := Function.update (fun _ _ => c) i a) x hi h2
  obtain ⟨t1, t2, -⟩ := last_second_price
    (s := Function.update (fun _ _ => c) i fun _ => x) x hi h2
  rw [rivalBid_update, hr, Function.update_self] at a1 a2 t1 t2
  rcases lt_or_gt_of_ne ha with h | h
  · rw [a2 (by linarith), t1 (by linarith)]; linarith
  · rw [a1 (by linarith), t2 (by linarith)]; linarith

/-! ### Earlier auctions -/

/-- The plans of bidders `1` and `2`: bidder `1` bids `c` in the first auction, and bidder `2` bids
`d` in the second one; their other bids are lower. -/
noncomputable def rivalPlans (c d : ℝ) (a : List ℝ → ℝ) : Fin 3 → List ℝ → ℝ :=
  ![a, fun h => if h = [] then c else d - 1, fun h => if h = [] then c - 1 else d]

/-- The payoff of bidder `0` with two auctions against `rivalPlans c d`. -/
theorem rivalPlans_payoff (c d x : ℝ) (a : List ℝ → ℝ) : ∃ p : ℝ,
    expect (secondRule (Fin 3)) (rivalPlans c d a) (profit 0 x) 2 [] =
      winWeight (a []) c * (x - c) + (1 - winWeight (a []) c) *
        (winWeight (a [p]) d * (x - d)) := by
  have hact : active ([] : List (Fin 3 × ℝ)) = Finset.univ := active_nil
  set p := secondRule (Fin 3) (active []) (fun l => rivalPlans c d a l (announced [])) 1 with hp
  refine ⟨p, ?_⟩
  have h1 := second_price_step (s := rivalPlans c d a) (i := 0) (j := 1) (m := 1) (r := [])
    (x := x) (by simp) (by simp) (by simp) fun l hl hlj => by
      have : l = 2 := by
        have := Finset.ne_of_mem_erase hl
        omega
      subst this
      simp [rivalPlans]
  have hact1 : active ([] ++ [((1 : Fin 3), p)]) = {0, 2} := by
    rw [active_append, active_nil]; decide
  have h2 := second_price_step (s := rivalPlans c d a) (i := 0) (j := 2) (m := 0)
    (r := [] ++ [((1 : Fin 3), p)]) (x := x) (by rw [hact1]; simp) (by rw [hact1]; simp)
    (by rw [hact1]; decide) fun l hl hlj => by
      rw [hact1] at hl
      have h3 := Finset.ne_of_mem_erase hl
      have h4 := Finset.mem_of_mem_erase hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at h4
      tauto
  have hact2 : (0 : Fin 3) ∈ active ([] ++ [((1 : Fin 3), p)] ++ [((2 : Fin 3),
      secondRule (Fin 3) (active ([] ++ [((1 : Fin 3), p)]))
        (fun l => rivalPlans c d a l (announced ([] ++ [((1 : Fin 3), p)]))) 2)]) := by
    rw [active_append, hact1]; decide
  rw [expect_zero, profit_of_mem_active hact2, mul_zero, add_zero] at h2
  rw [h1, ← hp, h2]
  simp [rivalPlans, announced]

/-- **p. 224** (Krishna). "While it is a dominant strategy to bid one's value in the last period,
this is not the case in earlier periods." With two sequential second-price auctions and three
bidders, a bidder with a positive value has no dominant plan at all: for every plan `a` there are
plans of the others against which another plan is better. -/
theorem claim_15_none_dominant {x : ℝ} (hx : 0 < x) (a : List ℝ → ℝ) :
    ∃ (s : Fin 3 → List ℝ → ℝ) (a' : List ℝ → ℝ),
      expect (secondRule (Fin 3)) (Function.update s 0 a) (profit 0 x) 2 [] <
        expect (secondRule (Fin 3)) (Function.update s 0 a') (profit 0 x) 2 [] := by
  have hup : ∀ c d b, Function.update (rivalPlans c d 0) 0 b = rivalPlans c d b := by
    intro c d b
    funext l
    fin_cases l <;> simp [rivalPlans]
  by_cases ha : 0 < a []
  · -- the option value of losing: the second object will be sold at the price `0`
    refine ⟨rivalPlans (a [] / 2) 0 0, fun h => if h = [] then 0 else 1, ?_⟩
    rw [hup, hup]
    obtain ⟨p, hp⟩ := rivalPlans_payoff (a [] / 2) 0 x a
    obtain ⟨p', hp'⟩ := rivalPlans_payoff (a [] / 2) 0 x fun h => if h = [] then 0 else 1
    rw [hp, hp']
    have h1 : winWeight (a []) (a [] / 2) = 1 := ite_eq_left (by linarith)
    have h2 : winWeight 0 (a [] / 2) = 0 := by
      unfold winWeight
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
    have h3 : winWeight 1 0 = 1 := ite_eq_left one_pos
    simp only [h1, ↓reduceIte, h2, h3, List.cons_ne_nil]
    linarith
  · -- the second object will be too expensive
    refine ⟨rivalPlans (x / 2) (x + 1) 0, fun _ => x, ?_⟩
    rw [hup, hup]
    obtain ⟨p, hp⟩ := rivalPlans_payoff (x / 2) (x + 1) x a
    obtain ⟨p', hp'⟩ := rivalPlans_payoff (x / 2) (x + 1) x fun _ => x
    rw [hp, hp']
    have h1 : winWeight (a []) (x / 2) = 0 := by
      unfold winWeight
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
    have h2 : winWeight x (x / 2) = 1 := ite_eq_left (by linarith)
    have h3 := (winWeight_mem (a [p]) (x + 1)).1
    simp only [h1, h2]
    linarith

/-- **p. 224** (Krishna). "The strategies in a sequential second-price auction are optimal only if
other bidders also adopt them": the equilibrium strategy of Proposition 15.3 is not optimal against
some plans of the others. -/
theorem claim_15_equilibrium_not_dominant (D : ValueDist) {x : ℝ} (hx : 0 < x) :
    ∃ (s : Fin 3 → List ℝ → ℝ) (a' : List ℝ → ℝ),
      expect (secondRule (Fin 3)) (Function.update s 0 (secondStrategy D 3 2 x)) (profit 0 x) 2 [] <
        expect (secondRule (Fin 3)) (Function.update s 0 a') (profit 0 x) 2 [] :=
  claim_15_none_dominant hx _

end Krishna.SequentialSales
