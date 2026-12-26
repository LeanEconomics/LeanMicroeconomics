/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentMechanisms.GeneralizedVCG
import KrishnaMultipleInterdependent.UnitDemand

/-!
# Example 18.1: three bidders in the Ausubel auction

Krishna, *Auction Theory*, §18.1.2, pp. 258-259. Two units are sold to three bidders, each of whom
wants one unit, worth `v^1 = x^1 + α x^2`, `v^2 = x^2`, `v^3 = x^3`, with signals in `[0, 1]` and
`0 < α < 1`.

* `example_18_1_singleCrossing`: the values of the wanted units satisfy the single crossing
  condition, and for `α < 1/2` even the average crossing condition of Chapter 9.
* `example_18_1`: bidders 2 and 3 have private values and drop out at these values. Then bidder 1
  has no strategy, not even one that depends on the history of the auction, with which the auction
  is always efficient; the signal `x^1 = 0` alone rules it out. The reason is the one given on
  p. 259: at low prices bidder 1 cannot distinguish `x^2 = x^3 = α/4` from `x^2 = 1`, `x^3 = α/2`.
* `example_18_1_dropout`: the book's version, in which bidder 1 follows a function `β` of the own
  signal; it need be neither increasing nor continuous.
-/

namespace Krishna.MultipleInterdependent

open Krishna.Foundations Krishna.EnglishEfficiency Krishna.MultiunitPrivate

/-- The values of the first unit in Example 18.1, as valuations in the sense of Chapter 9:
`v^1 = x^1 + α x^2`, `v^2 = x^2`, `v^3 = x^3`. -/
def unitDemandValues (α : ℝ) (hα : 0 < α) : Valuations (Fin 3) :=
  Valuations.linear (fun i j => if i = j then 1 else if i = 0 ∧ j = 1 then α else 0) (fun _ => 1)
    (fun _ => one_pos) (fun i j => by split_ifs <;> linarith) fun i => by simp

/-- The values of Example 18.1. -/
theorem unitDemandValues_v (α : ℝ) (hα : 0 < α) (x : Fin 3 → ℝ) :
    (unitDemandValues α hα).v 0 x = x 0 + α * x 1 ∧ (unitDemandValues α hα).v 1 x = x 1 ∧
      (unitDemandValues α hα).v 2 x = x 2 := by
  simp [unitDemandValues, Valuations.linear, Fin.sum_univ_three]

/-- **p. 258** (Krishna): "Clearly, the single crossing condition is satisfied" by the values of the
units that the bidders want. If `α < 1/2`, also the average crossing condition holds, so even the
hypothesis of Proposition 9.2 does not help with two units. -/
theorem example_18_1_singleCrossing {α : ℝ} (hα : 0 < α) :
    (α < 1 → (unitDemandValues α hα).SingleCrossing) ∧
      (α < 1 / 2 → (unitDemandValues α hα).AverageCrossing) := by
  constructor
  · intro h1
    refine InterdependentMechanisms.linear_singleCrossing fun i j hij => ?_
    simp only [hij, ↓reduceIte]
    split_ifs <;> linarith
  · intro h2
    refine linear_averageCrossing fun A i hi j hj hij => ?_
    have hsum : 1 ≤ ∑ k ∈ A, (if k = j then (1 : ℝ) else if k = 0 ∧ j = 1 then α else 0) := by
      refine le_trans (by simp) (Finset.single_le_sum (fun k _ => ?_) hj)
      split_ifs <;> linarith
    simp only [hij, ↓reduceIte]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      have hsum' : 1 + α ≤
          ∑ k ∈ A, (if k = 1 then (1 : ℝ) else if k = 0 ∧ (1 : Fin 3) = 1 then α else 0) := by
        have hsub : ({0, 1} : Finset (Fin 3)) ⊆ A := by
          intro k hk
          rcases Finset.mem_insert.1 hk with rfl | hk
          · exact hi
          · rwa [Finset.mem_singleton.1 hk]
        refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => ?_)
        · rw [Finset.sum_pair (by decide)]
          simp [add_comm]
        · split_ifs <;> linarith
      have hcard : (A.card : ℝ) ≤ 3 := by
        exact_mod_cast (Finset.card_le_univ A).trans_eq (Fintype.card_fin 3)
      nlinarith
    · linarith

/-- The marginal values of the three bidders in Example 18.1: the first unit has the value `v^i(x)`,
the second one is worth nothing. -/
def demandValues (α : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) (k : Fin 2) : ℝ :=
  if (k : ℕ) = 0 then (![x 0 + α * x 1, x 1, x 2] : Fin 3 → ℝ) i else 0

/-- The strategies when bidders 2 and 3 drop out at their values and bidder 1 follows `σ`. -/
def example181Strategies (σ : ClockStrategy (Fin 3) 2) (y z : ℝ) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Fin 3 → ClockStrategy (Fin 3) 2 :=
  ![σ, constStrategy (unitDemand 2 y hy), constStrategy (unitDemand 2 z hz)]

/-- Total welfare with unit demand. -/
theorem allocWelfare_demandValues (α : ℝ) (x : Fin 3 → ℝ) (q : Fin 3 → ℕ) :
    allocWelfare (demandValues α x) q = (if 0 < q 0 then x 0 + α * x 1 else 0) +
      (if 0 < q 1 then x 1 else 0) + if 0 < q 2 then x 2 else 0 := by
  simp [allocWelfare, totalValue, demandValues, Fin.sum_univ_three]

/-- Below the price at which the drop-out plans of bidders 2 and 3 differ, two auctions with the
same strategy of bidder 1 have the same history. -/
theorem example181_path {σ : ClockStrategy (Fin 3) 2} {y z y' z' m : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hy' : 0 ≤ y') (hz' : 0 ≤ z') (h1 : m ≤ y) (h2 : m ≤ z) (h1' : m ≤ y') (h2' : m ≤ z') {T : ℕ}
    (hT : (ascendingPath (example181Strategies σ y z hy hz) T).price < m) :
    ∀ t ≤ T, ascendingPath (example181Strategies σ y' z' hy' hz') t =
      ascendingPath (example181Strategies σ y z hy hz) t := by
  intro t
  induction t with
  | zero => exact fun _ => rfl
  | succ t ih =>
    intro ht
    have ih := ih (by omega)
    simp only [ascendingPath] at ih hT ⊢
    rw [clockPath_succ, clockPath_succ, ih]
    refine clockStep_congr (m := m) (fun c _ => ?_) ?_
    · obtain ⟨j, k⟩ := c
      have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      have hk : k = 0 ∨ k = 1 := by omega
      rcases hj with rfl | rfl | rfl
      · exact Or.inl rfl
      · rcases hk with rfl | rfl
        · exact Or.inr ⟨h1.trans (le_max_right _ _), h1'.trans (le_max_right _ _)⟩
        · exact Or.inl rfl
      · rcases hk with rfl | rfl
        · exact Or.inr ⟨h2.trans (le_max_right _ _), h2'.trans (le_max_right _ _)⟩
        · exact Or.inl rfl
    · refine lt_of_le_of_lt ?_ hT
      exact clockPath_price_mono _ _ ht

/-- If bidders 2 and 3 drop out at the same price `m > 0` and bidder 1 never wins, then the auction
ends at a price below `m`: bidder 1 drops out strictly before the others. -/
theorem example181_end {σ : ClockStrategy (Fin 3) 2} {m : ℝ} (hm : 0 < m)
    (h : ∀ S ∈ ascendingSales (example181Strategies σ m m hm.le hm.le), units S 0 = 0) :
    endPrice (example181Strategies σ m m hm.le hm.le) < m := by
  set τ := example181Strategies σ m m hm.le hm.le with hτ
  by_contra hge
  rw [not_lt] at hge
  set T := ascendingEnd τ with hT
  have hT0 : 0 < T := zero_lt_ascendingEnd two_pos τ
  have hnot : ∀ S ∈ ascendingSales τ, ∀ k, ((0 : Fin 3), k) ∉ S := by
    intro S hS k hk
    have := h S hS
    rw [units, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
    exact this hk rfl
  have hplan : ∀ s, ∀ c ∈ {c : Fin 3 × Fin 2 | c.1 ≠ 0},
      ascendingPlan τ s c = if (c.2 : ℕ) = 0 then m else 0 := by
    rintro s ⟨j, k⟩ hj
    have hj : j = 1 ∨ j = 2 := by
      have : j ≠ 0 := hj
      omega
    rcases hj with rfl | rfl <;> rfl
  have hc := fun t => clockPath_const (plan := ascendingPlan τ) (s₀ := clockStart (Fin 3) 2 0)
    hplan (fun c _ => ite_nonneg hm.le le_rfl)
    (fun c _ => by rw [openClaims_start]; exact Finset.mem_univ c) t
  -- the claims for a second unit of bidders 2 and 3 are closed by the first event
  have hfirst : ∀ j : Fin 3, j ≠ 0 → (j, (1 : Fin 2)) ∉ openClaims (ascendingPath τ 1) := by
    intro j hj hmem
    have h1 := (mem_openClaims_step (ascendingPlan τ)).1 hmem
    have h2 : closingPlan (ascendingPlan τ) (clockStart (Fin 3) 2 0) (j, 1) = 0 := by
      rw [closingPlan, hplan _ _ hj]
      simp [clockStart]
    have h3 := nextPrice_le (ascendingPlan τ) h1.1
    have h4 := price_le_nextPrice (ascendingPlan τ) (clockStart (Fin 3) 2 0)
    refine h1.2 ?_
    change closingPlan (ascendingPlan τ) (clockStart (Fin 3) 2 0) (j, 1) = _
    change nextPrice (ascendingPlan τ) (clockStart (Fin 3) 2 0) ≤
      closingPlan (ascendingPlan τ) (clockStart (Fin 3) 2 0) (j, 1) at h3
    rw [h2] at h3 ⊢
    exact le_antisymm h4 h3
  have hT1 : 1 ≤ T - 1 := by
    by_contra hlt
    have hT1 : T = 1 := by omega
    have h1 : (ascendingPath τ 1).price ≤ 0 := by
      have h2 := nextPrice_le (ascendingPlan τ) (s := clockStart (Fin 3) 2 0) (c := (1, 1))
        (by rw [openClaims_start]; exact Finset.mem_univ _)
      rw [closingPlan, hplan _ _ (by decide)] at h2
      refine h2.trans ?_
      simp [clockStart]
    have h2 : m ≤ (ascendingPath τ T).price := hge
    rw [hT1] at h2
    linarith
  have hprev : ∀ j : Fin 3, j ≠ 0 → (j, (1 : Fin 2)) ∉ openClaims (ascendingPath τ (T - 1)) :=
    fun j hj hmem => hfirst j hj
      (openClaims_path_anti (ascendingPlan τ) (clockStart (Fin 3) 2 0) hT1 hmem)
  have hcard : 2 < (openClaims (ascendingPath τ (T - 1))).card :=
    lt_card_of_lt_stopRound (ascendingPlan τ) (clockStart (Fin 3) 2 0) (Nat.sub_lt hT0 Nat.one_pos)
  -- bidder 1 still has an open claim before the last event
  obtain ⟨k, hk⟩ : ∃ k, ((0 : Fin 3), k) ∈ openClaims (ascendingPath τ (T - 1)) := by
    by_contra hn
    push Not at hn
    have hsub : openClaims (ascendingPath τ (T - 1)) ⊆ {(1, 0), (2, 0)} := by
      rintro ⟨j, k⟩ hjk
      have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      have hk : k = 0 ∨ k = 1 := by omega
      rcases hj with rfl | rfl | rfl
      · exact absurd hjk (hn k)
      · rcases hk with rfl | rfl
        · simp
        · exact absurd hjk (hprev 1 (by decide))
      · rcases hk with rfl | rfl
        · simp
        · exact absurd hjk (hprev 2 (by decide))
    have := (Finset.card_le_card hsub).trans (Finset.card_le_two)
    omega
  have hend : T - 1 + 1 = T := by omega
  -- all claims are closed by the last event
  have hempty : ∀ j : Fin 3, j ≠ 0 → (j, (0 : Fin 2)) ∉ openClaims (ascendingPath τ T) := by
    intro j hj hmem
    rw [← hend] at hmem
    have h1 := (mem_openClaims_step (ascendingPlan τ)).1 hmem
    have h2 := (hc (T - 1)).1 (j, 0) hj h1.1
    have h3 := nextPrice_le (ascendingPlan τ) h1.1
    have h4 : closingPlan (ascendingPlan τ) (ascendingPath τ (T - 1)) (j, 0) = m := by
      rw [closingPlan, hplan _ _ hj]
      exact max_eq_right h2
    have h5 : m ≤ nextPrice (ascendingPlan τ) (ascendingPath τ (T - 1)) := by
      have : (ascendingPath τ (T - 1 + 1)).price = endPrice τ := by rw [hend]; rfl
      exact hge.trans_eq this.symm
    exact h1.2 (h4.trans (le_antisymm h5 (h3.trans_eq h4)))
  obtain ⟨S₀, hS₀⟩ := ascendingSales_nonempty two_pos τ
  have hlast : openClaims (ascendingPath τ T) = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.2 ?_
    rintro ⟨j, k⟩ hjk
    have hk : k = 0 ∨ k = 1 := by omega
    by_cases hj : j = 0
    · subst hj
      exact hnot S₀ hS₀ k ((mem_ascendingSales.1 hS₀).2.1 hjk)
    · rcases hk with rfl | rfl
      · exact hempty j hj hjk
      · exact hprev j hj (openClaims_path_anti (ascendingPlan τ) (clockStart (Fin 3) 2 0)
          (Nat.sub_le T 1) hjk)
  obtain ⟨S, hS1, hS2, hS3⟩ := Finset.exists_subsuperset_card_eq (n := 2)
    (Finset.singleton_subset_iff.2 hk) (by simp) hcard.le
  refine hnot S (mem_ascendingSales.2 ⟨hS3, ?_, hS2⟩) k (hS1 (Finset.mem_singleton_self _))
  rw [← hT, hlast]
  exact Finset.empty_subset S

/-- **Example 18.1** (Krishna, pp. 258-259), for all strategies of bidder 1. Two units are sold in
an Ausubel auction to three bidders with unit demand and the values `x^1 + α x^2`, `x^2` and `x^3`.
Bidders 2 and 3, who have private values, drop out at their values. Then whatever strategy bidder 1
follows with the signal `x^1 = 0`, even one that depends on the history, there are signals `x^2` and
`x^3` in `[0, 1]` such that the auction may end with an inefficient allocation. So the auction has
no efficient equilibrium in which bidders 2 and 3 do what is optimal for them. -/
theorem example_18_1 {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (σ : ClockStrategy (Fin 3) 2) :
    ∃ y z : ℝ, ∃ hy : y ∈ Set.Icc (0 : ℝ) 1, ∃ hz : z ∈ Set.Icc (0 : ℝ) 1,
      ∃ S ∈ ascendingSales (example181Strategies σ y z hy.1 hz.1),
        ¬ IsEfficientAlloc (demandValues α ![0, y, z]) (units S) := by
  by_contra hcon
  push Not at hcon
  have hm : 0 < α / 4 := by positivity
  have hmI : α / 4 ∈ Set.Icc (0 : ℝ) 1 := ⟨hm.le, by linarith⟩
  have hzI : α / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  have h1I : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- with `x² = x³ = α/4` bidder 1 must not win
  have hB : ∀ S ∈ ascendingSales (example181Strategies σ (α / 4) (α / 4) hm.le hm.le),
      units S 0 = 0 := by
    intro S hS
    have heff := hcon _ _ hmI hmI S hS
    have h1 := heff.opt ![0, 1, 1] (by simp [Fin.sum_univ_three])
    have h2 := heff.sum_eq
    rw [Fin.sum_univ_three] at h2
    rw [allocWelfare_demandValues, allocWelfare_demandValues] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, lt_self_iff_false,
      zero_lt_one, ↓reduceIte, zero_add] at h1
    by_contra hne
    have h0 : 0 < units S 0 := Nat.pos_of_ne_zero hne
    have h3 : units S 1 = 0 ∨ units S 2 = 0 := by omega
    have h4 : α * (α / 4) < α / 4 := by nlinarith
    rcases h3 with h3 | h3 <;> simp only [h0, h3, ↓reduceIte, lt_self_iff_false] at h1 <;>
      split_ifs at h1 <;> linarith
  -- with `x² = 1`, `x³ = α/2` bidder 1 must win
  have hA : ∀ S ∈ ascendingSales (example181Strategies σ 1 (α / 2) h1I.1 hzI.1),
      units S 0 ≠ 0 := by
    intro S hS hzero
    have heff := hcon _ _ h1I hzI S hS
    have h1 := heff.opt ![1, 1, 0] (by simp [Fin.sum_univ_three])
    rw [allocWelfare_demandValues, allocWelfare_demandValues] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, lt_self_iff_false,
      zero_lt_one, ↓reduceIte, zero_add, hzero] at h1
    split_ifs at h1 <;> linarith
  -- but the two auctions have the same history
  have hend := example181_end hm hB
  set τ := example181Strategies σ (α / 4) (α / 4) hm.le hm.le with hτ
  set τ' := example181Strategies σ 1 (α / 2) h1I.1 hzI.1 with hτ'
  have hpath := example181_path hm.le hm.le h1I.1 hzI.1 le_rfl le_rfl hmI.2
    (by linarith : α / 4 ≤ α / 2) hend
  have hT0 : 0 < ascendingEnd τ := zero_lt_ascendingEnd two_pos τ
  have hT : ascendingEnd τ - 1 + 1 = ascendingEnd τ := by omega
  have hsame : ascendingEnd τ' = ascendingEnd τ := by
    rw [← hT]
    refine stopRound_eq _ _ ?_ ?_
    · have h1 := lt_card_of_lt_stopRound (ascendingPlan τ) (clockStart (Fin 3) 2 0)
        (Nat.sub_lt hT0 Nat.one_pos)
      have h2 := hpath (ascendingEnd τ - 1) (Nat.sub_le _ _)
      unfold ascendingPath at h2
      rw [h2]
      exact h1
    · have h1 := stopRound_spec (ascendingPlan τ) (clockStart (Fin 3) 2 0) 2
      have h2 := hpath (ascendingEnd τ) le_rfl
      unfold ascendingPath at h2
      rw [hT, h2]
      exact h1
  obtain ⟨S, hS⟩ := ascendingSales_nonempty two_pos τ
  refine hA S ?_ (hB S hS)
  rw [mem_ascendingSales] at hS ⊢
  rw [hsame, hpath _ le_rfl, hpath _ (Nat.sub_le _ _)]
  exact hS

/-- **Example 18.1** (Krishna, p. 259) as in the book: each bidder decides only when to drop out,
bidders 2 and 3 do so at their values, and bidder 1 at the price `β(x^1)`. For every function `β`,
whether increasing and continuous or not, the allocation is inefficient at some signals. -/
theorem example_18_1_dropout {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (β : ℝ → ℝ) (hβ : ∀ t, 0 ≤ β t) :
    ∃ x : Fin 3 → ℝ, ∃ hx : x ∈ Set.Icc (0 : Fin 3 → ℝ) 1,
      ∃ S ∈ ascendingSales (example181Strategies (constStrategy (unitDemand 2 (β (x 0)) (hβ _)))
        (x 1) (x 2) (hx.1 1) (hx.1 2)),
          ¬ IsEfficientAlloc (demandValues α x) (units S) := by
  obtain ⟨y, z, hy, hz, S, hS, h⟩ :=
    example_18_1 hα hα1 (constStrategy (unitDemand 2 (β 0) (hβ 0)))
  refine ⟨![0, y, z], ⟨fun j => ?_, fun j => ?_⟩, S, hS, h⟩
  · fin_cases j
    exacts [le_rfl, hy.1, hz.1]
  · fin_cases j
    exacts [zero_le_one, hy.2, hz.2]

end Krishna.MultipleInterdependent
