/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.AusubelEquilibrium

/-!
# English auctions of two units between two bidders

Preparations for `EnglishNonequivalence` (Krishna, *Auction Theory*, pp. 180 and 186-187): what can
be said about an ascending auction of two units between two bidders with arbitrary strategies, if
the first event is that bidder `j` gives up exactly one unit at the price `0` (`oneClosed j`).

`SameOutcome`: an English auction has the outcome of a uniform-price auction.
-/

namespace Krishna.MultiunitPrivate

/-- The English auction with the strategies `σ` has an outcome of the uniform-price auction with the
bids `b`: the price is the same, and however ties are broken in the English auction, everybody gets
the same number of units as in the uniform-price auction with some set of winning bids. -/
def SameOutcome {ι : Type*} {K : ℕ} [Fintype ι] [DecidableEq ι] (σ : ι → ClockStrategy ι K)
    (b : ι → Fin K → ℝ) : Prop :=
  endPrice σ = clearingPrice b ∧
    ∀ S ∈ ascendingSales σ, ∃ T, IsWinning b T ∧ ∀ i, units S i = units T i

/-- The state in which bidder `j` has given up one unit at the price `0`, and nothing else has
happened. -/
noncomputable def oneClosed (j : Fin 2) : UnitClock (Fin 2) 2 :=
  ⟨fun c => if c = (j, 1) then some 0 else none, 0⟩

theorem mem_openClaims_oneClosed (j : Fin 2) (c : Fin 2 × Fin 2) :
    c ∈ openClaims (oneClosed j) ↔ c ≠ (j, 1) := by
  rw [mem_openClaims]
  simp only [oneClosed]
  split_ifs with h <;> simp [h]

theorem openClaims_oneClosed (j : Fin 2) :
    openClaims (oneClosed j) = {(j + 1, 0), (j + 1, 1), (j, 0)} := by
  ext c
  rw [mem_openClaims_oneClosed]
  revert c j
  decide

theorem card_openClaims_oneClosed (j : Fin 2) : (openClaims (oneClosed j)).card = 3 := by
  rw [openClaims_oneClosed]
  revert j
  decide

/-- The claims that can be the last ones after `oneClosed j`. -/
theorem oneClosed_pairs (j : Fin 2) :
    (j + 1, (0 : Fin 2)) ≠ (j + 1, 1) ∧ (j + 1, (0 : Fin 2)) ≠ (j, 0) ∧
      units ({(j + 1, 0), (j + 1, 1)} : Finset (Fin 2 × Fin 2)) (j + 1) = 2 ∧
        units ({(j + 1, 0), (j, 0)} : Finset (Fin 2 × Fin 2)) (j + 1) = 1 := by
  revert j
  decide

theorem oneClosed_ne_start (j : Fin 2) : clockStart (Fin 2) 2 0 ≠ oneClosed j := fun h => by
  have h1 := congrFun (congrArg UnitClock.exit h) (j, 1)
  simp [clockStart, oneClosed] at h1

variable {ρ : Fin 2 → ClockStrategy (Fin 2) 2}

theorem ascendingPath_zero : ascendingPath ρ 0 = clockStart (Fin 2) 2 0 := rfl

/-- The first event takes place at the price `0` if a second claim is closed at the start. -/
theorem first_price_zero {j : Fin 2} (h : (ρ j (clockStart (Fin 2) 2 0)).1 1 = 0) :
    (ascendingPath ρ 1).price = 0 ∧ (j, 1) ∉ openClaims (ascendingPath ρ 1) := by
  have h1 : closingPlan (ascendingPlan ρ) (clockStart (Fin 2) 2 0) (j, 1) = 0 := by
    rw [closingPlan, ascendingPlan]
    simp only [h]
    exact max_self 0
  have h2 : nextPrice (ascendingPlan ρ) (clockStart (Fin 2) 2 0) = 0 :=
    nextPrice_eq _ (by rw [openClaims_start]; exact Finset.mem_univ _) h1
      fun d _ => le_max_left _ _
  refine ⟨h2, fun h3 => ?_⟩
  exact ((mem_openClaims_step _).1 h3).2 (h1.trans h2.symm)

/-- If the auction ends at the price `0`, somebody gives up a unit at the start. -/
theorem exists_closed_at_start (h : endPrice ρ = 0) :
    ∃ j, (ρ j (clockStart (Fin 2) 2 0)).1 1 = 0 := by
  have h0 := zero_lt_ascendingEnd (K := 2) (by norm_num) ρ
  have h1 : nextPrice (ascendingPlan ρ) (clockStart (Fin 2) 2 0) ≤ 0 :=
    (clockPath_price_mono (ascendingPlan ρ) (clockStart (Fin 2) 2 0) h0).trans_eq h
  obtain ⟨c, -, hc⟩ := exists_nextPrice (ascendingPlan ρ) (s := clockStart (Fin 2) 2 0)
    (by rw [openClaims_start]; exact Finset.univ_nonempty)
  refine ⟨c.1, le_antisymm ?_ ((ρ c.1 _).2.2 1)⟩
  have h2 : (ρ c.1 (clockStart (Fin 2) 2 0)).1 c.2 ≤ 0 :=
    (le_max_right _ _).trans (hc.symm.le.trans h1)
  exact ((ρ c.1 _).2.1 (Fin.le_last c.2)).trans h2

/-- If the auction ends at a positive price and bidder `j` gives up a unit at the start, he does not
win two units. -/
theorem units_le_one_of_closed {j : Fin 2} (h : (ρ j (clockStart (Fin 2) 2 0)).1 1 = 0)
    (hp : 0 < endPrice ρ) {S : Finset (Fin 2 × Fin 2)} (hS : S ∈ ascendingSales ρ) :
    1 < ascendingEnd ρ ∧ units S j ≤ 1 := by
  obtain ⟨h1, h2⟩ := first_price_zero h
  have h0 := zero_lt_ascendingEnd (K := 2) (by norm_num) ρ
  have h3 : 1 < ascendingEnd ρ := by
    refine lt_of_le_of_ne h0 fun h4 => hp.ne' ?_
    rw [endPrice, ← h4]
    exact h1
  refine ⟨h3, ?_⟩
  have h4 : (j, 1) ∉ S := fun h5 => h2 (openClaims_path_anti (ascendingPlan ρ)
    (clockStart (Fin 2) 2 0) (show 1 ≤ ascendingEnd ρ - 1 by omega)
      ((mem_ascendingSales.1 hS).2.2 h5))
  have h5 : S.filter (fun c => c.1 = j) ⊆ {(j, 0)} := fun c hc => by
    obtain ⟨hc1, hc2⟩ := Finset.mem_filter.1 hc
    rw [Finset.mem_singleton]
    refine Prod.ext hc2 ?_
    rcases Fin.exists_fin_two.1 ⟨c.2, rfl⟩ with h6 | h6
    · exact h6
    · exact absurd hc1 ((Prod.ext hc2 h6 : c = (j, 1)) ▸ h4)
  exact (Finset.card_le_card h5).trans_eq (Finset.card_singleton _)

/-- If the auction ends at a positive price and bidder `j` gives up a unit at the start, the state
after the first event is `oneClosed j`, and the auction ends with the second event. -/
theorem path_one_of_closed {j : Fin 2} (h : (ρ j (clockStart (Fin 2) 2 0)).1 1 = 0)
    (hp : 0 < endPrice ρ) : ascendingPath ρ 1 = oneClosed j := by
  obtain ⟨h1, h2⟩ := first_price_zero h
  obtain ⟨S, hS⟩ := ascendingSales_nonempty (K := 2) (by norm_num) ρ
  have h3 := (units_le_one_of_closed h hp hS).1
  have h4 : 2 < (openClaims (ascendingPath ρ 1)).card := lt_card_of_lt_stopRound _ _ h3
  have h5 : openClaims (ascendingPath ρ 1) = Finset.univ.erase (j, 1) := by
    refine Finset.eq_of_subset_of_card_le (fun c hc => Finset.mem_erase.2
      ⟨fun h6 => h2 (h6 ▸ hc), Finset.mem_univ _⟩) ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    exact h4
  have h6 : (ascendingPath ρ 1).exit = (oneClosed j).exit := by
    funext c
    by_cases hc : c = (j, 1)
    · have h7 := exit_step_of_closed (ascendingPlan ρ) (s := clockStart (Fin 2) 2 0) (c := c)
        (by rw [openClaims_start]; exact Finset.mem_univ _) (hc ▸ h2)
      refine h7.trans ?_
      simp only [oneClosed, hc, ↓reduceIte]
      exact congrArg some h1
    · have h7 : c ∈ openClaims (ascendingPath ρ 1) := by
        rw [h5]; exact Finset.mem_erase.2 ⟨hc, Finset.mem_univ _⟩
      rw [mem_openClaims.1 h7]
      simp only [oneClosed, hc, ↓reduceIte]
  calc ascendingPath ρ 1 = ⟨(ascendingPath ρ 1).exit, (ascendingPath ρ 1).price⟩ := rfl
    _ = oneClosed j := by rw [h6, h1]; rfl

/-- The end of the auction after `oneClosed j`. -/
theorem end_of_oneClosed {j : Fin 2} (h : ascendingPath ρ 1 = oneClosed j) :
    ascendingEnd ρ = 2 ∧ endPrice ρ = nextPrice (ascendingPlan ρ) (oneClosed j) ∧
      ∀ S ∈ ascendingSales ρ, S.card = 2 ∧
        openClaims (clockStep (ascendingPlan ρ) (oneClosed j)) ⊆ S ∧
          S ⊆ openClaims (oneClosed j) := by
  have h3 : (openClaims (oneClosed j)).card = 3 :=
    card_openClaims_oneClosed j
  have hs : ascendingPath ρ 2 = clockStep (ascendingPlan ρ) (oneClosed j) := by rw [← h]; rfl
  have h4 := card_openClaims_step_lt (ascendingPlan ρ) (s := oneClosed j)
    (Finset.card_pos.1 (by omega))
  have h5 : ascendingEnd ρ = 2 := by
    refine stopRound_eq (t := 1) _ _ ?_ ?_
    · change 2 < (openClaims (ascendingPath ρ 1)).card
      rw [h]; omega
    · change (openClaims (ascendingPath ρ 2)).card ≤ 2
      rw [hs]; omega
  refine ⟨h5, by rw [endPrice, h5, hs]; rfl, fun S hS => ?_⟩
  obtain ⟨h6, h7, h8⟩ := mem_ascendingSales.1 hS
  rw [h5] at h7 h8
  exact ⟨h6, hs ▸ h7, h ▸ h8⟩

/-- The price at which bidder `j` gives up his other unit is not below the final price, and it is
equal to it if he does not get any unit. -/
theorem plan_of_oneClosed {j : Fin 2} (h : ascendingPath ρ 1 = oneClosed j) :
    endPrice ρ ≤ (ρ j (oneClosed j)).1 0 ∧
      ((∃ S ∈ ascendingSales ρ, units S j = 0) → (ρ j (oneClosed j)).1 0 = endPrice ρ) := by
  obtain ⟨-, h2, h3⟩ := end_of_oneClosed h
  have h4 : (j, 0) ∈ openClaims (oneClosed j) := by
    rw [mem_openClaims_oneClosed]
    simp
  have h5 : closingPlan (ascendingPlan ρ) (oneClosed j) (j, 0) = (ρ j (oneClosed j)).1 0 :=
    max_eq_right ((ρ j (oneClosed j)).2.2 0)
  refine ⟨h2.trans_le ((nextPrice_le _ h4).trans_eq h5), fun ⟨S, hS, hu⟩ => ?_⟩
  by_contra hne
  have h6 : (j, 0) ∈ S := (h3 S hS).2.1 ((mem_openClaims_step _).2
    ⟨h4, fun h7 => hne (h5.symm.trans (h7.trans h2.symm))⟩)
  exact absurd hu (Finset.card_pos.2 (show (S.filter fun c => c.1 = j).Nonempty from
    ⟨(j, 0), Finset.mem_filter.2 ⟨h6, rfl⟩⟩)).ne'

/-- After `oneClosed j` the other bidder plans to give up one unit at the price `1` and to keep the
other one. If bidder `j` gives up before that, his opponent gets both units at that price. Otherwise
each bidder gets a unit at the price `1`. -/
theorem outcome_of_oneClosed {j : Fin 2} (h : ascendingPath ρ 1 = oneClosed j)
    (h0 : (ρ (j + 1) (oneClosed j)).1 0 = 1000) (h1 : (ρ (j + 1) (oneClosed j)).1 1 = 1) :
    ((ρ j (oneClosed j)).1 0 < 1 → endPrice ρ = (ρ j (oneClosed j)).1 0 ∧
      ∀ S ∈ ascendingSales ρ, units S (j + 1) = 2) ∧
    (1 < (ρ j (oneClosed j)).1 0 → endPrice ρ = 1 ∧
      ∀ S ∈ ascendingSales ρ, units S (j + 1) = 1) := by
  obtain ⟨-, h2, h3⟩ := end_of_oneClosed h
  have hm : ∀ c, c ∈ openClaims (oneClosed j) ↔ c = (j + 1, 0) ∨ c = (j + 1, 1) ∨ c = (j, 0) :=
    fun c => by rw [openClaims_oneClosed]; simp
  have c0 : closingPlan (ascendingPlan ρ) (oneClosed j) (j + 1, 0) = 1000 := by
    rw [closingPlan, ascendingPlan]; simp only [h0]
    exact max_eq_right (show (0 : ℝ) ≤ 1000 by norm_num)
  have c1 : closingPlan (ascendingPlan ρ) (oneClosed j) (j + 1, 1) = 1 := by
    rw [closingPlan, ascendingPlan]; simp only [h1]
    exact max_eq_right zero_le_one
  have c2 : closingPlan (ascendingPlan ρ) (oneClosed j) (j, 0) = (ρ j (oneClosed j)).1 0 :=
    max_eq_right ((ρ j (oneClosed j)).2.2 0)
  have hsale : ∀ S ∈ ascendingSales ρ, ∀ a b : Fin 2 × Fin 2, a ≠ b →
      a ∈ openClaims (clockStep (ascendingPlan ρ) (oneClosed j)) →
        b ∈ openClaims (clockStep (ascendingPlan ρ) (oneClosed j)) → S = {a, b} := by
    intro S hS a b hab ha hb
    refine (Finset.eq_of_subset_of_card_le (fun c hc => ?_) ?_).symm
    · rcases Finset.mem_insert.1 hc with rfl | hc
      · exact (h3 S hS).2.1 ha
      · rw [Finset.mem_singleton.1 hc]; exact (h3 S hS).2.1 hb
    · rw [Finset.card_pair hab, (h3 S hS).1]
  obtain ⟨n1, n2, u1, u2⟩ := oneClosed_pairs j
  constructor
  · intro hq
    have hn : nextPrice (ascendingPlan ρ) (oneClosed j) = (ρ j (oneClosed j)).1 0 :=
      nextPrice_eq _ ((hm _).2 (Or.inr (Or.inr rfl))) c2 fun d hd => by
        rcases (hm d).1 hd with rfl | rfl | rfl
        · rw [c0]; linarith
        · rw [c1]; exact hq.le
        · rw [c2]
    refine ⟨h2.trans hn, fun S hS => ?_⟩
    rw [hsale S hS _ _ n1
      ((mem_openClaims_step _).2 ⟨(hm _).2 (Or.inl rfl), by rw [c0, hn]; linarith⟩)
      ((mem_openClaims_step _).2 ⟨(hm _).2 (Or.inr (Or.inl rfl)), by rw [c1, hn]; exact hq.ne'⟩)]
    exact u1
  · intro hq
    have hn : nextPrice (ascendingPlan ρ) (oneClosed j) = 1 :=
      nextPrice_eq _ ((hm _).2 (Or.inr (Or.inl rfl))) c1 fun d hd => by
        rcases (hm d).1 hd with rfl | rfl | rfl
        · rw [c0]; norm_num
        · rw [c1]
        · rw [c2]; exact hq.le
    refine ⟨h2.trans hn, fun S hS => ?_⟩
    rw [hsale S hS _ _ n2
      ((mem_openClaims_step _).2 ⟨(hm _).2 (Or.inl rfl), by rw [c0, hn]; norm_num⟩)
      ((mem_openClaims_step _).2 ⟨(hm _).2 (Or.inr (Or.inr rfl)), by rw [c2, hn]; exact hq.ne'⟩)]
    exact u2

/-- If the first event is not that bidder `j` gives up a unit at the price `0`, the state
`oneClosed j` does not occur in the course of the auction. -/
theorem path_ne_oneClosed {j : Fin 2} (h : (ρ j (clockStart (Fin 2) 2 0)).1 1 ≠ 0) (t : ℕ) :
    ascendingPath ρ t ≠ oneClosed j := by
  intro h1
  have h2 := card_openClaims_path_le (ascendingPlan ρ) (clockStart (Fin 2) 2 0) t
  change (openClaims (ascendingPath ρ t)).card ≤ 2 * 2 - t at h2
  have h3 : (openClaims (oneClosed j)).card = 3 := card_openClaims_oneClosed j
  rw [h1, h3] at h2
  obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
  · exact oneClosed_ne_start j h1
  · have h4 : (j, 1) ∉ openClaims (clockStep (ascendingPlan ρ) (clockStart (Fin 2) 2 0)) := by
      change (j, 1) ∉ openClaims (ascendingPath ρ 1)
      rw [h1, mem_openClaims_oneClosed]; simp
    have h5 : closingPlan (ascendingPlan ρ) (clockStart (Fin 2) 2 0) (j, 1) =
        nextPrice (ascendingPlan ρ) (clockStart (Fin 2) 2 0) := by
      by_contra h6
      exact h4 ((mem_openClaims_step _).2 ⟨by rw [openClaims_start]; exact Finset.mem_univ _, h6⟩)
    have h6 : (ascendingPath ρ 1).price = 0 := by rw [h1]; rfl
    exact h ((max_eq_right ((ρ j (clockStart (Fin 2) 2 0)).2.2 1)).symm.trans (h5.trans h6))

/-- Strategies that agree in all states that occur lead to the same auction. -/
theorem ascending_congr {ρ' : Fin 2 → ClockStrategy (Fin 2) 2}
    (h : ∀ t i, ρ' i (ascendingPath ρ t) = ρ i (ascendingPath ρ t)) :
    ascendingSales ρ' = ascendingSales ρ ∧ endPrice ρ' = endPrice ρ := by
  have h1 : ∀ t, ascendingPath ρ' t = ascendingPath ρ t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have h2 : closingPlan (ascendingPlan ρ') (ascendingPath ρ t) =
          closingPlan (ascendingPlan ρ) (ascendingPath ρ t) := funext fun c => by
        rw [closingPlan, closingPlan, ascendingPlan, ascendingPlan, h t c.1]
      have h3 : clockStep (ascendingPlan ρ') (ascendingPath ρ t) =
          clockStep (ascendingPlan ρ) (ascendingPath ρ t) := by
        unfold clockStep nextPrice
        rw [h2]
      change clockStep (ascendingPlan ρ') (ascendingPath ρ' t) = _
      rw [ih, h3]
      rfl
  have h2 : ascendingEnd ρ' = ascendingEnd ρ := by
    unfold ascendingEnd stopRound
    refine congrArg sInf (Set.ext fun t => ?_)
    change (openClaims (ascendingPath ρ' t)).card ≤ 2 ↔ (openClaims (ascendingPath ρ t)).card ≤ 2
    rw [h1]
  refine ⟨?_, by rw [endPrice, endPrice, h2, h1]⟩
  ext S
  rw [mem_ascendingSales, mem_ascendingSales, h2, h1, h1]

/-- The first event depends only on the plans at the start. -/
theorem path_one_congr {ρ' : Fin 2 → ClockStrategy (Fin 2) 2}
    (h : ∀ i, ρ' i (clockStart (Fin 2) 2 0) = ρ i (clockStart (Fin 2) 2 0)) :
    ascendingPath ρ' 1 = ascendingPath ρ 1 := by
  have h2 : closingPlan (ascendingPlan ρ') (clockStart (Fin 2) 2 0) =
      closingPlan (ascendingPlan ρ) (clockStart (Fin 2) 2 0) := funext fun c => by
    rw [closingPlan, closingPlan, ascendingPlan, ascendingPlan, h c.1]
  change clockStep (ascendingPlan ρ') (clockStart (Fin 2) 2 0) =
    clockStep (ascendingPlan ρ) (clockStart (Fin 2) 2 0)
  unfold clockStep nextPrice
  rw [h2]

end Krishna.MultiunitPrivate
