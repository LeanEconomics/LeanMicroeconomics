/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.AusubelEquilibrium
import KrishnaMultiunitPrivate.DutchEquilibrium

/-!
# The information in a multiunit Dutch auction matters even with private values

Krishna, *Auction Theory*, p. 180: the multiunit Dutch and the discriminatory auction are weakly
equivalent, since "with private values the information acquired from the fact that one bidder is
willing to buy at some price, while available, is irrelevant"; and pp. 186-187: with private values
"any equilibrium in the discriminatory auction is equivalent to an equilibrium in the multiunit
Dutch auction".

Both are false. `claim_13_dutch_printed_false`: for the equilibrium of `DutchEquilibrium` (two
units, three bidders with single-unit demand, independent uniform values) no equilibrium of the
multiunit Dutch auction has almost surely the same outcomes, whatever strategies are
used that react to the history.

The reason: the price of the first unit reveals the value `w` of its buyer, and so that the only
remaining rival has a value below `w`. The expected payment on which the bid `β(x)` is based is
then no longer the right one. A bidder with the value `t` who claims the last unit at a slightly
higher price `β(t')` than `β(t)` ends the auction by this, so that nobody can react to it; and he
wins against rivals with values in `(t, t')`. For `t` slightly above `1 / 2` and `t' = 3 / 4` this
is profitable.

* `first_sale`: the course of a Dutch auction with the outcome of the discriminatory auction.
* `last_unit_sale`, `payoff_deviation_low`, `payoff_deviation_high`: the effect of claiming the last
  unit at the price `q`.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

/-- An event is determined by the planned prices. -/
theorem clockStep_congr {P Q : UnitClock (Fin 3) 2 → Fin 3 × Fin 2 → ℝ} {s : UnitClock (Fin 3) 2}
    (h : closingPlan P s = closingPlan Q s) : clockStep P s = clockStep Q s := by
  have h1 : nextPrice P s = nextPrice Q s := by unfold nextPrice; rw [h]
  unfold clockStep
  rw [h, h1]

/-! ### The history after the first sale -/

/-- The public history, in terms of prices, after bidder `a` has bought the first unit at the
price `p`. -/
def saleState (a : Fin 3) (p : ℝ) : UnitClock (Fin 3) 2 :=
  ⟨fun c => if c = (a, 0) then some p else none, p⟩

theorem mirror_exit_eq_none {s : UnitClock (Fin 3) 2} {c : Fin 3 × Fin 2} :
    s.mirror.exit c = none ↔ c ∈ openClaims s := by
  rw [mem_openClaims]
  simp [UnitClock.mirror]

theorem mem_openClaims_of_mirror {s : UnitClock (Fin 3) 2} {a : Fin 3} {p : ℝ}
    (h : s.mirror = saleState a p) (c : Fin 3 × Fin 2) : c ∈ openClaims s ↔ c ≠ (a, 0) := by
  rw [← mirror_exit_eq_none, h, saleState]
  by_cases hc : c = (a, 0) <;> simp [hc]

theorem price_of_mirror {s : UnitClock (Fin 3) 2} {a : Fin 3} {p : ℝ}
    (h : s.mirror = saleState a p) : s.price = -p := by
  have h1 := congrArg UnitClock.price h
  change -s.price = p at h1
  linarith

/-- After an event all claims closed by it have the price of the event. -/
theorem exit_descending {top : ℝ} {σ : Fin 3 → ClockStrategy (Fin 3) 2} {t : ℕ}
    {c : Fin 3 × Fin 2} (h1 : c ∈ openClaims (descendingPath top σ t))
    (h2 : c ∉ openClaims (descendingPath top σ (t + 1))) :
    (descendingPath top σ (t + 1)).exit c = some (descendingPath top σ (t + 1)).price :=
  exit_step_of_closed _ h1 h2

theorem card_claims : Fintype.card (Fin 3 × Fin 2) = 6 := by decide

/-- The number of closed claims. -/
theorem card_open_add (s : UnitClock (Fin 3) 2) :
    (openClaims s).card + (openClaims s)ᶜ.card = 6 := by
  rw [Finset.card_add_card_compl, card_claims]

/-- **The course of the auction.** Suppose that in every possible outcome bidders `a` and `b` get
one unit each and pay `pa` and `pb`, where `pb < pa`. Then `a` buys the first unit at the price
`pa`. After that no open claim is planned at a price above `pb`, some claim is planned at `pb`, and
all claims planned at `pb` belong to `b`. -/
theorem first_sale {top : ℝ} {σ : Fin 3 → ClockStrategy (Fin 3) 2} {a b : Fin 3} (hab : a ≠ b)
    {pa pb : ℝ} (hp : pb < pa)
    (h : ∀ S ∈ dutchSales top σ, units S a = 1 ∧ units S b = 1 ∧ dutchPay top σ S a = pa ∧
      dutchPay top σ S b = pb) :
    descendingEnd top σ = 2 ∧ (descendingPath top σ 1).mirror = saleState a pa ∧
      (∀ d ∈ openClaims (descendingPath top σ 1),
        -pb ≤ closingPlan (descendingPlan σ) (descendingPath top σ 1) d) ∧
      (∃ d ∈ openClaims (descendingPath top σ 1),
        closingPlan (descendingPlan σ) (descendingPath top σ 1) d = -pb) ∧
      ∀ d ∈ openClaims (descendingPath top σ 1),
        closingPlan (descendingPlan σ) (descendingPath top σ 1) d = -pb → d.1 = b := by
  have hall : ∀ c, c ∈ openClaims (descendingPath top σ 0) := fun c => by
    change c ∈ openClaims (clockStart (Fin 3) 2 (-top))
    rw [openClaims_start]; exact Finset.mem_univ c
  have hE0 : 0 < descendingEnd top σ := zero_lt_descendingEnd two_pos top σ
  obtain ⟨S, hS⟩ := dutchSales_nonempty two_pos top σ
  obtain ⟨hSc, hS1, hS2⟩ := mem_dutchSales.1 hS
  obtain ⟨hua, hub, hpa, hpb⟩ := h S hS
  -- the claims of `a` and `b` in `S`
  have hown : ∀ S : Finset (Fin 3 × Fin 2), ∀ j, units S j = 1 →
      ∃ k, S.filter (fun c => c.1 = j) = {(j, k)} := by
    intro S j hj
    obtain ⟨⟨l, k⟩, hk⟩ := Finset.card_eq_one.1 hj
    have h1 : (l, k) ∈ S.filter fun c => c.1 = j := by rw [hk]; exact Finset.mem_singleton_self _
    obtain rfl : l = j := (Finset.mem_filter.1 h1).2
    exact ⟨k, hk⟩
  obtain ⟨ka, hka⟩ := hown S a hua
  obtain ⟨kb, hkb⟩ := hown S b hub
  have haS : (a, ka) ∈ S := by
    have h1 := Finset.mem_singleton_self (a, ka)
    rw [← hka] at h1
    exact (Finset.mem_filter.1 h1).1
  have hbS : (b, kb) ∈ S := by
    have h1 := Finset.mem_singleton_self (b, kb)
    rw [← hkb] at h1
    exact (Finset.mem_filter.1 h1).1
  have hSeq : S = {(a, ka), (b, kb)} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro c hc
      rcases Finset.mem_insert.1 hc with rfl | hc
      · exact haS
      · rw [Finset.mem_singleton.1 hc]; exact hbS
    · rw [hSc, Finset.card_pair]
      exact fun h' => hab (Prod.ext_iff.1 h').1
  have hpa' : purchasePrice top σ (a, ka) = pa := by
    rw [← hpa, dutchPay, hka, Finset.sum_singleton]
  have hpb' : purchasePrice top σ (b, kb) = pb := by
    rw [← hpb, dutchPay, hkb, Finset.sum_singleton]
  have hend_spec : (openClaims (descendingPath top σ (descendingEnd top σ))).card ≤ 4 :=
    stopRound_spec (descendingPlan σ) (clockStart (Fin 3) 2 (-top)) _
  -- there is more than one event
  have hE1 : descendingEnd top σ ≠ 1 := by
    intro hE
    have key : ∀ c ∈ S, purchasePrice top σ c = -(descendingPath top σ 1).price := fun c hc => by
      have h1 := hS2 c hc
      rw [hE] at h1
      rw [purchasePrice, hE, exit_descending (hall c) h1, Option.getD_some]
    rw [key _ haS] at hpa'
    rw [key _ hbS] at hpb'
    linarith
  -- so exactly one claim is closed by the first event
  have hc1 : 4 < (openClaims (descendingPath top σ 1)).card :=
    lt_card_of_lt_stopRound (descendingPlan σ) (clockStart (Fin 3) 2 (-top)) (m := 4)
      (by change 1 < descendingEnd top σ; omega)
  have hc1' : (openClaims (descendingPath top σ 1)).card < 6 := by
    have h1 := card_openClaims_step_lt (descendingPlan σ)
      (s := clockStart (Fin 3) 2 (-top)) ⟨(0, 0), hall _⟩
    rw [openClaims_start, Finset.card_univ, card_claims] at h1
    exact h1
  have hcc1 := card_open_add (descendingPath top σ 1)
  obtain ⟨m, hm⟩ := Finset.card_eq_one.1
    (show (openClaims (descendingPath top σ 1))ᶜ.card = 1 by omega)
  have hopen1 : ∀ c, c ∈ openClaims (descendingPath top σ 1) ↔ c ≠ m := fun c => by
    rw [← not_iff_not, not_not, ← Finset.mem_compl, hm, Finset.mem_singleton]
  have hne2 : (openClaims (descendingPath top σ 1)).Nonempty := Finset.card_pos.1 (by omega)
  have hE : descendingEnd top σ = 2 := by
    refine stopRound_eq (descendingPlan σ) (clockStart (Fin 3) 2 (-top)) (t := 1) hc1 ?_
    have h1 := card_openClaims_step_lt (descendingPlan σ) hne2
    change (openClaims (clockStep (descendingPlan σ) (descendingPath top σ 1))).card ≤ 4
    omega
  -- the first claim is that for a first unit
  have hm2 : m.2 = 0 := by
    by_contra h1
    have h2 : m = (m.1, 1) := Prod.ext rfl (Fin.eq_one_of_ne_zero _ h1)
    have h3 : m ∉ openClaims (descendingPath top σ 1) := fun h => (hopen1 m).1 h rfl
    have h4 : (m.1, 0) ∈ openClaims (descendingPath top σ 1) :=
      (hopen1 _).2 fun h5 => h1 (Prod.ext_iff.1 h5).2.symm
    have h5 := (mem_openClaims_step (descendingPlan σ)
      (s := clockStart (Fin 3) 2 (-top))).1 h4
    have h6 : closingPlan (descendingPlan σ) (clockStart (Fin 3) 2 (-top)) m =
        nextPrice (descendingPlan σ) (clockStart (Fin 3) 2 (-top)) := by
      by_contra h7
      exact h3 ((mem_openClaims_step (descendingPlan σ)).2 ⟨hall m, h7⟩)
    have h7 := nextPrice_le (descendingPlan σ) h5.1
    refine h5.2 (le_antisymm ?_ h7)
    rw [← h6, h2]
    exact max_le_max le_rfl (neg_le_neg ((σ m.1 _).2.1 (Fin.zero_le 1)))
  have hmS : ∀ S ∈ dutchSales top σ, m ∈ S := fun S hS => by
    refine (mem_dutchSales.1 hS).2.1 m ?_
    rw [hE]
    exact fun h => (hopen1 m).1 h rfl
  have hm0 : m ∉ openClaims (descendingPath top σ 1) := fun h => (hopen1 m).1 h rfl
  have hexm : (descendingPath top σ 1).exit m = some (descendingPath top σ 1).price :=
    exit_descending (hall m) hm0
  -- prices
  have hppm : purchasePrice top σ m = -(descendingPath top σ 1).price := by
    have h1 : (descendingPath top σ 2).exit m = (descendingPath top σ 1).exit m :=
      exit_step_of_notMem (descendingPlan σ) hm0
    rw [purchasePrice, hE, h1, hexm, Option.getD_some]
  have hppd : ∀ d ∈ openClaims (descendingPath top σ 1),
      d ∉ openClaims (descendingPath top σ 2) →
        purchasePrice top σ d = -(descendingPath top σ 2).price := fun d h1 h2 => by
    rw [purchasePrice, hE, exit_descending h1 h2, Option.getD_some]
  have hprice : (descendingPath top σ 1).price ≤ (descendingPath top σ 2).price :=
    price_le_nextPrice (descendingPlan σ) (descendingPath top σ 1)
  -- the first unit is bought by `a`
  have hma : m = (a, ka) := by
    have h1 := hmS S hS
    rw [hSeq, Finset.mem_insert, Finset.mem_singleton] at h1
    refine h1.resolve_right fun h2 => ?_
    have h3 : (a, ka) ∈ openClaims (descendingPath top σ 1) :=
      (hopen1 _).2 fun h4 => hab (Prod.ext_iff.1 (h4.trans h2)).1
    have h4 := hS2 _ haS
    rw [hE] at h4
    rw [hppd _ h3 h4] at hpa'
    rw [← h2, hppm] at hpb'
    linarith
  have hka0 : ka = 0 := by rw [hma] at hm2; exact hm2
  subst hka0
  have hpr1 : (descendingPath top σ 1).price = -pa := by
    rw [hma] at hppm
    linarith
  have hpr2 : (descendingPath top σ 2).price = -pb := by
    have h3 : (b, kb) ∈ openClaims (descendingPath top σ 1) :=
      (hopen1 _).2 fun h4 => hab (Prod.ext_iff.1 (h4.trans hma)).1.symm
    have h4 := hS2 _ hbS
    rw [hE] at h4
    rw [hppd _ h3 h4] at hpb'
    linarith
  have hpr2' : nextPrice (descendingPlan σ) (descendingPath top σ 1) = -pb := hpr2
  refine ⟨hE, ?_, fun d hd => ?_, ?_, fun d hd hdq => ?_⟩
  · have h1 : (descendingPath top σ 1).mirror.exit = (saleState a pa).exit := by
      funext c
      by_cases hc : c = (a, 0)
      · subst hc
        change ((descendingPath top σ 1).exit (a, 0)).map (fun z => -z) = _
        rw [← hma, hexm, hpr1, hma]
        simp [saleState]
      · have h2 := mirror_exit_eq_none.2 ((hopen1 c).2 (hma ▸ hc))
        rw [h2]
        simp [saleState, hc]
    have h2 : (descendingPath top σ 1).mirror.price = pa := by
      change -(descendingPath top σ 1).price = pa
      rw [hpr1, neg_neg]
    calc (descendingPath top σ 1).mirror = ⟨(descendingPath top σ 1).mirror.exit,
          (descendingPath top σ 1).mirror.price⟩ := rfl
      _ = saleState a pa := by rw [h1, h2]; rfl
  · rw [← hpr2']
    exact nextPrice_le (descendingPlan σ) hd
  · obtain ⟨d, hd, hdq⟩ := exists_nextPrice (descendingPlan σ) hne2
    exact ⟨d, hd, hdq.symm.trans hpr2'⟩
  · -- `m` and `d` are a possible outcome
    have hd2 : d ∉ openClaims (descendingPath top σ 2) := fun h1 =>
      ((mem_openClaims_step (descendingPlan σ)).1 h1).2 (hdq.trans hpr2'.symm)
    have hdm : m ≠ d := fun h1 => (hopen1 d).1 hd h1.symm
    have h1 : ({m, d} : Finset (Fin 3 × Fin 2)) ∈ dutchSales top σ := by
      refine mem_dutchSales.2 ⟨Finset.card_pair hdm, fun c hc => ?_, fun c hc => ?_⟩
      · rw [hE] at hc
        change c ∉ openClaims (descendingPath top σ 1) at hc
        rw [hopen1, not_not] at hc
        rw [hc]
        exact Finset.mem_insert_self _ _
      · rw [hE]
        rcases Finset.mem_insert.1 hc with rfl | hc
        · exact fun h => hm0 (openClaims_step_subset (descendingPlan σ) _ h)
        · rw [Finset.mem_singleton.1 hc]; exact hd2
    obtain ⟨k, hk⟩ := hown _ b (h _ h1).2.1
    have h2 := Finset.mem_singleton_self (b, k)
    rw [← hk] at h2
    replace h2 := (Finset.mem_filter.1 h2).1
    rw [Finset.mem_insert, Finset.mem_singleton] at h2
    rcases h2 with h2 | h2
    · exact absurd (Prod.ext_iff.1 (h2.trans hma)).1 hab.symm
    · rw [← h2]

/-! ### Claiming the last unit -/

/-- If two profiles lead to the same plans at all states that are reached under the first one, they
lead to the same payoffs. -/
theorem dutchPayoff_congr {top : ℝ} {σ σ' : Fin 3 → ClockStrategy (Fin 3) 2}
    (h : ∀ t < descendingEnd top σ,
      descendingPlan σ' (descendingPath top σ t) = descendingPlan σ (descendingPath top σ t))
    (i : Fin 3) (v : ℕ → ℝ) : dutchPayoff top σ' i v = dutchPayoff top σ i v := by
  have h1 : ∀ t ≤ descendingEnd top σ, descendingPath top σ' t = descendingPath top σ t := by
    intro t
    induction t with
    | zero => exact fun _ => rfl
    | succ t ih =>
      intro ht
      have h2 := ih (Nat.le_of_succ_le ht)
      have h3 := h t ht
      change clockStep (descendingPlan σ') (descendingPath top σ' t) =
        clockStep (descendingPlan σ) (descendingPath top σ t)
      rw [h2]
      have h4 : closingPlan (descendingPlan σ') (descendingPath top σ t) =
          closingPlan (descendingPlan σ) (descendingPath top σ t) := by
        funext c
        rw [closingPlan, h3, closingPlan]
      exact clockStep_congr h4
  have hE0 : 0 < descendingEnd top σ := zero_lt_descendingEnd two_pos top σ
  have hend : descendingEnd top σ' = descendingEnd top σ := by
    obtain ⟨t, ht⟩ : ∃ t, descendingEnd top σ = t + 1 := ⟨descendingEnd top σ - 1, by omega⟩
    rw [ht]
    refine stopRound_eq (descendingPlan σ') (clockStart (Fin 3) 2 (-top)) ?_ ?_
    · change _ < (openClaims (descendingPath top σ' t)).card
      rw [h1 t (by omega)]
      exact lt_card_of_lt_stopRound (descendingPlan σ) (clockStart (Fin 3) 2 (-top))
        (by change t < descendingEnd top σ; omega)
    · change (openClaims (descendingPath top σ' (t + 1))).card ≤ _
      rw [← ht, h1 _ le_rfl]
      exact stopRound_spec (descendingPlan σ) (clockStart (Fin 3) 2 (-top)) _
  have hsales : dutchSales top σ' = dutchSales top σ := by
    ext S
    rw [mem_dutchSales, mem_dutchSales, hend, h1 _ le_rfl, h1 _ (Nat.sub_le _ _)]
  have hpay : ∀ S, dutchPay top σ' S i = dutchPay top σ S i := fun S => by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [purchasePrice, purchasePrice, hend, h1 _ le_rfl]
  rw [dutchPayoff, dutchPayoff, hsales]
  simp only [hpay]

/-- The second event of an auction in which `a` has bought the first unit: it is the last one. -/
theorem second_event {top : ℝ} {σ : Fin 3 → ClockStrategy (Fin 3) 2} {a : Fin 3} {p : ℝ}
    (h : (descendingPath top σ 1).mirror = saleState a p) :
    descendingEnd top σ = 2 ∧ ∀ S ∈ dutchSales top σ, S.card = 2 ∧ (a, 0) ∈ S ∧
      ∀ c ∈ S, c ≠ (a, 0) → closingPlan (descendingPlan σ) (descendingPath top σ 1) c =
        nextPrice (descendingPlan σ) (descendingPath top σ 1) := by
  have hopen := mem_openClaims_of_mirror h
  have hcard : (openClaims (descendingPath top σ 1)).card = 5 := by
    have h1 : openClaims (descendingPath top σ 1) = Finset.univ.erase (a, 0) := by
      ext c; rw [hopen]; simp
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_claims]
  have hE : descendingEnd top σ = 2 := by
    refine stopRound_eq (descendingPlan σ) (clockStart (Fin 3) 2 (-top)) (t := 1) ?_ ?_
    · change 4 < (openClaims (descendingPath top σ 1)).card
      omega
    · have h1 := card_openClaims_step_lt (descendingPlan σ)
        (Finset.card_pos.1 (by omega : 0 < (openClaims (descendingPath top σ 1)).card))
      change (openClaims (clockStep (descendingPlan σ) (descendingPath top σ 1))).card ≤ 4
      omega
  refine ⟨hE, fun S hS => ?_⟩
  obtain ⟨h1, h2, h3⟩ := mem_dutchSales.1 hS
  rw [hE] at h2 h3
  refine ⟨h1, h2 _ fun h4 => (hopen _).1 h4 rfl, fun c hc hca => ?_⟩
  by_contra h4
  exact h3 c hc ((mem_openClaims_step (descendingPlan σ)).2 ⟨(hopen c).2 hca, h4⟩)

/-- Bidder `0` claims the last unit at the price `q`, before all others do so: he gets it. -/
theorem last_unit_sale {top : ℝ} {σ : Fin 3 → ClockStrategy (Fin 3) 2} {a : Fin 3} (ha : a ≠ 0)
    {p q : ℝ}
    (h : (descendingPath top σ 1).mirror = saleState a p)
    (h0 : closingPlan (descendingPlan σ) (descendingPath top σ 1) (0, 0) = -q)
    (h1 : ∀ d ∈ openClaims (descendingPath top σ 1), d ≠ (0, 0) →
      -q < closingPlan (descendingPlan σ) (descendingPath top σ 1) d) (v : ℕ → ℝ) :
    dutchPayoff top σ 0 v = v 1 - q := by
  have hopen := mem_openClaims_of_mirror h
  obtain ⟨hE, hS⟩ := second_event h
  have h00 : (0, 0) ∈ openClaims (descendingPath top σ 1) :=
    (hopen _).2 fun h2 => ha (Prod.ext_iff.1 h2).1.symm
  have hnext : nextPrice (descendingPlan σ) (descendingPath top σ 1) = -q :=
    nextPrice_eq _ h00 h0 fun d hd => by
      by_cases hd0 : d = (0, 0)
      · rw [hd0, h0]
      · exact (h1 d hd hd0).le
  refine saleAverage_eq (dutchSales_nonempty two_pos top σ) fun S hSm => ?_
  obtain ⟨hc, haS, hrest⟩ := hS S hSm
  have hSeq : S = {(a, 0), (0, 0)} := by
    refine Finset.eq_of_subset_of_card_le (fun c hcS => ?_) ?_
    · by_cases hca : c = (a, 0)
      · rw [hca]; exact Finset.mem_insert_self _ _
      · by_cases hc0 : c = (0, 0)
        · rw [hc0]; simp
        · exact absurd ((hrest c hcS hca).trans hnext) (h1 c ((hopen c).2 hca) hc0).ne'
    · rw [hc]; exact Finset.card_le_two
  have hf : S.filter (fun c => c.1 = 0) = {(0, 0)} := by
    rw [hSeq]
    ext c
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h2⟩
      · exact absurd h2 ha
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, rfl⟩
  have hu : units S 0 = 1 := by
    rw [units, hf, Finset.card_singleton]
  have hcl : (0, 0) ∉ openClaims (descendingPath top σ 2) := fun h2 =>
    ((mem_openClaims_step (descendingPlan σ)).1 h2).2 (h0.trans hnext.symm)
  have hpp : purchasePrice top σ (0, 0) = q := by
    have h2 : (descendingPath top σ 2).price = -q := hnext
    rw [purchasePrice, hE, exit_descending h00 hcl, h2, Option.getD_some, neg_neg]
  rw [hu, dutchPay, hf, Finset.sum_singleton, hpp]

/-- If another bidder claims the last unit at a higher price than bidder `0`, bidder `0` gets
nothing. -/
theorem last_unit_too_late {top : ℝ} {σ : Fin 3 → ClockStrategy (Fin 3) 2} {a : Fin 3} (ha : a ≠ 0)
    {p : ℝ} (h : (descendingPath top σ 1).mirror = saleState a p) {d : Fin 3 × Fin 2}
    (hd : d ∈ openClaims (descendingPath top σ 1))
    (h1 : ∀ k, closingPlan (descendingPlan σ) (descendingPath top σ 1) d <
      closingPlan (descendingPlan σ) (descendingPath top σ 1) (0, k)) {v : ℕ → ℝ} (hv : v 0 = 0) :
    dutchPayoff top σ 0 v = 0 := by
  obtain ⟨-, hS⟩ := second_event h
  refine saleAverage_eq (dutchSales_nonempty two_pos top σ) fun S hSm => ?_
  obtain ⟨-, -, hrest⟩ := hS S hSm
  have hf : S.filter (fun c => c.1 = 0) = ∅ := by
    refine Finset.filter_eq_empty_iff.2 fun c hc h2 => ?_
    have h3 := hrest c hc fun h4 => ha ((Prod.ext_iff.1 h4).1.symm.trans h2)
    have h4 := nextPrice_le (descendingPlan σ) hd
    have h5 : c = (0, c.2) := Prod.ext h2 rfl
    rw [← h3, h5] at h4
    exact absurd h4 (not_le.2 (h1 c.2))
  have hu : units S 0 = 0 := by rw [units, hf, Finset.card_empty]
  rw [hu, dutchPay, hf, Finset.sum_empty, hv, sub_zero]

/-! ### Outcomes -/

/-- The Dutch auction with the strategies `σ` has **the same outcome** as the discriminatory auction
with the bids `b`: in every possible outcome of the former every bidder gets the same number of
units and makes the same payment as in a possible outcome of the latter. -/
def SameDutchOutcome (top : ℝ) (σ : Fin 3 → ClockStrategy (Fin 3) 2) (b : Fin 3 → BidVec 2) :
    Prop :=
  ∀ S ∈ dutchSales top σ, ∃ T, IsWinning (fun j => (b j).1) T ∧ ∀ i, units S i = units T i ∧
    dutchPay top σ S i = (discriminatory (Fin 3) 2).pay (fun j => (b j).1) i (units T i)

/-- In the discriminatory auction with the strategy `β` the two bidders with the highest values get
one unit each and pay their bids. -/
theorem single_outcome {x : Fin 3 → ℝ} (hx : ∀ j, x j ∈ Set.Ioo (0 : ℝ) 1) {a b c : Fin 3}
    (habc : ∀ j, j = a ∨ j = b ∨ j = c) (hab : x b < x a) (hbc : x c < x b)
    {T : Finset (Fin 3 × Fin 2)} (hT : IsWinning (fun j => (singleStrategy (x j)).1) T) :
    units T a = 1 ∧ units T b = 1 ∧ units T c = 0 := by
  have hIcc : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1 := fun j => ⟨(hx j).1.le, (hx j).2.le⟩
  have hbid0 : ∀ j, (singleStrategy (x j)).1 0 = singleBid (x j) := fun j => by
    change singleBid (clip (x j)) = _
    rw [clip_of_mem (hIcc j)]
  have hbid1 : ∀ j, (singleStrategy (x j)).1 1 = 0 := fun j => rfl
  have hlt : ∀ i j, x i < x j → singleBid (x i) < singleBid (x j) := fun i j h =>
    singleBid_strictMono (hIcc i) (hIcc j) h
  have hne : a ≠ b := fun h => by rw [h] at hab; exact lt_irrefl _ hab
  have hbpos := singleBid_pos (hx b)
  -- the claims with a bid of at least `β(x_b)`
  have hge : ∀ d : Fin 3 × Fin 2, singleBid (x b) ≤ (singleStrategy (x d.1)).1 d.2 ↔
      d = (a, 0) ∨ d = (b, 0) := by
    rintro ⟨j, k⟩
    have hk : k = 0 ∨ k = 1 := by omega
    rcases hk with rfl | rfl
    · rw [hbid0]
      simp only [Prod.mk.injEq, and_true]
      constructor
      · intro h
        rcases habc j with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd h (not_le.2 (hlt _ _ hbc))
      · rintro (rfl | rfl)
        · exact (hlt _ _ hab).le
        · exact le_rfl
    · rw [hbid1]
      simp only [Prod.mk.injEq, one_ne_zero, and_false, or_self, iff_false, not_le]
      exact hbpos
  have hset : (Finset.univ.filter fun d : Fin 3 × Fin 2 =>
      singleBid (x b) ≤ (singleStrategy (x d.1)).1 d.2) = {(a, 0), (b, 0)} := by
    ext d
    rw [Finset.mem_filter, hge]
    simp
  have hpair : ((a, 0) : Fin 3 × Fin 2) ≠ (b, 0) := fun h => hne (Prod.ext_iff.1 h).1
  have h1 := (isWinning_iff_of_threshold (b := fun j => (singleStrategy (x j)).1)
    (q := singleBid (x b)) (by
      refine (Finset.card_le_card (t := {(a, 0), (b, 0)}) fun d hd => ?_).trans Finset.card_le_two
      rw [← hset]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ d, (Finset.mem_filter.1 hd).2.le⟩)
    (by rw [hset, Finset.card_pair hpair]) T).1 hT
  have hTeq : T = {(a, 0), (b, 0)} := by
    refine Finset.eq_of_subset_of_card_le (fun d hd => ?_) (by rw [h1.1]; exact Finset.card_le_two)
    rw [← hset]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ d, h1.2.2 d hd⟩
  have hca : a ≠ c := fun h => by
    rw [h] at hab; exact lt_asymm hab hbc
  have hcb : b ≠ c := fun h => by rw [h] at hbc; exact lt_irrefl _ hbc
  rw [hTeq]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [units, Finset.filter_insert, Finset.filter_singleton, hne, hne.symm, hca, hcb]

/-- The course of a Dutch auction with the same outcome as the discriminatory auction, when the
values are `x_c < x_b < x_a`. -/
theorem same_first_sale {top : ℝ} {σ : Fin 3 → ClockStrategy (Fin 3) 2} {x : Fin 3 → ℝ}
    (hx : ∀ j, x j ∈ Set.Ioo (0 : ℝ) 1) {a b c : Fin 3} (habc : ∀ j, j = a ∨ j = b ∨ j = c)
    (hab : x b < x a) (hbc : x c < x b)
    (h : SameDutchOutcome top σ fun j => singleStrategy (x j)) :
    descendingEnd top σ = 2 ∧
      (descendingPath top σ 1).mirror = saleState a (singleBid (x a)) ∧
      (∀ d ∈ openClaims (descendingPath top σ 1),
        -singleBid (x b) ≤ closingPlan (descendingPlan σ) (descendingPath top σ 1) d) ∧
      (∃ d ∈ openClaims (descendingPath top σ 1),
        closingPlan (descendingPlan σ) (descendingPath top σ 1) d = -singleBid (x b)) ∧
      ∀ d ∈ openClaims (descendingPath top σ 1),
        closingPlan (descendingPlan σ) (descendingPath top σ 1) d = -singleBid (x b) →
          d.1 = b := by
  have hIcc : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1 := fun j => ⟨(hx j).1.le, (hx j).2.le⟩
  have hne : a ≠ b := fun h => by rw [h] at hab; exact lt_irrefl _ hab
  have hpay : ∀ j, totalValue (singleStrategy (x j)).1 1 = singleBid (x j) := fun j => by
    rw [singleStrategy, totalValue_single, clip_of_mem (hIcc j)]
    rfl
  refine first_sale hne (singleBid_strictMono (hIcc b) (hIcc a) hab) fun S hS => ?_
  obtain ⟨T, hT, hST⟩ := h S hS
  obtain ⟨ha, hb, -⟩ := single_outcome hx habc hab hbc hT
  refine ⟨(hST a).1.trans ha, (hST b).1.trans hb, ?_, ?_⟩
  · rw [(hST a).2, ha]; exact hpay a
  · rw [(hST b).2, hb]; exact hpay b

/-- The profit of bidder `0` with the value `t` if the outcome is that of the discriminatory
auction: it is `t - β(t)` if one of his rivals has a lower value, and `0` otherwise. -/
theorem same_payoff {top : ℝ} {σ : Fin 3 → ClockStrategy (Fin 3) 2} {x : Fin 3 → ℝ}
    (hx : ∀ j, x j ∈ Set.Ioo (0 : ℝ) 1) (hne : ∀ i j, i ≠ j → x i ≠ x j)
    (h : SameDutchOutcome top σ fun j => singleStrategy (x j)) :
    dutchPayoff top σ 0 (totalValue (singleValue (x 0)).1) =
      if x 1 < x 0 ∨ x 2 < x 0 then x 0 - singleBid (x 0) else 0 := by
  have hIcc : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1 := fun j => ⟨(hx j).1.le, (hx j).2.le⟩
  refine saleAverage_eq (dutchSales_nonempty two_pos top σ) fun S hS => ?_
  obtain ⟨T, hT, hST⟩ := h S hS
  have hu : units T 0 = if x 1 < x 0 ∨ x 2 < x 0 then 1 else 0 := by
    have h01 := hne 0 1 (by decide)
    have h02 := hne 0 2 (by decide)
    have h12 := hne 1 2 (by decide)
    rcases lt_or_gt_of_ne h01 with h1 | h1 <;> rcases lt_or_gt_of_ne h02 with h2 | h2 <;>
      rcases lt_or_gt_of_ne h12 with h3 | h3
    · rw [(single_outcome hx (a := 2) (b := 1) (c := 0) (by decide) h3 h1 hT).2.2]
      simp [not_lt.2 h1.le, not_lt.2 h2.le]
    · rw [(single_outcome hx (a := 1) (b := 2) (c := 0) (by decide) h3 h2 hT).2.2]
      simp [not_lt.2 h1.le, not_lt.2 h2.le]
    · linarith
    · rw [(single_outcome hx (a := 1) (b := 0) (c := 2) (by decide) h1 h2 hT).2.1]
      simp [h2]
    · rw [(single_outcome hx (a := 2) (b := 0) (c := 1) (by decide) h2 h1 hT).2.1]
      simp [h1]
    · linarith
    · rw [(single_outcome hx (a := 0) (b := 2) (c := 1) (by decide) h2 h3 hT).1]
      simp [h1]
    · rw [(single_outcome hx (a := 0) (b := 1) (c := 2) (by decide) h1 h3 hT).1]
      simp [h1]
  rw [(hST 0).2, (hST 0).1]
  change totalValue (singleValue (x 0)).1 _ - totalValue (singleStrategy (x 0)).1 _ = _
  rw [singleValue, singleStrategy, totalValue_single, totalValue_single, hu, clip_of_mem (hIcc 0)]
  split_ifs <;> simp_all

/-! ### The deviation -/

open Classical in
/-- The deviation: after a rival has bought the first unit at a price above `q`, claim one unit at
the price `q`; otherwise follow the strategy `s`. -/
noncomputable def claimAt (q : ℝ) (hq : 0 ≤ q) (s : ClockStrategy (Fin 3) 2) :
    ClockStrategy (Fin 3) 2 := fun z =>
  if ∃ a p, a ≠ 0 ∧ q < p ∧ z = saleState a p then pairBid q 0 hq le_rfl else s z

theorem saleState_injective {a a' : Fin 3} {p p' : ℝ} (h : saleState a p = saleState a' p') :
    a = a' ∧ p = p' := by
  refine ⟨?_, congrArg UnitClock.price h⟩
  have h1 := congrFun (congrArg UnitClock.exit h) (a, 0)
  by_contra h2
  simp [saleState, h2] at h1

variable {top : ℝ} {σ : Fin 3 → ClockStrategy (Fin 3) 2} {q : ℝ} (hq : 0 ≤ q)

/-- The deviation does not change the plans in states in which the condition is not satisfied. -/
theorem claimAt_plan_eq {s : UnitClock (Fin 3) 2}
    (h : ¬ ∃ a p, a ≠ 0 ∧ q < p ∧ s.mirror = saleState a p) :
    descendingPlan (Function.update σ 0 (claimAt q hq (σ 0))) s = descendingPlan σ s := by
  funext c
  unfold descendingPlan
  by_cases hc : c.1 = 0
  · rw [hc, Function.update_self, claimAt]
    simp only [h, ↓reduceIte]
  · rw [Function.update_of_ne hc]

theorem start_not_sale : ¬ ∃ a p, a ≠ 0 ∧ q < p ∧
    (clockStart (Fin 3) 2 (-top)).mirror = saleState a p := by
  rintro ⟨a, p, -, -, h⟩
  have h1 := congrFun (congrArg UnitClock.exit h) (a, 0)
  simp [saleState, clockStart, UnitClock.mirror] at h1

/-- The first event is not affected by the deviation. -/
theorem claimAt_first :
    descendingPath top (Function.update σ 0 (claimAt q hq (σ 0))) 1 = descendingPath top σ 1 := by
  change clockStep _ (clockStart (Fin 3) 2 (-top)) = clockStep _ (clockStart (Fin 3) 2 (-top))
  have h4 : closingPlan (descendingPlan (Function.update σ 0 (claimAt q hq (σ 0))))
      (clockStart (Fin 3) 2 (-top)) = closingPlan (descendingPlan σ)
        (clockStart (Fin 3) 2 (-top)) := by
    funext c
    rw [closingPlan, claimAt_plan_eq hq start_not_sale, closingPlan]
  exact clockStep_congr h4

/-- The payoff after the deviation, if no rival buys the first unit at a price above `q`: nothing
changes. -/
theorem payoff_deviation_same (hE : descendingEnd top σ = 2) {a : Fin 3} {p : ℝ}
    (hs : (descendingPath top σ 1).mirror = saleState a p) (h : a = 0 ∨ p ≤ q) (v : ℕ → ℝ) :
    dutchPayoff top (Function.update σ 0 (claimAt q hq (σ 0))) 0 v = dutchPayoff top σ 0 v := by
  refine dutchPayoff_congr (fun t ht => ?_) 0 v
  rw [hE] at ht
  interval_cases t
  · exact claimAt_plan_eq hq start_not_sale
  · refine claimAt_plan_eq hq ?_
    rintro ⟨a', p', ha', hp', h1⟩
    obtain ⟨rfl, rfl⟩ := saleState_injective (hs.symm.trans h1)
    rcases h with h | h
    · exact ha' h
    · linarith

/-- The planned prices after the deviation, if bidder `a` has bought the first unit at a price above
`q`. -/
theorem claimAt_closing {a : Fin 3} (ha : a ≠ 0) {p : ℝ} (hp : q < p)
    (hs : (descendingPath top σ 1).mirror = saleState a p) :
    let σ' := Function.update σ 0 (claimAt q hq (σ 0))
    (descendingPath top σ' 1).mirror = saleState a p ∧
      closingPlan (descendingPlan σ') (descendingPath top σ' 1) (0, 0) = -q ∧
      closingPlan (descendingPlan σ') (descendingPath top σ' 1) (0, 1) = 0 ∧
      ∀ d : Fin 3 × Fin 2, d.1 ≠ 0 →
        closingPlan (descendingPlan σ') (descendingPath top σ' 1) d =
          closingPlan (descendingPlan σ) (descendingPath top σ 1) d := by
  intro σ'
  have h1 : descendingPath top σ' 1 = descendingPath top σ 1 := claimAt_first hq
  have hprice := price_of_mirror hs
  have hplan : σ' 0 (descendingPath top σ 1).mirror = pairBid q 0 hq le_rfl := by
    have h2 : ∃ a' p', a' ≠ 0 ∧ q < p' ∧ (descendingPath top σ 1).mirror = saleState a' p' :=
      ⟨a, p, ha, hp, hs⟩
    simp only [σ', Function.update_self, claimAt, h2, ↓reduceIte]
  rw [h1]
  refine ⟨hs, ?_, ?_, fun d hd => ?_⟩
  · change max (descendingPath top σ 1).price (-(σ' 0 (descendingPath top σ 1).mirror).1 0) = -q
    rw [hplan, hprice]
    exact max_eq_right (neg_le_neg hp.le)
  · change max (descendingPath top σ 1).price (-(σ' 0 (descendingPath top σ 1).mirror).1 1) = 0
    rw [hplan, hprice]
    change max (-p) (-(0 : ℝ)) = 0
    rw [neg_zero]
    exact max_eq_right (by linarith)
  · unfold closingPlan descendingPlan
    simp only [σ', Function.update_of_ne hd]

/-- The payoff after the deviation, if a rival buys the first unit at a price above `q` and all
other rivals' claims are planned at prices below `q`: the last unit is bought at the price `q`. -/
theorem payoff_deviation_low (hq0 : 0 < q) {a : Fin 3} (ha : a ≠ 0) {p r : ℝ} (hp : q < p)
    (hs : (descendingPath top σ 1).mirror = saleState a p) (hr : r < q)
    (hle : ∀ d ∈ openClaims (descendingPath top σ 1),
      -r ≤ closingPlan (descendingPlan σ) (descendingPath top σ 1) d) (v : ℕ → ℝ) :
    dutchPayoff top (Function.update σ 0 (claimAt q hq (σ 0))) 0 v = v 1 - q := by
  obtain ⟨h1, h2, h3, h4⟩ := claimAt_closing hq ha hp hs
  refine last_unit_sale ha h1 h2 (fun d hd hd0 => ?_) v
  by_cases hd1 : d.1 = 0
  · have h5 : d = (0, 1) := Prod.ext hd1 (by
      have h6 : d.2 ≠ 0 := fun h6 => hd0 (Prod.ext hd1 h6)
      change d.2 = 1
      omega)
    rw [h5, h3]
    linarith
  · rw [h4 d hd1]
    rw [claimAt_first hq] at hd
    linarith [hle d hd]

/-- The payoff after the deviation, if a rival buys the first unit at a price above `q` and the
other one claims a unit at a price `r` above `q`: bidder `0` gets nothing. -/
theorem payoff_deviation_high (hq0 : 0 < q) {a : Fin 3} (ha : a ≠ 0) {p r : ℝ} (hp : q < p)
    (hs : (descendingPath top σ 1).mirror = saleState a p) (hr : q < r) {d : Fin 3 × Fin 2}
    (hd : d ∈ openClaims (descendingPath top σ 1)) (hd0 : d.1 ≠ 0)
    (hdr : closingPlan (descendingPlan σ) (descendingPath top σ 1) d = -r) {v : ℕ → ℝ}
    (hv : v 0 = 0) :
    dutchPayoff top (Function.update σ 0 (claimAt q hq (σ 0))) 0 v = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := claimAt_closing hq ha hp hs
  refine last_unit_too_late ha h1 (d := d) (by rw [claimAt_first hq]; exact hd) (fun k => ?_) hv
  rw [h4 d hd0, hdr]
  have hk : k = 0 ∨ k = 1 := by omega
  rcases hk with rfl | rfl
  · rw [h2]; linarith
  · rw [h3]; linarith

/-- The payoff of bidder `0` when he claims a unit at the price `β(t')` after a rival has bought the
first unit at a higher price, while the rivals bid in such a way that the outcome without the
deviation is that of the discriminatory auction. The value of bidder `0` is `x_0 < t'`, and the
rivals are `a` and `b` with `x_b < x_a`. -/
theorem deviation_cases {x : Fin 3 → ℝ} (hx : ∀ j, x j ∈ Set.Ioo (0 : ℝ) 1)
    (hne : ∀ i j, i ≠ j → x i ≠ x j) (h : SameDutchOutcome top σ fun j => singleStrategy (x j))
    {t' : ℝ} (ht : x 0 < t') (ht' : t' < 1) (hq' : q = singleBid t') {a b : Fin 3}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (habc : ∀ j, j = 0 ∨ j = a ∨ j = b) (hab : x b < x a) {v : ℕ → ℝ}
    (hv : v 0 = 0) :
    (x a < t' → dutchPayoff top (Function.update σ 0 (claimAt q hq (σ 0))) 0 v =
        dutchPayoff top σ 0 v) ∧
      (t' < x a → x b < t' →
        dutchPayoff top (Function.update σ 0 (claimAt q hq (σ 0))) 0 v = v 1 - q) ∧
      (t' < x b → dutchPayoff top (Function.update σ 0 (claimAt q hq (σ 0))) 0 v = 0) := by
  have hIcc : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1 := fun j => ⟨(hx j).1.le, (hx j).2.le⟩
  have htm : t' ∈ Set.Icc (0 : ℝ) 1 := ⟨(hx 0).1.le.trans ht.le, ht'.le⟩
  have hq0 : 0 < q := hq' ▸ singleBid_pos ⟨(hx 0).1.trans ht, ht'⟩
  refine ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h1 => ?_⟩
  · rcases lt_or_gt_of_ne (hne 0 a ha0.symm) with h3 | h3
    · have hp : singleBid (x a) ≤ q := hq' ▸ (singleBid_strictMono (hIcc a) htm h1).le
      rcases lt_or_gt_of_ne (hne 0 b hb0.symm) with h4 | h4
      · obtain ⟨hE, hs, -⟩ := same_first_sale hx (c := 0)
          (fun j => by rcases habc j with h | h | h <;> tauto) hab h4 h
        exact payoff_deviation_same hq hE hs (Or.inr hp) v
      · obtain ⟨hE, hs, -⟩ := same_first_sale hx (b := 0) (c := b)
          (fun j => by rcases habc j with h | h | h <;> tauto) h3 h4 h
        exact payoff_deviation_same hq hE hs (Or.inr hp) v
    · obtain ⟨hE, hs, -⟩ := same_first_sale hx habc h3 hab h
      exact payoff_deviation_same hq hE hs (Or.inl rfl) v
  · have hp : q < singleBid (x a) := hq' ▸ singleBid_strictMono htm (hIcc a) h1
    rcases lt_or_gt_of_ne (hne 0 b hb0.symm) with h4 | h4
    · obtain ⟨-, hs, hle, -⟩ := same_first_sale hx (c := 0)
        (fun j => by rcases habc j with h | h | h <;> tauto) hab h4 h
      exact payoff_deviation_low hq hq0 ha0 hp hs
        (hq' ▸ singleBid_strictMono (hIcc b) htm h2) hle v
    · obtain ⟨-, hs, hle, -⟩ := same_first_sale hx (b := 0) (c := b)
        (fun j => by rcases habc j with h | h | h <;> tauto) (ht.trans h1) h4 h
      exact payoff_deviation_low hq hq0 ha0 hp hs
        (hq' ▸ singleBid_strictMono (hIcc 0) htm ht) hle v
  · have hp : q < singleBid (x a) := hq' ▸ singleBid_strictMono htm (hIcc a) (h1.trans hab)
    obtain ⟨-, hs, -, ⟨d, hd, hdq⟩, hown⟩ := same_first_sale hx (c := 0)
      (fun j => by rcases habc j with h | h | h <;> tauto) hab (ht.trans h1) h
    exact payoff_deviation_high hq hq0 ha0 hp hs
      (hq' ▸ singleBid_strictMono htm (hIcc b) h1) hd (by rw [hown d hd hdq]; exact hb0) hdq hv

/-! ### The gain -/

/-- The values of the two rivals lie in `U` and in `V`. -/
def rivalBox (U V : Set ℝ) : Set (Fin 3 → ℝ) := {x | x 1 ∈ U ∧ x 2 ∈ V}

theorem measurableSet_rivalBox {U V : Set ℝ} (hU : MeasurableSet U) (hV : MeasurableSet V) :
    MeasurableSet (rivalBox U V) :=
  (measurable_pi_apply 1 hU).inter (measurable_pi_apply 2 hV)

theorem unitLaw_Ioo {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    unitLaw.real (Set.Ioo a b) = b - a := by
  have h1 : Set.Ioo a b ⊆ Set.Icc 0 1 := fun x hx => ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩
  rw [measureReal_def, unitLaw, Measure.restrict_apply measurableSet_Ioo,
    Set.inter_eq_left.2 h1, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.2 hab)]

/-- The probability of a box, in the opinion of bidder `0`. -/
theorem post_rivalBox (t : ℝ) {U V : Set ℝ} (hU : MeasurableSet U) (hV : MeasurableSet V) :
    (unitSignals.post 0 t).real (rivalBox U V) = unitLaw.real U * unitLaw.real V := by
  have := isProbabilityMeasure_unitLaw
  have h1 : unitSignals.post 0 t =
      (Measure.pi fun _ : Fin 3 => unitLaw).map fun x => Function.update x 0 t := rfl
  have h2 : (fun x : Fin 3 → ℝ => Function.update x 0 t) ⁻¹' rivalBox U V =
      Set.univ.pi ![Set.univ, U, V] := by
    ext x
    simp [rivalBox, Fin.forall_fin_succ, Function.update]
  rw [measureReal_def, h1, Measure.map_apply measurable_update_left
    (measurableSet_rivalBox hU hV), h2, Measure.pi_pi, Fin.prod_univ_three]
  simp [measureReal_def]

/-- The payoff of the deviation for given values, as a sum: the payoff without deviation, a loss
`β(t') - β(t)` if one rival has a value above `t'` and the other one a value below `t`, and a gain
`t - β(t')` if the values of the rivals are above `t'` and between `t` and `t'`. -/
theorem deviation_sum {x : Fin 3 → ℝ} (hx : ∀ j, x j ∈ Set.Ioo (0 : ℝ) 1)
    (hne : ∀ i j, i ≠ j → x i ≠ x j) (h : SameDutchOutcome top σ fun j => singleStrategy (x j))
    {t' : ℝ} (ht : x 0 < t') (ht' : t' < 1) (hq' : q = singleBid t') (h1 : x 1 ≠ t')
    (h2 : x 2 ≠ t') :
    dutchPayoff top (Function.update σ 0 (claimAt q hq (σ 0))) 0
        (totalValue (singleValue (x 0)).1) =
      dutchPayoff top σ 0 (totalValue (singleValue (x 0)).1) +
        ((singleBid (x 0) - q) *
          ((rivalBox (Set.Ioo t' 1) (Set.Ioo 0 (x 0))).indicator (fun _ => 1) x +
            (rivalBox (Set.Ioo 0 (x 0)) (Set.Ioo t' 1)).indicator (fun _ => 1) x) +
        (x 0 - q) *
          ((rivalBox (Set.Ioo t' 1) (Set.Ioo (x 0) t')).indicator (fun _ => 1) x +
            (rivalBox (Set.Ioo (x 0) t') (Set.Ioo t' 1)).indicator (fun _ => 1) x)) := by
  classical
  have hv0 : totalValue (singleValue (x 0)).1 0 = 0 := totalValue_zero _
  have hv1 : totalValue (singleValue (x 0)).1 1 = x 0 := by
    rw [singleValue, totalValue_single, clip_of_mem ⟨(hx 0).1.le, (hx 0).2.le⟩]
    rfl
  have hbase := same_payoff hx hne h
  have h01 := hne 0 1 (by decide)
  have h02 := hne 0 2 (by decide)
  have hx1 := hx 1
  have hx2 := hx 2
  have key : ∀ a b : Fin 3, a ≠ 0 → b ≠ 0 → (∀ j, j = 0 ∨ j = a ∨ j = b) → x b < x a → _ :=
    fun a b ha hb hj hlt => deviation_cases hq hx hne h ht ht' hq' ha hb hj hlt hv0
  have hI : ∀ U V : Set ℝ, (rivalBox U V).indicator (fun _ => (1 : ℝ)) x =
      if x 1 ∈ U ∧ x 2 ∈ V then 1 else 0 := fun U V => by
    by_cases h : x 1 ∈ U ∧ x 2 ∈ V
    · rw [Set.indicator_of_mem (show x ∈ rivalBox U V from h)]
      simp only [h, and_self, ↓reduceIte]
    · rw [Set.indicator_of_notMem (show x ∉ rivalBox U V from h)]
      simp only [h, ↓reduceIte]
  simp only [hI, Set.mem_Ioo]
  rcases lt_or_gt_of_ne (hne 1 2 (by decide)) with h12 | h12
  · obtain ⟨k1, k2, k3⟩ := key 2 1 (by decide) (by decide) (by decide) h12
    rcases lt_or_gt_of_ne h2 with h4 | h4
    · rw [k1 h4]
      simp [not_lt.2 h4.le, not_lt.2 (h12.trans h4).le]
    · rcases lt_or_gt_of_ne h1 with h5 | h5
      · rw [k2 h4 h5, hbase, hv1]
        rcases lt_or_gt_of_ne h01 with h6 | h6
        · simp [h4, h5, h6, hx1.1, hx2.2, not_lt.2 h5.le, not_lt.2 h6.le,
            not_lt.2 (h6.trans h12).le]
        · simp [h4, h6, hx1.1, hx2.2, not_lt.2 h5.le, not_lt.2 h6.le]
      · rw [k3 h5, hbase]
        simp [not_lt.2 h4.le, not_lt.2 h5.le, not_lt.2 (ht.trans h4).le,
          not_lt.2 (ht.trans h5).le]
  · obtain ⟨k1, k2, k3⟩ := key 1 2 (by decide) (by decide) (by decide) h12
    rcases lt_or_gt_of_ne h1 with h4 | h4
    · rw [k1 h4]
      simp [not_lt.2 h4.le, not_lt.2 (h12.trans h4).le]
    · rcases lt_or_gt_of_ne h2 with h5 | h5
      · rw [k2 h4 h5, hbase, hv1]
        rcases lt_or_gt_of_ne h02 with h6 | h6
        · simp [h4, h5, h6, hx2.1, hx1.2, not_lt.2 h5.le, not_lt.2 h6.le,
            not_lt.2 (h6.trans h12).le]
        · simp [h4, h6, hx2.1, hx1.2, not_lt.2 h5.le, not_lt.2 h6.le]
      · rw [k3 h5, hbase]
        simp [not_lt.2 h4.le, not_lt.2 h5.le, not_lt.2 (ht.trans h4).le,
          not_lt.2 (ht.trans h5).le]

/-- For a type `t` slightly above `1 / 2` the expected gain with `t' = 3 / 4` is positive. -/
theorem deviation_gain_pos {t : ℝ} (ht : t ∈ Set.Ioo (1 / 2 : ℝ) (51 / 100)) :
    0 < (singleBid t - singleBid (3 / 4)) * ((1 - 3 / 4) * t + t * (1 - 3 / 4)) +
      (t - singleBid (3 / 4)) * ((1 - 3 / 4) * (3 / 4 - t) + (3 / 4 - t) * (1 - 3 / 4)) := by
  obtain ⟨h1, h2⟩ := ht
  have hq : singleBid (3 / 4) = 3 / 10 := by norm_num [singleBid]
  have hb : t * singleBid t = t ^ 2 * (3 - 2 * t) / (3 * (2 - t)) := by
    unfold singleBid; ring
  have h3 : 9 / 40 - 3 / 4 * t + t ^ 2 < t * singleBid t := by
    rw [hb, lt_div_iff₀ (by linarith)]
    nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2), mul_pos (sub_pos.2 h1) (by linarith : 0 < t)]
  rw [hq]
  nlinarith [h3]

/-- **"Any equilibrium in the discriminatory auction is equivalent to an equilibrium in the
multiunit Dutch auction"** (Krishna, p. 187) **is false**, and so is the claim of p. 180 that with
private values the information available in the open auction is irrelevant. Two units, three bidders
with single-unit demand and independent uniform values: the strategy `β` is an equilibrium of the
discriminatory auction. No equilibrium `σ` of the multiunit Dutch auction, in whatever way the
strategies react to the history, has almost surely the same outcomes, i.e. the same numbers of
units and the same payments. -/
theorem claim_13_dutch_printed_false (top : ℝ) :
    ((discriminatory (Fin 3) 2).privateGame unitSignals fun _ => singleValue).IsBNE
        (fun _ => singleStrategy) ∧
      ∀ σ : Fin 3 → ℝ → ClockStrategy (Fin 3) 2,
        (dutchGame top unitSignals (privateValue fun _ => singleValue)).IsBNE σ →
          ¬ ∀ᵐ x ∂unitSignals.prior, SameDutchOutcome top (playAt σ x) fun j =>
            singleStrategy (x j) := by
  classical
  refine ⟨singleUnit_isBNE, fun σ hσ hsame => ?_⟩
  have := isProbabilityMeasure_unitLaw
  have : NullSingletonClass unitLaw := by unfold unitLaw; infer_instance
  have hpost := unitSignals.post_spec 0
  have hprior : unitSignals.prior = Measure.pi fun _ : Fin 3 => unitLaw := rfl
  -- almost surely all values are inside `(0, 1)`, different from each other and from `3 / 4`
  have hae1 : ∀ᵐ r ∂unitLaw, r ∈ Set.Ioo (0 : ℝ) 1 ∧ r ≠ 3 / 4 := by
    have h1 : ∀ᵐ r ∂unitLaw, r ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
    filter_upwards [h1, Measure.ae_ne unitLaw 0, Measure.ae_ne unitLaw 1,
      Measure.ae_ne unitLaw (3 / 4)] with r h2 h3 h4 h5
    exact ⟨⟨lt_of_le_of_ne h2.1 h3.symm, lt_of_le_of_ne h2.2 h4⟩, h5⟩
  have hae2 : ∀ᵐ x ∂unitSignals.prior, ∀ j, x j ∈ Set.Ioo (0 : ℝ) 1 ∧ x j ≠ 3 / 4 := by
    rw [hprior, ae_all_iff]
    exact fun j => (measurePreserving_eval (fun _ : Fin 3 => unitLaw) j).quasiMeasurePreserving.ae
      hae1
  have hae3 : ∀ᵐ x ∂unitSignals.prior, ∀ i j, i ≠ j → x i ≠ x j := by
    rw [hprior]
    simp only [ae_all_iff]
    exact fun i j hij => ae_ne_of_ne (fun _ : Fin 3 => unitLaw) hij
  have hall := hsame.and (hae2.and hae3)
  -- the same in the opinion of almost every type of bidder `0`
  have hK : ∀ᵐ t ∂unitLaw, ∀ᵐ x ∂(unitSignals.post 0 t),
      SameDutchOutcome top (playAt σ x) (fun j => singleStrategy (x j)) ∧
        (∀ j, x j ∈ Set.Ioo (0 : ℝ) 1 ∧ x j ≠ 3 / 4) ∧ ∀ i j, i ≠ j → x i ≠ x j := by
    rw [← hpost.average] at hall
    have h1 := Measure.ae_ae_of_ae_bind (unitSignals.post 0).aemeasurable hall
    rwa [hprior, (measurePreserving_eval (fun _ : Fin 3 => unitLaw) 0).map_eq] at h1
  -- choose a type slightly above `1 / 2`
  obtain ⟨t, ht, htK⟩ : ∃ t ∈ Set.Ioo (1 / 2 : ℝ) (51 / 100), ∀ᵐ x ∂(unitSignals.post 0 t),
      SameDutchOutcome top (playAt σ x) (fun j => singleStrategy (x j)) ∧
        (∀ j, x j ∈ Set.Ioo (0 : ℝ) 1 ∧ x j ≠ 3 / 4) ∧ ∀ i j, i ≠ j → x i ≠ x j := by
    by_contra hno
    have h1 : unitLaw (Set.Ioo (1 / 2 : ℝ) (51 / 100)) = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hK] with r hr hmem
      exact hno ⟨r, hmem, hr⟩
    have h2 := unitLaw_Ioo (a := 1 / 2) (b := 51 / 100) (by norm_num) (by norm_num) (by norm_num)
    rw [measureReal_def, h1] at h2
    norm_num at h2
  have htq : t < 3 / 4 := by linarith [ht.2]
  have hq : 0 ≤ singleBid (3 / 4) := singleBid_nonneg (by norm_num)
  set P := unitSignals.post 0 t with hP
  have hPp : IsProbabilityMeasure P := hpost.markov.isProbabilityMeasure t
  have hown : ∀ᵐ x ∂P, x 0 = t := hpost.own t
  -- the payoff without deviation
  set E : Set (Fin 3 → ℝ) := {x | x 1 < t ∨ x 2 < t} with hE
  have hEm : MeasurableSet E := (measurableSet_lt (measurable_pi_apply 1) measurable_const).union
    (measurableSet_lt (measurable_pi_apply 2) measurable_const)
  have hEi : ∀ x, E.indicator (fun _ => t - singleBid t) x =
      if x 1 < t ∨ x 2 < t then t - singleBid t else 0 := fun x => by
    by_cases h : x 1 < t ∨ x 2 < t
    · rw [Set.indicator_of_mem (show x ∈ E from h)]
      simp only [h, ↓reduceIte]
    · rw [Set.indicator_of_notMem (show x ∉ E from h)]
      simp only [h, ↓reduceIte]
  have hF0 : (fun x => (dutchGame top unitSignals (privateValue fun _ => singleValue)).devPayoff
      σ 0 (σ 0 t) x) =ᵐ[P] E.indicator fun _ => t - singleBid t := by
    filter_upwards [htK, hown] with x hx h0
    have h1 : Function.update (playAt σ x) 0 (σ 0 t) = playAt σ x := by
      rw [← h0]; exact playAt_update_self σ 0 x
    change dutchPayoff top (Function.update (playAt σ x) 0 (σ 0 t)) 0
      (totalValue (singleValue (x 0)).1) = _
    rw [h1, same_payoff (fun j => (hx.2.1 j).1) hx.2.2 hx.1, h0, ← hEi]
  set R : Set ℝ → Set ℝ → (Fin 3 → ℝ) → ℝ := fun U V => (rivalBox U V).indicator fun _ => 1
    with hR
  have hF1 : (fun x => (dutchGame top unitSignals (privateValue fun _ => singleValue)).devPayoff
      σ 0 (claimAt (singleBid (3 / 4)) hq (σ 0 t)) x) =ᵐ[P] fun x =>
        E.indicator (fun _ => t - singleBid t) x +
          ((singleBid t - singleBid (3 / 4)) *
            (R (Set.Ioo (3 / 4) 1) (Set.Ioo 0 t) x + R (Set.Ioo 0 t) (Set.Ioo (3 / 4) 1) x) +
          (t - singleBid (3 / 4)) *
            (R (Set.Ioo (3 / 4) 1) (Set.Ioo t (3 / 4)) x +
              R (Set.Ioo t (3 / 4)) (Set.Ioo (3 / 4) 1) x)) := by
    filter_upwards [htK, hown] with x hx h0
    have h1 := deviation_sum (top := top) (σ := playAt σ x) hq (fun j => (hx.2.1 j).1) hx.2.2 hx.1
      (t' := 3 / 4) (by rw [h0]; exact htq) (by norm_num) rfl (hx.2.1 1).2 (hx.2.1 2).2
    rw [same_payoff (fun j => (hx.2.1 j).1) hx.2.2 hx.1, h0] at h1
    have h2 : playAt σ x 0 = σ 0 t := by rw [← h0]; rfl
    rw [h2] at h1
    change dutchPayoff top (Function.update (playAt σ x) 0 _) 0
      (totalValue (singleValue (x 0)).1) = _
    rw [h0, h1, ← hEi]
  have hRi : ∀ U V, MeasurableSet U → MeasurableSet V → Integrable (R U V) P := fun U V hU hV =>
    (integrable_const _).indicator (measurableSet_rivalBox hU hV)
  have hRv : ∀ U V, MeasurableSet U → MeasurableSet V → ∫ x, R U V x ∂P =
      unitLaw.real U * unitLaw.real V := fun U V hU hV => by
    rw [hR, integral_indicator_const _ (measurableSet_rivalBox hU hV), hP, post_rivalBox t hU hV,
      smul_eq_mul, mul_one]
  have i1 := hRi _ _ (measurableSet_Ioo (a := (3 / 4 : ℝ)) (b := 1)) (measurableSet_Ioo (a := 0)
    (b := t))
  have i2 := hRi _ _ (measurableSet_Ioo (a := 0) (b := t)) (measurableSet_Ioo (a := (3 / 4 : ℝ))
    (b := 1))
  have i3 := hRi _ _ (measurableSet_Ioo (a := (3 / 4 : ℝ)) (b := 1)) (measurableSet_Ioo (a := t)
    (b := 3 / 4))
  have i4 := hRi _ _ (measurableSet_Ioo (a := t) (b := 3 / 4)) (measurableSet_Ioo
    (a := (3 / 4 : ℝ)) (b := 1))
  have s1 : Integrable (fun x => (singleBid t - singleBid (3 / 4)) *
      (R (Set.Ioo (3 / 4) 1) (Set.Ioo 0 t) x + R (Set.Ioo 0 t) (Set.Ioo (3 / 4) 1) x)) P :=
    (i1.add i2).const_mul _
  have s2 : Integrable (fun x => (t - singleBid (3 / 4)) *
      (R (Set.Ioo (3 / 4) 1) (Set.Ioo t (3 / 4)) x +
        R (Set.Ioo t (3 / 4)) (Set.Ioo (3 / 4) 1) x)) P :=
    (i3.add i4).const_mul _
  have s12 : Integrable (fun x => (singleBid t - singleBid (3 / 4)) *
      (R (Set.Ioo (3 / 4) 1) (Set.Ioo 0 t) x + R (Set.Ioo 0 t) (Set.Ioo (3 / 4) 1) x) +
        (t - singleBid (3 / 4)) * (R (Set.Ioo (3 / 4) 1) (Set.Ioo t (3 / 4)) x +
          R (Set.Ioo t (3 / 4)) (Set.Ioo (3 / 4) 1) x)) P := s1.add s2
  have s0 : Integrable (E.indicator fun _ => t - singleBid t) P :=
    (integrable_const _).indicator hEm
  have hle := hσ 0 t (claimAt (singleBid (3 / 4)) hq (σ 0 t))
  unfold IncompleteGame.interim at hle
  change ∫ x, _ ∂P ≤ ∫ x, _ ∂P at hle
  rw [integral_congr_ae hF0, integral_congr_ae hF1,
    integral_add s0 s12, integral_add s1 s2, integral_const_mul,
    integral_const_mul, integral_add i1 i2, integral_add i3 i4,
    hRv _ _ measurableSet_Ioo measurableSet_Ioo, hRv _ _ measurableSet_Ioo measurableSet_Ioo,
    hRv _ _ measurableSet_Ioo measurableSet_Ioo, hRv _ _ measurableSet_Ioo measurableSet_Ioo,
    unitLaw_Ioo (a := 3 / 4) (b := 1) (by norm_num) (by norm_num) le_rfl,
    unitLaw_Ioo (a := 0) (b := t) le_rfl (by linarith [ht.1]) (by linarith),
    unitLaw_Ioo (a := t) (b := 3 / 4) (by linarith [ht.1]) htq.le (by norm_num), sub_zero] at hle
  linarith [deviation_gain_pos ht]

end Krishna.MultiunitPrivate
