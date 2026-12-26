/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.UnitClock

/-!
# The multiunit Dutch, English and Ausubel auctions

Krishna, *Auction Theory*, §12.2 (pp. 179-182).

A strategy (`ClockStrategy`) gives after every public history the prices at which the bidder plans
to give up (ascending auctions) or to buy (Dutch auction) his units, as long as nothing else
happens. It can depend on everything that has been observed.

* **English auction**: the price rises from `0`, and demands fall, until at most `K` units are
  demanded. If demand falls from above `K` to below `K` at the last price, because several units
  are given up at the same time, the missing units go to claims given up at this price, chosen at
  random. All units are sold at the last price.
* **Ausubel auction**: the same clock, but whenever the residual supply facing a bidder increases,
  he is sold the additional units at the current price.
* **Dutch auction**: the price falls from `top`, and units are sold at the price at which they are
  claimed, until all `K` units are sold. If more units are claimed at the last price than are
  left, the claims to be honoured are chosen at random.

The outcome equivalences of p. 180 hold for any values: if every bidder follows a bid vector, the
sets of winning claims are those of the sealed-bid auction, with the same probabilities, and so
are the payments: `claim_12_english`, `claim_12_ausubel`, `claim_12_dutch`. `ausubelPay_eq` is the
key fact on the Ausubel auction, for arbitrary strategies of bidder `i`.
-/

namespace Krishna.MultiunitPrivate

open Krishna.Foundations

variable {ι : Type*} {K : ℕ}

/-! ### Strategies and sales -/

variable (ι K) in
/-- A strategy in a clock auction: after every public history, the vector of prices at which the
bidder plans to give up (ascending clock) or to buy (descending clock) his units if nothing else
happens. -/
abbrev ClockStrategy := UnitClock ι K → BidVec K

/-- The strategy of behaving according to the bid vector `b` whatever happens (Krishna, p. 180). -/
def constStrategy (b : BidVec K) : ClockStrategy ι K := fun _ => b

/-- The plans of the bidders in an ascending auction. -/
def ascendingPlan (σ : ι → ClockStrategy ι K) (s : UnitClock ι K) (c : ι × Fin K) : ℝ :=
  (σ c.1 s).1 c.2

/-- The state of the descending auction in terms of prices. The clock of `UnitClock` measures the
negative of the price. -/
def UnitClock.mirror (s : UnitClock ι K) : UnitClock ι K :=
  ⟨fun c => (s.exit c).map fun z => -z, -s.price⟩

/-- The plans of the bidders in a descending auction, in terms of the negative of the price. -/
def descendingPlan (σ : ι → ClockStrategy ι K) (s : UnitClock ι K) (c : ι × Fin K) : ℝ :=
  -(σ c.1 s.mirror).1 c.2

/-- The expectation of `f S` when the set `S` of winning claims is drawn from `W` with equal
probabilities. -/
noncomputable def saleAverage (W : Finset (Finset (ι × Fin K))) (f : Finset (ι × Fin K) → ℝ) : ℝ :=
  (W.card : ℝ)⁻¹ * ∑ S ∈ W, f S

theorem saleAverage_congr {W : Finset (Finset (ι × Fin K))} {f g : Finset (ι × Fin K) → ℝ}
    (h : ∀ S ∈ W, f S = g S) : saleAverage W f = saleAverage W g := by
  rw [saleAverage, saleAverage, Finset.sum_congr rfl h]

theorem saleAverage_le {W : Finset (Finset (ι × Fin K))} (hW : W.Nonempty)
    {f : Finset (ι × Fin K) → ℝ} {a : ℝ} (h : ∀ S ∈ W, f S ≤ a) : saleAverage W f ≤ a := by
  have hc : (0 : ℝ) < W.card := by exact_mod_cast Finset.card_pos.2 hW
  have h1 : ∑ S ∈ W, f S ≤ W.card * a := by
    have := Finset.sum_le_card_nsmul W f a h
    rwa [nsmul_eq_mul] at this
  rw [saleAverage, inv_mul_le_iff₀ hc]
  exact h1

theorem saleAverage_eq {W : Finset (Finset (ι × Fin K))} (hW : W.Nonempty)
    {f : Finset (ι × Fin K) → ℝ} {a : ℝ} (h : ∀ S ∈ W, f S = a) : saleAverage W f = a := by
  have hc : (W.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 hW).ne'
  rw [saleAverage_congr h, saleAverage, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hc, one_mul]

variable [Fintype ι]

/-- The tie rule of the sealed-bid auctions as an average over the sets of winning bids. -/
theorem tieAverage_eq_saleAverage (b : ι → Fin K → ℝ) (f : Finset (ι × Fin K) → ℝ) :
    tieAverage b f = saleAverage (winningSets b) f := rfl

/-! ### Ascending auctions -/

/-- The state of an ascending auction after `t` events. The price starts at `0`. -/
noncomputable def ascendingPath (σ : ι → ClockStrategy ι K) (t : ℕ) : UnitClock ι K :=
  clockPath (ascendingPlan σ) (clockStart ι K 0) t

/-- The number of events in an ascending auction: it ends when at most `K` units are demanded. -/
noncomputable def ascendingEnd (σ : ι → ClockStrategy ι K) : ℕ :=
  stopRound (ascendingPlan σ) (clockStart ι K 0) K

open Classical in
/-- The possible sets of winning claims in an ascending auction: `K` claims that include all those
that are still open at the end and otherwise only claims given up at the last price. -/
noncomputable def ascendingSales (σ : ι → ClockStrategy ι K) : Finset (Finset (ι × Fin K)) :=
  Finset.univ.filter fun S => S.card = K ∧
    openClaims (ascendingPath σ (ascendingEnd σ)) ⊆ S ∧
      S ⊆ openClaims (ascendingPath σ (ascendingEnd σ - 1))

theorem mem_ascendingSales {σ : ι → ClockStrategy ι K} {S : Finset (ι × Fin K)} :
    S ∈ ascendingSales σ ↔ S.card = K ∧
      openClaims (ascendingPath σ (ascendingEnd σ)) ⊆ S ∧
        S ⊆ openClaims (ascendingPath σ (ascendingEnd σ - 1)) := by
  simp [ascendingSales]

/-- The price at which an ascending auction ends. -/
noncomputable def endPrice (σ : ι → ClockStrategy ι K) : ℝ :=
  (ascendingPath σ (ascendingEnd σ)).price

theorem zero_lt_ascendingEnd [Nontrivial ι] (hK : 0 < K) (σ : ι → ClockStrategy ι K) :
    0 < ascendingEnd σ := by
  refine stopRound_pos _ _ ?_
  rw [openClaims_start, Finset.card_univ]
  exact succ_le_card_bids hK

/-- There is always a possible set of winning claims. -/
theorem ascendingSales_nonempty [Nontrivial ι] (hK : 0 < K) (σ : ι → ClockStrategy ι K) :
    (ascendingSales σ).Nonempty := by
  have h0 := zero_lt_ascendingEnd hK σ
  have h1 := stopRound_spec (ascendingPlan σ) (clockStart ι K 0) K
  have h2 := lt_card_of_lt_stopRound (ascendingPlan σ) (clockStart ι K 0) (m := K)
    (t := ascendingEnd σ - 1) (Nat.sub_lt h0 Nat.one_pos)
  obtain ⟨S, hS1, hS2, hS3⟩ := Finset.exists_subsuperset_card_eq
    (openClaims_path_anti (ascendingPlan σ) (clockStart ι K 0) (Nat.sub_le (ascendingEnd σ) 1))
    h1 h2.le
  exact ⟨S, mem_ascendingSales.2 ⟨hS3, hS1, hS2⟩⟩

variable [DecidableEq ι]

/-- **The English auction** (Krishna, p. 180): the expected profit of bidder `i` if `n` units are
worth `v n` to him. All units are sold at the price at which the auction ends. -/
noncomputable def englishPayoff (σ : ι → ClockStrategy ι K) (i : ι) (v : ℕ → ℝ) : ℝ :=
  saleAverage (ascendingSales σ) fun S => v (units S i) - units S i * endPrice σ

/-- Krishna, pp. 181-182: the units that bidder `i` has clinched in the state `s`: the residual
supply, that is, `K` less the number of units claimed by the others. -/
noncomputable def clinched (s : UnitClock ι K) (i : ι) : ℕ :=
  K - (rivalWins (openClaims s) i).card

/-- **The Ausubel auction** (Krishna, pp. 180-181): the payment of bidder `i` if he gets `n` units
in the end. At every event he is sold the units by which the residual supply facing him increases,
at the price of this event. At the last event he is sold what is missing to `n`. -/
noncomputable def ausubelPay (σ : ι → ClockStrategy ι K) (i : ι) (n : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (ascendingEnd σ - 1), (ascendingPath σ (t + 1)).price *
      ((clinched (ascendingPath σ (t + 1)) i : ℝ) - clinched (ascendingPath σ t) i) +
    endPrice σ * ((n : ℝ) - clinched (ascendingPath σ (ascendingEnd σ - 1)) i)

/-- The expected profit of bidder `i` in the Ausubel auction if `n` units are worth `v n` to
him. -/
noncomputable def ausubelPayoff (σ : ι → ClockStrategy ι K) (i : ι) (v : ℕ → ℝ) : ℝ :=
  saleAverage (ascendingSales σ) fun S => v (units S i) - ausubelPay σ i (units S i)

theorem rivalWins_mono {S T : Finset (ι × Fin K)} (h : S ⊆ T) (i : ι) :
    rivalWins S i ⊆ rivalWins T i := fun _ hc =>
  Finset.mem_filter.2 ⟨Finset.mem_univ _, h (Finset.mem_filter.1 hc).2⟩

/-- **p. 182** (Krishna): a clinched unit is won: whatever happens in the remainder of the auction,
bidder `i` gets at least the units that he has clinched before the last event. -/
theorem clinched_le_units {σ : ι → ClockStrategy ι K} {S : Finset (ι × Fin K)}
    (hS : S ∈ ascendingSales σ) (i : ι) {t : ℕ} (ht : t < ascendingEnd σ) :
    clinched (ascendingPath σ t) i ≤ units S i := by
  obtain ⟨hc, -, h2⟩ := mem_ascendingSales.1 hS
  have h3 := openClaims_path_anti (ascendingPlan σ) (clockStart ι K 0)
    (show t ≤ ascendingEnd σ - 1 by omega)
  have h4 := Finset.card_le_card (rivalWins_mono (h2.trans h3) i)
  have h5 := card_rivalWins S i
  rw [hc] at h5
  change K - (rivalWins (openClaims (ascendingPath σ t)) i).card ≤ _
  change _ ≤ (rivalWins (openClaims (ascendingPath σ t)) i).card at h4
  omega

/-- In the course of the auction (until the last event) a bidder still demands more units than he
has clinched. -/
theorem clinched_lt_units_open {σ : ι → ClockStrategy ι K} (i : ι) {t : ℕ}
    (ht : t < ascendingEnd σ) (hpos : 0 < clinched (ascendingPath σ t) i) :
    clinched (ascendingPath σ t) i < units (openClaims (ascendingPath σ t)) i := by
  have h1 := lt_card_of_lt_stopRound (ascendingPlan σ) (clockStart ι K 0) ht
  have h2 := card_rivalWins (openClaims (ascendingPath σ t)) i
  unfold clinched at hpos ⊢
  change K < (openClaims (ascendingPath σ t)).card at h1
  omega

/-- The increase of the total value over units with the same marginal value. -/
theorem totalValue_sub_of_const {g : Fin K → ℝ} {p : ℝ} {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ K)
    (h : ∀ k : Fin K, m ≤ (k : ℕ) → (k : ℕ) < n → g k = p) :
    totalValue g n - totalValue g m = p * ((n : ℝ) - m) := by
  induction n, hmn using Nat.le_induction with
  | base => ring
  | succ n hmn ih =>
    have h1 := totalValue_succ g ⟨n, hn⟩
    have h2 := ih (Nat.le_of_succ_le hn) fun k hk hk' => h k hk (Nat.lt_succ_of_lt hk')
    rw [h ⟨n, hn⟩ hmn (Nat.lt_succ_self n)] at h1
    simp only at h1
    push_cast
    linarith

variable [Nontrivial ι]

/-- At the start nothing is clinched. -/
theorem clinched_start (p : ℝ) (i : ι) : clinched (clockStart ι K p) i = 0 := by
  have h : rivalWins (openClaims (clockStart ι K p)) i = Finset.univ := by
    ext c; simp [rivalWins, openClaims_start]
  rw [clinched, h, Finset.card_univ]
  exact Nat.sub_eq_zero_of_le (le_card_rivalBids i)

/-- The price of unit `k`: if the others follow the bid vectors `y` and at the event `t + 1` the
number of their open claims falls from at least `K - k` to less, then this happens at the price
`c_{K-k}`. -/
theorem competing_eq_price {σ : ι → ClockStrategy ι K} {y : ι → BidVec K} {i : ι}
    (hσ : ∀ j, j ≠ i → σ j = constStrategy (y j)) (k : Fin K) {t : ℕ}
    (h1 : K - k ≤ (rivalWins (openClaims (ascendingPath σ t)) i).card)
    (h2 : (rivalWins (openClaims (ascendingPath σ (t + 1))) i).card < K - k) :
    competing (fun j => (y j).1) i (Fin.rev k) = (ascendingPath σ (t + 1)).price := by
  have hc := fun t => clockPath_const (plan := ascendingPlan σ) (s₀ := clockStart ι K 0)
    (J := {c | c.1 ≠ i}) (y := fun c => (y c.1).1 c.2)
    (fun s c hc => by rw [ascendingPlan, hσ c.1 hc]; rfl) (fun c _ => (y c.1).2.2 c.2)
    (fun c _ => by rw [openClaims_start]; exact Finset.mem_univ c) t
  have hk := k.2
  have hrev : ((Fin.rev k : Fin K) : ℕ) + 1 = K - k := by rw [Fin.val_rev]; omega
  have hcard : ((Fin.rev k : Fin K) : ℕ) + 1 ≤ Fintype.card ({j // j ≠ i} × Fin K) :=
    (Nat.succ_le_of_lt (Fin.rev k).2).trans (le_card_rivalBids i)
  refine orderStat_eq_of_card (by omega) hcard ?_ ?_
  · rw [hrev]
    refine h1.trans (Finset.card_le_card fun c hco => ?_)
    have hco' := (Finset.mem_filter.1 hco).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    by_cases hcn : (c.1.1, c.2) ∈ openClaims (ascendingPath σ (t + 1))
    · exact (hc (t + 1)).1 (c.1.1, c.2) c.1.2 hcn
    · exact ((hc t).2.1 (c.1.1, c.2) c.1.2 hco' hcn).ge
  · rw [hrev]
    refine lt_of_le_of_lt (Finset.card_le_card fun c hco => ?_) h2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    by_contra hcn
    exact absurd ((hc (t + 1)).2.2 (c.1.1, c.2) c.1.2 hcn).1
      (not_le.2 (Finset.mem_filter.1 hco).2)

/-- **p. 181** (Krishna): the pricing rule of the Ausubel auction is that of the Vickrey auction. If
the others follow the bid vectors `y`, then whatever strategy bidder `i` follows, if he gets `n`
units he pays `c_K + ⋯ + c_{K-n+1}`, where `c` is the vector of competing bids at `y`. -/
theorem ausubelPay_eq {σ : ι → ClockStrategy ι K} {y : ι → BidVec K} {i : ι}
    (hσ : ∀ j, j ≠ i → σ j = constStrategy (y j)) {S : Finset (ι × Fin K)}
    (hS : S ∈ ascendingSales σ) (hK : 0 < K) :
    ausubelPay σ i (units S i) = (vickrey ι K).pay (fun j => (y j).1) i (units S i) := by
  set g : Fin K → ℝ := fun k => competing (fun j => (y j).1) i (Fin.rev k) with hg
  have hle : ∀ t, clinched (ascendingPath σ t) i ≤ K := fun t => Nat.sub_le _ _
  have hmono : ∀ t, clinched (ascendingPath σ t) i ≤ clinched (ascendingPath σ (t + 1)) i :=
    fun t => Nat.sub_le_sub_left (Finset.card_le_card (rivalWins_mono
      (openClaims_step_subset (ascendingPlan σ) (ascendingPath σ t)) i)) K
  have hsum : ∀ m, ∑ t ∈ Finset.range m, (ascendingPath σ (t + 1)).price *
      ((clinched (ascendingPath σ (t + 1)) i : ℝ) - clinched (ascendingPath σ t) i) =
        totalValue g (clinched (ascendingPath σ m) i) := by
    intro m
    induction m with
    | zero =>
      rw [show ascendingPath σ 0 = clockStart ι K 0 from rfl, clinched_start, totalValue_zero,
        Finset.sum_range_zero]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, ← totalValue_sub_of_const (g := g) (hmono m) (hle _)]
      · ring
      · intro k h1 h2
        unfold clinched at h1 h2
        exact competing_eq_price hσ k (by omega) (by omega)
  have h0 := zero_lt_ascendingEnd hK σ
  have hcl := clinched_le_units hS i (Nat.sub_lt h0 Nat.one_pos)
  obtain ⟨hc, h2, -⟩ := mem_ascendingSales.1 hS
  have h3 := Finset.card_le_card (rivalWins_mono h2 i)
  have h4 := card_rivalWins S i
  rw [hc] at h4
  have hend : ascendingEnd σ - 1 + 1 = ascendingEnd σ := by omega
  rw [ausubelPay, hsum, endPrice, ← totalValue_sub_of_const (g := g) hcl (units_le S i)]
  · change _ = totalValue g (units S i)
    ring
  · intro k h5 h6
    unfold clinched at h5
    rw [← hend]
    refine competing_eq_price hσ k (by omega) ?_
    rw [hend]
    omega

omit [DecidableEq ι] in
/-- If every bidder follows a bid vector, the possible sets of winning claims in the ascending
auction are the sets of winning bids of the sealed-bid auctions, and the price at the end is the
highest losing bid. -/
theorem ascending_const (hK : 0 < K) (b : ι → BidVec K) :
    ascendingSales (fun j => constStrategy (b j)) = winningSets (fun j => (b j).1) ∧
      endPrice (fun j => constStrategy (b j)) = clearingPrice fun j => (b j).1 := by
  set σ : ι → ClockStrategy ι K := fun j => constStrategy (b j) with hσ
  have h0 := zero_lt_ascendingEnd hK σ
  have hend : ascendingEnd σ - 1 + 1 = ascendingEnd σ := by omega
  have h1 : (openClaims (ascendingPath σ (ascendingEnd σ))).card ≤ K :=
    stopRound_spec (ascendingPlan σ) (clockStart ι K 0) K
  have h2 : K < (openClaims (ascendingPath σ (ascendingEnd σ - 1))).card :=
    lt_card_of_lt_stopRound (ascendingPlan σ) (clockStart ι K 0) (Nat.sub_lt h0 Nat.one_pos)
  obtain ⟨h3, h4⟩ := clockPath_const_all (plan := ascendingPlan σ) (p := 0)
    (y := fun c => (b c.1).1 c.2) (fun s c => rfl) (fun c => (b c.1).2.2 c.2)
    (t := ascendingEnd σ - 1) (Finset.card_pos.1 (lt_of_le_of_lt (Nat.zero_le K) h2))
  rw [hend] at h3 h4
  have h3' : openClaims (ascendingPath σ (ascendingEnd σ - 1)) =
      Finset.univ.filter fun c : ι × Fin K => endPrice σ ≤ (b c.1).1 c.2 := by
    ext c; rw [Finset.mem_filter]; exact (h3 c).trans (by simp [endPrice, ascendingPath])
  have h4' : openClaims (ascendingPath σ (ascendingEnd σ)) =
      Finset.univ.filter fun c : ι × Fin K => endPrice σ < (b c.1).1 c.2 := by
    ext c; rw [Finset.mem_filter]; exact (h4 c).trans (by simp [endPrice, ascendingPath])
  rw [h3'] at h2
  rw [h4'] at h1
  constructor
  · ext S
    rw [mem_ascendingSales, mem_winningSets, h3', h4',
      isWinning_iff_of_threshold (b := fun j => (b j).1) h1 h2.le]
    simp only [Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  · exact (orderStat_eq_of_card (by omega) (succ_le_card_bids hK) h2 (Nat.lt_succ_of_le h1)).symm

/-- **p. 180** (Krishna): the multiunit English auction is outcome equivalent to the uniform-price
auction. If the bidders behave according to the bid vectors `b`, the same sets of claims win with
the same probabilities as in the sealed-bid auction, at the same price; so payoffs are equal
whatever the units are worth. -/
theorem claim_12_english (hK : 0 < K) (b : ι → BidVec K) (i : ι) (v : ℕ → ℝ) :
    englishPayoff (fun j => constStrategy (b j)) i v =
      (uniformPrice ι K).payoff (fun j => (b j).1) i v := by
  obtain ⟨h1, h2⟩ := ascending_const hK b
  rw [englishPayoff, h1, h2]
  rfl

/-- **p. 180** (Krishna): the Ausubel auction is outcome equivalent to the Vickrey auction. -/
theorem claim_12_ausubel (hK : 0 < K) (b : ι → BidVec K) (i : ι) (v : ℕ → ℝ) :
    ausubelPayoff (fun j => constStrategy (b j)) i v =
      (vickrey ι K).payoff (fun j => (b j).1) i v := by
  obtain ⟨h1, -⟩ := ascending_const hK b
  rw [ausubelPayoff, saleAverage_congr fun S hS => by
    rw [ausubelPay_eq (y := b) (fun j _ => rfl) hS hK], h1]
  rfl

/-! ### The Dutch auction -/


/-- The state of the Dutch auction with starting price `top` after `t` purchases, in terms of the
negative of the price. -/
noncomputable def descendingPath (top : ℝ) (σ : ι → ClockStrategy ι K) (t : ℕ) : UnitClock ι K :=
  clockPath (descendingPlan σ) (clockStart ι K (-top)) t

/-- The number of events in the Dutch auction: it ends when at least `K` units have been claimed,
that is, when at most `N K - K` claims are left. -/
noncomputable def descendingEnd (top : ℝ) (σ : ι → ClockStrategy ι K) : ℕ :=
  stopRound (descendingPlan σ) (clockStart ι K (-top)) (Fintype.card (ι × Fin K) - K)

open Classical in
/-- The possible sets of winning claims in the Dutch auction: `K` claims that include all units
bought before the last price and otherwise only units claimed at the last price. -/
noncomputable def dutchSales (top : ℝ) (σ : ι → ClockStrategy ι K) :
    Finset (Finset (ι × Fin K)) :=
  Finset.univ.filter fun S => S.card = K ∧
    (openClaims (descendingPath top σ (descendingEnd top σ - 1)))ᶜ ⊆ S ∧
      S ⊆ (openClaims (descendingPath top σ (descendingEnd top σ)))ᶜ

omit [Nontrivial ι] in
theorem mem_dutchSales {top : ℝ} {σ : ι → ClockStrategy ι K} {S : Finset (ι × Fin K)} :
    S ∈ dutchSales top σ ↔ S.card = K ∧
      (∀ c, c ∉ openClaims (descendingPath top σ (descendingEnd top σ - 1)) → c ∈ S) ∧
        ∀ c ∈ S, c ∉ openClaims (descendingPath top σ (descendingEnd top σ)) := by
  classical
  simp [dutchSales, Finset.subset_iff]

/-- The price at which the unit of claim `c` was bought. -/
noncomputable def purchasePrice (top : ℝ) (σ : ι → ClockStrategy ι K) (c : ι × Fin K) : ℝ :=
  -((descendingPath top σ (descendingEnd top σ)).exit c).getD 0

/-- What bidder `i` pays in the Dutch auction if the claims in `S` win: every unit is paid at the
price at which it was bought. -/
noncomputable def dutchPay (top : ℝ) (σ : ι → ClockStrategy ι K)
    (S : Finset (ι × Fin K)) (i : ι) : ℝ := ∑ c ∈ S with c.1 = i, purchasePrice top σ c

/-- **The multiunit Dutch auction** (Krishna, pp. 179-180): the expected profit of bidder `i` if `n`
units are worth `v n` to him. -/
noncomputable def dutchPayoff (top : ℝ) (σ : ι → ClockStrategy ι K) (i : ι)
    (v : ℕ → ℝ) : ℝ :=
  saleAverage (dutchSales top σ) fun S => v (units S i) - dutchPay top σ S i

omit [DecidableEq ι] [Nontrivial ι] in
theorem zero_lt_descendingEnd [Nonempty ι] (hK : 0 < K) (top : ℝ) (σ : ι → ClockStrategy ι K) :
    0 < descendingEnd top σ := by
  refine stopRound_pos _ _ ?_
  rw [openClaims_start, Finset.card_univ]
  have h : K ≤ Fintype.card (ι × Fin K) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.le_mul_of_pos_left K Fintype.card_pos
  omega

omit [Nontrivial ι] in
/-- There is always a possible set of winning claims. -/
theorem dutchSales_nonempty [Nonempty ι] (hK : 0 < K) (top : ℝ) (σ : ι → ClockStrategy ι K) :
    (dutchSales top σ).Nonempty := by
  classical
  have h0 := zero_lt_descendingEnd hK top σ
  have h1 := stopRound_spec (descendingPlan σ) (clockStart ι K (-top))
    (Fintype.card (ι × Fin K) - K)
  have h2 := lt_card_of_lt_stopRound (descendingPlan σ) (clockStart ι K (-top))
    (t := descendingEnd top σ - 1) (Nat.sub_lt h0 Nat.one_pos)
  have h : K ≤ Fintype.card (ι × Fin K) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.le_mul_of_pos_left K Fintype.card_pos
  have h3 : (openClaims (descendingPath top σ (descendingEnd top σ - 1)))ᶜ ⊆
      (openClaims (descendingPath top σ (descendingEnd top σ)))ᶜ :=
    Finset.compl_subset_compl.2 (openClaims_path_anti (descendingPlan σ)
      (clockStart ι K (-top)) (Nat.sub_le (descendingEnd top σ) 1))
  obtain ⟨S, hS1, hS2, hS3⟩ := Finset.exists_subsuperset_card_eq (n := K) h3
    (by rw [Finset.card_compl]; unfold descendingPath; omega)
    (by rw [Finset.card_compl]; unfold descendingPath descendingEnd; omega)
  refine ⟨S, ?_⟩
  simp only [dutchSales, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hS3, hS1, hS2⟩

omit [Fintype ι] [Nontrivial ι] in
/-- For a winning set, the sum of bidder `i`'s winning bids is the sum of his highest bids. -/
theorem IsWinning.sum_own {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j))
    {S : Finset (ι × Fin K)} (hS : IsWinning b S) (i : ι) :
    ∑ c ∈ S with c.1 = i, b c.1 c.2 = totalValue (b i) (units S i) := by
  have hu := units_le S i
  have h1 : ∑ c ∈ S with c.1 = i, b c.1 c.2 = ∑ k ∈ wonUnits S i, b i k := by
    refine (Finset.sum_bij (fun k _ => (i, k)) (fun k hk => ?_) (fun k _ l _ h => ?_)
      (fun c hc => ?_) fun k _ => rfl).symm
    · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hk).2, rfl⟩
    · exact (Prod.ext_iff.1 h).2
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hc
      subst h2
      exact ⟨c.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩, rfl⟩
  have h2 : IsTop (b i) (wonUnits S i) := fun s hs t ht =>
    hS.le (i, s) (Finset.mem_filter.1 hs).2 (i, t)
      fun h => ht (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have h3 : IsTop (b i) (Finset.univ.filter fun k : Fin K => (k : ℕ) < units S i) :=
    fun s hs t ht => hb i (Fin.le_def.2 (by
      have := (Finset.mem_filter.1 hs).2
      have : ¬ (t : ℕ) < units S i := fun h => ht (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      omega))
  have h4 : (Finset.univ.filter fun k : Fin K => (k : ℕ) < units S i).card =
      (wonUnits S i).card := by
    rw [card_wonUnits, Fin.card_filter_val_lt]; omega
  rw [h1, totalValue_eq_sum_filter]
  exact le_antisymm (h3.sum_le (Or.inl h4.symm)) (h2.sum_le (Or.inl h4))

omit [Nontrivial ι] in
/-- If every bidder follows a bid vector with bids up to the starting price, the possible sets of
winning claims in the Dutch auction are the sets of winning bids of the sealed-bid auctions, and
each unit is bought at the bid for it. -/
theorem dutch_const [Nonempty ι] (hK : 0 < K) {top : ℝ} (b : ι → BidVec K)
    (htop : ∀ j k, (b j).1 k ≤ top) :
    dutchSales top (fun j => constStrategy (b j)) = winningSets (fun j => (b j).1) ∧
      ∀ S ∈ dutchSales top (fun j => constStrategy (b j)), ∀ c ∈ S,
        purchasePrice top (fun j => constStrategy (b j)) c = (b c.1).1 c.2 := by
  set σ : ι → ClockStrategy ι K := fun j => constStrategy (b j) with hσ
  have h0 := zero_lt_descendingEnd hK top σ
  have hend : descendingEnd top σ - 1 + 1 = descendingEnd top σ := by omega
  have h1 : (openClaims (descendingPath top σ (descendingEnd top σ))).card ≤
      Fintype.card (ι × Fin K) - K := stopRound_spec (descendingPlan σ) (clockStart ι K (-top)) _
  have h2 : Fintype.card (ι × Fin K) - K <
      (openClaims (descendingPath top σ (descendingEnd top σ - 1))).card :=
    lt_card_of_lt_stopRound (descendingPlan σ) (clockStart ι K (-top)) (Nat.sub_lt h0 Nat.one_pos)
  have hN : K ≤ Fintype.card (ι × Fin K) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.le_mul_of_pos_left K Fintype.card_pos
  obtain ⟨h3, h4⟩ := clockPath_const_all (plan := descendingPlan σ) (p := -top)
    (y := fun c => -(b c.1).1 c.2) (fun s c => rfl) (fun c => neg_le_neg (htop c.1 c.2))
    (t := descendingEnd top σ - 1) (Finset.card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) h2))
  rw [hend] at h3 h4
  set q := (descendingPath top σ (descendingEnd top σ)).price with hq
  have h3' : ∀ c, c ∉ openClaims (descendingPath top σ (descendingEnd top σ - 1)) ↔
      -q < (b c.1).1 c.2 := fun c => by
    rw [descendingPath, h3 c]
    change ¬ q ≤ _ ↔ _
    rw [not_le]
    exact neg_lt
  have h4' : ∀ c, c ∉ openClaims (descendingPath top σ (descendingEnd top σ)) ↔
      -q ≤ (b c.1).1 c.2 := fun c => by
    rw [descendingPath, h4 c]
    change ¬ q < _ ↔ _
    rw [not_lt]
    exact neg_le
  classical
  have h5 : (Finset.univ.filter fun c : ι × Fin K => -q < (b c.1).1 c.2).card ≤ K := by
    have : (Finset.univ.filter fun c : ι × Fin K => -q < (b c.1).1 c.2) =
        (openClaims (descendingPath top σ (descendingEnd top σ - 1)))ᶜ := by
      ext c; rw [Finset.mem_compl, h3']; simp
    rw [this, Finset.card_compl]
    omega
  have h6 : K ≤ (Finset.univ.filter fun c : ι × Fin K => -q ≤ (b c.1).1 c.2).card := by
    have : (Finset.univ.filter fun c : ι × Fin K => -q ≤ (b c.1).1 c.2) =
        (openClaims (descendingPath top σ (descendingEnd top σ)))ᶜ := by
      ext c; rw [Finset.mem_compl, h4']; simp
    rw [this, Finset.card_compl]
    omega
  refine ⟨?_, fun S hS c hc => ?_⟩
  · ext S
    rw [mem_dutchSales, mem_winningSets,
      isWinning_iff_of_threshold (b := fun j => (b j).1) h5 h6]
    simp only [h3', h4']
  · have hcn := (mem_dutchSales.1 hS).2.2 c hc
    have := ((clockPath_const (J := Set.univ) (plan := descendingPlan σ)
      (s₀ := clockStart ι K (-top)) (y := fun c => -(b c.1).1 c.2) (fun s c _ => rfl)
      (fun c _ => neg_le_neg (htop c.1 c.2))
      (fun c _ => by rw [openClaims_start]; exact Finset.mem_univ c)
      (descendingEnd top σ)).2.2 c trivial hcn).2
    change ((descendingPath top σ (descendingEnd top σ)).exit c) = _ at this
    rw [purchasePrice, this, Option.getD_some, neg_neg]

omit [Nontrivial ι] in
/-- **p. 180** (Krishna): the multiunit Dutch auction is outcome equivalent to the discriminatory
auction. If the bidders behave according to the bid vectors `b`, buying the `k`-th unit when the
price reaches `b_k`, the same sets of claims win with the same probabilities as in the sealed-bid
auction, and everybody pays the same. The starting price must be at least as high as all bids. -/
theorem claim_12_dutch [Nonempty ι] (hK : 0 < K) {top : ℝ} (b : ι → BidVec K)
    (htop : ∀ j k, (b j).1 k ≤ top) (i : ι) (v : ℕ → ℝ) :
    dutchPayoff top (fun j => constStrategy (b j)) i v =
      (discriminatory ι K).payoff (fun j => (b j).1) i v := by
  obtain ⟨h1, h2⟩ := dutch_const hK b htop
  rw [dutchPayoff, saleAverage_congr (g := fun S =>
    v (units S i) - (discriminatory ι K).pay (fun j => (b j).1) i (units S i)) fun S hS => ?_, h1]
  · rfl
  · have hS' : IsWinning (fun j => (b j).1) S := mem_winningSets.1 (h1 ▸ hS)
    congr 1
    change dutchPay top _ S i = totalValue (b i).1 (units S i)
    rw [← hS'.sum_own (fun j => (b j).2.1) i, dutchPay]
    exact Finset.sum_congr rfl fun c hc => h2 S hS c (Finset.mem_filter.1 hc).1

end Krishna.MultiunitPrivate
