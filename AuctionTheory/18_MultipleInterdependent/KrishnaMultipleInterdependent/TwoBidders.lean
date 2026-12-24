/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultipleInterdependent.PairedUnits
import KrishnaMultiunitPrivate.AusubelEquilibrium

/-!
# Proposition 18.2: two bidders in the Vickrey and Ausubel auctions

Krishna, *Auction Theory*, §18.1.2, pp. 256-258.

* `breakEvenBids`: the bid vectors `β^i(x^i)` of the proof of Proposition 18.2.
* `proposition_18_2_strategy`, `proposition_18_2`: under the multiunit single crossing condition
  these bids are an ex post equilibrium of the Vickrey auction for two bidders, and every way to
  break ties gives an efficient allocation. No bid vector whatsoever gives a higher payoff, at any
  signals. `proposition_18_2_game` is the statement for the game of incomplete information.
* `claim_18_ausubel`: reducing the demand from `k` to `k - 1` units at the price `β_k^i(x^i)` is an
  efficient ex post equilibrium of the Ausubel auction. The deviations are all strategies that
  depend on the public history of the clock in any way. `claim_18_ausubel_game` is the game.
-/

namespace Krishna.MultipleInterdependent

open Krishna.Foundations Krishna.EnglishEfficiency Krishna.MultiunitPrivate

variable {K : ℕ} {V : MultiunitValuations (Fin 2) K}

/-- **The strategies `β^i`** (Krishna, p. 257): with the signal `t` bidder `i` bids the vector
`(β_1^i(t), …, β_K^i(t))`. -/
noncomputable def breakEvenBids (hV : V.SingleCrossing) (hzero : ∀ i k, V.v i k 0 = 0) (i : Fin 2)
    (t : Set.Icc (0 : ℝ) (V.ω i)) : BidVec K :=
  ⟨fun k => unitBid V i k t, unitBid_antitone hV hzero i t.2, fun k => unitBid_nonneg i k t⟩

/-- The signs of the profits on the units that are won and lost with the bids `β`. -/
theorem breakEvenBids_signs (hV : V.SingleCrossing) (hzero : ∀ i k, V.v i k 0 = 0)
    (x : ∀ j, Set.Icc (0 : ℝ) (V.ω j)) (i : Fin 2) {S : Finset (Fin 2 × Fin K)}
    (hS : IsWinning (fun j => (breakEvenBids hV hzero j (x j)).1) S) :
    (∀ k : Fin K, (k : ℕ) < units S i → 0 ≤ V.marginals (fun j => (x j : ℝ)) i k -
      competing (fun j => (breakEvenBids hV hzero j (x j)).1) i (Fin.rev k)) ∧
    ∀ k : Fin K, units S i ≤ (k : ℕ) → V.marginals (fun j => (x j : ℝ)) i k -
      competing (fun j => (breakEvenBids hV hzero j (x j)).1) i (Fin.rev k) ≤ 0 := by
  have hx : (fun j => (x j : ℝ)) ∈ V.box := ⟨fun j => (x j).2.1, fun j => (x j).2.2⟩
  obtain ⟨j, hij⟩ : ∃ j : Fin 2, i ≠ j := (exists_ne i).imp fun _ h => h.symm
  have hb : ∀ j, Antitone (breakEvenBids hV hzero j (x j)).1 := fun j => (breakEvenBids _ _ _ _).2.1
  constructor
  · intro k hk
    have h := hS.competing_le hb hk
    rw [competing_two hb hij] at h ⊢
    exact sub_nonneg.2 ((unitBid_wins hV hzero hij k hx).1 h).1
  · intro k hk
    have h := hS.le_competing hb hk
    rw [competing_two hb hij] at h ⊢
    exact sub_nonpos.2 (unitBid_loses hV hzero hij k hx h)

/-- The payoff from `β`, at true signals `x`, is the greatest sum of profits that bidder `i` can
have by winning some number `m` of units at the prices given by the other's bids. -/
theorem breakEvenBids_optimal (hV : V.SingleCrossing) (hzero : ∀ i k, V.v i k 0 = 0)
    (x : ∀ j, Set.Icc (0 : ℝ) (V.ω j)) (i : Fin 2) (m : ℕ) :
    totalValue (fun k => V.marginals (fun j => (x j : ℝ)) i k -
      competing (fun j => (breakEvenBids hV hzero j (x j)).1) i (Fin.rev k)) m ≤
      (vickrey (Fin 2) K).payoff (fun j => (breakEvenBids hV hzero j (x j)).1) i
        (totalValue (V.marginals (fun j => (x j : ℝ)) i)) := by
  rw [vickrey_payoff_eq]
  refine le_tieAverage fun S hS => ?_
  obtain ⟨h1, h2⟩ := breakEvenBids_signs hV hzero x i hS
  exact totalValue_le_of_sign h1 h2 m

/-- With the bids `β` every winning set gives an efficient allocation (Krishna, p. 258). -/
theorem breakEvenBids_efficient (hV : V.SingleCrossing) (hzero : ∀ i k, V.v i k 0 = 0)
    (x : ∀ j, Set.Icc (0 : ℝ) (V.ω j)) {S : Finset (Fin 2 × Fin K)}
    (hS : IsWinning (fun j => (breakEvenBids hV hzero j (x j)).1) S) :
    IsEfficientAlloc (V.marginals fun j => (x j : ℝ)) (units S) := by
  have hx : (fun j => (x j : ℝ)) ∈ V.box := ⟨fun j => (x j).2.1, fun j => (x j).2.2⟩
  have hb : ∀ j, Antitone (breakEvenBids hV hzero j (x j)).1 := fun j => (breakEvenBids _ _ _ _).2.1
  have hsum : ∑ i, units S i = K := (sum_units S).trans hS.card
  rw [isEfficientAlloc_iff (V.marginals_antitone hx) fun j k => V.v_nonneg j k hx]
  refine ⟨firstUnits K (units S), ⟨?_, ?_⟩, funext fun i => units_firstUnits (units_le S i)⟩
  · rw [card_firstUnits (units_le S), hsum]
  · rintro ⟨i, k⟩ hc ⟨j, l⟩ hd
    rw [mem_firstUnits] at hc hd
    simp only [not_lt] at hc hd
    by_cases hij : i = j
    · subst hij
      exact V.marginals_antitone hx i (Fin.le_def.2 (hc.le.trans hd))
    · have hs : units S i + units S j = K := by
        refine Eq.trans ?_ hsum
        rw [Fin.sum_univ_two]
        have : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      -- the last unit that `i` wins
      have hi := units_le S i
      set m : Fin K := ⟨units S i - 1, by omega⟩ with hm
      have h1 := hS.competing_le hb (i := i) (k := m) (by simp only [hm]; omega)
      rw [competing_two hb hij] at h1
      have h2 := ((unitBid_wins hV hzero hij m hx).1 h1).2
      refine (V.marginals_antitone hx j (Fin.le_def.2 ?_)).trans
        (h2.trans (V.marginals_antitone hx i (Fin.le_def.2 ?_)))
      · rw [Fin.val_rev]
        simp only [hm]
        omega
      · simp only [hm]
        omega

/-- **Proposition 18.2** (Krishna, pp. 256-258), with the strategies. There are two bidders, and the
valuations satisfy the multiunit single crossing condition and vanish at the zero signals. At all
signals `x`, no bidder `i` gains in the Vickrey auction by submitting any other bids `c` when both
follow `β`, and every winning set gives an efficient allocation. -/
theorem proposition_18_2_strategy (hV : V.SingleCrossing) (hzero : ∀ i k, V.v i k 0 = 0)
    (x : ∀ j, Set.Icc (0 : ℝ) (V.ω j)) :
    (∀ i, ∀ c : Fin K → ℝ, (vickrey (Fin 2) K).payoff
        (Function.update (fun j => (breakEvenBids hV hzero j (x j)).1) i c) i
          (totalValue (V.marginals (fun j => (x j : ℝ)) i)) ≤
      (vickrey (Fin 2) K).payoff (fun j => (breakEvenBids hV hzero j (x j)).1) i
          (totalValue (V.marginals (fun j => (x j : ℝ)) i))) ∧
    ∀ S, IsWinning (fun j => (breakEvenBids hV hzero j (x j)).1) S →
      IsEfficientAlloc (V.marginals fun j => (x j : ℝ)) (units S) := by
  refine ⟨fun i c => ?_, fun S hS => breakEvenBids_efficient hV hzero x hS⟩
  rw [vickrey_payoff_eq]
  refine tieAverage_le fun S _ => ?_
  rw [competing_update]
  exact breakEvenBids_optimal hV hzero x i _

/-- **Proposition 18.2** (Krishna, p. 256). Suppose that there are two bidders and the valuations
satisfy the multiunit single crossing condition (and vanish at the zero signals). Then there are
strategies, functions of the own signal, that are an ex post equilibrium of the Vickrey multiunit
auction and always lead to an efficient allocation. -/
theorem proposition_18_2 (hV : V.SingleCrossing) (hzero : ∀ i k, V.v i k 0 = 0) :
    ∃ β : ∀ i : Fin 2, Set.Icc (0 : ℝ) (V.ω i) → BidVec K, ∀ x : ∀ j, Set.Icc (0 : ℝ) (V.ω j),
      (∀ i, ∀ c : BidVec K, (vickrey (Fin 2) K).payoff
          (fun j => (Function.update (playAt β x) i c j).1) i
            (totalValue (V.marginals (fun j => (x j : ℝ)) i)) ≤
        (vickrey (Fin 2) K).payoff (fun j => (β j (x j)).1) i
            (totalValue (V.marginals (fun j => (x j : ℝ)) i))) ∧
      ∀ S, IsWinning (fun j => (β j (x j)).1) S →
        IsEfficientAlloc (V.marginals fun j => (x j : ℝ)) (units S) := by
  refine ⟨breakEvenBids hV hzero, fun x => ⟨fun i c => ?_,
    (proposition_18_2_strategy hV hzero x).2⟩⟩
  refine le_trans (le_of_eq ?_) ((proposition_18_2_strategy hV hzero x).1 i c.1)
  congr 1
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h, playAt]

/-- The hypotheses of Proposition 18.2 hold for `v_k^i(x) = (K + 1 - k) x_i + x_j / 2`. -/
theorem proposition_18_2_instance (K : ℕ) :
    ∃ V : MultiunitValuations (Fin 2) K, V.SingleCrossing ∧ ∀ i k, V.v i k 0 = 0 := by
  obtain ⟨V, h1, h2, -⟩ := multiunit_instance (Fin 2) K
  exact ⟨V, h1, h2⟩

/-! ### The games of incomplete information -/

/-- The equilibrium bids are measurable functions of the signal. -/
theorem measurable_breakEvenBids (hV : V.SingleCrossing) (hzero : ∀ i k, V.v i k 0 = 0)
    (i : Fin 2) : Measurable (breakEvenBids hV hzero i) := by
  refine Measurable.subtype_mk (measurable_pi_iff.2 fun k => Monotone.measurable ?_)
  exact fun s t hst => (unitBid_strictMono hV hzero i k).monotoneOn s.2 t.2 hst

/-- Bounds for the equilibrium payoffs. -/
theorem breakEvenBids_bounds (hV : V.SingleCrossing) (hzero : ∀ i k, V.v i k 0 = 0)
    (x : ∀ j, Set.Icc (0 : ℝ) (V.ω j)) (i : Fin 2) :
    0 ≤ (vickrey (Fin 2) K).payoff (fun j => (breakEvenBids hV hzero j (x j)).1) i
        (totalValue (V.marginals (fun j => (x j : ℝ)) i)) ∧
      (vickrey (Fin 2) K).payoff (fun j => (breakEvenBids hV hzero j (x j)).1) i
        (totalValue (V.marginals (fun j => (x j : ℝ)) i)) ≤ totalValue (V.marginals V.ω i) K := by
  have hx : (fun j => (x j : ℝ)) ∈ V.box := ⟨fun j => (x j).2.1, fun j => (x j).2.2⟩
  have hω : V.ω ∈ V.box := ⟨fun j => (V.ω_pos j).le, le_rfl⟩
  constructor
  · have := breakEvenBids_optimal hV hzero x i 0
    rwa [totalValue_zero] at this
  · rw [vickrey_payoff_eq]
    refine tieAverage_le fun S _ => Finset.sum_le_sum fun k _ => ?_
    have h1 : 0 ≤ competing (fun j => (breakEvenBids hV hzero j (x j)).1) i (Fin.rev k) :=
      competing_nonneg (fun j => (breakEvenBids hV hzero j (x j)).2.2) i _
    have h2 := V.v_mono i k hx hω hx.2
    have h3 := V.v_nonneg i k hω
    simp only [k.2, ↓reduceIte, MultiunitValuations.marginals]
    split_ifs
    · linarith
    · exact h3

/-- The equilibrium payoffs are measurable. -/
theorem measurable_breakEvenBids_payoff (hV : V.SingleCrossing) (hzero : ∀ i k, V.v i k 0 = 0)
    (i : Fin 2) : Measurable fun x : ∀ j, Set.Icc (0 : ℝ) (V.ω j) =>
      (vickrey (Fin 2) K).payoff (fun j => (breakEvenBids hV hzero j (x j)).1) i
        (totalValue (V.marginals (fun j => (x j : ℝ)) i)) :=
  vickrey_isMeasurable.payoff i (measurable_pi_iff.2 fun j => measurable_subtype_coe.comp
    ((measurable_breakEvenBids hV hzero j).comp (measurable_pi_apply j)))
    fun n => (measurable_totalValue n).comp
      ((measurable_pi_apply i).comp V.measurable_marginals)

/-- **Proposition 18.2** (Krishna, p. 256) in the sense of Appendix F: whatever the joint
distribution of the signals, `β` is an ex post equilibrium of the Vickrey auction. -/
theorem proposition_18_2_game (hV : V.SingleCrossing) (hzero : ∀ i k, V.v i k 0 = 0)
    (S : SignalStructure fun j => Set.Icc (0 : ℝ) (V.ω j)) :
    ((vickrey (Fin 2) K).game S fun i x =>
      totalValue (V.marginals (fun j => (x j : ℝ)) i)).IsExPost (breakEvenBids hV hzero) := by
  refine noRegret_isExPost (C := fun i _ => totalValue (V.marginals V.ω i) K) (fun i x c => ?_)
    (measurable_breakEvenBids_payoff hV hzero) (fun i x => (breakEvenBids_bounds hV hzero x i).1)
    fun i x => (breakEvenBids_bounds hV hzero x i).2
  refine le_trans (le_of_eq ?_) ((proposition_18_2_strategy hV hzero x).1 i c.1)
  change (vickrey (Fin 2) K).payoff _ i _ = _
  congr 1
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h, playAt]

/-! ### The Ausubel auction -/

/-- **p. 258** (Krishna). With two bidders the Ausubel open ascending price auction has an efficient
ex post equilibrium: at a price of zero both demand all units, and bidder `i` with the signal `x^i`
reduces the demand from `k` to `k - 1` units at the price `β_k^i(x^i)`, whatever happens. No
strategy `σ`, however it reacts to the history of the clock, gives bidder `i` a higher payoff at
any signals, and every way to ration at the last price is efficient. -/
theorem claim_18_ausubel (hK : 0 < K) (hV : V.SingleCrossing) (hzero : ∀ i k, V.v i k 0 = 0)
    (x : ∀ j, Set.Icc (0 : ℝ) (V.ω j)) :
    (∀ i, ∀ σ : ClockStrategy (Fin 2) K, ausubelPayoff
        (Function.update (fun j => constStrategy (breakEvenBids hV hzero j (x j))) i σ) i
          (totalValue (V.marginals (fun j => (x j : ℝ)) i)) ≤
      ausubelPayoff (fun j => constStrategy (breakEvenBids hV hzero j (x j))) i
          (totalValue (V.marginals (fun j => (x j : ℝ)) i))) ∧
    ∀ S ∈ ascendingSales fun j => constStrategy (breakEvenBids hV hzero j (x j)),
      IsEfficientAlloc (V.marginals fun j => (x j : ℝ)) (units S) := by
  constructor
  · intro i σ
    rw [claim_12_ausubel hK]
    refine saleAverage_le (ascendingSales_nonempty hK _) fun S hS => ?_
    rw [ausubelPay_eq (y := fun j => breakEvenBids hV hzero j (x j))
      (fun j hj => Function.update_of_ne hj _ _) hS hK]
    change _ - totalValue _ _ ≤ _
    rw [totalValue_sub_totalValue]
    exact breakEvenBids_optimal hV hzero x i _
  · intro S hS
    rw [(ascending_const hK _).1, mem_winningSets] at hS
    exact breakEvenBids_efficient hV hzero x hS

/-- **p. 258** (Krishna) in the sense of Appendix F: these strategies are an ex post equilibrium of
the Ausubel auction as a game of incomplete information. -/
theorem claim_18_ausubel_game (hK : 0 < K) (hV : V.SingleCrossing) (hzero : ∀ i k, V.v i k 0 = 0)
    (S : SignalStructure fun j => Set.Icc (0 : ℝ) (V.ω j)) :
    (ausubelGame S fun i x => totalValue (V.marginals (fun j => (x j : ℝ)) i)).IsExPost
      fun i t => constStrategy (breakEvenBids hV hzero i t) := by
  have hpay : ∀ i (x : ∀ j, Set.Icc (0 : ℝ) (V.ω j)),
      (ausubelGame S fun i x => totalValue (V.marginals (fun j => (x j : ℝ)) i)).payoff i
        (playAt (fun i t => constStrategy (breakEvenBids hV hzero i t)) x) x =
      (vickrey (Fin 2) K).payoff (fun j => (breakEvenBids hV hzero j (x j)).1) i
        (totalValue (V.marginals (fun j => (x j : ℝ)) i)) := fun i x =>
    claim_12_ausubel hK (fun j => breakEvenBids hV hzero j (x j)) i _
  refine noRegret_isExPost (C := fun i _ => totalValue (V.marginals V.ω i) K)
    (fun i x σ => (claim_18_ausubel hK hV hzero x).1 i σ) (fun i => ?_) (fun i x => ?_)
    fun i x => ?_
  · simp only [hpay]
    exact measurable_breakEvenBids_payoff hV hzero i
  · rw [hpay]
    exact (breakEvenBids_bounds hV hzero x i).1
  · rw [hpay]
    exact (breakEvenBids_bounds hV hzero x i).2

end Krishna.MultipleInterdependent
