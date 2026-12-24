/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.IncompleteInformation
import KrishnaPrivateValues.Auctions

/-!
# Strategic equivalence; the Dutch auction

Krishna, *Auction Theory*, §1.1 and §1.3 (pp. 2, 4-5).

* `StrategicallyEquivalent G H` (footnote 2, p. 4): the two games have the same normal form except
  for duplicate strategies. That is, the actions of each player in the two games are matched, each
  action having at least one match, and matched profiles give everybody the same payoffs at all
  signals. It is an equivalence relation, and matched strategies are Bayesian-Nash equilibria of
  both games or of neither (`StrategicallyEquivalent.isBNE_iff`).
* The Dutch auction as a clock game. The price falls continuously from `top` to `0`. While nobody
  has claimed the object a bidder learns nothing, so his strategy is the set of prices at which he
  would claim it (`DutchPlan`, a closed set, so that there is a first such price). The auction ends
  at the first price at which somebody claims the object, and it goes to one of those who do, with
  equal probability, at that price.
* `claim_1_a`: the Dutch auction is strategically equivalent to the first-price sealed-bid auction
  with bids up to `top`, in which staying out is allowed. The values may be private or
  interdependent and the signals may have any joint distribution.
-/

namespace Krishna.PrivateValues

open MeasureTheory Krishna.Foundations

/-! ### Strategic equivalence -/

variable {ι : Type*} [DecidableEq ι] {A B C X : ι → Type*} [∀ i, MeasurableSpace (X i)]

omit [DecidableEq ι] in
variable (G : IncompleteGame A X) (H : IncompleteGame B X) (R : ∀ i, A i → B i → Prop) in
/-- `R i` matches the actions of player `i` in the games `G` and `H`: every action has a match, and
matched profiles give the same payoffs. -/
structure IsMatching : Prop where
  signals : G.signals = H.signals
  left : ∀ i a, ∃ b, R i a b
  right : ∀ i b, ∃ a, R i a b
  payoff : ∀ i a b x, (∀ j, R j (a j) (b j)) → G.payoff i a x = H.payoff i b x

/-- **Strategic equivalence** (Krishna, footnote 2, p. 4): the two games have the same normal form
except for duplicate strategies. -/
def StrategicallyEquivalent (G : IncompleteGame A X) (H : IncompleteGame B X) : Prop :=
  ∃ R : ∀ i, A i → B i → Prop, IsMatching G H R

omit [DecidableEq ι] in
theorem StrategicallyEquivalent.refl (G : IncompleteGame A X) : StrategicallyEquivalent G G :=
  ⟨fun _ a b => a = b, rfl, fun _ a => ⟨a, rfl⟩, fun _ a => ⟨a, rfl⟩,
    fun _ _ _ _ h => by rw [funext h]⟩

omit [DecidableEq ι] in
theorem StrategicallyEquivalent.symm {G : IncompleteGame A X} {H : IncompleteGame B X}
    (h : StrategicallyEquivalent G H) : StrategicallyEquivalent H G := by
  obtain ⟨R, hR⟩ := h
  exact ⟨fun i b a => R i a b, hR.signals.symm, hR.right, hR.left,
    fun i b a x hab => (hR.payoff i a b x hab).symm⟩

omit [DecidableEq ι] in
theorem StrategicallyEquivalent.trans {G : IncompleteGame A X} {H : IncompleteGame B X}
    {K : IncompleteGame C X} (h : StrategicallyEquivalent G H) (h' : StrategicallyEquivalent H K) :
    StrategicallyEquivalent G K := by
  obtain ⟨R, hR⟩ := h
  obtain ⟨Q, hQ⟩ := h'
  refine ⟨fun i a c => ∃ b, R i a b ∧ Q i b c, hR.signals.trans hQ.signals, fun i a => ?_,
    fun i c => ?_, fun i a c x hac => ?_⟩
  · obtain ⟨b, hb⟩ := hR.left i a
    obtain ⟨c, hc⟩ := hQ.left i b
    exact ⟨c, b, hb, hc⟩
  · obtain ⟨b, hb⟩ := hQ.right i c
    obtain ⟨a, ha⟩ := hR.right i b
    exact ⟨a, b, ha, hb⟩
  · choose b hb hc using hac
    rw [hR.payoff i a b x hb, hQ.payoff i b c x hc]

/-- Matched strategies give the same interim payoffs. -/
theorem IsMatching.interim_eq {G : IncompleteGame A X} {H : IncompleteGame B X}
    {R : ∀ i, A i → B i → Prop} (h : IsMatching G H R) {α : ∀ i, X i → A i} {β : ∀ i, X i → B i}
    (hαβ : ∀ i t, R i (α i t) (β i t)) (i : ι) (t : X i) {a : A i} {b : B i} (hab : R i a b) :
    G.interim α i t a = H.interim β i t b := by
  unfold IncompleteGame.interim IncompleteGame.post
  rw [h.signals]
  congr 1
  funext x
  refine h.payoff i _ _ x fun j => ?_
  by_cases hj : j = i
  · subst hj
    rwa [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    exact hαβ j (x j)

/-- Matched strategies are Bayesian-Nash equilibria of both games or of neither. -/
theorem IsMatching.isBNE_iff {G : IncompleteGame A X} {H : IncompleteGame B X}
    {R : ∀ i, A i → B i → Prop} (h : IsMatching G H R) {α : ∀ i, X i → A i} {β : ∀ i, X i → B i}
    (hαβ : ∀ i t, R i (α i t) (β i t)) : G.IsBNE α ↔ H.IsBNE β := by
  constructor
  · intro hG i t b
    obtain ⟨a, ha⟩ := h.right i b
    rw [← h.interim_eq hαβ i t ha, ← h.interim_eq hαβ i t (hαβ i t)]
    exact hG i t a
  · intro hH i t a
    obtain ⟨b, hb⟩ := h.left i a
    rw [h.interim_eq hαβ i t hb, h.interim_eq hαβ i t (hαβ i t)]
    exact hH i t b

/-- **p. 4** (Krishna): in strategically equivalent games, for every strategy profile in one game
there is one in the other with the same payoffs at all signals. It is an equilibrium if the first
one is. -/
theorem StrategicallyEquivalent.isBNE_iff {G : IncompleteGame A X} {H : IncompleteGame B X}
    (h : StrategicallyEquivalent G H) (α : ∀ i, X i → A i) :
    ∃ β : ∀ i, X i → B i, (∀ i x, G.payoff i (playAt α x) x = H.payoff i (playAt β x) x) ∧
      (G.IsBNE α ↔ H.IsBNE β) := by
  obtain ⟨R, hR⟩ := h
  choose f hf using hR.left
  exact ⟨fun i t => f i (α i t), fun i x => hR.payoff i _ _ x fun j => hf j _,
    hR.isBNE_iff fun i t => hf i _⟩

/-! ### The Dutch auction -/

variable {κ : Type*} [Fintype κ] {Y : κ → Type*} [∀ i, MeasurableSpace (Y i)]

/-- A strategy in the Dutch auction with starting price `top`: the set of prices at which the bidder
claims the object if it is still available. The set is closed, so that as the price falls there
is a first price at which he claims it, unless the set is empty and he never does. -/
structure DutchPlan (top : ℝ) where
  stops : Set ℝ
  closed : IsClosed stops
  bounded : stops ⊆ Set.Icc 0 top

omit [Fintype κ] in
/-- The first price, on the way down, at which some bidder claims the object. -/
noncomputable def dutchPrice {top : ℝ} (S : κ → DutchPlan top) : ℝ :=
  sSup {p | ∃ i, p ∈ (S i).stops}

open Classical in
/-- The bidders who claim the object when the clock stops. -/
noncomputable def dutchClaimants {top : ℝ} (S : κ → DutchPlan top) : Finset κ :=
  Finset.univ.filter fun i => dutchPrice S ∈ (S i).stops

open Classical in
/-- The expected profit of bidder `i` in the Dutch auction if the object is worth `v` to him: the
object goes to each of those who claim it first with equal probability, at the price at which the
clock stopped. -/
noncomputable def dutchPayoff {top : ℝ} (S : κ → DutchPlan top) (i : κ) (v : ℝ) : ℝ :=
  if i ∈ dutchClaimants S then ((dutchClaimants S).card : ℝ)⁻¹ * (v - dutchPrice S) else 0

/-- A sealed bid `b` corresponds to the plan `S` if `b` is the first price at which `S` claims the
object, or if `S` never does and `b` is negative, that is, the bidder stays out. -/
def DutchMatch {top : ℝ} (S : DutchPlan top) (b : ℝ) : Prop :=
  (S.stops = ∅ ∧ b < 0) ∨ (0 ≤ b ∧ IsGreatest S.stops b)

/-- Corresponding strategies have the same outcome: the same winners and the same price, and hence
the same payoffs whatever the object is worth. -/
theorem dutchPayoff_eq {top : ℝ} {S : κ → DutchPlan top} {b : κ → ℝ}
    (h : ∀ i, DutchMatch (S i) (b i)) (i : κ) (v : ℝ) :
    dutchPayoff S i v = (firstPrice κ 0).payoff b i v := by
  classical
  rw [firstPrice_payoff]
  -- the clock stops at the highest bid
  have key : dutchClaimants S = winners 0 b ∧ ∀ j ∈ winners 0 b, dutchPrice S = b j := by
    by_cases hall : ∀ j, b j < 0
    · have hempty : ∀ j, (S j).stops = ∅ := fun j =>
        (h j).elim (fun h1 => h1.1) fun h1 => absurd h1.1 (not_le.2 (hall j))
      have hw : winners 0 b = ∅ := Finset.eq_empty_of_forall_notMem fun j hj =>
        absurd (mem_winners.1 hj).1 (not_le.2 (hall j))
      refine ⟨?_, fun j hj => ?_⟩
      · rw [hw]
        exact Finset.eq_empty_of_forall_notMem fun j hj => by
          simp [dutchClaimants, hempty] at hj
      · rw [hw] at hj; exact absurd hj (Finset.notMem_empty j)
    · push Not at hall
      obtain ⟨j₀, hj₀⟩ := hall
      have : Nonempty κ := ⟨j₀⟩
      obtain ⟨k, hk⟩ := Finite.exists_max b
      have hk0 : 0 ≤ b k := hj₀.trans (hk j₀)
      have hgr : ∀ j p, p ∈ (S j).stops → p ≤ b j := fun j p hp =>
        (h j).elim (fun h1 => absurd hp (by rw [h1.1]; exact Set.notMem_empty p))
          fun h1 => h1.2.2 hp
      have hmem : ∀ j, 0 ≤ b j → b j ∈ (S j).stops := fun j hj =>
        (h j).elim (fun h1 => absurd hj (not_le.2 h1.2)) fun h1 => h1.2.1
      have hp : dutchPrice S = b k := by
        have : IsGreatest {p | ∃ i, p ∈ (S i).stops} (b k) :=
          ⟨⟨k, hmem k hk0⟩, fun p ⟨j, hj⟩ => (hgr j p hj).trans (hk j)⟩
        exact this.csSup_eq
      refine ⟨?_, fun j hj => ?_⟩
      · ext j
        rw [mem_winners]
        simp only [dutchClaimants, Finset.mem_filter, Finset.mem_univ, true_and, hp]
        constructor
        · intro hj
          have := hgr j _ hj
          exact ⟨hk0.trans this, fun l => (hk l).trans this⟩
        · rintro ⟨h1, h2⟩
          rw [le_antisymm (h2 k) (hk j)]
          exact hmem j h1
      · rw [hp]; exact le_antisymm ((mem_winners.1 hj).2 k) (hk j)
  unfold dutchPayoff
  rw [key.1]
  by_cases hi : i ∈ winners 0 b
  · simp only [hi, ↓reduceIte]
    rw [winProb_of_mem hi, key.2 i hi]
  · simp only [hi, ↓reduceIte]
    rw [winProb_of_notMem hi, zero_mul]

/-- The Dutch auction as a game of incomplete information. Bidder `i` observes the signal `x_i`, and
the object is worth `v i x` to him at the signals `x`. -/
noncomputable def dutchGame (top : ℝ) (S : SignalStructure Y) (v : κ → (∀ j, Y j) → ℝ) :
    IncompleteGame (fun _ : κ => DutchPlan top) Y where
  signals := S
  payoff i a x := dutchPayoff a i (v i x)

/-- The first-price sealed-bid auction with bids up to `top`, as a game of incomplete information
with values `v i x`. Negative bids stand for staying out. -/
noncomputable def cappedFirstPriceGame (top : ℝ) (S : SignalStructure Y)
    (v : κ → (∀ j, Y j) → ℝ) : IncompleteGame (fun _ : κ => Set.Iic top) Y where
  signals := S
  payoff i b x := (firstPrice κ 0).payoff (fun j => (b j : ℝ)) i (v i x)

/-- **§1.3** (Krishna, p. 4): the Dutch open descending price auction is strategically equivalent to
the first-price sealed-bid auction. Claiming the object as soon as the price reaches `b` is
matched with the sealed bid `b`. Private values are not needed: the object may be worth any
function `v i x` of all signals to bidder `i`. -/
theorem claim_1_a (top : ℝ) (S : SignalStructure Y) (v : κ → (∀ j, Y j) → ℝ) :
    StrategicallyEquivalent (dutchGame top S v) (cappedFirstPriceGame top S v) := by
  refine ⟨fun _ P b => DutchMatch P b, rfl, fun _ P => ?_, fun _ b => ?_, fun i P b x h => ?_⟩
  · rcases Set.eq_empty_or_nonempty P.stops with h | h
    · refine ⟨⟨min top (-1), Set.mem_Iic.2 (min_le_left _ _)⟩, Or.inl ⟨h, ?_⟩⟩
      exact (min_le_right top (-1)).trans_lt (by norm_num)
    · have hbdd : BddAbove P.stops := ⟨top, fun p hp => (P.bounded hp).2⟩
      have hm := P.closed.csSup_mem h hbdd
      exact ⟨⟨sSup P.stops, (P.bounded hm).2⟩,
        Or.inr ⟨(P.bounded hm).1, hm, fun p hp => le_csSup hbdd hp⟩⟩
  · rcases lt_or_ge (b : ℝ) 0 with h | h
    · exact ⟨⟨∅, isClosed_empty, Set.empty_subset _⟩, Or.inl ⟨rfl, h⟩⟩
    · exact ⟨⟨{(b : ℝ)}, isClosed_singleton, Set.singleton_subset_iff.2 ⟨h, b.2⟩⟩,
        Or.inr ⟨h, isGreatest_singleton⟩⟩
  · exact dutchPayoff_eq h i (v i x)

/-- **§1.3** (Krishna, p. 4): for every strategy profile of one of the two auctions there is one of
the other with the same payoffs at all signals, and it is an equilibrium iff the first one is. -/
theorem claim_1_b [DecidableEq κ] (top : ℝ) (S : SignalStructure Y) (v : κ → (∀ j, Y j) → ℝ) :
    (∀ α : ∀ i : κ, Y i → DutchPlan top, ∃ β : ∀ i : κ, Y i → Set.Iic top,
      (∀ i x, (dutchGame top S v).payoff i (playAt α x) x =
        (cappedFirstPriceGame top S v).payoff i (playAt β x) x) ∧
      ((dutchGame top S v).IsBNE α ↔ (cappedFirstPriceGame top S v).IsBNE β)) ∧
    ∀ β : ∀ i : κ, Y i → Set.Iic top, ∃ α : ∀ i : κ, Y i → DutchPlan top,
      (∀ i x, (cappedFirstPriceGame top S v).payoff i (playAt β x) x =
        (dutchGame top S v).payoff i (playAt α x) x) ∧
      ((cappedFirstPriceGame top S v).IsBNE β ↔ (dutchGame top S v).IsBNE α) :=
  ⟨(claim_1_a top S v).isBNE_iff, (claim_1_a top S v).symm.isBNE_iff⟩

end Krishna.PrivateValues
