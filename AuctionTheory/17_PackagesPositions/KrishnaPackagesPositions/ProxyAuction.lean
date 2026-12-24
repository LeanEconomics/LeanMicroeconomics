/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaPackagesPositions.CoalitionSurplus

/-!
# The ascending proxy auction

Krishna, *Auction Theory*, §17.1.1, pp. 240-241, and p. 244.

* `IsSellerRule`: after each round the seller chooses an allocation that maximises the sum of the
  bids, with a fixed tie-breaking rule. The sum of the bids `∑ᵢ bⁱ(Sⁱ)` is `welfare b S`.
* `minBid`, `IsProxyRun`: the minimum bids and the rounds of proxy bidding. All bids start at `0`.
  In every round each proxy bids the minimum bid on packages that are most profitable at the
  minimum bids for the reported values. If several packages are most profitable, a proxy may bid on
  any of them; all results hold for every such choice.
* `proxyBids`: the run in which proxies bid on all most profitable packages; `proxyBids_isRun`.
* `IsFinalRound`: no bid was raised. `exists_finalRound`: the auction ends, within
  `∑ᵢ ∑_S max(zⁱ(S), 0) / ε` rounds.
* `profitLevel`: the highest profit `π` of a bidder at his current bids over all packages. By
  `bid_ge` and `bid_gap`, his bid on a package `S` is at least `z(S) - π`, and it is at most
  `z(S) - π + ε` unless it is `0`. This is the book's `β(S | z) = max(z(S) - π, 0)`, up to `ε`.
* `final_profit`: at the end the profit of a bidder is his profit level, up to `ε`.
* `equation_17_3`: the lower bound for the revenue.
-/

namespace Krishna.PackagesPositions

open Krishna.NonidenticalObjects

variable {ι K : Type*} [Fintype ι] [Fintype K] [DecidableEq K]

/-! ### The rules -/

/-- Krishna, p. 240: a rule by which the seller selects, for all bids `b`, an allocation that
maximises the revenue `∑ᵢ bⁱ(Sⁱ)`. The rule includes the fixed way of breaking ties. -/
def IsSellerRule (sel : AllocationRule ι K) : Prop := ∀ b, IsEfficient b (sel b)

/-- A seller's rule exists. -/
theorem exists_sellerRule [Nonempty ι] : ∃ sel : AllocationRule ι K, IsSellerRule sel := by
  classical
  obtain ⟨sel, h⟩ := exists_efficient_rule (ι := ι) (K := K)
  exact ⟨sel, fun b => h (fun _ => Set.univ) b fun _ => Set.mem_univ _⟩

omit [Fintype ι] [Fintype K] in
/-- Krishna, p. 241: the minimum bid of bidder `i` on the package `S` in the next round, if `b` are
the current bids and `A` is the provisional allocation: his current bid if `S` is his provisional
package, and `ε` more otherwise. -/
def minBid (ε : ℝ) (b : ι → PackageValue K) (A : ι → Finset K) (i : ι) (S : Finset K) : ℝ :=
  if S = A i then b i S else b i S + ε

variable (sel : AllocationRule ι K) (z : ι → PackageValue K) (ε : ℝ)
  (b : ℕ → ι → PackageValue K) in
/-- Krishna, p. 241: `b t` are the bids at the end of round `t` of the ascending proxy auction with
the reports `z` and the increment `ε`. All bids start at `0`. In each round the proxy of bidder `i`
selects a nonempty set `M` of packages with the highest profit at the minimum bids. He bids the
minimum bid on each of them if this does not exceed the reported value, and leaves the other bids
unchanged. -/
structure IsProxyRun : Prop where
  start : b 0 = 0
  step : ∀ t i, ∃ M : Finset (Finset K), M.Nonempty ∧
    (∀ S ∈ M, ∀ T, z i T - minBid ε (b t) (sel (b t)).1 i T ≤
      z i S - minBid ε (b t) (sel (b t)).1 i S) ∧
    ∀ S, b (t + 1) i S = if S ∈ M ∧ minBid ε (b t) (sel (b t)).1 i S ≤ z i S then
      minBid ε (b t) (sel (b t)).1 i S else b t i S

/-- Krishna, p. 240: the auction ends after a round in which no bid was raised. -/
def IsFinalRound (b : ℕ → ι → PackageValue K) (T : ℕ) : Prop := b (T + 1) = b T

/-- Krishna, p. 240: the payoff of bidder `i` with the values `x i` at the bids `b`: the value of
the package that the seller awards to him less his bid on it. -/
def proxyPayoff (sel : AllocationRule ι K) (x b : ι → PackageValue K) (i : ι) : ℝ :=
  x i ((sel b).1 i) - b i ((sel b).1 i)

open Classical in
/-- The ascending proxy auction in which proxies bid on all most profitable packages. -/
noncomputable def proxyBids (sel : AllocationRule ι K) (z : ι → PackageValue K) (ε : ℝ) :
    ℕ → ι → PackageValue K
  | 0 => 0
  | t + 1 => fun i S =>
    if (∀ T, z i T - minBid ε (proxyBids sel z ε t) (sel (proxyBids sel z ε t)).1 i T ≤
        z i S - minBid ε (proxyBids sel z ε t) (sel (proxyBids sel z ε t)).1 i S) ∧
      minBid ε (proxyBids sel z ε t) (sel (proxyBids sel z ε t)).1 i S ≤ z i S then
      minBid ε (proxyBids sel z ε t) (sel (proxyBids sel z ε t)).1 i S
    else proxyBids sel z ε t i S

/-- `proxyBids` is a run of the ascending proxy auction. -/
theorem proxyBids_isRun (sel : AllocationRule ι K) (z : ι → PackageValue K) (ε : ℝ) :
    IsProxyRun sel z ε (proxyBids sel z ε) := by
  classical
  refine ⟨rfl, fun t i => ⟨Finset.univ.filter fun S => ∀ T,
    z i T - minBid ε (proxyBids sel z ε t) (sel (proxyBids sel z ε t)).1 i T ≤
      z i S - minBid ε (proxyBids sel z ε t) (sel (proxyBids sel z ε t)).1 i S, ?_, ?_, ?_⟩⟩
  · obtain ⟨S, hS⟩ := Finite.exists_max fun S =>
      z i S - minBid ε (proxyBids sel z ε t) (sel (proxyBids sel z ε t)).1 i S
    exact ⟨S, by simpa using hS⟩
  · intro S hS
    exact (Finset.mem_filter.1 hS).2
  · intro S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [proxyBids]

/-! ### Bids in the course of the auction -/

variable {sel : AllocationRule ι K} {z : ι → PackageValue K} {ε : ℝ} {b : ℕ → ι → PackageValue K}

omit [Fintype ι] [Fintype K] in
/-- The minimum bid is between the current bid and the current bid plus `ε`. -/
theorem minBid_mem (hε : 0 ≤ ε) (c : ι → PackageValue K) (A : ι → Finset K) (i : ι)
    (S : Finset K) : c i S ≤ minBid ε c A i S ∧ minBid ε c A i S ≤ c i S + ε := by
  unfold minBid; split_ifs <;> constructor <;> linarith

/-- Bids never fall. -/
theorem IsProxyRun.le_succ (h : IsProxyRun sel z ε b) (hε : 0 ≤ ε) (t : ℕ) (i : ι)
    (S : Finset K) : b t i S ≤ b (t + 1) i S := by
  obtain ⟨M, -, -, hM⟩ := h.step t i
  rw [hM S]
  split_ifs
  · exact (minBid_mem hε _ _ i S).1
  · exact le_rfl

/-- Bids are nonnegative. -/
theorem IsProxyRun.nonneg (h : IsProxyRun sel z ε b) (hε : 0 ≤ ε) (t : ℕ) (i : ι)
    (S : Finset K) : 0 ≤ b t i S := by
  induction t with
  | zero => rw [h.start]; exact le_rfl
  | succ t ih => exact ih.trans (h.le_succ hε t i S)

/-- A positive bid does not exceed the reported value. -/
theorem IsProxyRun.le_value (h : IsProxyRun sel z ε b) (t : ℕ) (i : ι) (S : Finset K) :
    b t i S ≤ max (z i S) 0 := by
  induction t with
  | zero => rw [h.start]; exact le_max_right _ _
  | succ t ih =>
    obtain ⟨M, -, -, hM⟩ := h.step t i
    rw [hM S]
    split_ifs with h1
    · exact h1.2.trans (le_max_left _ _)
    · exact ih

/-- Nobody bids for nothing. -/
theorem IsProxyRun.empty (h : IsProxyRun sel z ε b) (hε : 0 ≤ ε) {i : ι} (hz : z i ∅ = 0) (t : ℕ) :
    b t i ∅ = 0 :=
  le_antisymm (by simpa [hz] using h.le_value t i ∅) (h.nonneg hε t i ∅)

/-- A round that is not final raises some bid by `ε`, so the sum of all bids grows by `ε`. -/
theorem IsProxyRun.sum_succ (h : IsProxyRun sel z ε b) (hε : 0 ≤ ε) {t : ℕ}
    (ht : ¬ IsFinalRound b t) : ∑ i, ∑ S, b t i S + ε ≤ ∑ i, ∑ S, b (t + 1) i S := by
  classical
  have : ∃ i S, b (t + 1) i S ≠ b t i S := by
    by_contra hc
    push Not at hc
    exact ht (funext fun i => funext fun S => hc i S)
  obtain ⟨i, S, hiS⟩ := this
  have h1 : b (t + 1) i S = b t i S + ε := by
    obtain ⟨M, -, -, hM⟩ := h.step t i
    rw [hM S] at hiS ⊢
    split_ifs at hiS ⊢ with h1
    · unfold minBid at hiS ⊢
      split_ifs at hiS ⊢ with h2
      · exact absurd rfl hiS
      · rfl
    · exact absurd rfl hiS
  have h2 : ∑ T, b t i T + ε ≤ ∑ T, b (t + 1) i T := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ S),
      ← Finset.add_sum_erase _ (b (t + 1) i) (Finset.mem_univ S), h1]
    have := Finset.sum_le_sum (s := Finset.univ.erase S) fun T _ => h.le_succ hε t i T
    linarith
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => ∑ T, b (t + 1) j T) (Finset.mem_univ i)]
  have := Finset.sum_le_sum (s := Finset.univ.erase i) fun j _ =>
    Finset.sum_le_sum (s := Finset.univ) fun T _ => h.le_succ hε t j T
  linarith

/-- **The ascending proxy auction ends** (Krishna, p. 240): there is a first round `T` after which
no bid is raised, and `T ε` is at most the sum of all positive reported values. -/
theorem IsProxyRun.exists_finalRound (h : IsProxyRun sel z ε b) (hε : 0 < ε) :
    ∃ T : ℕ, IsFinalRound b T ∧ (∀ t < T, ¬ IsFinalRound b t) ∧
      T * ε ≤ ∑ i, ∑ S, max (z i S) 0 := by
  classical
  have key : ∀ n : ℕ, (∀ t < n, ¬ IsFinalRound b t) → n * ε ≤ ∑ i, ∑ S, b n i S := by
    intro n
    induction n with
    | zero => intro _; simp [h.start]
    | succ n ih =>
      intro hn
      have h1 := ih fun t ht => hn t (by omega)
      have h2 := h.sum_succ hε.le (hn n (by omega))
      push_cast
      linarith
  have hb : ∀ n : ℕ, ∑ i, ∑ S, b n i S ≤ ∑ i, ∑ S, max (z i S) 0 := fun n =>
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun S _ => h.le_value n i S
  have hex : ∃ T, IsFinalRound b T := by
    by_contra hc
    push Not at hc
    obtain ⟨n, hn⟩ := exists_nat_gt ((∑ i, ∑ S, max (z i S) 0) / ε)
    rw [div_lt_iff₀ hε] at hn
    linarith [key n fun t _ => hc t, hb n]
  exact ⟨Nat.find hex, Nat.find_spec hex, fun t ht => Nat.find_min hex ht,
    (key _ fun t ht => Nat.find_min hex ht).trans (hb _)⟩

/-! ### Profit levels -/

/-- The profit level of a bidder with the reported values `z` and the bids `c`: the highest profit
`z(S) - c(S)` over all packages. This is the book's `π` in the formula `max(x(S) - π, 0)` for the
bids of a proxy (Krishna, p. 244). -/
noncomputable def profitLevel (z c : PackageValue K) : ℝ := ⨆ S, (z S - c S)

omit [Fintype K] [DecidableEq K] in
/-- The bid on `S` is at least `z(S) - π`. -/
theorem bid_ge [Finite K] (z c : PackageValue K) (S : Finset K) : z S - profitLevel z c ≤ c S := by
  have := Fintype.ofFinite K
  have : z S - c S ≤ profitLevel z c :=
    le_ciSup (f := fun S => z S - c S) (Set.finite_range _).bddAbove S
  linarith

omit [Fintype K] [DecidableEq K] in
/-- Some package attains the profit level. -/
theorem exists_profitLevel [Finite K] (z c : PackageValue K) :
    ∃ S, z S - c S = profitLevel z c := by
  have := Fintype.ofFinite K
  exact exists_eq_ciSup_of_finite

omit [Fintype ι] [Fintype K] in
/-- The most profitable package at the minimum bids yields at least the profit level less `ε`, and
at least the profit of the provisional package. -/
theorem best_ge [Finite K] (hε : 0 ≤ ε) (c : ι → PackageValue K) (A : ι → Finset K) (i : ι)
    {S : Finset K}
    (hS : ∀ T, z i T - minBid ε c A i T ≤ z i S - minBid ε c A i S) :
    profitLevel (z i) (c i) - ε ≤ z i S - minBid ε c A i S ∧
      z i (A i) - c i (A i) ≤ z i S - minBid ε c A i S := by
  obtain ⟨T, hT⟩ := exists_profitLevel (z i) (c i)
  constructor
  · have := (minBid_mem hε c A i T).2
    linarith [hS T]
  · have := hS (A i)
    simpa [minBid] using this

/-- The profit level never rises. -/
theorem IsProxyRun.level_succ (h : IsProxyRun sel z ε b) (hε : 0 ≤ ε) (t : ℕ) (i : ι) :
    profitLevel (z i) (b (t + 1) i) ≤ profitLevel (z i) (b t i) := by
  obtain ⟨S, hS⟩ := exists_profitLevel (z i) (b (t + 1) i)
  have := bid_ge (z i) (b t i) S
  linarith [h.le_succ hε t i S]

/-- A bid that is not `0` leaves the bidder at least his profit level less `ε`. -/
theorem IsProxyRun.bid_gap (h : IsProxyRun sel z ε b) (hε : 0 ≤ ε) (t : ℕ) (i : ι) (S : Finset K)
    (hS : 0 < b t i S) : profitLevel (z i) (b t i) - ε ≤ z i S - b t i S := by
  induction t with
  | zero => rw [h.start] at hS; exact absurd hS (lt_irrefl _)
  | succ t ih =>
    have h1 := h.level_succ hε t i
    obtain ⟨M, -, hbest, hM⟩ := h.step t i
    rw [hM S] at hS ⊢
    split_ifs at hS ⊢ with h2
    · linarith [(best_ge hε (b t) (sel (b t)).1 i (hbest S h2.1)).1]
    · linarith [ih hS]

/-- **Claim** (Krishna, p. 244), with `ε` taken into account: with the profit level `π`, the bid of
a proxy on the package `S` lies between `max(z(S) - π, 0)` and `max(z(S) - π + ε, 0)`. The book
neglects `ε` and has equality. -/
theorem claim_17_proxy_bids (h : IsProxyRun sel z ε b) (hε : 0 ≤ ε) (t : ℕ) (i : ι)
    (S : Finset K) : max (z i S - profitLevel (z i) (b t i)) 0 ≤ b t i S ∧
      b t i S ≤ max (z i S - profitLevel (z i) (b t i) + ε) 0 := by
  refine ⟨max_le (bid_ge _ _ S) (h.nonneg hε t i S), ?_⟩
  rcases (h.nonneg hε t i S).eq_or_lt with h0 | h0
  · rw [← h0]; exact le_max_right _ _
  · exact le_max_of_le_left (by linarith [h.bid_gap hε t i S h0])

/-- At the end, a bidder with nonnegative reported values gets his profit level up to `ε`. -/
theorem IsProxyRun.final_profit (h : IsProxyRun sel z ε b) (hε : 0 < ε) {T : ℕ}
    (hT : IsFinalRound b T) {i : ι} (hz : ∀ S, 0 ≤ z i S) :
    profitLevel (z i) (b T i) - ε ≤ proxyPayoff sel z (b T) i ∧
      proxyPayoff sel z (b T) i ≤ profitLevel (z i) (b T i) := by
  refine ⟨?_, by unfold proxyPayoff; linarith [bid_ge (z i) (b T i) ((sel (b T)).1 i)]⟩
  obtain ⟨M, ⟨S, hS⟩, hbest, hM⟩ := h.step T i
  have h1 := best_ge hε.le (b T) (sel (b T)).1 i (hbest S hS)
  have h2 := h.le_value T i ((sel (b T)).1 i)
  rw [max_eq_left (hz _)] at h2
  have h3 := hM S
  rw [hT] at h3
  have h4 : minBid ε (b T) (sel (b T)).1 i S ≤ z i S := by linarith [h1.2]
  simp only [hS, h4, and_self, ↓reduceIte] at h3
  have h5 : S = (sel (b T)).1 i := by
    by_contra hn
    simp only [minBid, hn, ↓reduceIte] at h3
    linarith
  have h6 := h1.1
  rw [← h3, h5] at h6
  exact h6

/-! ### The seller's revenue -/

/-- **Equation (17.3)** (Krishna, p. 244) for every coalition `I`: at nonnegative bids the revenue
is at least `w(I) - ∑_{j ∈ I} πʲ`, where `πʲ` is the profit level of bidder `j`. This holds in
every round, and for any bids. -/
theorem revenue_ge (hsel : IsSellerRule sel) {c : ι → PackageValue K} (hc : ∀ i S, 0 ≤ c i S)
    [Nonempty ι] (I : Finset ι) :
    surplus z I - ∑ j ∈ I, profitLevel (z j) (c j) ≤ welfare c (sel c).1 := by
  classical
  obtain ⟨A, hA⟩ := exists_surplus z I
  refine le_trans ?_ (hsel c A)
  rw [← hA, ← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum fun j _ => bid_ge (z j) (c j) (A.1 j)).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hc j _

/-- **Equation (17.3)** (Krishna, p. 244): the revenue and the profit levels of the bidders other
than `i` add up to at least `w(N \ i)`, in every round and whatever bidder `i` reported. -/
theorem equation_17_3 [DecidableEq ι] (hsel : IsSellerRule sel) (x : ι → PackageValue K) (i : ι)
    (h : IsProxyRun sel z ε b) (hε : 0 ≤ ε) (t : ℕ) :
    surplus x (Finset.univ.erase i) ≤ welfare (b t) (sel (b t)).1 +
      ∑ j ∈ Finset.univ.erase i, profitLevel (x j) (b t j) := by
  have : Nonempty ι := ⟨i⟩
  have := revenue_ge (z := x) hsel (h.nonneg hε t) (Finset.univ.erase i)
  linarith

/-- An upper bound for the revenue: if `I` contains all bidders with a positive winning bid, then
the revenue is at most `w(I) - ∑_{j ∈ I} (πʲ - ε)`. -/
theorem IsProxyRun.revenue_le (h : IsProxyRun sel z ε b) (hε : 0 ≤ ε) (t : ℕ) {I : Finset ι}
    (hI : ∀ j, j ∈ I ↔ 0 < b t j ((sel (b t)).1 j)) :
    welfare (b t) (sel (b t)).1 ≤ surplus z I - ∑ j ∈ I, (profitLevel (z j) (b t j) - ε) := by
  have h1 : welfare (b t) (sel (b t)).1 = ∑ j ∈ I, b t j ((sel (b t)).1 j) := by
    refine (Finset.sum_subset (Finset.subset_univ I) fun j _ hj => ?_).symm
    rw [hI, not_lt] at hj
    exact le_antisymm hj (h.nonneg hε t j _)
  have h2 := le_surplus z I (sel (b t))
  have h3 := Finset.sum_le_sum fun j (hj : j ∈ I) => h.bid_gap hε t j _ ((hI j).1 hj)
  rw [Finset.sum_sub_distrib (f := fun j => z j _)] at h3
  linarith

end Krishna.PackagesPositions
