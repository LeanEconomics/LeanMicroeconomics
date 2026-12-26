/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaPackagesPositions.ProxyEquilibrium
import KrishnaNonidenticalObjects.BundlingExamples

/-!
# Two objects: the bid increment, and auctions without package bids

Krishna, *Auction Theory*, pp. 243-244, and Problem 17.1, p. 247.

* `proposition_17_1_printed_false`: for a fixed positive increment the statement of Proposition 17.1
  is not exactly true. There are gross substitutes values for which truthful reporting does not give
  the VCG payoff, and for which a bidder gains by misreporting.
* `claim_17_provisional_winner_printed_false`: with the payoffs as defined on p. 240, where losers
  get `0`, a payoff below the VCG payoff does not make a bidder a provisional winner. The proof of
  the proposition needs the profit level instead.
* `problem_17_1`: without package bids there are no prices at which all bidders are content.
-/

namespace Krishna.PackagesPositions

open Krishna.NonidenticalObjects

/-! ### Two objects -/

/-- Two objects satisfy the gross substitutes condition if and only if the pair is worth at most the
sum of the values of the objects. -/
theorem grossSubstitutes_twoGoods {a b ab : ℝ} :
    GrossSubstitutesAll (twoGoods a b ab) ↔ ab ≤ a + b := by
  refine ⟨fun h => (twoGoods_iff a b ab).2.1 (problem_17_2_all h), fun h => ?_⟩
  have hS : ∀ S : Finset (Fin 2), S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0, 1} := by decide
  refine grossSubstitutes_of_exchange fun S T c hc hn => ?_
  rcases hS S with rfl | rfl | rfl | rfl <;> rcases hS T with rfl | rfl | rfl | rfl <;>
    fin_cases c <;> simp at hc hn <;>
    first
    | (left; simp [twoGoods, Finset.erase_insert_eq_erase]; done)
    | (left; simp [twoGoods, Finset.erase_insert_eq_erase]; linarith)
    | (right; refine ⟨1, by simp, by simp, ?_⟩; simp [twoGoods]; linarith)
    | (right; refine ⟨0, by simp, by simp, ?_⟩; simp [twoGoods]; linarith)

/-- A seller's rule with a fixed order of preference: it selects `A` if that maximises the revenue,
otherwise `B` if that does, and otherwise some other maximiser. -/
theorem exists_priorityRule {ι K : Type*} [Fintype ι] [Fintype K] [DecidableEq K] [Nonempty ι]
    (A B : Allocation ι K) : ∃ sel : AllocationRule ι K, IsSellerRule sel ∧
      (∀ b, IsEfficient b A → sel b = A) ∧
      ∀ b, ¬ IsEfficient b A → IsEfficient b B → sel b = B := by
  classical
  obtain ⟨sel, hsel⟩ := exists_sellerRule (ι := ι) (K := K)
  refine ⟨fun b => if IsEfficient b A then A else if IsEfficient b B then B else sel b,
    fun b => ?_, fun b h => by simp [h], fun b h h' => by simp [h, h']⟩
  dsimp only
  split_ifs with h1 h2
  · exact h1
  · exact h2
  · exact hsel b

/-- A round of proxy bidding with integer data and increment `1`, for given bidding sets `M`. -/
def IntegerRound (z b b' : Fin 2 → Finset (Fin 2) → ℤ) (A : Fin 2 → Finset (Fin 2))
    (M : Fin 2 → Finset (Finset (Fin 2))) : Prop :=
  ∀ i, (M i).Nonempty ∧
    (∀ S ∈ M i, ∀ T, z i T - (if T = A i then b i T else b i T + 1) ≤
      z i S - (if S = A i then b i S else b i S + 1)) ∧
    ∀ S, b' i S = if S ∈ M i ∧ (if S = A i then b i S else b i S + 1) ≤ z i S then
      (if S = A i then b i S else b i S + 1) else b i S

/-- A run of the proxy auction with integer data that stops after one round. -/
theorem isProxyRun_of_integer {sel : AllocationRule (Fin 2) (Fin 2)}
    {z c : Fin 2 → Finset (Fin 2) → ℤ} {A B : Allocation (Fin 2) (Fin 2)}
    {M M' : Fin 2 → Finset (Finset (Fin 2))} (hA : sel 0 = A)
    (hB : sel (fun i S => (c i S : ℝ)) = B) (h1 : IntegerRound z 0 c A.1 M)
    (h2 : IntegerRound z c c B.1 M') :
    IsProxyRun sel (fun i S => (z i S : ℝ)) 1 (fun t => if t = 0 then 0 else fun i S => (c i S : ℝ))
      ∧ IsFinalRound (fun t => if t = 0 then 0 else fun (i : Fin 2) (S : Finset (Fin 2)) =>
        (c i S : ℝ)) 1 := by
  have key : ∀ (b b' : Fin 2 → Finset (Fin 2) → ℤ) (C : Fin 2 → Finset (Fin 2))
      (N : Fin 2 → Finset (Finset (Fin 2))), IntegerRound z b b' C N → ∀ i,
      ∃ M : Finset (Finset (Fin 2)), M.Nonempty ∧
      (∀ S ∈ M, ∀ T, (z i T : ℝ) - minBid 1 (fun i S => (b i S : ℝ)) C i T ≤
        z i S - minBid 1 (fun i S => (b i S : ℝ)) C i S) ∧
      ∀ S, (b' i S : ℝ) = if S ∈ M ∧ minBid 1 (fun i S => (b i S : ℝ)) C i S ≤ z i S then
        minBid 1 (fun i S => (b i S : ℝ)) C i S else b i S := by
    intro b b' C N h i
    obtain ⟨g1, g2, g3⟩ := h i
    have hm : ∀ S, minBid 1 (fun i S => (b i S : ℝ)) C i S =
        ((if S = C i then b i S else b i S + 1 : ℤ) : ℝ) := fun S => by
      unfold minBid; split_ifs <;> push_cast <;> rfl
    refine ⟨N i, g1, fun S hS T => ?_, fun S => ?_⟩
    · rw [hm, hm]; exact_mod_cast g2 S hS T
    · rw [hm, g3 S]
      simp only [Int.cast_le]
      split_ifs <;> rfl
  refine ⟨⟨rfl, fun t i => ?_⟩, rfl⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have h := key 0 c A.1 M h1 i
    have h0 : (fun (i : Fin 2) (S : Finset (Fin 2)) => (((0 : Fin 2 → Finset (Fin 2) → ℤ) i S : ℤ) :
        ℝ)) = 0 := by funext i S; simp
    rw [h0] at h
    simpa [hA] using h
  · have h := key c c B.1 M' h2 i
    simpa [ht.ne', hB] using h

/-- The true values of the example for Proposition 17.1, as integers: bidder `0` values the objects
at `2` and `0` and the pair at `2`; bidder `1` values them at `1` and `3` and the pair at `3`. -/
def smallValues : Fin 2 → Finset (Fin 2) → ℤ := fun i S =>
  if i = 0 then if 0 ∈ S then 2 else 0
  else if 1 ∈ S then 3 else if 0 ∈ S then 1 else 0

/-- The report with which bidder `0` gains: `2` and `1` for the objects and `3` for the pair. -/
def smallReport : Finset (Fin 2) → ℤ := fun S =>
  (if 0 ∈ S then 2 else 0) + if 1 ∈ S then 1 else 0

/-- The values of the example in the notation for two objects. -/
theorem smallValues_eq : (fun i S => (smallValues i S : ℝ)) =
    fun i => twoGoods (![2, 1] i) (![0, 3] i) (![2, 3] i) := by
  funext i S
  fin_cases i <;> simp only [smallValues, twoGoods] <;> split_ifs <;> simp_all

/-- The payoffs of bidder `0` in the VCG mechanism of the example is `2`. -/
theorem smallValues_vcg : vcgPayoff (fun i S => (smallValues i S : ℝ)) 0 = 2 := by
  rw [vcgPayoff, surplus_univ, surplus_erase, smallValues_eq, update_twoGoods]
  have h1 := (maxWelfare_twoGoods (a := ![(2 : ℝ), 1]) (b := ![0, 3]) (ab := ![2, 3]) (c := 5) 0 1
    (by simp; norm_num) (fun p q => by fin_cases p <;> fin_cases q <;> simp <;> norm_num)).1
  have h2 := (maxWelfare_twoGoods (a := Function.update ![(2 : ℝ), 1] 0 0)
    (b := Function.update ![(0 : ℝ), 3] 0 0) (ab := Function.update ![(2 : ℝ), 3] 0 0) (c := 3) 1 1
    (by simp) (fun p q => by fin_cases p <;> fin_cases q <;> simp)).1
  rw [h1, h2]; norm_num

/-- The integer values of the example satisfy the standing assumptions and gross substitutes. -/
theorem smallValues_ok : (∀ i, IsPackageValue fun S => (smallValues i S : ℝ)) ∧
    ∀ i, GrossSubstitutes fun S => (smallValues i S : ℝ) := by
  have h : ∀ i, (fun S => (smallValues i S : ℝ)) =
      twoGoods (![2, 1] i) (![0, 3] i) (![2, 3] i) := fun i => congrFun smallValues_eq i
  constructor <;> intro i <;> rw [h]
  · fin_cases i <;> exact isPackageValue_twoGoods (by simp) (by simp) (by simp) (by simp)
  · refine (grossSubstitutes_twoGoods.2 ?_).nonneg
    fin_cases i <;> simp

/-- **Proposition 17.1 as printed fails for a fixed positive increment** (Krishna, p. 243). In the
example with the increment `1` and a suitable tie-breaking rule, all bidders satisfy the gross
substitutes condition. With truthful reports the auction ends after one round and bidder `0` gets
`1`, while his payoff in the VCG mechanism is `2`. With the report `smallReport` he gets `2`. So the
proposition holds only up to multiples of the increment. -/
theorem proposition_17_1_printed_false :
    ∃ (x : Fin 2 → PackageValue (Fin 2)) (z : PackageValue (Fin 2))
      (sel : AllocationRule (Fin 2) (Fin 2)) (b b' : ℕ → Fin 2 → PackageValue (Fin 2)) (T T' : ℕ),
      (∀ i, IsPackageValue (x i)) ∧ (∀ i, GrossSubstitutes (x i)) ∧ IsPackageValue z ∧
      IsSellerRule sel ∧ IsProxyRun sel x 1 b ∧ IsFinalRound b T ∧
      IsProxyRun sel (Function.update x 0 z) 1 b' ∧ IsFinalRound b' T' ∧
      proxyPayoff sel x (b T) 0 = 1 ∧ vcgPayoff x 0 = 2 ∧ proxyPayoff sel x (b' T') 0 = 2 := by
  let A : Allocation (Fin 2) (Fin 2) := giveTwo 1 0
  let B : Allocation (Fin 2) (Fin 2) := giveTwo 0 1
  obtain ⟨sel, hsel, hA, hB⟩ := exists_priorityRule A B
  let x : Fin 2 → Finset (Fin 2) → ℤ := smallValues
  let c : Fin 2 → Finset (Fin 2) → ℤ := fun i S =>
    if i = 0 then if 0 ∈ S then 1 else 0 else if 1 ∈ S then 1 else 0
  let c' : Fin 2 → Finset (Fin 2) → ℤ := fun i S =>
    if i = 0 then if 0 ∈ S ∧ 1 ∈ S then 1 else 0 else if 1 ∈ S then 1 else 0
  let z : Fin 2 → Finset (Fin 2) → ℤ := Function.update smallValues 0 smallReport
  have hA1 : A.1 = ![{1}, {0}] := by decide
  have hB1 : B.1 = ![{0}, {1}] := by decide
  have hw : ∀ (d : Fin 2 → Finset (Fin 2) → ℤ) (C : Allocation (Fin 2) (Fin 2)),
      welfare (fun i S => (d i S : ℝ)) C.1 = ((d 0 (C.1 0) + d 1 (C.1 1) : ℤ) : ℝ) := fun d C => by
    rw [welfare, Fin.sum_univ_two]; push_cast; rfl
  have hall : ∀ C : Allocation (Fin 2) (Fin 2), ∃ p q, C = giveTwo p q := fun C =>
    ⟨_, _, eq_giveTwo rfl rfl⟩
  have he : ∀ d : Fin 2 → Finset (Fin 2) → ℤ,
      (∀ p q : Fin 2, d 0 ((giveTwo p q).1 0) + d 1 ((giveTwo p q).1 1) ≤ d 0 {0} + d 1 {1}) →
      d 0 {1} + d 1 {0} < d 0 {0} + d 1 {1} → sel (fun i S => (d i S : ℝ)) = B := by
    intro d h1 h2
    refine hB _ (fun h => ?_) fun C => ?_
    · have := h B
      rw [hw, hw, hA1, hB1, Int.cast_le] at this
      exact absurd this (not_le.2 h2)
    · obtain ⟨p, q, rfl⟩ := hall C
      rw [hw, hw, hB1, Int.cast_le]
      exact h1 p q
  have h0 : sel 0 = A := hA _ fun C => by simp [welfare]
  have hc : sel (fun i S => (c i S : ℝ)) = B := he c (by decide) (by decide)
  have hc' : sel (fun i S => (c' i S : ℝ)) = B := he c' (by decide) (by decide)
  obtain ⟨r1, r2⟩ := isProxyRun_of_integer (z := x) (c := c)
    (M := ![{{0}, {0, 1}}, {{1}, {0, 1}}]) (M' := ![{{0}}, {{1}}]) h0 hc
    (by rw [hA1]; unfold IntegerRound; decide) (by rw [hB1]; unfold IntegerRound; decide)
  obtain ⟨r3, r4⟩ := isProxyRun_of_integer (z := z) (c := c')
    (M := ![{{0, 1}}, {{1}, {0, 1}}]) (M' := ![{{0}}, {{1}}]) h0 hc'
    (by rw [hA1]; unfold IntegerRound; decide) (by rw [hB1]; unfold IntegerRound; decide)
  have hz : (fun i S => (z i S : ℝ)) = Function.update (fun i S => (x i S : ℝ)) 0
      fun S => (smallReport S : ℝ) := by
    funext i S
    by_cases hi : i = 0
    · subst hi; simp [z]
    · simp [z, x, Function.update_of_ne hi]
  rw [hz] at r3
  refine ⟨_, _, sel, _, _, 1, 1, smallValues_ok.1, smallValues_ok.2, ⟨by simp [smallReport], ?_⟩,
    hsel, r1, r2, r3, r4, ?_, smallValues_vcg, ?_⟩
  · intro S T h
    rw [Int.cast_le]
    revert S T
    decide
  · simp only [proxyPayoff, one_ne_zero, ↓reduceIte]
    rw [hc, hB1]
    simp [c, smallValues]
    norm_num
  · simp only [proxyPayoff, one_ne_zero, ↓reduceIte]
    rw [hc', hB1]
    simp [c', smallValues]

/-- **A step of the printed proof of Proposition 17.1 is imprecise** (Krishna, p. 243). On p. 240
the provisional payoff of a bidder who is not a provisional winner is defined as `0`. With this
definition a payoff below the VCG payoff does not imply that the bidder is a provisional winner: in
the example, if the first provisional allocation gives everything to bidder `1`, then the payoff of
bidder `0` is `0 < 2`, and he has won nothing. The claim holds for the profit level instead
(`claim_17_provisional_winner`). -/
theorem claim_17_provisional_winner_printed_false :
    ∃ (x : Fin 2 → PackageValue (Fin 2)) (sel : AllocationRule (Fin 2) (Fin 2))
      (b : ℕ → Fin 2 → PackageValue (Fin 2)), (∀ i, IsPackageValue (x i)) ∧
      (∀ i, GrossSubstitutes (x i)) ∧ IsSellerRule sel ∧ IsProxyRun sel x 1 b ∧
      proxyPayoff sel x (b 0) 0 < vcgPayoff x 0 ∧ (sel (b 0)).1 0 = ∅ := by
  obtain ⟨sel, hsel, hA, -⟩ := exists_priorityRule (giveAll 1 : Allocation (Fin 2) (Fin 2))
    (giveAll 1)
  have h0 : sel 0 = giveAll 1 := hA _ fun C => by simp [welfare]
  have h1 : (giveAll 1 : Allocation (Fin 2) (Fin 2)).1 0 = ∅ := giveAll_of_ne (by decide)
  refine ⟨_, sel, proxyBids sel _ 1, smallValues_ok.1, smallValues_ok.2, hsel,
    proxyBids_isRun sel _ 1, ?_, ?_⟩
  · rw [smallValues_vcg]
    simp only [proxyPayoff, proxyBids]
    rw [h0, h1]
    simp [smallValues]
  · simp only [proxyBids]
    rw [h0, h1]

/-! ### Problem 17.1 -/

/-- An outcome of an ascending auction in which bidders bid on individual objects only, with final
prices `p`, allocation `A` and increment `ε`. Every bidder is *content*: his package gives him at
least the profit of any other package when each object of the other package costs the final price
plus `ε`. The price of a package is the sum of the prices of its objects. -/
def IsItemOutcome {ι K : Type*} (x : ι → PackageValue K) (ε : ℝ) (A : ι → Finset K)
    (p : K → ℝ) : Prop :=
  ∀ i T, x i T - ∑ a ∈ T, p a - ε * (T.card : ℝ) ≤ x i (A i) - ∑ a ∈ A i, p a

/-- The values of Problem 17.1 (Krishna, p. 247). -/
def exposureValues (y z : ℝ) : Fin 2 → PackageValue (Fin 2) := fun i =>
  twoGoods (![y, 2] i) (![z, 2] i) (![2, 2] i)

/-- **Problem 17.1** (Krishna, p. 247): for `0 ≤ y < 1` and `z < 1` the maximal welfare is
`2 + max(y, z)`, and it is reached if bidder 1 gets the object that he values more and bidder 2 the
other one. If bidders can bid on the objects only individually, then for small increments there are
no prices at which every bidder is content with the efficient allocation, or with any other. Bidder
1 would have to pay less than `1` for his object and see a price above `1` for the other one, but
bidder 2 regards the objects as equivalent. -/
theorem problem_17_1 {y z : ℝ} (hy : 0 ≤ y) (hy1 : y < 1) (hz1 : z < 1) :
    maxWelfare (exposureValues y z) = 2 + max y z ∧
      (IsEfficient (exposureValues y z) (giveTwo 0 1) ↔ z ≤ y) ∧
      (IsEfficient (exposureValues y z) (giveTwo 1 0) ↔ y ≤ z) ∧
      ∀ ε, 0 ≤ ε → 2 * ε < 1 - max y z → ∀ (A : Allocation (Fin 2) (Fin 2)) (p : Fin 2 → ℝ),
        ¬ IsItemOutcome (exposureValues y z) ε A.1 p := by
  have hw : ∀ p q : Fin 2, welfare (exposureValues y z) (giveTwo p q).1 =
      if p = q then 2 else ![y, 2] p + ![z, 2] q := fun p q => by
    have := welfare_twoGoods ![y, 2] ![z, 2] ![2, 2] (giveTwo p q)
    rw [(owner_giveTwo p q).1, (owner_giveTwo p q).2] at this
    unfold exposureValues
    rw [this]
    fin_cases p <;> simp
  have hle : ∀ C : Allocation (Fin 2) (Fin 2),
      welfare (exposureValues y z) C.1 ≤ 2 + max y z := fun C => by
    rw [eq_giveTwo (A := C) rfl rfl, hw]
    have h1 := le_max_left y z
    have h2 := le_max_right y z
    generalize owner C 0 = p
    generalize owner C 1 = q
    have h3 : y + 2 ≤ 2 + max y z := by linarith
    fin_cases p <;> fin_cases q <;> simp [hy, h2, h3]
  have h01 : welfare (exposureValues y z) (giveTwo 0 1).1 = 2 + y := by
    rw [hw]; simp [add_comm]
  have h10 : welfare (exposureValues y z) (giveTwo 1 0).1 = 2 + z := by
    rw [hw]; simp
  have hW : maxWelfare (exposureValues y z) = 2 + max y z := by
    rcases le_total z y with h | h
    · exact (maxWelfare_eq_of (giveTwo 0 1) (by rw [h01, max_eq_left h]) hle).1
    · exact (maxWelfare_eq_of (giveTwo 1 0) (by rw [h10, max_eq_right h]) hle).1
  refine ⟨hW, ?_, ?_, fun ε hε hlt A p hA => ?_⟩
  · rw [isEfficient_iff, hW, h01, add_right_inj, eq_comm, max_eq_left_iff]
  · rw [isEfficient_iff, hW, h10, add_right_inj, eq_comm, max_eq_right_iff]
  · have g1 := le_max_left y z
    have g2 := le_max_right y z
    have hS : (A.1 0 = ∅ ∧ A.1 1 = {0, 1}) ∨ (A.1 0 = {0} ∧ A.1 1 = {1}) ∨
        (A.1 0 = {1} ∧ A.1 1 = {0}) ∨ (A.1 0 = {0, 1} ∧ A.1 1 = ∅) := by
      rw [eq_giveTwo (A := A) rfl rfl]
      generalize owner A 0 = p
      generalize owner A 1 = q
      revert p q
      decide
    have e0 : ∀ i, exposureValues y z i ∅ = 0 := fun i => by simp [exposureValues, twoGoods]
    have e1 : ∀ i, exposureValues y z i {0} = ![y, 2] i := fun i => by
      simp [exposureValues, twoGoods]
    have e2 : ∀ i, exposureValues y z i {1} = ![z, 2] i := fun i => by
      simp [exposureValues, twoGoods]
    have e3 : ∀ i, exposureValues y z i {0, 1} = 2 := fun i => by
      fin_cases i <;> simp [exposureValues, twoGoods]
    have c0 := fun i => hA i ∅
    have c1 := fun i => hA i {0}
    have c2 := fun i => hA i {1}
    have c3 := fun i => hA i {0, 1}
    simp only [e0, e1, e2, e3, Finset.sum_empty, Finset.card_empty, Finset.sum_singleton,
      Finset.card_singleton, Finset.card_pair (show (0 : Fin 2) ≠ 1 by decide),
      Finset.sum_pair (show (0 : Fin 2) ≠ 1 by decide)] at c0 c1 c2 c3
    rcases hS with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
    · have a0 := c0 0
      have a1 := c1 0
      have a2 := c2 0
      have a3 := c3 0
      have b0 := c0 1
      have b1 := c1 1
      have b2 := c2 1
      have b3 := c3 1
      rw [h0] at a0 a1 a2 a3
      rw [h1] at b0 b1 b2 b3
      simp [e0, e1, e2, e3] at a0 a1 a2 a3 b0 b1 b2 b3
      linarith

/-- **Problem 17.1** (Krishna, p. 247), the contrast: the ascending proxy auction with package bids
reaches a welfare of at least `2 + max(y, z) - 2 ε` with truthful reports. -/
theorem problem_17_1_packages {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (hy1 : y < 1) (hz1 : z < 1)
    {sel : AllocationRule (Fin 2) (Fin 2)} (hsel : IsSellerRule sel) {ε : ℝ} (hε : 0 < ε)
    {b : ℕ → Fin 2 → PackageValue (Fin 2)} (h : IsProxyRun sel (exposureValues y z) ε b) {T : ℕ}
    (hT : IsFinalRound b T) :
    2 + max y z - 2 * ε ≤ welfare (exposureValues y z) (sel (b T)).1 := by
  have hy2 : y ≤ 2 := by linarith
  have hz2 : z ≤ 2 := by linarith
  have h1 := proxy_efficient hsel (fun j S => (show IsPackageValue (exposureValues y z j) from
    isPackageValue_twoGoods (by fin_cases j <;> simp [hy]) (by fin_cases j <;> simp [hz])
      (by fin_cases j <;> simp [hy2]) (by fin_cases j <;> simp [hz2])).nonneg S) hε h hT
  rw [(problem_17_1 hy hy1 hz1).1] at h1
  simpa using h1

/-- **Problem 17.1** (Krishna, p. 247): the end point `y = 1` must be excluded. For `y = 1` both
bidders are content with the efficient allocation at the prices `(1, 1)`. -/
theorem problem_17_1_endpoint {z : ℝ} (hz : z ≤ 1) :
    IsEfficient (exposureValues 1 z) (giveTwo 0 1) ∧
      IsItemOutcome (exposureValues 1 z) 0 (giveTwo 0 1).1 fun _ => 1 := by
  constructor
  · refine (maxWelfare_twoGoods (a := ![1, 2]) (b := ![z, 2]) (ab := ![2, 2]) (c := 3) 0 1
      (by simp; norm_num) fun p q => ?_).2
    have h2 : 2 + z ≤ 3 := by linarith
    have h3 : (2 : ℝ) ≤ 3 := by norm_num
    have h4 : (1 : ℝ) + 2 = 3 := by norm_num
    fin_cases p <;> fin_cases q <;> simp [h2, h3, h4]
  · intro i T
    have hS : ∀ S : Finset (Fin 2), S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0, 1} := by decide
    have h0 : (giveTwo 0 1 : Allocation (Fin 2) (Fin 2)).1 = ![{0}, {1}] := by decide
    rw [h0]
    rcases hS T with rfl | rfl | rfl | rfl <;> fin_cases i <;>
      simp [exposureValues, twoGoods]
    all_goals linarith

end Krishna.PackagesPositions
