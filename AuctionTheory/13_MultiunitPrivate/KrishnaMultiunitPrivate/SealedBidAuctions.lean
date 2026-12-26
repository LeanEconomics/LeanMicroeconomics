/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.IncompleteInformation
import KrishnaMultiunitPrivate.MultiunitWelfare
import KrishnaPrivateValues.Auctions

/-!
# Discriminatory, uniform-price and Vickrey auctions

Krishna, *Auction Theory*, §12.1.1-§12.1.3 (pp. 176-179).

* `MultiunitFormat ι K`: a standard auction of `K` units: the `K` highest bids win (with the tie
  rule of `WinningBids`), and `pay b i n` is what bidder `i` pays at the bids `b` if he gets `n`
  units.
* `discriminatory`, `uniformPrice`, `vickrey`: the three pricing rules.
* `MultiunitFormat.payoff A b i v`: bidder `i`'s expected profit at the bids `b` if `n` units are
  worth `v n` to him, the expectation being over the tie rule. The function `v` is arbitrary, so
  that values may be private or interdependent. `payoff_eq_sum`: the payoff in terms of the
  probabilities `unitProb b i n` of getting `n` units.
* `BidVec K`: nonnegative decreasing vectors, the possible bids. `MultiunitFormat.game`: the auction
  as a game of incomplete information with values `v i x n` that may depend on all signals `x`.
  `MultiunitFormat.privateGame`: his own marginal values depend on his signal only.
* `claim_12_discriminatory_one`, `claim_12_uniform_one`, `claim_12_vickrey_one`: with one unit these
  are the first- and second-price auctions of Chapter 2.
* `claim_12_externality`: the Vickrey payment is an externality.
* `claim_12_payment_order`: at the *same* bids the discriminatory payment is the highest and the
  Vickrey payment the lowest (p. 176 warns that this does not rank equilibrium revenues).
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

/-! ### Formats -/

/-- A **standard auction** of `K` identical units (Krishna, p. 176): the `K` highest bids win. The
pricing rule `pay b i n` is what bidder `i` pays if the bids are `b` and he gets `n` units. -/
structure MultiunitFormat (ι : Type*) (K : ℕ) where
  pay : (ι → Fin K → ℝ) → ι → ℕ → ℝ

variable {ι : Type*} {K : ℕ}

variable (ι K) in
/-- **Discriminatory auction** (Krishna, p. 176): a bidder pays the sum of his winning bids,
`b_1 + ⋯ + b_n`. -/
noncomputable def discriminatory : MultiunitFormat ι K where
  pay b i n := totalValue (b i) n

variable [Fintype ι]

variable (ι K) in
/-- **Uniform-price auction** (Krishna, pp. 177-178): all units are sold at the highest losing
bid. -/
noncomputable def uniformPrice : MultiunitFormat ι K where
  pay b _ n := n * clearingPrice b

variable [DecidableEq ι]

variable (ι K) in
/-- **Vickrey auction** (Krishna, pp. 178-179): a bidder pays `c_K` for the first unit, `c_{K-1}`
for the second unit, and so on, where `c` is the vector of competing bids. -/
noncomputable def vickrey : MultiunitFormat ι K where
  pay b i n := totalValue (fun k => competing b i (Fin.rev k)) n

/-- **p. 179 and (13.3)** (Krishna): a bidder who wins `n` units in a Vickrey auction pays
`∑_{k=1}^n c_{K-n+k}`, the sum of the `n` lowest competing bids. -/
theorem equation_13_3 (b : ι → Fin K → ℝ) (i : ι) {n : ℕ} (hn : n ≤ K) :
    (vickrey ι K).pay b i n =
      ∑ k : Fin n, competing b i ⟨K - n + k, by have := k.2; omega⟩ := by
  change totalValue (fun k => competing b i (Fin.rev k)) n = _
  rw [totalValue_eq_sum_fin _ hn]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
  congr 1
  ext
  have := k.2
  simp only [Fin.val_rev, Fin.val_castLE, Fin.revPerm_apply]
  omega

namespace MultiunitFormat

variable (A : MultiunitFormat ι K)

/-- The expected payment of bidder `i` at the bids `b`, given the tie rule. -/
noncomputable def payment (b : ι → Fin K → ℝ) (i : ι) : ℝ :=
  tieAverage b fun S => A.pay b i (units S i)

/-- The expected profit of bidder `i` at the bids `b` if `n` units are worth `v n` to him. -/
noncomputable def payoff (b : ι → Fin K → ℝ) (i : ι) (v : ℕ → ℝ) : ℝ :=
  tieAverage b fun S => v (units S i) - A.pay b i (units S i)

/-- The seller's revenue at the bids `b`. -/
noncomputable def revenueAt (b : ι → Fin K → ℝ) : ℝ := ∑ i, A.payment b i

end MultiunitFormat

/-- The probability that bidder `i` gets exactly `n` units at the bids `b`. -/
noncomputable def unitProb (b : ι → Fin K → ℝ) (i : ι) (n : ℕ) : ℝ :=
  tieAverage b fun S => if units S i = n then 1 else 0

theorem unitProb_nonneg (b : ι → Fin K → ℝ) (i : ι) (n : ℕ) : 0 ≤ unitProb b i n := by
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun S _ => ?_)
  split_ifs <;> norm_num

/-- The expectation of a function of the number of units that bidder `i` gets. -/
theorem tieAverage_units (b : ι → Fin K → ℝ) (i : ι) (g : ℕ → ℝ) :
    tieAverage b (fun S => g (units S i)) =
      ∑ n ∈ Finset.range (K + 1), unitProb b i n * g n := by
  simp only [unitProb, ← tieAverage_mul_const]
  rw [← tieAverage_sum]
  refine tieAverage_congr fun S _ => ?_
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq, ite_eq_left_of_eq_true]
  exact eq_true (Finset.mem_range.2 (Nat.lt_succ_of_le (units_le S i)))

theorem sum_unitProb [Nonempty ι] (b : ι → Fin K → ℝ) (i : ι) :
    ∑ n ∈ Finset.range (K + 1), unitProb b i n = 1 := by
  have h := tieAverage_units b i fun _ => 1
  simp only [mul_one] at h
  rw [← h]
  obtain ⟨S, hS⟩ := exists_isWinning b
  have hc : ((winningSets b).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 ⟨S, mem_winningSets.2 hS⟩).ne'
  rw [tieAverage, Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hc]

/-- The payoff in terms of the probabilities of getting `n` units. -/
theorem MultiunitFormat.payoff_eq_sum (A : MultiunitFormat ι K) (b : ι → Fin K → ℝ) (i : ι)
    (v : ℕ → ℝ) :
    A.payoff b i v = ∑ n ∈ Finset.range (K + 1), unitProb b i n * (v n - A.pay b i n) :=
  tieAverage_units b i fun n => v n - A.pay b i n

theorem MultiunitFormat.payment_eq_sum (A : MultiunitFormat ι K) (b : ι → Fin K → ℝ) (i : ι) :
    A.payment b i = ∑ n ∈ Finset.range (K + 1), unitProb b i n * A.pay b i n :=
  tieAverage_units b i fun n => A.pay b i n

/-- Expected profit is the expected value of the units less the expected payment. -/
theorem MultiunitFormat.payoff_eq_sub (A : MultiunitFormat ι K) (b : ι → Fin K → ℝ) (i : ι)
    (v : ℕ → ℝ) : A.payoff b i v = tieAverage b (fun S => v (units S i)) - A.payment b i :=
  tieAverage_sub b _ _

/-- If bidder `i` gets `n` units however ties are broken, the payoff is `v n` less the payment. -/
theorem MultiunitFormat.payoff_eq_of_units [Nontrivial ι] (A : MultiunitFormat ι K)
    {b : ι → Fin K → ℝ} {i : ι} {n : ℕ} (h : ∀ S, IsWinning b S → units S i = n) (v : ℕ → ℝ) :
    A.payoff b i v = v n - A.pay b i n :=
  tieAverage_eq fun S hS => by rw [h S hS]

/-- In all three auctions a bidder who gets no unit pays nothing. -/
theorem pay_zero (b : ι → Fin K → ℝ) (i : ι) :
    (discriminatory ι K).pay b i 0 = 0 ∧ (uniformPrice ι K).pay b i 0 = 0 ∧
      (vickrey ι K).pay b i 0 = 0 :=
  ⟨totalValue_zero _, by simp [uniformPrice], totalValue_zero _⟩

/-! ### Measurability -/

omit [DecidableEq ι] [Fintype ι] in
theorem measurableSet_isWinning [Finite ι] (S : Finset (ι × Fin K)) :
    MeasurableSet {b : ι → Fin K → ℝ | IsWinning b S} := by
  have hbid : ∀ c : ι × Fin K, Measurable fun b : ι → Fin K → ℝ => b c.1 c.2 := fun c =>
    (measurable_pi_apply c.2).comp (measurable_pi_apply c.1)
  have : {b : ι → Fin K → ℝ | IsWinning b S} = {_b | S.card = K} ∩
      ⋂ s : ι × Fin K, ⋂ t : ι × Fin K, ⋂ (_ : s ∈ S), ⋂ (_ : t ∉ S),
        {b : ι → Fin K → ℝ | b t.1 t.2 ≤ b s.1 s.2} := by
    ext b
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨h.card, fun s t hs ht => h.le s hs t ht⟩,
      fun h => ⟨h.1, fun s hs t ht => h.2 s t hs ht⟩⟩
  rw [this]
  exact (MeasurableSet.const _).inter (MeasurableSet.iInter fun s => MeasurableSet.iInter fun t =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le (hbid t) (hbid s))

omit [DecidableEq ι] in
/-- Averages over the tie rule are measurable functions of the bids. -/
theorem measurable_tieAverage {β : Type*} [MeasurableSpace β] {g : β → ι → Fin K → ℝ}
    (hg : Measurable g) {f : β → Finset (ι × Fin K) → ℝ} (hf : ∀ S, Measurable fun x => f x S) :
    Measurable fun x => tieAverage (g x) (f x) := by
  classical
  have hs : ∀ S, MeasurableSet {x | IsWinning (g x) S} := fun S =>
    hg (measurableSet_isWinning S)
  have h1 : ∀ x, tieAverage (g x) (f x) =
      (∑ S : Finset (ι × Fin K), if IsWinning (g x) S then (1 : ℝ) else 0)⁻¹ *
        ∑ S : Finset (ι × Fin K), if IsWinning (g x) S then f x S else 0 := fun x => by
    have : winningSets (g x) = Finset.univ.filter fun S => IsWinning (g x) S := by
      ext S; simp [mem_winningSets]
    rw [tieAverage, this, Finset.sum_filter, Finset.card_filter]
    push_cast
    rfl
  simp only [h1]
  refine (Finset.measurable_sum _ fun S _ => ?_).inv.mul (Finset.measurable_sum _ fun S _ => ?_)
  · exact Measurable.ite (hs S) measurable_const measurable_const
  · exact Measurable.ite (hs S) (hf S) measurable_const

theorem measurable_unitProb (i : ι) (n : ℕ) :
    Measurable fun b : ι → Fin K → ℝ => unitProb b i n :=
  measurable_tieAverage measurable_id fun _ => measurable_const

/-- The pricing rule is measurable in the bids. -/
def MultiunitFormat.IsMeasurable (A : MultiunitFormat ι K) : Prop :=
  ∀ i n, Measurable fun b => A.pay b i n

/-- The payoff is measurable in the bids and the values of the units. -/
theorem MultiunitFormat.IsMeasurable.payoff {A : MultiunitFormat ι K} (h : A.IsMeasurable) (i : ι)
    {β : Type*} [MeasurableSpace β] {g : β → ι → Fin K → ℝ} (hg : Measurable g) {v : β → ℕ → ℝ}
    (hv : ∀ n, Measurable fun x => v x n) : Measurable fun x => A.payoff (g x) i (v x) :=
  measurable_tieAverage hg fun _ => (hv _).sub ((h i _).comp hg)

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_bid (i : ι) (k : Fin K) : Measurable fun b : ι → Fin K → ℝ => b i k :=
  (measurable_pi_apply k).comp (measurable_pi_apply i)

omit [DecidableEq ι] in
theorem measurable_clearingPrice : Measurable (clearingPrice : (ι → Fin K → ℝ) → ℝ) :=
  (measurable_orderStat (K + 1)).comp
    (measurable_pi_iff.2 fun c : ι × Fin K => measurable_bid c.1 c.2)

theorem measurable_competing (i : ι) (k : Fin K) :
    Measurable fun b : ι → Fin K → ℝ => competing b i k :=
  (measurable_orderStat _).comp
    (measurable_pi_iff.2 fun c : {j // j ≠ i} × Fin K => measurable_bid c.1.1 c.2)

omit [Fintype ι] [DecidableEq ι] in
theorem discriminatory_isMeasurable : (discriminatory ι K).IsMeasurable := fun i n =>
  (measurable_totalValue n).comp (measurable_pi_apply i)

omit [DecidableEq ι] in
omit [DecidableEq ι] in
theorem uniformPrice_isMeasurable : (uniformPrice ι K).IsMeasurable := fun _ _ =>
  measurable_const.mul measurable_clearingPrice

theorem vickrey_isMeasurable : (vickrey ι K).IsMeasurable := fun i n =>
  (measurable_totalValue n).comp (measurable_pi_iff.2 fun k => measurable_competing i (Fin.rev k))

/-! ### The auctions as games -/

/-- A **bid vector** (Krishna, p. 174): `K` nonnegative bids with `b_1 ≥ b_2 ≥ ⋯ ≥ b_K`. Vectors of
marginal values are of the same form (p. 185). -/
abbrev BidVec (K : ℕ) := {b : Fin K → ℝ // Antitone b ∧ ∀ k, 0 ≤ b k}

/-- A standard auction as a game of incomplete information: the signals have any joint distribution,
and `n` units are worth `v i x n` to bidder `i` at the signals `x`. -/
noncomputable def MultiunitFormat.game (A : MultiunitFormat ι K) {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (S : SignalStructure X) (v : ι → (∀ j, X j) → ℕ → ℝ) :
    IncompleteGame (fun _ : ι => BidVec K) X where
  signals := S
  payoff i b x := A.payoff (fun j => (b j).1) i (v i x)

/-- A standard auction with **private values** (Krishna, p. 185): bidder `i`'s signal `x i`
determines the vector `val i (x i)` of his marginal values. (The signal is this vector itself if
`val i` is the identity or an inclusion.) The signals of different bidders have any joint
distribution. -/
noncomputable def MultiunitFormat.privateGame (A : MultiunitFormat ι K) {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (S : SignalStructure X) (val : ∀ i, X i → BidVec K) :
    IncompleteGame (fun _ : ι => BidVec K) X :=
  A.game S fun i x => totalValue (val i (x i)).1

/-! ### Comparison of the payments -/

/-- **p. 179** (Krishna): in a Vickrey auction every bidder pays the externality he exerts on the
others: the highest total value, according to their bids, that the others could derive from the
`K` units if he were absent, less what they get when he is present. -/
theorem claim_12_externality [Nontrivial ι] {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j))
    (h0 : ∀ j k, 0 ≤ b j k) {S : Finset (ι × Fin K)} (hS : IsWinning b S) (i : ι) :
    IsGreatest {w | ∃ q : ι → ℕ, ∑ j ∈ Finset.univ.erase i, q j ≤ K ∧
      w = ∑ j ∈ Finset.univ.erase i, totalValue (b j) (q j)}
      ((vickrey ι K).pay b i (units S i) +
        ∑ j ∈ Finset.univ.erase i, totalValue (b j) (units S j)) :=
  externality hb h0 hS i

/-- **p. 176** (Krishna): if the *same* bids are submitted in all three auctions, every bidder pays
the most in the discriminatory and the least in the Vickrey auction. As the text warns, this says
nothing about revenues in equilibrium. -/
theorem claim_12_payment_order [Nontrivial ι] {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j))
    {S : Finset (ι × Fin K)} (hS : IsWinning b S) (i : ι) :
    (vickrey ι K).pay b i (units S i) ≤ (uniformPrice ι K).pay b i (units S i) ∧
      (uniformPrice ι K).pay b i (units S i) ≤ (discriminatory ι K).pay b i (units S i) := by
  have hu := units_le S i
  have hconst : (uniformPrice ι K).pay b i (units S i) =
      totalValue (fun _ : Fin K => clearingPrice b) (units S i) := by
    rw [totalValue_eq_sum_fin _ hu]
    simp [uniformPrice]
  rw [hconst]
  rcases Nat.eq_zero_or_pos (units S i) with h0 | hpos
  · simp [h0, totalValue_zero, vickrey, discriminatory]
  have hK : 0 < K := by omega
  have key : ∀ (x y : Fin K → ℝ), (∀ k : Fin K, (k : ℕ) < units S i → x k ≤ y k) →
      totalValue x (units S i) ≤ totalValue y (units S i) := fun x y h =>
    Finset.sum_le_sum fun k _ => by
      split_ifs with hk
      · exact h k hk
      · exact le_rfl
  obtain ⟨-, h2, -⟩ := hS.clearingPrice_spec hK
  obtain ⟨h3, h4⟩ := claim_12_price_a hb hS (i := i) (k := ⟨units S i - 1, by omega⟩)
    (by simp only; omega)
  constructor
  · refine key _ _ fun k hk => ?_
    have h5 : competing b i (Fin.rev ⟨units S i - 1, by omega⟩) ≤ clearingPrice b := by
      rcases Nat.lt_or_ge (units S i) K with h | h
      · exact (le_max_right _ _).trans_eq (h3 ⟨units S i, h⟩ (by simp only; omega)).symm
      · exact (h4 (by simp only; omega)).ge
    refine (competing_antitone b i (Fin.rev_le_rev.2 ?_)).trans h5
    exact Fin.le_def.2 (by simp only; omega)
  · refine key _ _ fun k hk => ?_
    obtain ⟨l, hl, hlS⟩ := exists_won_ge hk
    exact (h2 _ hlS).trans (hb i hl)

/-! ### One unit -/

omit [DecidableEq ι] in
/-- With one unit, the sets of winning bids are the highest bids. -/
theorem isWinning_one_iff {b : ι → Fin 1 → ℝ} (h0 : ∀ j, 0 ≤ b j 0) (S : Finset (ι × Fin 1)) :
    IsWinning b S ↔ ∃ j ∈ PrivateValues.winners 0 fun j => b j 0, S = {(j, 0)} := by
  classical
  constructor
  · intro h
    obtain ⟨⟨j, k⟩, hS⟩ := Finset.card_eq_one.1 h.card
    obtain rfl : k = 0 := Subsingleton.elim _ _
    refine ⟨j, PrivateValues.mem_winners.2 ⟨h0 j, fun l => ?_⟩, hS⟩
    by_cases hl : l = j
    · rw [hl]
    · exact h.le (j, 0) (by simp [hS]) (l, 0) (by simp [hS, hl])
  · rintro ⟨j, hj, rfl⟩
    refine ⟨Finset.card_singleton _, fun s hs t _ => ?_⟩
    rw [Finset.mem_singleton] at hs
    subst hs
    have := (PrivateValues.mem_winners.1 hj).2 t.1
    rwa [Subsingleton.elim t.2 0]

omit [DecidableEq ι] in
/-- With one unit the tie rule is that of Chapter 2: every highest bidder gets the unit with equal
probability. -/
theorem tieAverage_one (b : ι → Fin 1 → ℝ) (h0 : ∀ j, 0 ≤ b j 0)
    (f : Finset (ι × Fin 1) → ℝ) :
    tieAverage b f = ∑ j, PrivateValues.winProb 0 (fun j => b j 0) j * f {(j, 0)} := by
  classical
  classical
  set W := PrivateValues.winners 0 fun j => b j 0 with hW
  have hinj : Set.InjOn (fun j : ι => ({(j, 0)} : Finset (ι × Fin 1))) W := fun j _ l _ h => by
    have := Finset.singleton_injective h
    exact (Prod.ext_iff.1 this).1
  have himg : winningSets b = W.image fun j => {(j, 0)} := by
    ext S
    rw [mem_winningSets, isWinning_one_iff h0, Finset.mem_image]
    exact ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, h.symm⟩, fun ⟨j, hj, h⟩ => ⟨j, hj, h.symm⟩⟩
  rw [tieAverage, himg, Finset.card_image_of_injOn hinj, Finset.sum_image hinj, Finset.mul_sum]
  have h1 : ∀ j, PrivateValues.winProb 0 (fun j => b j 0) j * f {(j, 0)} =
      if j ∈ W then (W.card : ℝ)⁻¹ * f {(j, 0)} else 0 := fun j => by
    by_cases hj : j ∈ W
    · rw [PrivateValues.winProb_of_mem hj, ← hW]; simp [hj]
    · rw [PrivateValues.winProb_of_notMem hj]; simp [hj]
  simp only [h1, Finset.sum_ite_mem, Finset.univ_inter]

/-- With one unit a bidder's expected payoff is a sum over winning and losing. -/
theorem payoff_one [Nonempty ι] (A : MultiunitFormat ι 1) (b : ι → Fin 1 → ℝ)
    (h0 : ∀ j, 0 ≤ b j 0) (i : ι) (v : ℕ → ℝ) :
    A.payoff b i v = PrivateValues.winProb 0 (fun j => b j 0) i * (v 1 - A.pay b i 1) +
      (1 - PrivateValues.winProb 0 (fun j => b j 0) i) * (v 0 - A.pay b i 0) := by
  have hu : ∀ j, units ({(j, 0)} : Finset (ι × Fin 1)) i = if j = i then 1 else 0 := fun j => by
    by_cases h : j = i <;> simp [units, Finset.filter_singleton, h]
  rw [MultiunitFormat.payoff, tieAverage_one b h0]
  simp only [hu]
  have h1 := PrivateValues.sum_winProb (r := 0) (b := fun j => b j 0)
    ⟨Classical.arbitrary ι, h0 _⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1 ⊢
  simp only [↓reduceIte]
  congr 1
  rw [show 1 - PrivateValues.winProb 0 (fun j => b j 0) i =
    ∑ j ∈ Finset.univ.erase i, PrivateValues.winProb 0 (fun j => b j 0) j by linarith,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.ne_of_mem_erase hj, ↓reduceIte]

/-- **p. 177** (Krishna): with a single unit for sale the discriminatory auction is the first-price
auction. -/
theorem claim_12_discriminatory_one [Nonempty ι] (b : ι → Fin 1 → ℝ) (h0 : ∀ j, 0 ≤ b j 0)
    (i : ι) {v : ℕ → ℝ} (hv : v 0 = 0) :
    (discriminatory ι 1).payoff b i v =
      (PrivateValues.firstPrice ι 0).payoff (fun j => b j 0) i (v 1) := by
  rw [payoff_one _ b h0, PrivateValues.firstPrice_payoff, hv, (pay_zero b i).1]
  have : (discriminatory ι 1).pay b i 1 = b i 0 := by simp [discriminatory, totalValue]
  rw [this]
  ring

omit [DecidableEq ι] in
omit [DecidableEq ι] in
/-- With one unit the highest losing bid is the second-highest bid. -/
theorem clearingPrice_one (b : ι → Fin 1 → ℝ) : clearingPrice b = orderStat 2 fun j => b j 0 := by
  classical
  have h := orderStat_comp_equiv (Equiv.prodUnique ι (Fin 1)) 2 fun j => b j 0
  rw [← h, clearingPrice]
  congr 1
  funext c
  rw [Subsingleton.elim c.2 0]
  rfl

/-- With one unit the competing bid is the highest bid of the others. -/
theorem competing_one (b : ι → Fin 1 → ℝ) (i : ι) :
    competing b i 0 = PrivateValues.highestRival (fun j => b j 0) i := by
  have h := orderStat_comp_equiv (Equiv.prodUnique {j // j ≠ i} (Fin 1)) 1
    fun j : {j // j ≠ i} => b j 0
  rw [PrivateValues.highestRival, ← h, competing]
  congr 1
  funext c
  rw [Subsingleton.elim c.2 0]
  rfl

/-- **p. 179** (Krishna): with a single unit for sale the Vickrey auction is the second-price
auction. -/
theorem claim_12_vickrey_one [Nontrivial ι] (b : ι → Fin 1 → ℝ) (h0 : ∀ j, 0 ≤ b j 0)
    (i : ι) {v : ℕ → ℝ} (hv : v 0 = 0) :
    (vickrey ι 1).payoff b i v =
      (PrivateValues.secondPrice ι 0).payoff (fun j => b j 0) i (v 1) := by
  rw [payoff_one _ b h0, PrivateValues.secondPrice_payoff, hv, (pay_zero b i).2.2]
  have : (vickrey ι 1).pay b i 1 = PrivateValues.highestRival (fun j => b j 0) i := by
    rw [← competing_one]
    simp [vickrey, totalValue]
  obtain ⟨j, -, hj⟩ := PrivateValues.exists_highestRival_eq (fun j => b j 0) i
  rw [this, max_eq_right (hj ▸ h0 j)]
  ring

/-- **p. 178** (Krishna): with a single unit for sale the uniform-price auction is the second-price
auction. -/
theorem claim_12_uniform_one [Nontrivial ι] (b : ι → Fin 1 → ℝ) (h0 : ∀ j, 0 ≤ b j 0)
    (i : ι) {v : ℕ → ℝ} (hv : v 0 = 0) :
    (uniformPrice ι 1).payoff b i v =
      (PrivateValues.secondPrice ι 0).payoff (fun j => b j 0) i (v 1) := by
  rw [payoff_one _ b h0, PrivateValues.secondPrice_payoff, hv, (pay_zero b i).2.1]
  by_cases hi : i ∈ PrivateValues.winners 0 fun j => b j 0
  · have : (uniformPrice ι 1).pay b i 1 = PrivateValues.highestRival (fun j => b j 0) i := by
      rw [PrivateValues.highestRival_eq_orderStat_two (PrivateValues.mem_winners.1 hi).2,
        ← clearingPrice_one]
      simp [uniformPrice]
    obtain ⟨j, -, hj⟩ := PrivateValues.exists_highestRival_eq (fun j => b j 0) i
    rw [this, max_eq_right (hj ▸ h0 j)]
    ring
  · rw [PrivateValues.winProb_of_notMem hi]
    ring

end Krishna.MultiunitPrivate
