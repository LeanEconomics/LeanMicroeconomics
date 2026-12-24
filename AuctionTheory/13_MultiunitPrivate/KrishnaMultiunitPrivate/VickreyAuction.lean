/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.SealedBidAuctions

/-!
# Truthful bidding in the Vickrey auction

Krishna, *Auction Theory*, §13.2 (pp. 187-189).

* `vickrey_payoff_eq`, `vickrey_payoff_truthful`: the profit in a Vickrey auction is the sum of
  `x_k - p_k` over the units won, where `p_k = c_{K-k+1}` is the price of the `k`-th unit; bidding
  truthfully wins exactly the units on which there is something to be gained.
* `proposition_13_1`: bidding one's values is a weakly dominant strategy, for any joint distribution
  of the signals and for asymmetric bidders. `proposition_13_1_exPost`: truthful bidding is an ex
  post equilibrium.
* `proposition_13_2`: the resulting allocation is efficient for all values and however ties are
  broken.
* `claim_13_prices_monotone`, `claim_13_prices_printed_false`: the prices of the successive units
  are increasing if the `k`-th unit costs `c_{K-k+1}`, but not with the formula on p. 187.
* `example_13_unfair`, `claim_13_unfair`: of two bidders who win the same number of units the one
  with the higher bids pays less.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

/-! ### Two general facts -/

/-- Suppose a profile is optimal for everybody whatever the signals. If the payoffs at the profile
are measurable, nonnegative, and bounded for each signal of the player, then the profile is a
Bayesian-Nash equilibrium, and so an ex post equilibrium. No assumption is needed on the payoffs
after deviations. -/
theorem noRegret_isExPost {ι : Type*} [DecidableEq ι] {A X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {G : IncompleteGame A X} {α : ∀ i, X i → A i}
    (h : G.NoRegret α) (hm : ∀ i, Measurable fun x => G.payoff i (playAt α x) x)
    (h0 : ∀ i x, 0 ≤ G.payoff i (playAt α x) x) {C : ∀ i, X i → ℝ}
    (hC : ∀ i x, G.payoff i (playAt α x) x ≤ C i (x i)) : G.IsExPost α := by
  refine ⟨fun i t a => ?_, h⟩
  have hown := (G.post_spec i).own t
  have := ((G.post_spec i).markov).isProbabilityMeasure t
  rw [G.interim_self]
  have hint : Integrable (fun x => G.payoff i (playAt α x) x) (G.post i t) := by
    refine Integrable.of_bound (hm i).aestronglyMeasurable (C i t) ?_
    filter_upwards [hown] with x hx
    rw [Real.norm_of_nonneg (h0 i x), ← hx]
    exact hC i x
  by_cases hd : Integrable (G.devPayoff α i a) (G.post i t)
  · exact integral_mono hd hint fun x => h i x a
  · rw [IncompleteGame.interim, integral_undef hd]
    exact integral_nonneg fun x => h0 i x

variable {K : ℕ}

/-- A sum over the first `m` units differs strictly from the largest one if a unit with nonzero
surplus is wrongly included or excluded. -/
theorem totalValue_lt_of_sign {y : Fin K → ℝ} {n m : ℕ} (h1 : ∀ k : Fin K, (k : ℕ) < n → 0 ≤ y k)
    (h2 : ∀ k : Fin K, n ≤ (k : ℕ) → y k ≤ 0) {k : Fin K}
    (hk : 0 < y k ∧ m ≤ k ∨ y k < 0 ∧ (k : ℕ) < m) : totalValue y m < totalValue y n := by
  refine Finset.sum_lt_sum (fun l _ => ?_) ⟨k, Finset.mem_univ k, ?_⟩
  · split_ifs with h3 h4 h4
    · exact le_rfl
    · exact h2 l (not_lt.1 h4)
    · exact h1 l h4
    · exact le_rfl
  · rcases hk with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have h5 : (k : ℕ) < n := by
        by_contra h
        exact absurd (h2 k (not_lt.1 h)) (not_le.2 h3)
      simp only [h5, not_lt.2 h4, ↓reduceIte]
      exact h3
    · have h5 : ¬ (k : ℕ) < n := fun h => absurd (h1 k h) (not_le.2 h3)
      simp only [h5, h4, ↓reduceIte]
      exact h3

/-! ### The profit in a Vickrey auction -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

omit [Nontrivial ι] in
/-- The profit of a bidder with values `x` in a Vickrey auction: on each unit won he gains his
marginal value less the price of this unit. -/
theorem vickrey_payoff_eq (b : ι → Fin K → ℝ) (i : ι) (x : Fin K → ℝ) :
    (vickrey ι K).payoff b i (totalValue x) =
      tieAverage b fun S => totalValue (fun k => x k - competing b i (Fin.rev k)) (units S i) :=
  tieAverage_congr fun _ _ => totalValue_sub_totalValue _ _ _

/-- **p. 188** (Krishna, proof of Proposition 13.1): if bidder `i` bids his values and wins `n`
units, the values of the first `n` units are at least equal to their prices, and those of the
other units are at most equal to their prices. -/
theorem claim_13_truthful_signs {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j))
    {S : Finset (ι × Fin K)} (hS : IsWinning b S) (i : ι) :
    (∀ k : Fin K, (k : ℕ) < units S i → 0 ≤ b i k - competing b i (Fin.rev k)) ∧
      ∀ k : Fin K, units S i ≤ (k : ℕ) → b i k - competing b i (Fin.rev k) ≤ 0 :=
  ⟨fun _ hk => sub_nonneg.2 (hS.competing_le hb hk),
    fun _ hk => sub_nonpos.2 (hS.le_competing hb hk)⟩

/-- The profit from truthful bidding does not depend on how ties are broken. -/
theorem vickrey_payoff_truthful {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j))
    {S : Finset (ι × Fin K)} (hS : IsWinning b S) (i : ι) :
    (vickrey ι K).payoff b i (totalValue (b i)) =
      totalValue (fun k => b i k - competing b i (Fin.rev k)) (units S i) := by
  rw [vickrey_payoff_eq]
  refine tieAverage_eq fun T hT => ?_
  have h1 := claim_13_truthful_signs hb hS i
  have h2 := claim_13_truthful_signs hb hT i
  exact le_antisymm (totalValue_le_of_sign h1.1 h1.2 _) (totalValue_le_of_sign h2.1 h2.2 _)

/-- **p. 188** (Krishna, proof of Proposition 13.1): with the values `x`, no number of units gives a
higher profit at the prices `c_K, c_{K-1}, …` than truthful bidding does. -/
theorem vickrey_le_truthful {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j)) (i : ι) (m : ℕ) :
    totalValue (fun k => b i k - competing b i (Fin.rev k)) m ≤
      (vickrey ι K).payoff b i (totalValue (b i)) := by
  obtain ⟨S, hS⟩ := exists_isWinning b
  rw [vickrey_payoff_truthful hb hS i]
  have h1 := claim_13_truthful_signs hb hS i
  exact totalValue_le_of_sign h1.1 h1.2 m

/-- The profit from truthful bidding is nonnegative and at most the value of all units. -/
theorem vickrey_truthful_bounds (b : ι → BidVec K) (i : ι) :
    0 ≤ (vickrey ι K).payoff (fun j => (b j).1) i (totalValue (b i).1) ∧
      (vickrey ι K).payoff (fun j => (b j).1) i (totalValue (b i).1) ≤ totalValue (b i).1 K := by
  have hb : ∀ j, Antitone (b j).1 := fun j => (b j).2.1
  constructor
  · have h := vickrey_le_truthful hb i 0
    rwa [totalValue_zero] at h
  · refine tieAverage_le fun S _ => ?_
    have h1 : 0 ≤ (vickrey ι K).pay (fun j => (b j).1) i (units S i) :=
      totalValue_nonneg (fun k => competing_nonneg (fun j => (b j).2.2) i _) _
    have h2 : totalValue (b i).1 (units S i) ≤ totalValue (b i).1 K :=
      Finset.sum_le_sum fun k _ => by
        have := (b i).2.2 k
        split_ifs <;> first | exact le_rfl | exact this | exact absurd k.2 ‹_›
    linarith

/-- If all rivals bid `p` for all units, all competing bids are `p`. -/
theorem competing_const {b : ι → Fin K → ℝ} {i : ι} {p : ℝ} (h : ∀ j, j ≠ i → ∀ k, b j k = p)
    (k : Fin K) : competing b i k = p := by
  obtain ⟨c, hc⟩ := exists_orderStat_eq (k := (k : ℕ) + 1) (by omega)
    ((Nat.succ_le_of_lt k.2).trans (le_card_rivalBids i))
    fun c : {j // j ≠ i} × Fin K => b c.1 c.2
  exact hc.trans (h c.1 c.1.2 c.2)

/-! ### Propositions 13.1 and 13.2 -/

variable {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- Truthful bidding in the Vickrey auction is optimal whatever the others bid. -/
theorem vickrey_isAlwaysOptimal (S : SignalStructure X) (val : ∀ i, X i → BidVec K) (i : ι) :
    ((vickrey ι K).privateGame S val).IsAlwaysOptimal i (val i) := by
  intro x a b
  change (vickrey ι K).payoff (fun j => (Function.update a i b j).1) i _ ≤
    (vickrey ι K).payoff (fun j => (Function.update a i (val i (x i)) j).1) i _
  set c : ι → Fin K → ℝ := fun j => (Function.update a i (val i (x i)) j).1 with hc
  have hci : c i = (val i (x i)).1 := by simp [hc]
  have hcomp : competing (fun j => (Function.update a i b j).1) i = competing c i :=
    competing_congr fun j hj => by simp [hc, hj]
  rw [vickrey_payoff_eq, hcomp, ← hci]
  exact tieAverage_le fun T _ =>
    vickrey_le_truthful (fun j => (Function.update a i (val i (x i)) j).2.1) i _

/-- **Proposition 13.1** (Krishna, p. 188): in a Vickrey auction it is a weakly dominant strategy to
bid one's marginal values, `β^V(x) = x`. The signals may have any joint distribution, and bidders
may be asymmetric. Weak dominance is meant in the sense of Appendix F: truthful bidding is never
worse than another strategy, whatever the others bid, and for every other strategy there are bids of
the others against which it is strictly better. -/
theorem proposition_13_1 (S : SignalStructure X) (val : ∀ i, X i → BidVec K) :
    ((vickrey ι K).privateGame S val).IsDominantEq val := by
  intro i
  rw [IncompleteGame.isDominant_iff]
  refine ⟨vickrey_isAlwaysOptimal S val i, fun α' hne => ?_⟩
  obtain ⟨t, ht⟩ := Function.ne_iff.1 hne
  -- a profile of signals in which bidder `i` has the signal `t`
  have := S.prior_prob
  obtain ⟨x₀⟩ : Nonempty (∀ j, X j) := nonempty_of_isProbabilityMeasure S.prior
  set v := val i t with hv
  set a := α' t with ha
  obtain ⟨k, hk⟩ : ∃ k, a.1 k ≠ v.1 k := by
    by_contra h
    push Not at h
    exact ht (Subtype.ext (funext h))
  set p : ℝ := (a.1 k + v.1 k) / 2 with hp
  have hp0 : 0 ≤ p := by
    have h1 := a.2.2 k
    have h2 := v.2.2 k
    linarith
  set r : BidVec K := ⟨fun _ => p, fun _ _ _ => le_rfl, fun _ => hp0⟩ with hr
  refine ⟨Function.update x₀ i t, fun _ => r, ?_⟩
  rw [Function.update_self]
  change (vickrey ι K).payoff (fun j => (Function.update (fun _ => r) i a j).1) i
      (totalValue (val i (Function.update x₀ i t i)).1) ≠
    (vickrey ι K).payoff (fun j => (Function.update (fun _ => r) i v j).1) i
      (totalValue (val i (Function.update x₀ i t i)).1)
  rw [Function.update_self, ← hv]
  refine ne_of_lt ?_
  set ba : ι → Fin K → ℝ := fun j => (Function.update (fun _ => r) i a j).1 with hba
  set bv : ι → Fin K → ℝ := fun j => (Function.update (fun _ => r) i v j).1 with hbv
  have hbaA : ∀ j, Antitone (ba j) := fun j => (Function.update (fun _ => r) i a j).2.1
  have hbvA : ∀ j, Antitone (bv j) := fun j => (Function.update (fun _ => r) i v j).2.1
  have hbai : ba i = a.1 := by simp [hba]
  have hbvi : bv i = v.1 := by simp [hbv]
  have hca : ∀ l, competing ba i l = p := competing_const fun j hj l => by simp [hba, hj, hr]
  have hcv : ∀ l, competing bv i l = p := competing_const fun j hj l => by simp [hbv, hj, hr]
  obtain ⟨T, hT⟩ := exists_isWinning bv
  have hsgn := claim_13_truthful_signs hbvA hT i
  have h1 := vickrey_payoff_truthful hbvA hT i
  simp only [hbvi, hcv] at hsgn h1
  rw [h1, vickrey_payoff_eq]
  simp only [hca]
  obtain ⟨T', hT', hle⟩ := exists_tieAverage_le ba fun S =>
    totalValue (fun k => v.1 k - p) (units S i)
  refine hle.trans_lt (totalValue_lt_of_sign hsgn.1 hsgn.2 (k := k) ?_)
  rcases lt_or_gt_of_ne hk with h | h
  · refine Or.inl ⟨by linarith, ?_⟩
    by_contra hlt
    have := hT'.competing_le hbaA (not_le.1 hlt)
    rw [hca, hbai] at this
    linarith
  · refine Or.inr ⟨by linarith, ?_⟩
    by_contra hlt
    have := hT'.le_competing hbaA (not_lt.1 hlt)
    rw [hca, hbai] at this
    linarith

/-- Truthful bidding in the Vickrey auction is an **ex post equilibrium**, and in particular a
Bayesian-Nash equilibrium, whatever the joint distribution of the signals. -/
theorem proposition_13_1_exPost (S : SignalStructure X) (val : ∀ i, X i → BidVec K)
    (hval : ∀ i, Measurable (val i)) : ((vickrey ι K).privateGame S val).IsExPost val := by
  have hbid : Measurable fun x : ∀ j, X j => fun j => (val j (x j)).1 :=
    measurable_pi_iff.2 fun j =>
      measurable_subtype_coe.comp ((hval j).comp (measurable_pi_apply j))
  refine noRegret_isExPost (IncompleteGame.noRegret_of_isAlwaysOptimal fun i =>
    vickrey_isAlwaysOptimal S val i) (fun i => ?_)
    (fun i x => (vickrey_truthful_bounds (fun j => val j (x j)) i).1)
    (C := fun i t => totalValue (val i t).1 K)
    (fun i x => (vickrey_truthful_bounds (fun j => val j (x j)) i).2)
  exact vickrey_isMeasurable.payoff i hbid fun n =>
    (measurable_totalValue n).comp ((measurable_pi_apply i).comp hbid)

omit [Nontrivial ι] [(i : ι) → MeasurableSpace (X i)] in
/-- **Proposition 13.2** (Krishna, p. 188): in the equilibrium of the Vickrey auction in which
everybody bids his values, the units are allocated efficiently, for all signals and however ties
are broken: no allocation of at most `K` units gives a higher total value. -/
theorem proposition_13_2 (val : ∀ i, X i → BidVec K) (x : ∀ j, X j) {S : Finset (ι × Fin K)}
    (hS : IsWinning (fun j => (playAt val x j).1) S) :
    IsEfficientAlloc (fun j => (val j (x j)).1) (units S) :=
  IsWinning.isEfficientAlloc (fun j => (val j (x j)).2.1) (fun j => (val j (x j)).2.2) hS

/-! ### The prices of the successive units -/

/-- **p. 187** (Krishna), corrected: the price of the `k`-th unit, `c_{K-k+1}`, increases with
`k`. -/
theorem claim_13_prices_monotone (b : ι → Fin K → ℝ) (i : ι) :
    Monotone fun k => competing b i (Fin.rev k) := fun _ _ h =>
  competing_antitone b i (Fin.rev_le_rev.2 h)

omit [Nontrivial ι] in
/-- With two bidders the competing bids of one are the bids of the other. -/
theorem competing_of_two {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j)) {i j : ι} (hij : j ≠ i)
    (h : ∀ l, l = i ∨ l = j) (k : Fin K) : competing b i k = b j k := by
  have hu : ∀ l : {l // l ≠ i}, l = ⟨j, hij⟩ := fun l =>
    Subtype.ext ((h l).resolve_left l.2)
  have : Unique {l // l ≠ i} := ⟨⟨⟨j, hij⟩⟩, hu⟩
  have h1 := orderStat_eq_of_antitone (Equiv.uniqueProd (Fin K) {l // l ≠ i}).symm
    (x := fun c : {l // l ≠ i} × Fin K => b c.1 c.2) (fun m n hmn => by
      simp only [Equiv.uniqueProd_symm_apply]
      exact hb _ hmn) k
  rw [competing, h1]
  simp only [Equiv.uniqueProd_symm_apply]
  rw [hu default]

/-- **p. 187** (Krishna), as printed, is false: with `p_k = c_{K-n+k}` for the `k`-th of `n` units
the prices are *decreasing* in `k`. For example, if a bidder wins two units against the bids
`(2, 1)`, the formula gives `p_1 = c_1 = 2` and `p_2 = c_2 = 1`. -/
theorem claim_13_prices_printed_false :
    ∃ b : Fin 2 → Fin 2 → ℝ, (∀ j, Antitone (b j)) ∧ (∀ S, IsWinning b S → units S 0 = 2) ∧
      ¬ Monotone fun k : Fin 2 => competing b 0 ⟨2 - 2 + k, by omega⟩ := by
  have hb : ∀ j, Antitone ((![![4, 3], ![2, 1]] : Fin 2 → Fin 2 → ℝ) j) := fun j => by
    refine Fin.antitone_iff_succ_le.2 fun k => ?_
    fin_cases j <;> fin_cases k <;> norm_num
  have hc := fun k => competing_of_two hb (i := 0) (j := 1) (by decide) (by decide) k
  refine ⟨_, hb, ?_, fun h => ?_⟩
  · rw [claim_12_units_iff _ hb 0 le_rfl]
    refine ⟨fun k hk => ?_, fun k hk => absurd hk k.2.ne⟩
    obtain rfl : k = 1 := Fin.ext (by simpa using hk)
    rw [hc]
    norm_num [Fin.rev]
  · have := h (show (0 : Fin 2) ≤ 1 by decide)
    simp only [hc] at this
    norm_num at this

/-! ### Payments of the two bidders -/

/-- **p. 189** (Krishna): two bidders with the values `(10, 6)` and `(9, 2)`. In the Vickrey auction
each wins one unit; bidder 1 pays `2` and bidder 2 pays `6`. -/
theorem example_13_unfair :
    (∀ S, IsWinning (![![10, 6], ![9, 2]] : Fin 2 → Fin 2 → ℝ) S → units S = ![1, 1]) ∧
      (vickrey (Fin 2) 2).payment ![![10, 6], ![9, 2]] 0 = 2 ∧
        (vickrey (Fin 2) 2).payment ![![10, 6], ![9, 2]] 1 = 6 := by
  have hb : ∀ j, Antitone ((![![10, 6], ![9, 2]] : Fin 2 → Fin 2 → ℝ) j) := fun j => by
    refine Fin.antitone_iff_succ_le.2 fun k => ?_
    fin_cases j <;> fin_cases k <;> norm_num
  have h0 := fun k => competing_of_two hb (i := 0) (j := 1) (by decide) (by decide) k
  have h1 := fun k => competing_of_two hb (i := 1) (j := 0) (by decide) (by decide) k
  have hu0 : ∀ S, IsWinning (![![10, 6], ![9, 2]] : Fin 2 → Fin 2 → ℝ) S → units S 0 = 1 := by
    rw [claim_12_units_iff _ hb 0 (by norm_num)]
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · obtain rfl : k = 0 := Fin.ext (by simpa using hk)
      rw [h0]; norm_num [Fin.rev]
    · obtain rfl : k = 1 := Fin.ext (by simpa using hk)
      rw [h0]; norm_num [Fin.rev]
  have hu1 : ∀ S, IsWinning (![![10, 6], ![9, 2]] : Fin 2 → Fin 2 → ℝ) S → units S 1 = 1 := by
    rw [claim_12_units_iff _ hb 1 (by norm_num)]
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · obtain rfl : k = 0 := Fin.ext (by simpa using hk)
      rw [h1]; norm_num [Fin.rev]
    · obtain rfl : k = 1 := Fin.ext (by simpa using hk)
      rw [h1]; norm_num [Fin.rev]
  refine ⟨fun S hS => funext fun j => ?_, ?_, ?_⟩
  · fin_cases j
    · exact hu0 S hS
    · exact hu1 S hS
  · refine tieAverage_eq fun S hS => ?_
    rw [hu0 S hS]
    simp [vickrey, totalValue, Fin.sum_univ_two, h0, Fin.rev]
  · refine tieAverage_eq fun S hS => ?_
    rw [hu1 S hS]
    simp [vickrey, totalValue, Fin.sum_univ_two, h1, Fin.rev]

/-- **p. 189** (Krishna): if bidder `i`'s bids are at least as high as bidder `j`'s, the competing
bids faced by `j` are at least as high as those faced by `i`. -/
theorem claim_13_competing_le {b : ι → Fin K → ℝ} {i j : ι} (h : ∀ k, b j k ≤ b i k) (k : Fin K) :
    competing b i k ≤ competing b j k := by
  -- exchange the roles of `i` and `j` among the rivals
  have e : ∀ l : {l // l ≠ i}, Equiv.swap i j l ≠ j := fun l hl => l.2 (by
    have := congrArg (Equiv.swap i j) hl
    rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this)
  let E : {l // l ≠ i} ≃ {l // l ≠ j} :=
    { toFun := fun l => ⟨Equiv.swap i j l, e l⟩
      invFun := fun l => ⟨Equiv.swap i j l, fun hl => l.2 (by
        have := congrArg (Equiv.swap i j) hl
        rwa [Equiv.swap_apply_self, Equiv.swap_apply_left] at this)⟩
      left_inv := fun l => Subtype.ext (Equiv.swap_apply_self i j l)
      right_inv := fun l => Subtype.ext (Equiv.swap_apply_self i j l) }
  have h1 := orderStat_comp_equiv (E.prodCongr (Equiv.refl (Fin K))) (k + 1)
    fun c : {l // l ≠ j} × Fin K => b c.1 c.2
  rw [competing, competing, ← h1]
  refine orderStat_mono (by omega) ((Nat.succ_le_of_lt k.2).trans (le_card_rivalBids i))
    fun c => ?_
  change b c.1 c.2 ≤ b (Equiv.swap i j c.1) c.2
  by_cases hc : (c.1 : ι) = j
  · rw [hc, Equiv.swap_apply_right]
    exact h c.2
  · rw [Equiv.swap_apply_of_ne_of_ne c.1.2 hc]

/-- **p. 189** (Krishna): if bidder `i`'s bids are at least as high as bidder `j`'s and both win `n`
units in a Vickrey auction, then `j` pays at least as much as `i`. -/
theorem claim_13_unfair {b : ι → Fin K → ℝ} {i j : ι} (h : ∀ k, b j k ≤ b i k) (n : ℕ) :
    (vickrey ι K).pay b i n ≤ (vickrey ι K).pay b j n :=
  totalValue_mono_left (fun k => claim_13_competing_le h (Fin.rev k)) n

end Krishna.MultiunitPrivate
