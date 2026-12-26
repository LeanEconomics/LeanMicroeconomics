/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.TwoBidderUniform

/-!
# An equilibrium of the uniform-price auction with the price zero

Krishna, *Auction Theory*, Example 13.1 (p. 195).

Two units are sold to two bidders whose value vectors are uniformly distributed on `X` with `ω = 1`
(density `2`). `example_13_1`: bidding `β(x_1, x_2) = (x_1, 0)` is a symmetric equilibrium in
undominated strategies. `example_13_1_outcome`: each bidder wins one unit, and the price is zero.
`example_13_1_derivative`, `example_13_1_bound`: the derivative of the expected payoff in the book.
`example_13_1_inefficient`: the equilibrium is inefficient, as Proposition 13.5 says.

Low revenue and the number of bidders (end of Example 13.1): `claim_13_low_revenue`: if there are
more bidders than units, the price is at least the `(K + 1)`-th highest value of a first unit
whenever the first bids are truthful, so it is positive almost surely in every undominated
equilibrium. `claim_13_low_revenue_printed_false`: without "undominated" the remark is false: with
any numbers of bidders and units there is an equilibrium with the price zero.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

/-! ### The equilibrium -/

/-- The strategy `β(x_1, x_2) = (x_1, 0)`. -/
noncomputable def zeroSecond (t : valueSet 1 2) : BidVec 2 := pairBid (t.1 0) 0 (t.2.2 0).1 le_rfl

theorem zeroSecond_apply (t : valueSet 1 2) : (zeroSecond t).1 0 = t.1 0 ∧ (zeroSecond t).1 1 = 0 :=
  ⟨rfl, rfl⟩

theorem measurable_zeroSecond : Measurable zeroSecond := by
  have h1 : Measurable fun t : valueSet 1 2 => t.1 0 :=
    (measurable_pi_apply 0).comp measurable_subtype_coe
  refine Measurable.subtype_mk (measurable_pi_iff.2 fun k => ?_)
  fin_cases k
  · exact h1
  · exact measurable_const

/-- **p. 195** (Krishna): `F_1(x_1) = (x_1)²`. -/
theorem example_13_1_cdf {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (uniformValues 2).real {t | t.1 0 ≤ y} = y ^ 2 := by
  rw [uniformValues_cdf 0 hy]
  simp

/-- **p. 195** (Krishna): the derivative of
`F_1(b) (x_1 + x_2) - 2 ∫₀ᵇ y f_1(y) dy + (1 - F_1(b)) (x_1 - b)`, where `F_1(y) = y²` and
`f_1(y) = 2 y`, is `2 b (x_2 - b) - 1 + b²`. -/
theorem example_13_1_derivative (x₁ x₂ b : ℝ) :
    HasDerivAt (fun b : ℝ => b ^ 2 * (x₁ + x₂) - 2 * (∫ y in (0 : ℝ)..b, y * (2 * y)) +
      (1 - b ^ 2) * (x₁ - b)) (2 * b * (x₂ - b) - 1 + b ^ 2) b := by
  have h1 : ∀ b : ℝ, ∫ y in (0 : ℝ)..b, y * (2 * y) = 2 * b ^ 3 / 3 := fun b => by
    have : ∀ y : ℝ, y * (2 * y) = 2 * y ^ 2 := fun y => by ring
    simp only [this, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  simp only [h1]
  have h2 := hasDerivAt_pow 2 b
  have h3 := hasDerivAt_pow 3 b
  have h4 := ((h2.mul_const (x₁ + x₂)).sub (((h3.const_mul 2).div_const 3).const_mul 2)).add
    (((hasDerivAt_const b 1).sub h2).mul ((hasDerivAt_const b x₁).sub (hasDerivAt_id b)))
  refine h4.congr_deriv ?_
  simp only [Pi.sub_apply, id]
  norm_num
  ring

/-- **p. 195** (Krishna): for `b ≤ x_2 ≤ 1` the derivative is at most `-(x_2 - b)² ≤ 0`, and so it
is negative if `b < x_2`. -/
theorem example_13_1_bound {x₂ b : ℝ} (h0 : 0 ≤ x₂) (h1 : x₂ ≤ 1) :
    2 * b * (x₂ - b) - 1 + b ^ 2 ≤ -(x₂ - b) ^ 2 ∧ -(x₂ - b) ^ 2 ≤ 0 ∧
      (b < x₂ → 2 * b * (x₂ - b) - 1 + b ^ 2 < 0) := by
  have h2 : 2 * b * (x₂ - b) - 1 + b ^ 2 ≤ -(x₂ - b) ^ 2 := by nlinarith
  refine ⟨h2, by nlinarith [sq_nonneg (x₂ - b)], fun h => h2.trans_lt ?_⟩
  exact neg_neg_iff_pos.2 (pow_pos (sub_pos.2 h) 2)

/-- **Example 13.1** (Krishna, p. 195): with two units, two bidders, and value vectors uniformly
distributed on `X` with `ω = 1`, bidding `β(x_1, x_2) = (x_1, 0)` is a symmetric equilibrium of the
uniform-price auction: no type gains by any other bid vector. The strategies are undominated. -/
theorem example_13_1 :
    ((uniformPrice (Fin 2) 2).privateGame (symmetricSignals (Fin 2) (uniformValues 2)
      (uniformValues_isValueLaw 2).2) fun _ => valueBid).IsUndominatedEq fun _ => zeroSecond := by
  have := (uniformValues_isValueLaw 2).2
  have hne : Nonempty (valueSet 1 2) := nonempty_of_isProbabilityMeasure (uniformValues 2)
  refine ⟨(IncompleteGame.isBNE_iff_isBNEOn_univ _ _).2 (twoBidder_isBNEOn (uniformValues 2)
    measurable_valueBid measurable_zeroSecond (C := 1)
      (fun t => Fin.forall_fin_two.2 ⟨(t.2.2 0).2, zero_le_one⟩) Set.univ
        (fun t _ => Fin.forall_fin_two.2 ⟨le_rfl, (t.2.2 1).1⟩)
          fun t _ => Fin.forall_fin_two.2 ⟨fun b hb => ?_, fun b hb => ?_⟩), fun i => ?_⟩
  · -- the first unit
    have h1 := unitValue_zero (P := uniformValues 2) (c := fun y => (zeroSecond y).1 (Fin.rev 0))
      (c' := prevRival zeroSecond 0) (fun _ => rfl) (fun _ => rfl) 0 (t.2.2 0).1 hb
    exact h1.1.trans h1.2.ge
  · -- the second unit
    have hx := t.2.2 1
    have hr : ∀ y, prevRival zeroSecond 1 y = 0 := fun _ => rfl
    have h2 : ∫ y, unitSurplus ((1 : Fin 2) : ℕ) ((valueBid t).1 1) ((zeroSecond t).1 1)
        ((zeroSecond y).1 (Fin.rev 1)) (prevRival zeroSecond 1 y) ∂(uniformValues 2) = 0 := by
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
      have h3 : ¬ (zeroSecond y).1 (Fin.rev 1) < 0 := not_lt.2 ((zeroSecond y).2.2 _)
      simp only [unitSurplus, hr, (zeroSecond_apply t).2, h3, ↓reduceIte]
      simp
    rw [h2]
    have key : ∀ b ∈ Set.Icc (0 : ℝ) 1, unitValue (uniformValues 2)
        (fun y => (zeroSecond y).1 (Fin.rev 1)) (prevRival zeroSecond 1) ((1 : Fin 2) : ℕ)
          ((valueBid t).1 1) b ≤ 0 := fun b hb => by
      have e1 : (uniformValues 2).real {y | (zeroSecond y).1 (Fin.rev 1) < b} = b ^ 2 :=
        (uniformValues_atom 0 b).2.trans (example_13_1_cdf hb)
      have e2 : (uniformValues 2).real {y | (zeroSecond y).1 (Fin.rev 1) = b} = 0 :=
        (uniformValues_atom 0 b).1
      have e3 : ∫ z in (0 : ℝ)..b, (uniformValues 2).real
          {y | (zeroSecond y).1 (Fin.rev 1) ≤ z} = b ^ 3 / 3 := by
        rw [intervalIntegral.integral_congr (g := fun z => z ^ 2) fun z hz => ?_, integral_pow]
        · norm_num
        · rw [Set.uIcc_of_le hb.1] at hz
          exact example_13_1_cdf ⟨hz.1, hz.2.trans hb.2⟩
      have e4 : ∫ z in (0 : ℝ)..b, (uniformValues 2).real
          {y | prevRival zeroSecond 1 y ≤ z} = b := by
        rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun z hz => ?_]
        · simp
        · rw [Set.uIcc_of_le hb.1] at hz
          simp [hr, hz.1]
      rw [unitValue, e1, e2, e3, e4]
      change b ^ 2 * (t.1 1 - b) + 0 * _ + (((1 : ℕ) : ℝ) + 1) * (b ^ 3 / 3) -
        ((1 : ℕ) : ℝ) * b ≤ 0
      push_cast
      nlinarith [mul_nonneg hb.1 (sub_nonneg.2 hb.2), mul_nonneg (sq_nonneg b) (sub_nonneg.2 hx.2),
        mul_nonneg (mul_nonneg hb.1 hb.1) hb.1]
    rcases le_or_gt b 1 with h | h
    · exact key b ⟨hb, h⟩
    · exact (unitValue_le_one (c := fun y => (zeroSecond y).1 (Fin.rev 1))
        ((measurable_pi_apply _).comp (measurable_subtype_coe.comp measurable_zeroSecond))
        (measurable_prevRival measurable_zeroSecond 1) (fun y => (y.2.2 0).2)
          (fun y => (hr y).trans_le zero_le_one) _ hx.2 h).trans (key 1 ⟨zero_le_one, le_rfl⟩)
  · refine (isUndominated_iff_bids _ _ _ i _).2 fun t => ?_
    exact (claim_13_undominated_two i (valueBid t) (zeroSecond t)).2 ⟨rfl, (t.2.2 1).1⟩

/-- **Example 13.1** (Krishna, p. 195): "each bidder wins one unit and the price is zero", so that
revenue is zero. This holds whenever the values of the first units are positive, that is, almost
surely. -/
theorem example_13_1_outcome {x : Fin 2 → valueSet 1 2} (hx : ∀ i, 0 < (x i).1 0) :
    let b := fun j => (zeroSecond (x j)).1
    (∀ S, IsWinning b S → ∀ i, units S i = 1) ∧ clearingPrice b = 0 ∧
      (uniformPrice (Fin 2) 2).revenueAt b = 0 := by
  intro b
  have hb : ∀ j, Antitone (b j) := fun j => (zeroSecond (x j)).2.1
  have h1 : ∀ i : Fin 2, i + 1 ≠ i ∧ ∀ l, l = i ∨ l = i + 1 := by decide
  have hc : ∀ i k, competing b i k = b (i + 1) k := fun i k =>
    competing_of_two hb (h1 i).1 (h1 i).2 k
  have hu : ∀ S, IsWinning b S → ∀ i, units S i = 1 := fun S hS i => by
    refine (claim_12_units_iff b hb i (by norm_num)).2 ⟨fun k hk => ?_, fun k hk => ?_⟩ S hS
    · obtain rfl : k = 0 := Fin.ext (by simpa using hk)
      rw [hc]
      exact hx i
    · obtain rfl : k = 1 := Fin.ext (by simpa using hk)
      rw [hc]
      exact hx (i + 1)
  have hp : clearingPrice b = 0 := by
    obtain ⟨S, hS⟩ := exists_isWinning b
    have h2 := (claim_12_price_a hb hS (i := 0) (k := 0) (by rw [hu S hS]; rfl)).1 1 rfl
    rw [h2, hc]
    exact max_self _
  refine ⟨hu, hp, Finset.sum_eq_zero fun i _ => tieAverage_eq fun S _ => ?_⟩
  change (units S i : ℝ) * clearingPrice b = 0
  rw [hp, mul_zero]

/-- The first values are positive almost surely in Example 13.1. -/
theorem example_13_1_ae : ∀ᵐ x ∂(Measure.pi fun _ : Fin 2 => uniformValues 2),
    ∀ i, 0 < (x i).1 0 := by
  have := (uniformValues_isValueLaw 2).2
  exact ae_all_iff.2 fun i => (measurePreserving_eval (fun _ : Fin 2 => uniformValues 2)
    i).quasiMeasurePreserving.ae ((ae_of_ae_map measurable_subtype_coe.aemeasurable
      (uniformValues_isValueLaw 2).1.ae_mem_Ioo).mono fun _ h => (h.2 0).1)

/-- The equilibrium in Example 13.1 is inefficient with positive probability, as Proposition 13.5
says. -/
theorem example_13_1_inefficient :
    ¬ ∀ᵐ x ∂(Measure.pi fun _ : Fin 2 => uniformValues 2), ∀ S,
      IsWinning (fun j => (zeroSecond (x j)).1) S → IsEfficientAlloc (fun j => (x j).1) (units S) :=
  have := (uniformValues_isValueLaw 2).2
  proposition_13_5 le_rfl (fun _ => (uniformValues_isValueLaw 2).1) (fun _ => measurable_zeroSecond)
    example_13_1

/-! ### Low revenue and the number of bidders -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] {K : ℕ}

omit [DecidableEq ι] in
/-- If there are more bidders than units and the first bids are at least `y_j`, the clearing price
is at least the `(K + 1)`-th highest of the numbers `y_j`. -/
theorem orderStat_le_clearingPrice (hK : 0 < K) (hN : K < Fintype.card ι) {b : ι → Fin K → ℝ}
    {y : ι → ℝ} (h : ∀ j, y j ≤ b j ⟨0, hK⟩) : orderStat (K + 1) y ≤ clearingPrice b := by
  rw [le_clearingPrice_iff hK]
  have h1 := (le_orderStat_iff (by omega) (by omega) y (orderStat (K + 1) y)).1 le_rfl
  refine h1.trans ?_
  let e : ι ↪ ι × Fin K := ⟨fun j => (j, ⟨0, hK⟩), fun _ _ h => (Prod.ext_iff.1 h).1⟩
  rw [← Finset.card_map e]
  refine Finset.card_le_card fun c hc => ?_
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hc
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2.trans (h j)⟩

/-- **p. 195** (Krishna), made precise: "low revenue equilibria of this sort cannot arise if the
number of bidders exceeds the number of units". In every undominated equilibrium of the
uniform-price auction with `N > K` the price is positive almost surely: it is at least the `(K +
1)`-th highest of the bidders' values for their last units, and at least the `(K + 1)`-th highest of
their values for their first units if the first bids are truthful, as they are for `K = 2`. -/
theorem claim_13_low_revenue {ω : ℝ} {μ : ι → Measure (valueSet ω K)}
    [∀ i, IsProbabilityMeasure (μ i)] (hK : 0 < K) (hN : K < Fintype.card ι)
    (hμ : ∀ i, IsValueLaw ω K ((μ i).map (↑))) {β : ι → valueSet ω K → BidVec K}
    (heq : ((uniformPrice ι K).privateGame (SignalStructure.indep μ)
      fun _ => valueBid).IsUndominatedEq β) :
    (∀ x : ι → valueSet ω K, orderStat (K + 1) (fun j => (x j).1 ⟨K - 1, by omega⟩) ≤
        clearingPrice fun j => (β j (x j)).1) ∧
      (∀ x : ι → valueSet ω K, (∀ j, (β j (x j)).1 ⟨0, hK⟩ = (x j).1 ⟨0, hK⟩) →
        orderStat (K + 1) (fun j => (x j).1 ⟨0, hK⟩) ≤ clearingPrice fun j => (β j (x j)).1) ∧
      ∀ᵐ x ∂(Measure.pi μ), 0 < clearingPrice fun j => (β j (x j)).1 := by
  have h1 : ∀ x : ι → valueSet ω K, orderStat (K + 1) (fun j => (x j).1 ⟨K - 1, by omega⟩) ≤
      clearingPrice fun j => (β j (x j)).1 := fun x =>
    orderStat_le_clearingPrice hK hN fun j =>
      (undominated_first (undominated_bids heq j (x j)) (f := ⟨0, hK⟩) rfl).2 _ fun l =>
        Fin.mk_le_mk.2 (by have := l.2; omega)
  refine ⟨h1, fun x hx => orderStat_le_clearingPrice hK hN fun j => (hx j).ge, ?_⟩
  have h2 : ∀ᵐ x ∂(Measure.pi μ), ∀ j, 0 < (x j).1 ⟨K - 1, by omega⟩ := ae_all_iff.2 fun j =>
    (measurePreserving_eval μ j).quasiMeasurePreserving.ae
      ((ae_of_ae_map measurable_subtype_coe.aemeasurable (hμ j).ae_mem_Ioo).mono
        fun _ h => (h.2 _).1)
  filter_upwards [h2] with x hx
  refine lt_of_lt_of_le ?_ (h1 x)
  obtain ⟨j, hj⟩ := exists_orderStat_eq (k := K + 1) (by omega) (by omega)
    fun j => (x j).1 ⟨K - 1, by omega⟩
  rw [hj]
  exact hx j

/-- The bidders in `J` bid `ω` for one unit and `0` for the others; the other bidders bid `0`. -/
noncomputable def cornerBids {ω : ℝ} (hω : 0 < ω) (J : Finset ι) (i : ι) : BidVec K :=
  if i ∈ J then stepBid K 1 ω hω.le else flatBid K 0 le_rfl

omit [Fintype ι] [Nontrivial ι] in
theorem cornerBids_apply {ω : ℝ} (hω : 0 < ω) (J : Finset ι) (i : ι) :
    (i ∈ J → ∀ k : Fin K, (cornerBids hω J i).1 k = if (k : ℕ) < 1 then ω else 0) ∧
      (i ∉ J → ∀ k : Fin K, (cornerBids hω J i).1 k = 0) :=
  ⟨fun hi k => by simp only [cornerBids, hi, ↓reduceIte, stepBid],
    fun hi k => by simp only [cornerBids, hi, ↓reduceIte, flatBid]⟩

theorem cornerBids_price (hK : 0 < K) {ω : ℝ} (hω : 0 < ω) {J : Finset ι}
    (hJ : J.card = K) : clearingPrice (fun j => (cornerBids (K := K) hω J j).1) = 0 := by
  have hb₀J := fun i (hi : i ∈ J) => (cornerBids_apply (K := K) hω J i).1 hi
  have hb₀N := fun i (hi : i ∉ J) => (cornerBids_apply (K := K) hω J i).2 hi
  have h0 : ∀ i k, 0 ≤ (cornerBids (K := K) hω J i).1 k := fun i => (cornerBids hω J i).2.2
  set b₀ := cornerBids (K := K) hω J with hb₀
  refine le_antisymm (not_lt.1 fun h => ?_) (clearingPrice_nonneg hK h0)
  rw [lt_clearingPrice_iff hK] at h
  refine absurd h (not_le.2 (Nat.lt_succ_of_le ?_))
  have h1 : bidsAbove (fun j => (b₀ j).1) 0 ≤
      (J.image fun j => (j, (⟨0, hK⟩ : Fin K))).card := Finset.card_le_card fun c hc => by
    have hc1 : 0 < (b₀ c.1).1 c.2 := (Finset.mem_filter.1 hc).2
    have hcJ : c.1 ∈ J := by
      by_contra hcJ
      rw [hb₀N _ hcJ] at hc1
      exact lt_irrefl _ hc1
    rw [hb₀J _ hcJ] at hc1
    refine Finset.mem_image.2 ⟨c.1, hcJ, Prod.ext rfl (Fin.ext ?_)⟩
    by_contra hc2
    have hc3 : ¬ (c.2 : ℕ) < 1 := fun h' => hc2 (by change 0 = (c.2 : ℕ); omega)
    simp only [hc3, ↓reduceIte, lt_irrefl] at hc1
  exact h1.trans (Finset.card_image_le.trans_eq hJ)

theorem cornerBids_competing (hK : 0 < K) {ω : ℝ} (hω : 0 < ω) {J : Finset ι} (i : ι)
    (a : BidVec K) (l : Fin K) (hl : K - l ≤ (J.erase i).card) :
    ω ≤ competing (bidsWith (cornerBids hω J) i a) i (Fin.rev l) := by
  have hb₀J := fun i (hi : i ∈ J) => (cornerBids_apply (K := K) hω J i).1 hi
  have hb₀N := fun i (hi : i ∉ J) => (cornerBids_apply (K := K) hω J i).2 hi
  set b₀ := cornerBids (K := K) hω J with hb₀
  rw [competing, le_orderStat_iff (by omega)
    ((Nat.succ_le_of_lt (Fin.rev l).2).trans (le_card_rivalBids i))]
  have h1 : ((Fin.rev l : Fin K) : ℕ) + 1 = K - l := by
    rw [Fin.val_rev]; have := l.2; omega
  change ((Fin.rev l : Fin K) : ℕ) + 1 ≤ _
  rw [h1]
  refine hl.trans ?_
  refine Finset.card_le_card_of_injOn (fun j => if hj : j ≠ i then (⟨j, hj⟩, ⟨0, hK⟩) else
    (⟨_, (exists_ne i).choose_spec⟩, ⟨0, hK⟩)) (fun j hj => ?_) fun j hj j' hj' h => ?_
  · obtain ⟨h2, h3⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hj)
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    simp only [ne_eq, h2, not_false_eq_true, ↓reduceDIte]
    rw [bidsWith_of_ne _ h2, hb₀J _ h3]
    simp
  · have h2 := (Finset.mem_erase.1 (Finset.mem_coe.1 hj)).1
    have h3 := (Finset.mem_erase.1 (Finset.mem_coe.1 hj')).1
    simp only [ne_eq, h2, h3, not_false_eq_true, ↓reduceDIte, Prod.mk.injEq, and_true] at h
    exact congrArg Subtype.val h

/-- A bidder who wins more units than the rivals in `J` leave to him pays at least `ω` per unit. -/
theorem cornerBids_le_price (hK : 0 < K) {ω : ℝ} (hω : 0 < ω) {J : Finset ι} (i : ι)
    (a : BidVec K) (S' : Finset (ι × Fin K)) (hS' : IsWinning (bidsWith (cornerBids hω J) i a) S')
    (l : Fin K) (hl : (l : ℕ) < units S' i) (hlJ : K - l ≤ (J.erase i).card) :
    ω ≤ clearingPrice (bidsWith (cornerBids hω J) i a) := by
  have hcomp := cornerBids_competing hK hω (J := J)
  set b₀ := cornerBids (K := K) hω J with hb₀
  have hn := units_le S' i
  have hn1 : units S' i - 1 < K := by omega
  have h1 := claim_12_price_a (bidsWith_antitone b₀ i a) hS' (i := i)
    (k := ⟨units S' i - 1, hn1⟩) (by change _ = units S' i - 1 + 1; omega)
  have h2 := hcomp i a ⟨units S' i - 1, hn1⟩ (by change K - (units S' i - 1) ≤ _; omega)
  rcases hn.eq_or_lt with h3 | h3
  · rw [h1.2 (by change units S' i - 1 + 1 = K; omega)]; exact h2
  · rw [h1.1 ⟨units S' i, h3⟩ (by change units S' i = units S' i - 1 + 1; omega)]
    exact h2.trans (le_max_right _ _)

/-- At these bids the bidders in `J` get one unit each for nothing. -/
theorem cornerBids_payoff (hK : 0 < K) {ω : ℝ} (hω : 0 < ω) {J : Finset ι}
    (hJ : J.card = K) (i : ι) (v : BidVec K) :
    (if i ∈ J then v.1 ⟨0, hK⟩ else 0) ≤
      (uniformPrice ι K).payoff (fun j => (cornerBids hω J j).1) i (totalValue v.1) := by
  have hb₀J := fun i (hi : i ∈ J) => (cornerBids_apply (K := K) hω J i).1 hi
  have hb₀N := fun i (hi : i ∉ J) => (cornerBids_apply (K := K) hω J i).2 hi
  set b₀ := cornerBids (K := K) hω J with hb₀
  have hprice : clearingPrice (fun j => (b₀ j).1) = 0 := cornerBids_price hK hω hJ
  have hf : ∀ k : Fin K, (k : ℕ) < 1 → k = ⟨0, hK⟩ := fun k hk => Fin.ext (by simpa using hk)
  rw [uniformPrice_payoff_eq]
  refine le_tieAverage fun S' hS' => ?_
  simp only [hprice, sub_zero]
  split_ifs with hi
  · have h1 : 0 < units S' i := by
      have hmem : (i, (⟨0, hK⟩ : Fin K)) ∈ S' := by
        by_contra hn
        have h2 : S' ⊆ (J.erase i).image fun j => (j, (⟨0, hK⟩ : Fin K)) := fun c hc => by
          have h3 := hS'.2 c hc _ hn
          change (b₀ i).1 ⟨0, hK⟩ ≤ (b₀ c.1).1 c.2 at h3
          rw [hb₀J i hi] at h3
          simp only [zero_lt_one, ↓reduceIte] at h3
          have hcJ : c.1 ∈ J := by
            by_contra hcJ
            rw [hb₀N _ hcJ] at h3
            exact absurd h3 (not_le.2 hω)
          rw [hb₀J _ hcJ] at h3
          have hc2 : (c.2 : ℕ) < 1 := by
            by_contra hc2
            simp only [hc2, ↓reduceIte] at h3
            exact absurd h3 (not_le.2 hω)
          have hc3 : c = (c.1, (⟨0, hK⟩ : Fin K)) := Prod.ext rfl (hf _ hc2)
          refine Finset.mem_image.2 ⟨c.1, Finset.mem_erase.2 ⟨fun h => hn ?_, hcJ⟩, hc3.symm⟩
          rw [← h, ← hc3]
          exact hc
        have h4 := (Finset.card_le_card h2).trans Finset.card_image_le
        rw [Finset.card_erase_of_mem hi, hJ, hS'.1] at h4
        omega
      exact Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨hmem, rfl⟩⟩
    have h5 := Finset.single_le_sum (f := fun k : Fin K => if (k : ℕ) < units S' i then
      v.1 k else 0) (fun k _ => by split_ifs; exacts [v.2.2 k, le_rfl])
        (Finset.mem_univ (⟨0, hK⟩ : Fin K))
    simp only [h1, ↓reduceIte] at h5
    exact h5
  · exact totalValue_nonneg v.2.2 _

/-- No other bid vector gives more, if the values are at most `ω`. -/
theorem cornerBids_deviation (hK : 0 < K) {ω : ℝ} (hω : 0 < ω) {J : Finset ι}
    (hJ : J.card = K) (i : ι) (v a : BidVec K) (hv : ∀ k, v.1 k ≤ ω) :
    (uniformPrice ι K).payoff (bidsWith (cornerBids hω J) i a) i (totalValue v.1) ≤
      if i ∈ J then v.1 ⟨0, hK⟩ else 0 := by
  have hpr := cornerBids_le_price hK hω (J := J)
  set b₀ := cornerBids (K := K) hω J with hb₀
  have hf : ∀ k : Fin K, (k : ℕ) < 1 → k = ⟨0, hK⟩ := fun k hk => Fin.ext (by simpa using hk)
  have h0' : 0 ≤ if i ∈ J then v.1 ⟨0, hK⟩ else 0 := by split_ifs; exacts [v.2.2 _, le_rfl]
  have hp0 := clearingPrice_nonneg hK (bidsWith_nonneg b₀ i a)
  rw [uniformPrice_payoff_eq]
  refine tieAverage_le fun S' hS' => ?_
  by_cases hp : ω ≤ clearingPrice (bidsWith b₀ i a)
  · refine le_trans (Finset.sum_nonpos fun k _ => ?_) h0'
    split_ifs
    · linarith [hv k]
    · exact le_rfl
  · have h1 : units S' i ≤ if i ∈ J then 1 else 0 := by
      have hn := units_le S' i
      by_contra h2
      split_ifs at h2 with hi
      · refine hp (hpr i a S' hS' ⟨units S' i - 1, by omega⟩
          (by change units S' i - 1 < _; omega) ?_)
        rw [Finset.card_erase_of_mem hi, hJ]
        change K - (units S' i - 1) ≤ K - 1
        omega
      · refine hp (hpr i a S' hS' ⟨0, hK⟩ (by change 0 < _; omega) ?_)
        rw [Finset.erase_eq_of_notMem hi, hJ]
        exact Nat.sub_le _ _
    split_ifs at h1 ⊢ with hi
    · refine (Finset.sum_le_sum (g := fun k : Fin K => if k = ⟨0, hK⟩ then v.1 k else 0)
        fun k _ => ?_).trans_eq (by simp)
      split_ifs with h2 h3 h3
      · linarith
      · exact absurd (hf k (by omega)) h3
      · exact v.2.2 k
      · exact le_rfl
    · rw [Nat.le_zero.1 h1, totalValue_zero]

/-- **p. 195** (Krishna), as printed, is false for equilibria in dominated strategies: let the
values be at most `ω > 0`. For any number of bidders `N ≥ K`, also for `N > K`, there is an ex post
equilibrium of the uniform-price auction in which the price is always zero: `K` bidders bid `ω` for
one unit and `0` for the others, and the other bidders bid `0`. -/
theorem claim_13_low_revenue_printed_false {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (hK : 0 < K) (hN : K ≤ Fintype.card ι) {ω : ℝ} (hω : 0 < ω) (S : SignalStructure X)
    (val : ∀ i, X i → BidVec K) (hval : ∀ i, Measurable (val i))
    (hle : ∀ i t k, (val i t).1 k ≤ ω) :
    ∃ α : ∀ i, X i → BidVec K, ((uniformPrice ι K).privateGame S val).IsExPost α ∧
      ∀ x, clearingPrice (fun j => (playAt α x j).1) = 0 := by
  classical
  obtain ⟨J, -, hJ⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) (n := K)
    (by rwa [Finset.card_univ])
  have hprice := cornerBids_price hK hω hJ
  have hge := cornerBids_payoff hK hω hJ
  have hdev := cornerBids_deviation hK hω hJ
  set b₀ := cornerBids (K := K) hω J with hb₀
  refine ⟨fun i _ => b₀ i, noRegret_isExPost (C := fun i t => (val i t).1 ⟨0, hK⟩)
    (fun i x a => ?_) (fun i => ?_) (fun i x => ?_) fun i x => ?_, fun _ => hprice⟩
  · change (uniformPrice ι K).payoff (bidsWith b₀ i a) i (totalValue (val i (x i)).1) ≤
      (uniformPrice ι K).payoff (fun j => (b₀ j).1) i (totalValue (val i (x i)).1)
    exact (hdev i _ a fun k => hle i _ k).trans (hge i _)
  · have h1 : ∀ n, Measurable fun x : ∀ i, X i => totalValue (val i (x i)).1 n := fun n =>
      (measurable_totalValue n).comp
        (measurable_subtype_coe.comp ((hval i).comp (measurable_pi_apply i)))
    have h2 : Measurable fun _ : ∀ i, X i => fun j => (b₀ j).1 := measurable_const
    have h3 := uniformPrice_isMeasurable.payoff i h2 h1
    exact h3
  · refine le_trans ?_ (hge i (val i (x i)))
    split_ifs
    exacts [(val i (x i)).2.2 _, le_rfl]
  · have h1 := hdev i (val i (x i)) (b₀ i) fun k => hle i _ k
    have h2 : bidsWith b₀ i (b₀ i) = fun j => (b₀ j).1 := funext fun j => by
      by_cases hj : j = i
      · subst hj; exact bidsWith_self _ _ _
      · exact bidsWith_of_ne _ hj _
    rw [h2] at h1
    refine h1.trans ?_
    split_ifs
    exacts [le_rfl, (val i (x i)).2.2 _]

end Krishna.MultiunitPrivate
