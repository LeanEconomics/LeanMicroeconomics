/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaEnglishEfficiency.BreakEvenEquation
import KrishnaEnglishEfficiency.BreakEvenStrategies
import KrishnaEnglishEfficiency.ValuationExamples
import Mathlib.Tactic.FinCases

/-!
# Examples 9.2 and 9.4, and Problem 9.1 (a)

Krishna, *Auction Theory*, pp. 141-143. Bidders are numbered from `0`.

* `example_9_2`: the bidder who drops out first need not have the lowest value.
* `example_9_4`: the second-price auction has no efficient equilibrium, although the English auction
  has one.
* `problem_9_1_a`: with `v_1 = (2/3) x_1 + (1/3) x_2` and `v_2 = (1/3) x_1 + (2/3) x_2`, bidding
  one's signal is an efficient ex post equilibrium.
* `lemma_9_2_printed_false`: the break-even conditions need not have a solution at all prices
  `p ≥ 0` in a subauction.
-/

namespace Krishna.EnglishEfficiency

/-! ### Linear break-even paths -/

/-- If the break-even point at each price `p ≤ r t` is `p / r` in coordinate `i`, the exit price of
the signal `t` is `r t`. -/
theorem exitTime_linear {ι : Type*} [Fintype ι] {V : Valuations ι} (H : HasBreakEvenPaths V)
    {c : ι → ℝ} (hc : c ∈ V.box) {i : ι} {r t : ℝ} (hr : 0 < r) (ht0 : 0 ≤ t) (ht : t ≤ c i)
    (hz : ∀ p ∈ Set.Icc 0 (r * t), breakEvenPath V c p i = p / r) :
    exitTime V c i t = r * t := by
  have h0 : 0 ≤ r * t := mul_nonneg hr.le ht0
  have h1 : exitTime V c i t ≤ r * t := by
    rw [exitTime_le_iff H hc ht h0, hz _ ⟨h0, le_rfl⟩, mul_div_cancel_left₀ _ hr.ne']
  have h2 := breakEvenPath_exitTime H hc ht0 ht
  rw [hz _ ⟨exitTime_nonneg i t, h1⟩, div_eq_iff hr.ne'] at h2
  linarith

/-! ### Example 9.2 -/

/-- The coefficients of Examples 9.2 and 9.4: `v_1 = x_1 + x_3 / 3`, `v_2 = x_1 / 3 + x_2`,
`v_3 = x_2 / 3 + x_3`. -/
noncomputable def cyclicCoeff : Fin 3 → Fin 3 → ℝ := ![![1, 0, 1/3], ![1/3, 1, 0], ![0, 1/3, 1]]

/-- The valuations of Examples 9.2 and 9.4 (Krishna, pp. 142-143), with signals in `[0, 1]`. -/
noncomputable def cyclicValuations : Valuations (Fin 3) :=
  Valuations.linear cyclicCoeff (fun _ => 1) (fun _ => one_pos)
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [cyclicCoeff])
    (fun i => by fin_cases i <;> simp [cyclicCoeff])

/-- The formulas of Example 9.2. -/
theorem cyclicValuations_v (x : Fin 3 → ℝ) :
    cyclicValuations.v 0 x = x 0 + 1/3 * x 2 ∧ cyclicValuations.v 1 x = 1/3 * x 0 + x 1 ∧
      cyclicValuations.v 2 x = 1/3 * x 1 + x 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [cyclicValuations, Valuations.linear, cyclicCoeff, Fin.sum_univ_three]

/-- **Example 9.2: the average crossing condition holds** (Krishna, p. 142). -/
theorem cyclicValuations_averageCrossing : cyclicValuations.AverageCrossing := by
  refine linear_averageCrossing fun A i hi j hj hij => ?_
  have h1 : cyclicCoeff i j ≤ 1/3 := by
    fin_cases i <;> fin_cases j <;> simp_all [cyclicCoeff]
  have h2 : cyclicCoeff j j = 1 := by fin_cases j <;> simp [cyclicCoeff]
  have h0 : ∀ k l, 0 ≤ cyclicCoeff k l := fun k l => by
    fin_cases k <;> fin_cases l <;> simp [cyclicCoeff]
  have h3 : (A.card : ℝ) ≤ 3 := by
    have := Finset.card_le_univ A
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have h4 : cyclicCoeff i j + cyclicCoeff j j ≤ ∑ k ∈ A, cyclicCoeff k j := by
    rw [← Finset.sum_pair (f := fun k => cyclicCoeff k j) hij]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => h0 k j
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact hi
    · rwa [Finset.mem_singleton.1 hk]
  nlinarith [h0 i j]

/-- **Example 9.2: the equilibrium when all bidders are active** (Krishna, p. 142):
`β_i^N(x_i) = (4/3) x_i`. -/
theorem example_9_2_strategy (i : Fin 3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    breakEvenStrategy cyclicValuations i t Finset.univ 0 = 4/3 * t := by
  have hV := cyclicValuations_averageCrossing
  have H := averageCrossing_hasBreakEvenPaths hV
  have hω := cyclicValuations.omega_mem
  rw [breakEvenStrategy, inferredCaps_eq H hω (fun _ _ => rfl)
    fun k hk => absurd (Finset.mem_univ k) hk]
  refine exitTime_linear H hω (by norm_num) ht.1 ht.2 fun p hp => ?_
  have h1 : (fun _ : Fin 3 => p / (4/3)) = breakEvenPath cyclicValuations cyclicValuations.ω p := by
    refine breakEven_unique hV hω hp.1 ⟨fun _ => ?_, fun _ => ?_, fun k => ?_⟩
    · exact div_nonneg hp.1 (by norm_num)
    · change p / (4/3) ≤ 1
      rw [div_le_iff₀ (by norm_num)]
      linarith [hp.2, ht.2]
    · obtain ⟨h1, h2, h3⟩ := cyclicValuations_v fun _ => p / (4/3)
      have : cyclicValuations.v k (fun _ => p / (4/3)) = p := by
        fin_cases k
        · exact h1.trans (by ring)
        · exact h2.trans (by ring)
        · exact h3.trans (by ring)
      exact ⟨this.le, fun _ => this⟩
  rw [← h1]

/-- **Example 9.2** (Krishna, pp. 141-142). The break-even strategies form an efficient ex post
equilibrium. At the signals `(ε², ε, 1 - ε)` with `0 < ε < 1/2` bidder 1 is the first to drop out,
alone; but if `ε` is small (`2ε² - 4ε + 1 > 0`, that is, `ε < 1 - √2/2`) then
`v_2 < v_1 < v_3`, so he does not have the lowest value. -/
theorem example_9_2 :
    IsExPostEquilibrium cyclicValuations (breakEvenStrategy cyclicValuations) ∧
      IsEfficient cyclicValuations (breakEvenStrategy cyclicValuations) ∧
      ∀ ε : ℝ, 0 < ε → ε < 1/2 →
        ![ε ^ 2, ε, 1 - ε] ∈ cyclicValuations.box ∧
        leavers (plansAt (breakEvenStrategy cyclicValuations) ![ε ^ 2, ε, 1 - ε])
          (clockInit (Fin 3)) = {0} ∧
        (0 < 2 * ε ^ 2 - 4 * ε + 1 →
          cyclicValuations.v 1 ![ε ^ 2, ε, 1 - ε] < cyclicValuations.v 0 ![ε ^ 2, ε, 1 - ε] ∧
          cyclicValuations.v 0 ![ε ^ 2, ε, 1 - ε] < cyclicValuations.v 2 ![ε ^ 2, ε, 1 - ε]) := by
  obtain ⟨h1, h2⟩ := proposition_9_2_strategy cyclicValuations_averageCrossing
  refine ⟨h1, h2, fun ε h0 h12 => ?_⟩
  have hmem : ![ε ^ 2, ε, 1 - ε] ∈ cyclicValuations.box := by
    constructor
    · intro i; fin_cases i
      · exact sq_nonneg ε
      · exact h0.le
      · change (0 : ℝ) ≤ 1 - ε; linarith
    · intro i; fin_cases i
      · change ε ^ 2 ≤ 1; nlinarith
      · change ε ≤ 1; linarith
      · change 1 - ε ≤ 1; linarith
  refine ⟨hmem, ?_, fun hε => ?_⟩
  · set s := plansAt (breakEvenStrategy cyclicValuations) ![ε ^ 2, ε, 1 - ε] with hs
    have hpl : ∀ i, plannedExit s (clockInit (Fin 3)) i = 4/3 * ![ε ^ 2, ε, 1 - ε] i := by
      intro i
      rw [show plannedExit s (clockInit (Fin 3)) i =
        max (breakEvenStrategy cyclicValuations i (![ε ^ 2, ε, 1 - ε] i) Finset.univ 0) 0 from rfl,
        example_9_2_strategy i ⟨hmem.1 i, hmem.2 i⟩]
      exact max_eq_left (mul_nonneg (by norm_num) (hmem.1 i))
    have p0 : plannedExit s (clockInit (Fin 3)) 0 = 4/3 * ε ^ 2 := hpl 0
    have p1 : plannedExit s (clockInit (Fin 3)) 1 = 4/3 * ε := hpl 1
    have p2 : plannedExit s (clockInit (Fin 3)) 2 = 4/3 * (1 - ε) := hpl 2
    have hle := nextExit_le s (σ := clockInit (Fin 3)) (Finset.mem_univ 0)
    have h01 : ε ^ 2 < ε := by nlinarith
    have hlt : ∀ i ∈ leavers s (clockInit (Fin 3)), i = 0 := by
      intro i hi
      have := (Finset.mem_filter.1 hi).2
      fin_cases i
      · rfl
      · exact absurd this (ne_of_gt (hle.trans_lt (by rw [p0]; exact p1 ▸ by linarith)))
      · exact absurd this (ne_of_gt (hle.trans_lt (by rw [p0]; exact p2 ▸ by linarith)))
    obtain ⟨i, hi⟩ := leavers_nonempty s (σ := clockInit (Fin 3)) Finset.univ_nonempty
    ext k
    rw [Finset.mem_singleton]
    exact ⟨hlt k, fun h => by rw [h, ← hlt i hi]; exact hi⟩
  · obtain ⟨e1, e2, e3⟩ := cyclicValuations_v ![ε ^ 2, ε, 1 - ε]
    rw [e1, e2, e3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor <;> nlinarith

/-- The condition on `ε` in Example 9.2 can be satisfied. -/
theorem example_9_2_small : (0 : ℝ) < 2 * (1/4) ^ 2 - 4 * (1/4) + 1 := by norm_num

/-! ### Example 9.4 -/

/-- **Example 9.4** (Krishna, p. 143). With the valuations of Example 9.2 no profile of bidding
strategies whatever makes the second-price auction efficient, so it has no efficient equilibrium.
The English auction has one. -/
theorem example_9_4 :
    (∀ B : Fin 3 → ℝ → ℝ, ¬ IsSecondPriceEfficient cyclicValuations B) ∧
      ∃ β : Fin 3 → ℝ → ExitPlan (Fin 3),
        IsExPostEquilibrium cyclicValuations β ∧ IsEfficient cyclicValuations β := by
  refine ⟨fun B hB => ?_, proposition_9_2 cyclicValuations_averageCrossing⟩
  have hbox : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ![1/2, 5/12, t] ∈ cyclicValuations.box := by
    intro t h0 h1
    constructor
    · intro i; fin_cases i
      · change (0 : ℝ) ≤ 1/2; norm_num
      · change (0 : ℝ) ≤ 5/12; norm_num
      · exact h0
    · intro i; fin_cases i
      · change (1/2 : ℝ) ≤ 1; norm_num
      · change (5/12 : ℝ) ≤ 1; norm_num
      · exact h1
  -- the winner when bidder 3 has the signal `t`
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ i : Fin 3,
      (∀ k, k ≠ i → cyclicValuations.v k ![1/2, 5/12, t] < cyclicValuations.v i ![1/2, 5/12, t]) →
        ∀ k, k ≠ i → B k (![1/2, 5/12, t] k) < B i (![1/2, 5/12, t] i) := by
    intro t h0 h1 i hi k hk
    by_contra hle
    obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun k => B k (![1/2, 5/12, t] k))
      Finset.univ_nonempty
    have hwin : ∀ l, l ∈ highBidders (fun k => B k (![1/2, 5/12, t] k)) → l = i := by
      intro l hl
      by_contra hli
      exact absurd (hB _ (hbox t h0 h1) l hl i) (not_le.2 (hi l hli))
    have hmi := hwin m (mem_highBidders.2 fun k => hm k (Finset.mem_univ k))
    subst hmi
    refine hk (hwin k (mem_highBidders.2 fun l => ?_))
    exact (hm l (Finset.mem_univ l)).trans (not_lt.1 hle)
  have h1 := key (1/3) (by norm_num) (by norm_num) 0 (fun k hk => by
    obtain ⟨e1, e2, e3⟩ := cyclicValuations_v ![1/2, 5/12, 1/3]
    fin_cases k
    · exact absurd rfl hk
    · refine e2.trans_lt (lt_of_lt_of_eq ?_ e1.symm)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
    · refine e3.trans_lt (lt_of_lt_of_eq ?_ e1.symm)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num) 1
    (by decide)
  have h2 := key (1/6) (by norm_num) (by norm_num) 1 (fun k hk => by
    obtain ⟨e1, e2, e3⟩ := cyclicValuations_v ![1/2, 5/12, 1/6]
    fin_cases k
    · refine e1.trans_lt (lt_of_lt_of_eq ?_ e2.symm)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
    · exact absurd rfl hk
    · refine e3.trans_lt (lt_of_lt_of_eq ?_ e2.symm)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num) 0
    (by decide)
  exact lt_asymm h1 h2

/-- **Example 9.4, the point of indifference** (Krishna, p. 143): at `x = (1/2, 5/12, 1/4)`,
`v_1 = v_2 > v_3`. -/
theorem example_9_4_values :
    cyclicValuations.v 0 ![1/2, 5/12, 1/4] = cyclicValuations.v 1 ![1/2, 5/12, 1/4] ∧
      cyclicValuations.v 2 ![1/2, 5/12, 1/4] < cyclicValuations.v 1 ![1/2, 5/12, 1/4] := by
  obtain ⟨e1, e2, e3⟩ := cyclicValuations_v ![1/2, 5/12, 1/4]
  rw [e1, e2, e3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-! ### Lemma 9.2 as printed -/

/-- **Lemma 9.2 is false as printed** (Krishna, p. 139), which asserts a solution of (9.9) for *all*
signals `x_{N∖A}` and *all* prices `p ≤ min_i φ_i⁻¹(ω_i)`. In Example 9.2 let bidder 3 have dropped
out with the signal `1`. Then `v_1 ≥ 1/3` whatever `x_1` and `x_2`, so there is no solution at the
price `0`. The price from which a solution exists is the initial condition in `lemma_9_2`. -/
theorem lemma_9_2_printed_false : ∃ V : Valuations (Fin 3), V.AverageCrossing ∧
    ∃ (A : Finset (Fin 3)) (x : Fin 3 → ℝ), 2 ≤ A.card ∧ x ∈ V.box ∧
      ¬ ∃ φ : ℝ → Fin 3 → ℝ, (∀ p, 0 ≤ p → φ p ∈ V.box ∧ ∀ k, k ∉ A → φ p k = x k) ∧
        ∀ p, 0 ≤ p → (∀ q, 0 ≤ q → q < p → ∀ i ∈ A, φ q i < V.ω i) →
          ∀ j ∈ A, V.v j (φ p) = p := by
  refine ⟨cyclicValuations, cyclicValuations_averageCrossing, {0, 1}, cyclicValuations.ω,
    by decide, cyclicValuations.omega_mem, ?_⟩
  rintro ⟨φ, h1, h2⟩
  have h3 := h2 0 le_rfl (fun q hq hq' => absurd hq (not_le.2 hq')) 0 (by decide)
  have h4 := (h1 0 le_rfl).1.1 0
  have h5 : φ 0 2 = 1 := (h1 0 le_rfl).2 2 (by decide)
  rw [(cyclicValuations_v (φ 0)).1, h5] at h3
  simp only [Pi.zero_apply] at h4
  linarith

/-! ### Problem 9.1 (a) -/

/-- The valuations of Problem 9.1 (Krishna, p. 143). -/
noncomputable def problemValuations : Valuations (Fin 2) :=
  Valuations.linear (fun i j => if i = j then 2/3 else 1/3) (fun _ => 1) (fun _ => one_pos)
    (fun i j => by split_ifs <;> norm_num) (fun i => by simp)

/-- The formulas of Problem 9.1. -/
theorem problemValuations_v (x : Fin 2 → ℝ) :
    problemValuations.v 0 x = 2/3 * x 0 + 1/3 * x 1 ∧
      problemValuations.v 1 x = 1/3 * x 0 + 2/3 * x 1 := by
  constructor <;> simp [problemValuations, Valuations.linear, Fin.sum_univ_two]

/-- The single crossing condition holds in Problem 9.1. -/
theorem problemValuations_singleCrossing : problemValuations.SingleCrossing := by
  intro i j hij x _ _ _
  simp only [problemValuations, Valuations.linear, hij, ↓reduceIte]
  norm_num

/-- **Problem 9.1 (a), the break-even conditions** (Krishna, p. 143): `φ_1(p) = φ_2(p) = p` is their
only solution, so `β_i(x_i) = x_i` while both bidders are active. -/
theorem problem_9_1_a_strategy :
    (∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ problemValuations.box,
      (∀ i, problemValuations.v i z = p) ↔ z = fun _ => p) ∧
    ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      breakEvenStrategy problemValuations i t Finset.univ 0 = t := by
  have hV : problemValuations.AverageCrossing :=
    (averageCrossing_iff_singleCrossing (Fintype.card_fin 2)).2 problemValuations_singleCrossing
  have H := averageCrossing_hasBreakEvenPaths hV
  have hω := problemValuations.omega_mem
  have hdiag : ∀ p : ℝ, ∀ i, problemValuations.v i (fun _ => p) = p := by
    intro p i
    obtain ⟨h1, h2⟩ := problemValuations_v fun _ => p
    fin_cases i
    · exact h1.trans (by ring)
    · exact h2.trans (by ring)
  have hmem : ∀ p ∈ Set.Icc (0 : ℝ) 1, (fun _ => p) ∈ problemValuations.box := fun p hp =>
    ⟨fun _ => hp.1, fun _ => hp.2⟩
  constructor
  · intro p hp z hz
    refine ⟨fun h => ?_, fun h => h ▸ hdiag p⟩
    exact figure_9_1 (Fintype.card_fin 2) problemValuations_singleCrossing hz (hmem p hp) h
      (hdiag p)
  · intro i t ht
    rw [breakEvenStrategy, inferredCaps_eq H hω (fun _ _ => rfl)
      fun k hk => absurd (Finset.mem_univ k) hk]
    conv_rhs => rw [← one_mul t]
    refine exitTime_linear H hω one_pos ht.1 ht.2 fun p hp => ?_
    have hp' : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1, hp.2.trans (by linarith [ht.2])⟩
    rw [← breakEven_unique hV hω hp.1 ⟨(hmem p hp').1, (hmem p hp').2, fun i =>
      ⟨(hdiag p i).le, fun _ => hdiag p i⟩⟩, div_one]

/-- **Problem 9.1 (a)** (Krishna, p. 143): bidding one's signal is an efficient ex post equilibrium
of the English auction and of the second-price auction. -/
theorem problem_9_1_a :
    IsExPostEquilibrium problemValuations (fun _ t _ _ => t) ∧
      IsEfficient problemValuations (fun _ t _ _ => t) ∧
      IsSecondPriceEquilibrium problemValuations (fun _ t => t) ∧
      IsSecondPriceEfficient problemValuations (fun _ t => t) := by
  have h2 : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  have hV : problemValuations.AverageCrossing :=
    (averageCrossing_iff_singleCrossing h2).2 problemValuations_singleCrossing
  obtain ⟨h, h'⟩ := proposition_9_2_strategy hV
  rw [twoBidder_equilibrium h2] at h
  rw [twoBidder_efficient h2] at h'
  have hbid : ∀ x ∈ problemValuations.box, (fun k => max (breakEvenStrategy problemValuations k
      (x k) Finset.univ 0) 0) = fun k => x k := by
    intro x hx
    funext k
    rw [problem_9_1_a_strategy.2 k (x k) ⟨hx.1 k, hx.2 k⟩]
    exact max_eq_left (hx.1 k)
  have h3 : IsSecondPriceEquilibrium problemValuations (fun _ t => t) := by
    intro x hx i d hd
    have := h x hx i d hd
    rwa [hbid x hx] at this
  have h4 : IsSecondPriceEfficient problemValuations (fun _ t => t) := by
    intro x hx i hi
    exact h' x hx i (by rw [hbid x hx]; exact hi)
  refine ⟨(twoBidder_equilibrium h2 _ _).2 ?_, (twoBidder_efficient h2 _ _).2 ?_, h3, h4⟩
  · intro x hx i d hd
    have hb : (fun k => max (x k) 0) = fun k => x k := funext fun k => max_eq_left (hx.1 k)
    rw [hb]
    exact h3 x hx i d hd
  · intro x hx i hi
    have hb : (fun k => max (x k) 0) = fun k => x k := funext fun k => max_eq_left (hx.1 k)
    rw [hb] at hi
    exact h4 x hx i hi

end Krishna.EnglishEfficiency
