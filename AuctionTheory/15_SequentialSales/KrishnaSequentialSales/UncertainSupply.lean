/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaSequentialSales.OptionValue
import KrishnaSequentialSales.PriceMartingale

/-!
# Declining prices when the number of units is uncertain

Krishna, *Auction Theory*, p. 226 (chapter notes, on Jeitschko 1999). At most two units are sold;
at the time of the first auction the bidders only know that a second unit will be sold with
probability `q`. The notes assert that this drives up the price in the first auction, so that prices
decline. Here this is proved for second-price auctions.

* `uncertainStrategy`: bid `(1 - q) x + q β^II_1(x)` first, and the value `x` in the second auction.
* `claim_15_uncertain_equilibrium`: this is a symmetric equilibrium against all plans.
* `claim_15_uncertain_higher`: for `q < 1` the first bid is higher than with a certain second unit.
* `claim_15_uncertain_declining`: for `q < 1` the price in the second auction, if it is held, is on
  average lower than the first price, given the first price; for `q = 1` it is equal on average.
-/

namespace Krishna.SequentialSales

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ValueDist}

/-- The first bid if the second unit is sold with probability `q`. -/
noncomputable def uncertainBid (D : ValueDist) (N : ℕ) (q x : ℝ) : ℝ :=
  (1 - q) * x + q * secondBid D N 2 0 x

/-- The strategy: `uncertainBid` in the first auction and the value in the second one. -/
noncomputable def uncertainStrategy (D : ValueDist) (N : ℕ) (q : ℝ) : Strategy :=
  fun x h => if h = [] then uncertainBid D N q x else x

/-- The expected profit of bidder `i` with the value `x` and the plan `a`, if the others follow `σ`
and a second unit is sold with probability `q`. -/
noncomputable def uncertainPayoff (R : PriceRule ι) (D : ValueDist) (σ : Strategy) (q : ℝ) (i : ι)
    (x : ℝ) (a : List ℝ → ℝ) : ℝ :=
  ∫ y, ((1 - q) * expect R (plansAt σ i a y) (profit i x) 1 [] +
    q * expect R (plansAt σ i a y) (profit i x) 2 []) ∂(Measure.pi fun _ : ι => D.law)

theorem isBidFunction_uncertainBid (D : ValueDist) {N : ℕ} (hN : 2 < N) {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) : IsBidFunction D.ω (uncertainBid D N q) := by
  have h := isBidFunction_secondBid D hN 0
  have hq1 := sub_nonneg.2 hq.2
  refine ⟨(continuous_const.mul continuous_id).add (continuous_const.mul h.cont),
    fun x y hxy => ?_, fun x hx y hy hxy => ?_, ?_⟩
  · exact add_le_add (mul_le_mul_of_nonneg_left hxy hq1) (mul_le_mul_of_nonneg_left (h.mono hxy)
      hq.1)
  · have h1 := h.strict hx hy hxy
    unfold uncertainBid
    rcases hq.1.eq_or_lt with h0 | h0
    · rw [← h0]; linarith
    · nlinarith [mul_lt_mul_of_pos_left h1 h0, mul_le_mul_of_nonneg_left hxy.le hq1]
  · simp [uncertainBid, h.zero]

/-- The highest and the second-highest value of the rivals of `i`. -/
noncomputable def topTwo (i : ι) (y : ι → ℝ) : ℝ × ℝ :=
  (kth (Finset.univ.erase i) 1 y, kth (Finset.univ.erase i) 2 y)

/-- The profit in terms of the two highest values of the rivals, if the second bid is optimal. -/
noncomputable def uncertainProfit (D : ValueDist) (N : ℕ) (q x b : ℝ) (z : ℝ × ℝ) : ℝ :=
  winWeight b (uncertainBid D N q z.1) * (x - uncertainBid D N q z.1) +
    (1 - winWeight b (uncertainBid D N q z.1)) * (q * max (x - z.2) 0)

theorem topTwo_le (hN : 2 < Fintype.card ι) (i : ι) (y : ι → ℝ) :
    (topTwo i y).2 ≤ (topTwo i y).1 := by
  have hcE : 2 ≤ (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]; omega
  have h1 := (kth_le_iff (A := Finset.univ.erase i) (m := 1) le_rfl (by omega) y _).1
    (le_refl (topTwo i y).1)
  exact (kth_le_iff (by norm_num) hcE y _).2 (by omega)

/-- The payoff at given values of the others: at most `uncertainProfit`, with equality for
`uncertainStrategy`. -/
theorem uncertain_pointwise (hN : 2 < Fintype.card ι) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) {i : ι}
    (x : ℝ) {y : ι → ℝ} (hy : Function.Injective y) (hyω : ∀ l, y l ∈ closedSupport D.ω) :
    (∀ a : List ℝ → ℝ,
      (1 - q) * expect (secondRule ι) (plansAt (uncertainStrategy D (Fintype.card ι) q) i a y)
          (profit i x) 1 [] +
        q * expect (secondRule ι) (plansAt (uncertainStrategy D (Fintype.card ι) q) i a y)
          (profit i x) 2 [] ≤
      uncertainProfit D (Fintype.card ι) q x (a []) (topTwo i y)) ∧
    (1 - q) * expect (secondRule ι) (plansAt (uncertainStrategy D (Fintype.card ι) q) i
          (uncertainStrategy D (Fintype.card ι) q x) y) (profit i x) 1 [] +
        q * expect (secondRule ι) (plansAt (uncertainStrategy D (Fintype.card ι) q) i
          (uncertainStrategy D (Fintype.card ι) q x) y) (profit i x) 2 [] =
      uncertainProfit D (Fintype.card ι) q x (uncertainBid D (Fintype.card ι) q x)
        (topTwo i y) := by
  set N := Fintype.card ι with hNdef
  set σ := uncertainStrategy D N q with hσ
  have hcE : (Finset.univ.erase i).card = N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  obtain ⟨j, hj, hmax⟩ := (Finset.univ.erase i).exists_max_image y
    (Finset.card_pos.1 (by omega))
  have hji := Finset.ne_of_mem_erase hj
  have h1 : (topTwo i y).1 = y j := kth_one_of_forall_le hj hmax
  have h2 : (topTwo i y).2 = kth ((Finset.univ.erase i).erase j) 1 y :=
    kth_succ_of_forall_le le_rfl (by omega) hj hmax
  have hβ := (isBidFunction_uncertainBid D hN hq).strict
  have hstep : ∀ (a : List ℝ → ℝ) (m : ℕ), m + 1 ≤ N → ∃ p,
      expect (secondRule ι) (plansAt σ i a y) (profit i x) (m + 1) [] =
        winWeight (a []) (uncertainBid D N q (y j)) * (x - uncertainBid D N q (y j)) +
          (1 - winWeight (a []) (uncertainBid D N q (y j))) *
            expect (secondRule ι) (plansAt σ i a y) (profit i x) m [(j, p)] := by
    intro a m hm
    have hs : ∀ l, l ≠ i → plansAt σ i a y l (announced ([] : List (ι × ℝ))) =
        uncertainBid D N q (y l) :=
      fun l hl => by rw [plansAt_of_ne _ _ _ hl]; simp [hσ, uncertainStrategy]
    have h := second_price_step (s := plansAt σ i a y) (i := i) (j := j) (m := m) (r := []) (x := x)
      (by simp) (by rw [active_nil, Finset.card_univ]; exact hm) (by rw [active_nil]; exact hj)
      fun l hl hlj => by
        rw [active_nil] at hl
        rw [hs l (Finset.ne_of_mem_erase hl), hs j hji]
        exact hβ (hyω l) (hyω j) (lt_of_le_of_ne (hmax l hl) fun h => hlj (hy h))
    rw [hs j hji, plansAt_self, announced_nil] at h
    exact ⟨_, h⟩
  -- the second auction
  have hact : ∀ p : ℝ, active [((j : ι), p)] = Finset.univ.erase j := fun p => by
    have := active_append ([] : List (ι × ℝ)) j p
    simpa using this
  have hiact : ∀ p : ℝ, i ∈ active [((j : ι), p)] := fun p => by
    rw [hact]; exact Finset.mem_erase.2 ⟨hji.symm, Finset.mem_univ i⟩
  have hcact : ∀ p : ℝ, 2 ≤ (active [((j : ι), p)]).card := fun p => by
    rw [hact, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ]; omega
  have hriv : ∀ (a : List ℝ → ℝ) (p : ℝ), rivalBid (plansAt σ i a y) [(j, p)] i =
      (topTwo i y).2 := by
    intro a p
    have h3 : rivalBid (plansAt σ i a y) [(j, p)] i = kth ((active [(j, p)]).erase i) 1
        (fun l => plansAt σ i a y l (announced [(j, p)])) := rfl
    rw [h2, h3, hact, Finset.erase_right_comm]
    refine kth_congr 1 fun l hl => ?_
    rw [plansAt_of_ne _ _ _ (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl))]
    simp [hσ, uncertainStrategy, announced]
  have hzero : ∀ (a : List ℝ → ℝ) (p : ℝ),
      expect (secondRule ι) (plansAt σ i a y) (profit i x) 0 [(j, p)] = 0 := fun a p => by
    rw [expect_zero, profit_of_mem_active (hiact p)]
  constructor
  · intro a
    obtain ⟨p, hp⟩ := hstep a 0 (by omega)
    obtain ⟨p', hp'⟩ := hstep a 1 (by omega)
    obtain ⟨-, -, w, hw, hlast⟩ := last_second_price (s := plansAt σ i a y) x (hiact p') (hcact p')
    rw [hriv] at hlast
    have hle : w * (x - (topTwo i y).2) ≤ max (x - (topTwo i y).2) 0 := by
      rcases le_total 0 (x - (topTwo i y).2) with h | h
      · exact (mul_le_of_le_one_left h hw.2).trans (le_max_left _ _)
      · exact (mul_nonpos_of_nonneg_of_nonpos hw.1 h).trans (le_max_right _ _)
    have hW := winWeight_mem (a []) (uncertainBid D N q (y j))
    rw [hp, hp', hzero, hlast, uncertainProfit, h1]
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hq.1)
      (sub_nonneg.2 hW.2)
    linarith
  · obtain ⟨p, hp⟩ := hstep (σ x) 0 (by omega)
    obtain ⟨p', hp'⟩ := hstep (σ x) 1 (by omega)
    obtain ⟨t1, t2, w, -, t3⟩ := last_second_price (s := plansAt σ i (σ x) y) x (hiact p')
      (hcact p')
    have hbid : plansAt σ i (σ x) y i (announced [((j : ι), p')]) = x := by
      rw [plansAt_self]; simp [hσ, uncertainStrategy, announced]
    rw [hriv, hbid] at t1 t2
    rw [hriv] at t3
    have hlast : expect (secondRule ι) (plansAt σ i (σ x) y) (profit i x) 1 [(j, p')] =
        max (x - (topTwo i y).2) 0 := by
      rcases lt_trichotomy (topTwo i y).2 x with h | h | h
      · rw [t1 h, max_eq_left (by linarith)]
      · rw [t3, h]; simp
      · rw [t2 h, max_eq_right (by linarith)]
    have h0 : σ x [] = uncertainBid D N q x := by simp [hσ, uncertainStrategy]
    rw [hp, hp', hzero, hlast, uncertainProfit, h1, h0]
    ring

theorem measurable_winWeight {b : ℝ} : Measurable fun c : ℝ => winWeight b c :=
  Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite (measurableSet_eq_fun measurable_const measurable_id) measurable_const
      measurable_const)

/-- **p. 226** (Krishna, on Jeitschko 1999). Two second-price auctions, the second of which is held
with probability `q`: to bid `(1 - q) x + q β^II_1(x)` in the first auction and the value in the
second one is a symmetric equilibrium, against all plans. For `q = 1` this is Proposition 15.3 for
`K = 2`. -/
theorem claim_15_uncertain_equilibrium (hD : Integrable (fun x => x) D.law)
    (hN : 2 < Fintype.card ι) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (i : ι) {x : ℝ}
    (hx : x ∈ closedSupport D.ω) (a : List ℝ → ℝ) :
    uncertainPayoff (secondRule ι) D (uncertainStrategy D (Fintype.card ι) q) q i x a ≤
      uncertainPayoff (secondRule ι) D (uncertainStrategy D (Fintype.card ι) q) q i x
        (uncertainStrategy D (Fintype.card ι) q x) := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  set N := Fintype.card ι with hNdef
  set P : Measure (ι → ℝ) := Measure.pi fun _ : ι => D.law with hP
  have hcE : (Finset.univ.erase i).card = N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  have hBF := isBidFunction_uncertainBid D hN hq
  have hSB := isBidFunction_secondBid D hN 0
  have hbm : Measurable (uncertainBid D N q) := hBF.cont.measurable
  have hm1 : Measurable fun y : ι → ℝ => (topTwo i y).1 := measurable_kth _ _
  have hm2 : Measurable fun y : ι → ℝ => (topTwo i y).2 := measurable_kth _ _
  have hi1 : Integrable (fun y : ι → ℝ => (topTwo i y).1) P := integrable_kth hD _ _
  have hi2 : Integrable (fun y : ι → ℝ => (topTwo i y).2) P := integrable_kth hD _ _
  have hmem1 : ∀ᵐ y ∂P, (topTwo i y).1 ∈ closedSupport D.ω := by
    filter_upwards [ae_mem_support (ι := ι) D] with y hy
    obtain ⟨j, -, hj⟩ := exists_kth_eq (A := Finset.univ.erase i) (m := 1) le_rfl (by omega) y
    change kth _ 1 y ∈ _
    rw [hj]
    exact openSupport_subset_closedSupport _ (hy j)
  have hbound : ∀ t : ℝ, 0 ≤ t → uncertainBid D N q t ∈ Set.Icc 0 t := fun t ht => by
    refine ⟨hBF.nonneg (E := D) ht, ?_⟩
    have h1 : secondBid D N 2 0 t ≤ t := restMean_le D _ _ (by omega) ht
    unfold uncertainBid
    nlinarith [mul_le_mul_of_nonneg_left h1 hq.1]
  have hiS : Integrable (fun y : ι → ℝ => secondBid D N 2 0 (topTwo i y).1) P := by
    refine hi1.mono' (hSB.cont.measurable.comp hm1).aestronglyMeasurable ?_
    filter_upwards [hmem1] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (hSB.nonneg (E := D) hy.1)]
    exact restMean_le D _ _ (by omega) hy.1
  have hib : Integrable (fun y : ι → ℝ => uncertainBid D N q (topTwo i y).1) P :=
    (hi1.const_mul (1 - q)).add (hiS.const_mul q)
  have hWm : ∀ b, Measurable fun y : ι → ℝ => winWeight b (uncertainBid D N q (topTwo i y).1) :=
    fun b => measurable_winWeight.comp (hbm.comp hm1)
  have hWb : ∀ b, ∀ᵐ y ∂P, ‖winWeight b (uncertainBid D N q (topTwo i y).1)‖ ≤ 1 := fun b =>
    Filter.Eventually.of_forall fun y => by
      have h := winWeight_mem b (uncertainBid D N q (topTwo i y).1)
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2
  have hWb' : ∀ b, ∀ᵐ y ∂P, ‖1 - winWeight b (uncertainBid D N q (topTwo i y).1)‖ ≤ 1 := fun b =>
    Filter.Eventually.of_forall fun y => by
      have h := winWeight_mem b (uncertainBid D N q (topTwo i y).1)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 h.2)]; linarith [h.1]
  have hU : ∀ b, Integrable (fun y => uncertainProfit D N q x b (topTwo i y)) P := fun b => by
    refine Integrable.add (((integrable_const x).sub hib).bdd_mul (hWm b).aestronglyMeasurable
      (hWb b)) (Integrable.bdd_mul ?_ (measurable_const.sub (hWm b)).aestronglyMeasurable (hWb' b))
    exact (((integrable_const x).sub hi2).sup (integrable_const 0)).const_mul q
  -- the average of `Y_2 - β^II_1(Y_1)` is zero, also after multiplication with functions of `Y_1`
  have hrank : ∀ g : ℝ → ℝ, Measurable g → (∀ t, |g t| ≤ 1) →
      ∫ y, g (topTwo i y).1 * ((topTwo i y).2 - secondBid D N 2 0 (topTwo i y).1) ∂P = 0 := by
    intro g hg hgb
    have h := setIntegral_rank (ι := ι) hD 1 0 (Finset.univ.erase i) Set.univ (fun z => g (z 0))
      isLowerSet_univ (hg.comp (measurable_pi_apply 0)) ⟨1, fun z => hgb _⟩ (by omega)
    rw [below_univ, setIntegral_univ, setIntegral_univ, hcE] at h
    have hgi : ∀ {f : (ι → ℝ) → ℝ}, Integrable f P →
        Integrable (fun y => g (topTwo i y).1 * f y) P := fun hf =>
      hf.bdd_mul (c := 1) (hg.comp hm1).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => hgb _)
    simp only [mul_sub]
    rw [integral_sub (hgi hi2) (hgi hiS), sub_eq_zero]
    refine Eq.trans ?_ (h.trans ?_)
    · rfl
    · rfl
  have hstar : uncertainPayoff (secondRule ι) D (uncertainStrategy D N q) q i x
      (uncertainStrategy D N q x) =
        ∫ y, uncertainProfit D N q x (uncertainBid D N q x) (topTwo i y) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [ae_injective (ι := ι) D.law, ae_mem_support (ι := ι) D] with y hy hyω
    exact (uncertain_pointwise hN hq x hy fun l => openSupport_subset_closedSupport _ (hyω l)).2
  rw [hstar]
  -- winning is worth more than losing on average iff the own value is higher
  have hcmp : ∀ b, ∫ y, uncertainProfit D N q x b (topTwo i y) ∂P ≤
      ∫ y, uncertainProfit D N q x (uncertainBid D N q x) (topTwo i y) ∂P := by
    intro b
    set g : ℝ → ℝ := fun t => winWeight (uncertainBid D N q x) (uncertainBid D N q t) -
      winWeight b (uncertainBid D N q t) with hg
    have hgm : Measurable g :=
      (measurable_winWeight.comp hbm).sub (measurable_winWeight.comp hbm)
    have hgb : ∀ t, |g t| ≤ 1 := fun t => by
      have h1 := winWeight_mem (uncertainBid D N q x) (uncertainBid D N q t)
      have h2 := winWeight_mem b (uncertainBid D N q t)
      rw [abs_le]; constructor <;> simp only [hg] <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have h0 := hrank g hgm hgb
    have hint0 : Integrable (fun y => g (topTwo i y).1 * ((topTwo i y).2 -
        secondBid D N 2 0 (topTwo i y).1)) P := (hi2.sub hiS).bdd_mul (c := 1)
      (hgm.comp hm1).aestronglyMeasurable (Filter.Eventually.of_forall fun y => hgb _)
    have hle : ∫ y, (uncertainProfit D N q x b (topTwo i y) + q * (g (topTwo i y).1 *
        ((topTwo i y).2 - secondBid D N 2 0 (topTwo i y).1))) ∂P ≤
        ∫ y, uncertainProfit D N q x (uncertainBid D N q x) (topTwo i y) ∂P := by
      refine integral_mono_ae ((hU b).add (hint0.const_mul q)) (hU _) ?_
      filter_upwards [hmem1] with y hy
      set t := (topTwo i y).1
      set u := (topTwo i y).2
      have hW := winWeight_mem b (uncertainBid D N q t)
      have hmax := le_max_left (x - u) 0
      have hmul := mul_le_mul_of_nonneg_left hmax hq.1
      have hq1 := sub_nonneg.2 hq.2
      have hexp : x - uncertainBid D N q t - q * (x - u) =
          (1 - q) * (x - t) + q * (u - secondBid D N 2 0 t) := by unfold uncertainBid; ring
      change uncertainProfit D N q x b (t, u) + _ ≤ uncertainProfit D N q x _ (t, u)
      simp only [uncertainProfit, hg]
      rcases lt_trichotomy t x with h | h | h
      · have hw : winWeight (uncertainBid D N q x) (uncertainBid D N q t) = 1 :=
          ite_eq_left (hBF.strict hy hx h)
        have hut : u ≤ t := topTwo_le hN i y
        rw [hw, max_eq_left (by linarith)]
        have h1 : 0 ≤ (1 - winWeight b (uncertainBid D N q t)) * ((1 - q) * (x - t)) :=
          mul_nonneg (sub_nonneg.2 hW.2) (mul_nonneg hq1 (by linarith))
        have h2 : (1 - winWeight b (uncertainBid D N q t)) *
            (x - uncertainBid D N q t - q * (x - u)) =
          (1 - winWeight b (uncertainBid D N q t)) * ((1 - q) * (x - t)) +
            (1 - winWeight b (uncertainBid D N q t)) * (q * (u - secondBid D N 2 0 t)) := by
          rw [hexp]; ring
        linarith
      · rw [h]
        have h3 : uncertainBid D N q x = (1 - q) * x + q * secondBid D N 2 0 x := rfl
        have hux : u ≤ x := (topTwo_le hN i y).trans h.le
        rw [max_eq_left (by linarith), h3]
        refine le_of_eq ?_
        ring
      · have hlt := hBF.strict hx hy h
        have hw : winWeight (uncertainBid D N q x) (uncertainBid D N q t) = 0 := by
          unfold winWeight
          rw [ite_eq_right hlt.not_gt, ite_eq_right hlt.ne]
        rw [hw]
        have h1 : winWeight b (uncertainBid D N q t) * ((1 - q) * (x - t)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hW.1
            (mul_nonpos_of_nonneg_of_nonpos hq1 (by linarith))
        have h2 : winWeight b (uncertainBid D N q t) *
            (x - uncertainBid D N q t - q * (x - u)) =
          winWeight b (uncertainBid D N q t) * ((1 - q) * (x - t)) +
            winWeight b (uncertainBid D N q t) * (q * (u - secondBid D N 2 0 t)) := by
          rw [hexp]; ring
        have h3 := mul_le_mul_of_nonneg_left hmul hW.1
        linarith
    rwa [integral_add (hU b) (hint0.const_mul q), integral_const_mul, h0, mul_zero,
      add_zero] at hle
  rw [uncertainPayoff]
  by_cases hint : Integrable (fun y => (1 - q) * expect (secondRule ι)
      (plansAt (uncertainStrategy D N q) i a y) (profit i x) 1 [] + q * expect (secondRule ι)
      (plansAt (uncertainStrategy D N q) i a y) (profit i x) 2 []) P
  · refine (integral_mono_ae hint (hU (a [])) ?_).trans (hcmp _)
    filter_upwards [ae_injective (ι := ι) D.law, ae_mem_support (ι := ι) D] with y hy hyω
    exact (uncertain_pointwise hN hq x hy fun l =>
      openSupport_subset_closedSupport _ (hyω l)).1 a
  · rw [integral_undef hint]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hmem1] with y hy
    have hW := winWeight_mem (uncertainBid D N q x) (uncertainBid D N q (topTwo i y).1)
    have h2 : 0 ≤ (1 - winWeight (uncertainBid D N q x) (uncertainBid D N q (topTwo i y).1)) *
        (q * max (x - (topTwo i y).2) 0) :=
      mul_nonneg (sub_nonneg.2 hW.2) (mul_nonneg hq.1 (le_max_right _ _))
    refine add_nonneg ?_ h2
    rcases le_or_gt (topTwo i y).1 x with h | h
    · exact mul_nonneg hW.1 (sub_nonneg.2 ((hbound _ hy.1).2.trans h))
    · have hlt := hBF.strict hx hy h
      have hw : winWeight (uncertainBid D N q x) (uncertainBid D N q (topTwo i y).1) = 0 := by
        unfold winWeight
        rw [ite_eq_right hlt.not_gt, ite_eq_right hlt.ne]
      rw [hw, zero_mul]

/-! ### Prices -/

/-- **p. 226** (Krishna). Uncertainty about the second unit drives up the first bid. -/
theorem claim_15_uncertain_higher (D : ValueDist) {N : ℕ} (hN : 2 < N) {q : ℝ} (hq : q < 1) {x : ℝ}
    (hx : 0 < x) : secondBid D N 2 0 x < uncertainBid D N q x := by
  have h : secondBid D N 2 0 x < x := by
    have := restMean_lt D (r := N - 2 - 0) (q := 0) (by omega) hx
    exact this
  unfold uncertainBid
  nlinarith

/-- The prices of the two auctions: the bid of the bidder with the second-highest value, and the
third-highest value. -/
theorem uncertain_prices (hN : 2 < Fintype.card ι) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ v ∂(Measure.pi fun _ : ι => D.law),
      pricePath (secondRule ι) (uncertainStrategy D (Fintype.card ι) q) 1 0 v =
          uncertainBid D (Fintype.card ι) q (orderStat 2 v) ∧
        pricePath (secondRule ι) (uncertainStrategy D (Fintype.card ι) q) 2 0 v =
          uncertainBid D (Fintype.card ι) q (orderStat 2 v) ∧
        pricePath (secondRule ι) (uncertainStrategy D (Fintype.card ι) q) 2 1 v =
          orderStat 3 v := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  filter_upwards [ae_injective (ι := ι) D.law, ae_mem_support (ι := ι) D] with v hv hvω
  have hvω' := fun j => openSupport_subset_closedSupport _ (hvω j)
  obtain ⟨w, hw⟩ := exists_isRanking v
  set N := Fintype.card ι with hNdef
  have hβ := (isBidFunction_uncertainBid D hN hq).strict
  set p : ℕ → ℝ := fun k => if k = 0 then uncertainBid D N q (v (w 1)) else v (w (k + 1)) with hp
  have hmono : ∀ h, ∀ i j, v i < v j →
      uncertainStrategy D N q (v i) h < uncertainStrategy D N q (v j) h := fun h i j hij => by
    unfold uncertainStrategy
    split_ifs
    · exact hβ (hvω' i) (hvω' j) hij
    · exact hij
  have hpath : ∀ K ≤ 2, ∀ Φ : List (ι × ℝ) → ℝ, expect (secondRule ι)
      (fun j => uncertainStrategy D N q (v j)) Φ K [] = Φ (saleRecord w p K) := by
    intro K hK Φ
    refine expect_saleRecord fun k hk => ?_
    have hmem := hw.self_mem_active (p := p) (le_refl k) (show k < Fintype.card ι by omega)
    have hmem' := hw.self_mem_active (p := p) (Nat.le_succ k)
      (show k + 1 < Fintype.card ι by omega)
    have hne : w (k + 1) ≠ w k := fun h => by
      have := hw.injOn (show k + 1 < Fintype.card ι by omega) (by omega) h
      omega
    refine ⟨hmem, fun j hj hjw => ?_, ?_⟩
    · obtain ⟨l, hkl, hl, rfl⟩ := hw.mem_active hj
      refine hmono _ _ _ (hw.lt hv (lt_of_le_of_ne hkl fun h => hjw (h ▸ rfl)) hl)
    · rw [secondRule_eq (l' := w (k + 1)) (Finset.mem_erase.2 ⟨hne, hmem'⟩) fun j hj => ?_]
      · by_cases hk0 : k = 0
        · subst hk0; simp [hp, uncertainStrategy]
        · have : announced (saleRecord w p k) ≠ [] := by
            rw [← List.length_pos_iff_ne_nil, length_announced, length_saleRecord]; omega
          have e : ∀ j, uncertainStrategy D N q (v j) (announced (saleRecord w p k)) = v j :=
            fun j => ite_eq_right this
          exact (e _).trans (by simp only [hp, hk0, ↓reduceIte])
      · obtain ⟨hjk, hj'⟩ := Finset.mem_erase.1 hj
        obtain ⟨l, hkl, hl, rfl⟩ := hw.mem_active hj'
        have hlk : k < l := lt_of_le_of_ne hkl fun h => hjk (h ▸ rfl)
        rcases (show k + 1 ≤ l from hlk).eq_or_lt with h | h
        · rw [h]
        · exact (hmono _ _ _ (hw.lt hv h hl)).le
  have h1 : v (w 1) = orderStat 2 v := hw.value (by omega)
  have h2 : v (w 2) = orderStat 3 v := hw.value (by omega)
  unfold pricePath
  refine ⟨?_, ?_, ?_⟩
  · rw [hpath 1 (by omega), priceAt_saleRecord _ _ (by omega), ← h1]; simp [hp]
  · rw [hpath 2 le_rfl, priceAt_saleRecord _ _ (by omega), ← h1]; simp [hp]
  · rw [hpath 2 le_rfl, priceAt_saleRecord _ _ (by omega), ← h2]; simp [hp]

/-- **p. 226** (Krishna, on Jeitschko 1999). Prices decline: if the second auction is held, then
given the first price `P₁` (and even given the two highest values), the expected second price is
`P₁ - (1 - q) (X₂ - β^II_1(X₂))`, where `X₂` is the second-highest value. For `q < 1` this is almost
surely less than `P₁`. -/
theorem claim_15_uncertain_declining (hD : Integrable (fun x => x) D.law)
    (hN : 2 < Fintype.card ι) {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) :
    ((Measure.pi fun _ : ι => D.law)[pricePath (secondRule ι)
        (uncertainStrategy D (Fintype.card ι) q) 2 1 | topInfo ι 2]
      =ᵐ[Measure.pi fun _ => D.law] fun v => secondBid D (Fintype.card ι) 2 0 (orderStat 2 v)) ∧
    (∀ᵐ v ∂(Measure.pi fun _ : ι => D.law),
      (Measure.pi fun _ : ι => D.law)[pricePath (secondRule ι)
        (uncertainStrategy D (Fintype.card ι) q) 2 1 | topInfo ι 2] v <
      pricePath (secondRule ι) (uncertainStrategy D (Fintype.card ι) q) 2 0 v) := by
  have := D.isProbabilityMeasure_law
  have hprices := uncertain_prices (D := D) (ι := ι) hN ⟨hq.1, hq.2.le⟩
  have h := condExp_orderStat (ι := ι) hD (k := 1) (q := 1) (by omega)
  have h1 : (Measure.pi fun _ : ι => D.law)[pricePath (secondRule ι)
        (uncertainStrategy D (Fintype.card ι) q) 2 1 | topInfo ι 2]
      =ᵐ[Measure.pi fun _ => D.law] fun v => secondBid D (Fintype.card ι) 2 0 (orderStat 2 v) :=
    (condExp_congr_ae (hprices.mono fun v hv => hv.2.2)).trans h.symm
  refine ⟨h1, ?_⟩
  filter_upwards [h1, hprices, ae_mem_support (ι := ι) D] with v e1 e2 hv
  rw [e1, e2.2.1]
  obtain ⟨j, hj⟩ := exists_orderStat_eq (k := 2) (by norm_num) (by omega) v
  exact claim_15_uncertain_higher D hN hq.2 (hj ▸ (hv j).1)

end Krishna.SequentialSales
