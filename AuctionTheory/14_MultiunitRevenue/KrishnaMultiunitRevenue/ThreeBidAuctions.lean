/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.UniformPriceProblems
import KrishnaMultiunitPrivate.DiscriminatoryPayoffs
import KrishnaMultiunitPrivate.MultiunitWelfare
import KrishnaMultiunitRevenue.DiscriminatoryEquilibrium

/-!
# The equilibria in the auctions of Chapter 12

Krishna, *Auction Theory*, §14.2 (pp. 206-210), in the sealed-bid auctions of Chapter 12 for `K = 3`
units, in which bid vectors have three components. A bidder may now bid a positive amount for the
third unit, and a first bid of `0` can be tied with the rival's bid `0` for the third unit.

* `claim_14_efficient`: giving the second unit to the bidder with the higher value for it is
  efficient.
* `claim_14_uniform_threeBids`: `(x_1, β(x_2), 0)` is an equilibrium in undominated strategies of
  the uniform-price auction, for all types and against all bid vectors.
* `claim_14_vickrey_threeBids`: truthful bidding is an equilibrium in dominant strategies.
* `claim_14_discriminatory_threeBids`: `(β(x_2), β(x_2), 0)` is optimal in the discriminatory
  auction for all types with `x_2 > 0`, against all bid vectors.
* `claim_14_discriminatory_threeBids_printed_false`: a type `(x_1, 0)` with `x_1 > 0` has no best
  reply there. So the claim of p. 206 that each bidder is assured of a unit needs positive bids, or
  auctions in which only two bids are submitted.
-/

namespace Krishna.MultiunitRevenue

open MeasureTheory Krishna.Foundations Krishna.MultiunitPrivate

variable {ω : ℝ}

/-- `x_1 + ⋯ + x_n` for the marginal values `(x_1, x_2, 0)`. -/
theorem totalValue_three (t : valueSet ω 2) : totalValue (threeValue t).1 0 = 0 ∧
    totalValue (threeValue t).1 1 = t.1 0 ∧ totalValue (threeValue t).1 2 = t.1 0 + t.1 1 ∧
      totalValue (threeValue t).1 3 = t.1 0 + t.1 1 := by
  simp [totalValue, threeValue, Fin.sum_univ_three]

/-- **pp. 206-208** (Krishna): if every bidder gets one unit, it is efficient to give the third
unit to the bidder with the higher value for a second unit. -/
theorem claim_14_efficient (t : Fin 2 → valueSet ω 2) (i : Fin 2)
    (h : (t (i + 1)).1 1 ≤ (t i).1 1) :
    IsEfficientAlloc (fun j => (threeValue (t j)).1) fun j => (extraAlloc i j : ℕ) := by
  have h0 := totalValue_three (t 0)
  have h1 := totalValue_three (t 1)
  have a0 := (t 0).2.2 0
  have a1 := (t 0).2.2 1
  have b0 := (t 1).2.2 0
  have b1 := (t 1).2.2 1
  have a2 : (t 0).1 1 ≤ (t 0).1 0 := (t 0).2.1 (by decide)
  have b2 : (t 1).1 1 ≤ (t 1).1 0 := (t 1).2.1 (by decide)
  refine ⟨(by decide : ∀ i, ∑ j, (extraAlloc i j : ℕ) = 3) i, fun q hq => ?_⟩
  rw [Fin.sum_univ_two] at hq
  rw [allocWelfare, allocWelfare, Fin.sum_univ_two, Fin.sum_univ_two]
  have hi : totalValue (threeValue (t 0)).1 (extraAlloc i 0) +
      totalValue (threeValue (t 1)).1 (extraAlloc i 1) = (t 0).1 0 + (t 1).1 0 + (t i).1 1 := by
    fin_cases i
    · change totalValue _ 2 + totalValue _ 1 = _
      rw [h0.2.2.1, h1.2.1]
      change _ = _ + _ + (t 0).1 1
      ring
    · change totalValue _ 1 + totalValue _ 2 = _
      rw [h0.2.1, h1.2.2.1]
      change _ = _ + _ + (t 1).1 1
      ring
  rw [hi]
  have hmax : (t 0).1 1 ≤ (t i).1 1 ∧ (t 1).1 1 ≤ (t i).1 1 := by
    fin_cases i
    exacts [⟨le_rfl, h⟩, ⟨h, le_rfl⟩]
  have hq0 : q 0 ≤ 3 := by omega
  have hq1 : q 1 ≤ 3 := by omega
  generalize q 0 = m at *
  generalize q 1 = n at *
  interval_cases m <;> interval_cases n <;>
    simp only [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2] <;>
    linarith

/-! ### The uniform-price auction -/

variable {D : ValueDist} {μ : Measure (valueSet ω 2)}

/-- The strategy `(x_1, β(x_2), 0)`. -/
noncomputable def uniformThree (hω : D.ω = (ω : EReal)) (t : valueSet ω 2) : BidVec 3 :=
  padBid (uniformStrategy hω t)

theorem measurable_padBid : Measurable padBid := by
  refine Measurable.subtype_mk (measurable_pi_iff.2 fun k => ?_)
  have h : ∀ k : Fin 2, Measurable fun a : BidVec 2 => a.1 k := fun k =>
    (measurable_pi_apply k).comp measurable_subtype_coe
  fin_cases k
  exacts [h 0, h 1, measurable_const]

/-- **p. 209** (Krishna): "a symmetric equilibrium bidding strategy in the uniform-price auction is
`β^U(x_1, x_2) = (x_1, β(x_2))`". In the uniform-price auction of Chapter 12 for three units, the
strategy `(x_1, β(x_2), 0)` is a symmetric equilibrium, for all types and against all vectors of
three bids, and it is undominated. -/
theorem claim_14_uniform_threeBids (h : IsSecondUnitLaw μ D) :
    ((uniformPrice (Fin 2) 3).privateGame (symmetricSignals (Fin 2) μ h.prob)
      fun _ => threeValue).IsUndominatedEq fun _ => uniformThree h.top := by
  have := h.prob
  have hω := h.top
  have hω0 := h.pos
  have hne : Nonempty (valueSet ω 2) := nonempty_of_isProbabilityMeasure μ
  have hle : ∀ t k, (uniformThree hω t).1 k ≤ (threeValue t).1 k := fun t =>
    Fin.forall_fin_succ.2 ⟨le_rfl, Fin.forall_fin_two.2
      ⟨(uniformBid_mem hω (t.2.2 1)).2, le_rfl⟩⟩
  have hvω : ∀ t k, (threeValue (ω := ω) t).1 k ≤ ω := fun t =>
    Fin.forall_fin_succ.2 ⟨(t.2.2 0).2, Fin.forall_fin_two.2 ⟨(t.2.2 1).2, hω0.le⟩⟩
  have hm : Measurable (uniformThree (ω := ω) hω) :=
    measurable_padBid.comp (measurable_uniformStrategy hω)
  have hmr : ∀ l : Fin 3, Measurable fun y => (uniformThree (ω := ω) hω y).1 (Fin.rev l) :=
    fun l => (measurable_pi_apply _).comp (measurable_subtype_coe.comp hm)
  have hmp := fun l => measurable_prevRival hm l
  refine ⟨(IncompleteGame.isBNE_iff_isBNEOn_univ _ _).2 (twoBidder_isBNEOn μ
    measurable_threeValue hm (fun t k => (hle t k).trans (hvω t k)) Set.univ (fun t _ => hle t)
      fun t _ l b hb => ?_), fun i => ?_⟩
  · fin_cases l
    · exact unitValue_first (P := μ) (hmr 0) (hmp 0) (fun y => (uniformThree hω y).2.2 _)
        (prevRival_nonneg _ _) (t.2.2 0).1 hb
    · -- the second unit
      have hmono := uniformBid_strictMonoOn hω
      have hq := aestronglyMeasurable_of_monotoneOn hω
        (g := fun y => 2 * uniformBid D y) fun x hx y hy hxy =>
          mul_le_mul_of_nonneg_left (uniformBid_monotone hω hxy) (by norm_num)
      have hq' : AEStronglyMeasurable (fun y => t.1 1 - 2 * uniformBid D y) D.law :=
        aestronglyMeasurable_const.sub hq
      have hC : ∀ y ∈ Set.Icc 0 ω, |t.1 1 - 2 * uniformBid D y| ≤ 3 * ω := fun y hy => by
        have h1 := (uniformBid_mem hω hy).1
        have h2 := t.2.2 1
        exact abs_le.2 ⟨by linarith [h1.1, h1.2, h2.1], by linarith [h1.1, h1.2, h2.2]⟩
      have hF : ∀ z ∈ Set.Icc 0 ω, ∫ y in (0 : ℝ)..z, (t.1 1 - 2 * uniformBid D y) * D.f y =
          D.F z * t.1 1 - ∫ y in (0 : ℝ)..z, 2 * uniformBid D y * D.f y := fun z hz => by
        have h1 : IntervalIntegrable (fun y => 2 * uniformBid D y * D.f y) volume 0 z := by
          simpa only [mul_assoc] using (integrable_uniformBid hω hz).1.const_mul 2
        have h2 : IntervalIntegrable (fun y => t.1 1 * D.f y) volume 0 z :=
          D.f_int.intervalIntegrable.const_mul _
        rw [D.F_eq_integral, mul_comm, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub h2 h1]
        exact intervalIntegral.integral_congr fun y _ => by ring
      -- the contribution of a bid that defeats the values below `z`
      have key : ∀ b, 0 ≤ b → ∀ z ∈ Set.Icc 0 ω, (uniformBid D z = b ∨ z = ω) →
          (∀ᵐ y : valueSet ω 2 ∂μ, (uniformBid D (y.1 1) < b ↔ y.1 1 < z) ∧
            uniformBid D (y.1 1) ≠ b) →
          ∫ y, unitSurplus 1 (t.1 1) b (uniformBid D (y.1 1)) 0 ∂μ =
            D.F z * t.1 1 - lowMean D z := fun b hb z hz hza hae => by
        have h1 : ∀ᵐ y : valueSet ω 2 ∂μ, unitSurplus 1 (t.1 1) b (uniformBid D (y.1 1)) 0 =
            if y.1 1 < z then t.1 1 - 2 * uniformBid D (y.1 1) else -b := by
          filter_upwards [hae] with y hy
          rw [unitSurplus, sub_zero, max_eq_left hb]
          simp only [hy.1]
          split_ifs <;> push_cast <;> ring
        have h2 : (1 - D.F z) * -b = -((1 - D.F z) * uniformBid D z) := by
          rcases hza with h3 | h3
          · rw [h3]; ring
          · rw [h3, tail_zero hω le_rfl]; ring
        rw [integral_congr_ae h1, secondUnit_integral h hz
          (g := fun y => t.1 1 - 2 * uniformBid D y) hq' hC, hF z hz, h2, lowMean,
          uniformBid_equation hω hz]
        ring
      have hown := key (uniformBid D (t.1 1)) (uniformBid_nonneg hω _) (t.1 1) (t.2.2 1)
        (Or.inl rfl) (by
          filter_upwards [h.ae_mem (t.1 1)] with y hy
          exact ⟨hmono.lt_iff_lt (y.2.2 1) (t.2.2 1),
            fun he => hy.2 (hmono.injOn (y.2.2 1) (t.2.2 1) he)⟩)
      obtain ⟨z, hz, hza, -, hae⟩ := exists_cutoff h hmono
        (uniformBid_continuousOn hω) uniformBid_zero hb
      have h1 : μ.real {y | uniformBid D (y.1 1) = b} = 0 := by
        have h2 : μ {y | uniformBid D (y.1 1) = b} = 0 :=
          measure_eq_zero_iff_ae_notMem.2 (hae.mono fun y hy he => hy.2 he)
        rw [measureReal_def, h2, ENNReal.toReal_zero]
      have h2 := unitValue_eq_of_atom (P := μ) (hmr 1) (hmp 1)
        (fun y => (uniformThree hω y).2.2 _) (prevRival_nonneg _ _) ((1 : Fin 3) : ℕ)
          (t.1 1) hb h1
      refine le_of_eq_of_le (h2.trans (key b hb z hz hza hae)) ?_
      refine le_of_le_of_eq (lowMean_optimal D (t.1 1) z) hown.symm
    · -- the third unit
      have h3 : ∫ y, unitSurplus ((2 : Fin 3) : ℕ) ((threeValue t).1 2) ((uniformThree hω t).1 2)
          ((uniformThree hω y).1 (Fin.rev 2)) (prevRival (uniformThree hω) 2 y) ∂μ = 0 := by
        refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
        exact unitSurplus_zero ((uniformThree hω y).2.2 _) (prevRival_nonneg _ _ _)
      refine le_of_le_of_eq ?_ h3.symm
      change μ.real {y | y.1 0 < b} * (0 - b) + μ.real {y | y.1 0 = b} * max (0 - b) 0 +
        (((2 : ℕ) : ℝ) + 1) * (∫ z in (0 : ℝ)..b, μ.real {y | y.1 0 ≤ z}) -
          ((2 : ℕ) : ℝ) * (∫ z in (0 : ℝ)..b, μ.real {y | uniformBid D (y.1 1) ≤ z}) ≤ 0
      have hG : ∀ Y : valueSet ω 2 → ℝ, Monotone fun z => μ.real {y | Y y ≤ z} := fun Y z z' hz =>
        measureReal_mono fun w hw => le_trans hw hz
      have h4 : ∫ z in (0 : ℝ)..b, μ.real {y | y.1 0 ≤ z} ≤ b * μ.real {y | y.1 0 < b} := by
        have h5 : ∫ z in (0 : ℝ)..b, μ.real {y | y.1 0 ≤ z} ≤
            ∫ _z in (0 : ℝ)..b, μ.real {y | y.1 0 < b} := by
          refine intervalIntegral.integral_mono_on_of_le_Ioo hb (hG _).intervalIntegrable
            intervalIntegrable_const fun z hz => ?_
          exact measureReal_mono fun w hw => lt_of_le_of_lt hw hz.2
        rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h5
      have h5 : ∫ z in (0 : ℝ)..b, μ.real {y | y.1 0 ≤ z} ≤
          ∫ z in (0 : ℝ)..b, μ.real {y | uniformBid D (y.1 1) ≤ z} := by
        refine intervalIntegral.integral_mono_on hb (hG _).intervalIntegrable
          (hG _).intervalIntegrable fun z _ => measureReal_mono fun y hy => ?_
        exact ((uniformBid_mem hω (y.2.2 1)).2.trans (y.2.1 (by decide : (0 : Fin 2) ≤ 1))).trans hy
      rw [max_eq_right (by linarith : 0 - b ≤ 0)]
      push_cast
      linarith
  · refine (isUndominated_iff_bids _ _ _ i _).2 fun t => ?_
    exact claim_13_undominated_of_le i (threeValue t) (uniformThree hω t) (fun k hk => by
      obtain rfl : k = 0 := Fin.ext hk
      rfl) (hle t)

/-- **p. 207** (Krishna): in the Vickrey auction of Chapter 12 for three units, truthful bidding is
an equilibrium in weakly dominant strategies. -/
theorem claim_14_vickrey_threeBids (h : IsSecondUnitLaw μ D) :
    ((vickrey (Fin 2) 3).privateGame (symmetricSignals (Fin 2) μ h.prob)
      fun _ => threeValue).IsDominantEq fun _ => threeValue :=
  proposition_13_1 _ _

/-! ### The discriminatory auction -/

/-- The strategy `(β(x_2), β(x_2), 0)`. -/
noncomputable def discriminatoryThree (D : ValueDist) (t : valueSet ω 2) : BidVec 3 :=
  padBid (discriminatoryStrategy D t)

/-- The payoff in the discriminatory auction against the bids `(c, c, 0)`, `c > 0`: the first unit
is won for sure if `a_1 > 0`, but not if `a = 0`; the second one is won if and only if `a_2 > c`;
and a positive bid for the third unit is useless. -/
theorem discriminatory_threePayoff (a : BidVec 3) {c : ℝ} (hc : 0 < c) (i : Fin 2)
    (t : valueSet ω 2) (hne : c ≠ a.1 1) :
    let P := (discriminatory (Fin 2) 3).payoff
      (bidsWith (fun _ => padBid ⟨fun _ => c, fun _ _ _ => le_rfl, fun _ => hc.le⟩) i a) i
        (totalValue (threeValue t).1)
    (0 < a.1 0 → P ≤ t.1 0 - a.1 0 + (if c < a.1 1 then t.1 1 - a.1 1 else 0) ∧
      (a.1 2 = 0 → P = t.1 0 - a.1 0 + (if c < a.1 1 then t.1 1 - a.1 1 else 0))) ∧
    (a.1 0 = 0 → P ≤ t.1 0 ∧ (0 < t.1 0 → P < t.1 0)) := by
  intro P
  set C : BidVec 3 := padBid ⟨fun _ => c, fun _ _ _ => le_rfl, fun _ => hc.le⟩ with hC
  set b : Fin 2 → BidVec 3 := Function.update (fun _ => C) i a with hb
  have hi : ∀ i : Fin 2, i + 1 ≠ i ∧ ∀ l, l = i ∨ l = i + 1 := by decide
  have hbi : b i = a := by simp [hb]
  have hbj : b (i + 1) = C := by simp [hb]
  have hcomp : ∀ k, competing (fun j => (b j).1) i k = C.1 k := fun k => by
    rw [competing_of_two (fun j => (b j).2.1) (hi i).1 (hi i).2, hbj]
  set w := (ofFormat (discriminatory (Fin 2) 3)).winProb b i with hw
  have hw01 := fun k => (ofFormat (discriminatory (Fin 2) 3)).winProb_mem b i k
  have hP : P = w 0 * (t.1 0 - a.1 0) + w 1 * (t.1 1 - a.1 1) + w 2 * (0 - a.1 2) := by
    have h1 := ofFormat_payoff (discriminatory (Fin 2) 3) b i (threeValue t).1
    have h2 := tieAverage_totalValue (discriminatory (Fin 2) 3) b i (b i).1
    have h3 : (ofFormat (discriminatory (Fin 2) 3)).pay b i =
        tieAverage (fun j => (b j).1) fun S => totalValue (b i).1 (units S i) := rfl
    rw [AuctionForm.payoff_eq, h3, h2, hbi, dotProduct, Fin.sum_univ_three,
      Fin.sum_univ_three] at h1
    refine h1.symm.trans ?_
    change w 0 * t.1 0 + w 1 * t.1 1 + w 2 * 0 - (w 0 * a.1 0 + w 1 * a.1 1 + w 2 * a.1 2) = _
    ring
  have hw1 : w 1 = if c < a.1 1 then 1 else 0 := by
    have h1 := ofFormat_winProb_eq (discriminatory (Fin 2) 3) b i 1 (by
      rw [hcomp, hbi]; exact hne)
    rw [hcomp, hbi] at h1
    exact h1
  have ha1 := a.2.2 1
  have ha2 := a.2.2 2
  have ha01 : a.1 1 ≤ a.1 0 := a.2.1 (by decide)
  have ha12 : a.1 2 ≤ a.1 1 := a.2.1 (by decide)
  have hw2 : 0 ≤ w 2 * a.1 2 := mul_nonneg (hw01 2).1 ha2
  have h01 : w 1 * (t.1 1 - a.1 1) = if c < a.1 1 then t.1 1 - a.1 1 else 0 := by
    rw [hw1]
    split_ifs <;> ring
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · have hw0 : w 0 = 1 := by
      have h1 := ofFormat_winProb_eq (discriminatory (Fin 2) 3) b i 0 (by
        rw [hcomp, hbi]; exact h0.ne)
      rw [hcomp, hbi] at h1
      exact h1.trans (ite_eq_left h0)
    rw [hP, h01, hw0]
    refine ⟨by linarith, fun h2 => ?_⟩
    rw [h2]
    ring
  · have h1 : a.1 1 = 0 := le_antisymm (ha01.trans_eq h0) ha1
    have h2 : a.1 2 = 0 := le_antisymm (ha12.trans_eq h1) ha2
    have h3 : P = w 0 * t.1 0 := by
      rw [hP, h01, ite_eq_right (by rw [h1]; exact not_lt.2 hc.le), h0, h2]
      ring
    rw [h3]
    refine ⟨mul_le_of_le_one_left (t.2.2 0).1 (hw01 0).2, fun hx => ?_⟩
    refine mul_lt_of_lt_one_left hx ?_
    -- all three units may go to the rival
    set S₀ : Finset (Fin 2 × Fin 3) := Finset.univ.filter fun s => s.1 = i + 1 with hS₀
    have hS : IsWinning (fun j => (b j).1) S₀ := by
      refine ⟨by rw [hS₀]; exact (by decide : ∀ i : Fin 2,
        (Finset.univ.filter fun s : Fin 2 × Fin 3 => s.1 = i + 1).card = 3) i,
          fun s hs u hu => ?_⟩
      have h4 : u.1 = i := ((hi i).2 u.1).resolve_right fun h => hu (by simp [hS₀, h])
      have h5 : (b u.1).1 u.2 = 0 := by
        rw [h4, hbi]
        refine le_antisymm ?_ (a.2.2 _)
        exact (a.2.1 (Fin.zero_le u.2)).trans_eq h0
      change (b u.1).1 u.2 ≤ _
      rw [h5]
      exact (b s.1).2.2 _
    have hu : units S₀ i = 0 := by
      rw [units, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s hs hsi
      have h6 : s.1 = i + 1 := by simpa [hS₀] using hs
      exact (hi i).1 (h6.symm.trans hsi)
    have h4 : w 0 = tieAverage (fun j => (b j).1) fun S =>
        if ((0 : Fin 3) : ℕ) < units S i then 1 else 0 := ofFormat_winProb _ _ _ _
    rw [h4, tieAverage, inv_mul_lt_one₀ (card_winningSets_pos _)]
    have h5 : ((winningSets fun j => (b j).1).card : ℝ) =
        ∑ _S ∈ winningSets fun j => (b j).1, (1 : ℝ) := by simp
    rw [h5]
    refine Finset.sum_lt_sum (fun S _ => by split_ifs <;> norm_num)
      ⟨S₀, mem_winningSets.2 hS, ?_⟩
    rw [hu]
    norm_num

theorem measurable_discriminatoryThree (D : ValueDist) :
    Measurable (discriminatoryThree (ω := ω) D) :=
  measurable_padBid.comp (measurable_discriminatoryStrategy D)

/-- The expected payoff in the discriminatory auction of Chapter 12 as an integral over the signal
of the rival. -/
theorem discriminatoryThree_interim (h : IsSecondUnitLaw μ D) (i : Fin 2) (t : valueSet ω 2)
    (a : BidVec 3) : ((discriminatory (Fin 2) 3).privateGame (symmetricSignals (Fin 2) μ h.prob)
      fun _ => threeValue).interim (fun _ => discriminatoryThree D) i t a =
        ∫ y, (discriminatory (Fin 2) 3).payoff (bidsWith (fun _ => discriminatoryThree D y) i a) i
          (totalValue (threeValue t).1) ∂μ ∧
      Integrable (fun y => (discriminatory (Fin 2) 3).payoff
        (bidsWith (fun _ => discriminatoryThree D y) i a) i (totalValue (threeValue t).1)) μ := by
  have := h.prob
  have hm := measurable_discriminatoryThree (ω := ω) D
  refine ⟨twoBidder_interim discriminatory_isMeasurable μ measurable_threeValue hm i t a, ?_⟩
  have h1 := discriminatory_isMeasurable.payoff (ι := Fin 2) (K := 3) i
    (measurable_pi_iff.2 fun j => ?_ : Measurable fun y : valueSet ω 2 =>
      bidsWith (fun _ => discriminatoryThree D y) i a)
    (v := fun _ => totalValue (threeValue t).1) fun n => measurable_const
  · refine Integrable.of_bound h1.aestronglyMeasurable (∑ k, ((threeValue t).1 k + a.1 k))
      (Filter.Eventually.of_forall fun y => ?_)
    rw [discriminatory_payoff_eq, bidsWith_self, Real.norm_eq_abs]
    refine abs_tieAverage_le fun S _ => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ => ?_)
    have h2 := (threeValue t).2.2 k
    have h3 := a.2.2 k
    split_ifs
    · exact abs_le.2 ⟨by linarith, by linarith⟩
    · rw [abs_zero]
      linarith
  · by_cases hj : j = i
    · subst hj
      simp only [bidsWith_self]
      exact measurable_const
    · simp only [bidsWith_of_ne _ hj]
      exact measurable_subtype_coe.comp hm

/-- The bids of the rival are `(c, c, 0)` with `c = β(y_2) > 0`, almost surely. -/
theorem discriminatoryThree_payoff (h : IsSecondUnitLaw μ D) (i : Fin 2) (t : valueSet ω 2)
    (a : BidVec 3) {z : ℝ} (hae : ∀ᵐ y : valueSet ω 2 ∂μ, (discriminatoryBid D (y.1 1) < a.1 1 ↔
      y.1 1 < z) ∧ discriminatoryBid D (y.1 1) ≠ a.1 1) :
    ∀ᵐ y ∂μ, (0 < a.1 0 →
        (discriminatory (Fin 2) 3).payoff (bidsWith (fun _ => discriminatoryThree D y) i a) i
          (totalValue (threeValue t).1) ≤
            t.1 0 - a.1 0 + (if y.1 1 < z then t.1 1 - a.1 1 else 0) ∧
        (a.1 2 = 0 → (discriminatory (Fin 2) 3).payoff
          (bidsWith (fun _ => discriminatoryThree D y) i a) i (totalValue (threeValue t).1) =
            t.1 0 - a.1 0 + (if y.1 1 < z then t.1 1 - a.1 1 else 0))) ∧
      (a.1 0 = 0 →
        (discriminatory (Fin 2) 3).payoff (bidsWith (fun _ => discriminatoryThree D y) i a) i
          (totalValue (threeValue t).1) ≤ t.1 0 ∧
        (0 < t.1 0 → (discriminatory (Fin 2) 3).payoff
          (bidsWith (fun _ => discriminatoryThree D y) i a) i
            (totalValue (threeValue t).1) < t.1 0)) := by
  have hω := h.pos
  filter_upwards [hae, h.ae_mem 0] with y hy hy0
  have hc : 0 < discriminatoryBid D (y.1 1) := by
    rw [← discriminatoryBid_zero D]
    exact discriminatoryBid_strictMonoOn h.top ⟨le_rfl, hω.le⟩ (y.2.2 1) hy0.1.1
  have h1 := discriminatory_threePayoff a hc i t hy.2
  simp only [hy.1] at h1
  exact h1

/-- **p. 210** (Krishna): "a symmetric equilibrium in the discriminatory auction is
`β^D(x_1, x_2) = (β(x_2), β(x_2))`". In the discriminatory auction of Chapter 12 for three units,
the bid vector `(β(x_2), β(x_2), 0)` is optimal for every type with `x_2 > 0`, that is for almost
all types, against all vectors of three bids. -/
theorem claim_14_discriminatory_threeBids (h : IsSecondUnitLaw μ D) :
    ((discriminatory (Fin 2) 3).privateGame (symmetricSignals (Fin 2) μ h.prob)
      fun _ => threeValue).IsBNEOn (fun _ => {t | 0 < t.1 1}) fun _ => discriminatoryThree D := by
  have := h.prob
  have hω := h.pos
  have hmono := discriminatoryBid_strictMonoOn h.top
  intro i t ht a
  have ht0 : 0 < t.1 1 := ht
  -- integrals of the bounds
  have hint : ∀ (a₀ a₁ : ℝ), ∀ z ∈ Set.Icc 0 ω,
      Integrable (fun y : valueSet ω 2 => t.1 0 - a₀ + if y.1 1 < z then t.1 1 - a₁ else 0) μ ∧
      ∫ y : valueSet ω 2, (t.1 0 - a₀ + if y.1 1 < z then t.1 1 - a₁ else 0) ∂μ =
        t.1 0 - a₀ + D.F z * (t.1 1 - a₁) := fun a₀ a₁ z hz => by
    have h1 : Integrable (fun y : valueSet ω 2 => if y.1 1 < z then t.1 1 - a₁ else 0) μ := by
      refine Integrable.of_bound (Measurable.ite (measurableSet_lt measurable_secondValue
        measurable_const) measurable_const measurable_const).aestronglyMeasurable |t.1 1 - a₁|
          (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs]
      split_ifs
      · exact le_rfl
      · rw [abs_zero]
        exact abs_nonneg _
    refine ⟨(integrable_const _).add h1, ?_⟩
    rw [integral_add (integrable_const _) h1, integral_const, probReal_univ, one_smul,
      secondUnit_integral h hz (g := fun _ => t.1 1 - a₁) aestronglyMeasurable_const
        (fun _ _ => le_rfl), intervalIntegral.integral_const_mul, ← D.F_eq_integral]
    ring
  -- the payoff in equilibrium
  have hown : ((discriminatory (Fin 2) 3).privateGame (symmetricSignals (Fin 2) μ h.prob)
      fun _ => threeValue).interim (fun _ => discriminatoryThree D) i t (discriminatoryThree D t) =
        t.1 0 + (D.F (t.1 1) * t.1 1 - lowMean D (t.1 1)) := by
    have hpos : 0 < (discriminatoryThree D t).1 0 := by
      change 0 < discriminatoryBid D (t.1 1)
      rw [← discriminatoryBid_zero D]
      exact hmono ⟨le_rfl, hω.le⟩ (t.2.2 1) ht0
    have h1 := discriminatoryThree_payoff h i t (discriminatoryThree D t) (z := t.1 1) (by
      filter_upwards [h.ae_mem (t.1 1)] with y hy
      exact ⟨hmono.lt_iff_lt (y.2.2 1) (t.2.2 1),
        fun he => hy.2 (hmono.injOn (y.2.2 1) (t.2.2 1) he)⟩)
    rw [(discriminatoryThree_interim h i t _).1,
      integral_congr_ae (h1.mono fun y hy => (hy.1 hpos).2 rfl), (hint _ _ _ (t.2.2 1)).2,
      ← discriminatoryBid_mul]
    change t.1 0 - discriminatoryBid D (t.1 1) + D.F (t.1 1) *
      (t.1 1 - discriminatoryBid D (t.1 1)) = _
    ring
  obtain ⟨z, hz, -, hza, hae⟩ := exists_cutoff h hmono
    (discriminatoryBid_continuous D).continuousOn (discriminatoryBid_zero D) (a.2.2 1)
  have h1 := discriminatoryThree_payoff h i t a hae
  rw [hown, (discriminatoryThree_interim h i t a).1]
  rcases (a.2.2 0).eq_or_lt with h0 | h0
  · have h2 := integral_mono_ae (discriminatoryThree_interim h i t a).2 (integrable_const (t.1 0))
      (h1.mono fun y hy => (hy.2 h0.symm).1)
    rw [integral_const, probReal_univ, one_smul] at h2
    have h3 := lowMean_optimal D (t.1 1) 0
    have h4 : lowMean D 0 = 0 := intervalIntegral.integral_same
    rw [D.F_zero, h4, zero_mul, sub_zero] at h3
    linarith
  · have h2 := integral_mono_ae (discriminatoryThree_interim h i t a).2
      (hint (a.1 0) (a.1 1) z hz).1
      (h1.mono fun y hy => (hy.1 h0).1)
    rw [(hint _ _ z hz).2] at h2
    have h3 := lowMean_optimal D (t.1 1) z
    have h4 := discriminatoryBid_mul D z
    have h5 := mul_le_mul_of_nonneg_left hza (D.F_nonneg z)
    have h6 : a.1 1 ≤ a.1 0 := a.2.1 (by decide)
    linarith

/-- **pp. 206 and 209-210** (Krishna), in the auctions of Chapter 12: "in any standard auction each
bidder is assured of winning at least one unit" fails for a bidder whose bids are all `0`, and
therefore `(β(x_2), β(x_2), 0)` is not optimal for the types `(x_1, 0)` with `x_1 > 0`, for which
`β(x_2) = 0`: they are tied with the bid `0` of the rival for the third unit. These types have no
best reply at all: they would like to bid the smallest positive number. The set of these types has
probability zero. -/
theorem claim_14_discriminatory_threeBids_printed_false (h : IsSecondUnitLaw μ D) (i : Fin 2)
    (t : valueSet ω 2) (ht : 0 < t.1 0) (ht1 : t.1 1 = 0) :
    let G := (discriminatory (Fin 2) 3).privateGame (symmetricSignals (Fin 2) μ h.prob)
      fun _ => threeValue
    ∀ a : BidVec 3, ∃ a' : BidVec 3, G.interim (fun _ => discriminatoryThree D) i t a <
      G.interim (fun _ => discriminatoryThree D) i t a' := by
  intro G a
  have := h.prob
  have hω := h.pos
  have hmono := discriminatoryBid_strictMonoOn h.top
  -- every payoff is below `x_1`
  have hlt : G.interim (fun _ => discriminatoryThree D) i t a < t.1 0 := by
    obtain ⟨z, hz, -, hza, hae⟩ := exists_cutoff h hmono
      (discriminatoryBid_continuous D).continuousOn (discriminatoryBid_zero D) (a.2.2 1)
    have h1 := discriminatoryThree_payoff h i t a hae
    have h2 : ∀ᵐ y ∂μ, (discriminatory (Fin 2) 3).payoff
        (bidsWith (fun _ => discriminatoryThree D y) i a) i (totalValue (threeValue t).1) <
          t.1 0 := by
      filter_upwards [h1] with y hy
      rcases (a.2.2 0).eq_or_lt with h0 | h0
      · exact (hy.2 h0.symm).2 ht
      · refine (hy.1 h0).1.trans_lt ?_
        have h3 := a.2.2 1
        rw [ht1]
        split_ifs <;> linarith
    change (((discriminatory (Fin 2) 3).privateGame (symmetricSignals (Fin 2) μ h.prob)
      fun _ => threeValue).interim (fun _ => discriminatoryThree D) i t a) < _
    obtain ⟨h3, h4⟩ := discriminatoryThree_interim h i t a
    rw [h3]
    have h5 : 0 < ∫ y, (t.1 0 - (discriminatory (Fin 2) 3).payoff
        (bidsWith (fun _ => discriminatoryThree D y) i a) i (totalValue (threeValue t).1)) ∂μ := by
      rw [integral_pos_iff_support_of_nonneg_ae (h2.mono fun y hy => (sub_pos.2 hy).le)
        ((integrable_const _).sub h4)]
      refine pos_iff_ne_zero.2 fun h0 => ?_
      have h6 := measure_eq_zero_iff_ae_notMem.1 h0
      obtain ⟨y, hy, hy'⟩ := (h6.and h2).exists
      exact hy (sub_pos.2 hy').ne'
    rw [integral_sub (integrable_const _) h4, integral_const, probReal_univ, one_smul] at h5
    linarith
  -- a small positive bid gives nearly `x_1`
  set δ := t.1 0 - G.interim (fun _ => discriminatoryThree D) i t a with hδ
  have hδ0 : 0 < δ := sub_pos.2 hlt
  set a' : BidVec 3 := ⟨![δ / 2, 0, 0], by
    refine ⟨Fin.antitone_iff_succ_le.2 (Fin.forall_fin_two.2 ⟨(half_pos hδ0).le, le_rfl⟩),
      Fin.forall_fin_succ.2 ⟨(half_pos hδ0).le, Fin.forall_fin_two.2 ⟨le_rfl, le_rfl⟩⟩⟩⟩ with ha'
  refine ⟨a', ?_⟩
  have h1 := discriminatoryThree_payoff h i t a' (z := 0) (by
    filter_upwards [h.ae_mem 0] with y hy
    have h2 : 0 < discriminatoryBid D (y.1 1) := by
      rw [← discriminatoryBid_zero D]
      exact hmono ⟨le_rfl, hω.le⟩ (y.2.2 1) hy.1.1
    exact ⟨⟨fun h3 => absurd h3 (not_lt.2 h2.le), fun h3 => absurd h3 (not_lt.2 hy.1.1.le)⟩,
      h2.ne'⟩)
  have h2 : G.interim (fun _ => discriminatoryThree D) i t a' = t.1 0 - δ / 2 := by
    refine (discriminatoryThree_interim h i t a').1.trans ?_
    have h3 : ∀ᵐ y ∂μ, (discriminatory (Fin 2) 3).payoff
        (bidsWith (fun _ => discriminatoryThree D y) i a') i (totalValue (threeValue t).1) =
          t.1 0 - δ / 2 := by
      filter_upwards [h1, h.ae_mem 0] with y hy hy0
      rw [(hy.1 (half_pos hδ0)).2 rfl, ite_eq_right (not_lt.2 hy0.1.1.le), add_zero]
      rfl
    rw [integral_congr_ae h3, integral_const, probReal_univ, one_smul]
  rw [h2]
  linarith

end Krishna.MultiunitRevenue
