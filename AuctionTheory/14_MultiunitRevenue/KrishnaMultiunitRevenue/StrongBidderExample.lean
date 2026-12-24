/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitRevenue.TwoUnitOutcomes
import KrishnaMultiunitRevenue.UniformSignals

/-!
# An example in which the Vickrey auction has the lowest revenue

Krishna, *Auction Theory*, p. 206: "no general ranking of the revenues can be obtained - depending
on the distribution of values one or the other auction may be superior". The book gives no example
here. This one has two units and two bidders, one of whom is strong: his values are uniform on
`[5, 6] × [4, 5]`, and those of the weak bidder are uniform on `[1, 2] × [0, 1]`.

* `strong_uniform_equilibrium`, `strong_vickrey_equilibrium`: truthful bidding is an equilibrium of
  the uniform-price and of the Vickrey auction.
* `strong_discriminatory_equilibrium`: in the discriminatory auction, the strong bidder bids `2` for
  each unit and the weak bidder bids truthfully.
* `strong_revenue`: the expected revenues are `4` in the discriminatory, `3` in the uniform-price
  and `2` in the Vickrey auction.

In all three equilibria the strong bidder wins both units, so the allocation is the same, and the
differences are the constants of Proposition 14.1: they come from the payment of the strong bidder
at his lowest values, which are not `0`.
-/

namespace Krishna.MultiunitRevenue

open MeasureTheory Krishna.Foundations Krishna.MultiunitPrivate

/-! ### Values and strategies -/

/-- The values `(p + U_1, q + U_2)`, with `p ≥ q + 1`. -/
noncomputable def shiftedValue (p q : ℝ) (hq : 0 ≤ q) (hp : q + 1 ≤ p) (u : ℝ × ℝ) : BidVec 2 :=
  ⟨![p + unitClamp u.1, q + unitClamp u.2], by
    have h1 := unitClamp_mem u.1
    have h2 := unitClamp_mem u.2
    refine ⟨Fin.antitone_iff_succ_le.2 fun k => ?_,
      Fin.forall_fin_two.2 ⟨add_nonneg (by linarith) h1.1, add_nonneg hq h2.1⟩⟩
    obtain rfl : k = 0 := Subsingleton.elim _ _
    change q + unitClamp u.2 ≤ p + unitClamp u.1
    linarith⟩

theorem measurable_shiftedValue (p q : ℝ) (hq : 0 ≤ q) (hp : q + 1 ≤ p) :
    Measurable (shiftedValue p q hq hp) := by
  refine Measurable.subtype_mk (measurable_pi_iff.2 fun k => ?_)
  fin_cases k
  exacts [(measurable_unitClamp.comp measurable_fst).const_add p,
    (measurable_unitClamp.comp measurable_snd).const_add q]

/-- The values of the strong bidder `0`, uniform on `[5, 6] × [4, 5]`, and of the weak bidder `1`,
uniform on `[1, 2] × [0, 1]`. -/
noncomputable def strongValue (i : Fin 2) : ℝ × ℝ → BidVec 2 :=
  if i = 0 then shiftedValue 5 4 (by norm_num) (by norm_num)
  else shiftedValue 1 0 le_rfl (by norm_num)

/-- The equilibrium in the discriminatory auction: the strong bidder bids `(2, 2)`, and the weak
bidder bids his values. -/
noncomputable def strongBid (i : Fin 2) : ℝ × ℝ → BidVec 2 :=
  if i = 0 then fun _ => flatBid ⟨2, by norm_num⟩ else shiftedValue 1 0 le_rfl (by norm_num)

theorem measurable_strongValue (i : Fin 2) : Measurable (strongValue i) := by
  unfold strongValue
  split_ifs <;> exact measurable_shiftedValue _ _ _ _

theorem measurable_strongBid (i : Fin 2) : Measurable (strongBid i) := by
  unfold strongBid
  split_ifs
  exacts [measurable_const, measurable_shiftedValue _ _ _ _]

/-- The distribution of the pair of signals of a bidder. -/
noncomputable def pairLaw : Measure (ℝ × ℝ) := unitLaw.prod unitLaw

theorem pairLaw_prob : IsProbabilityMeasure pairLaw :=
  have := unitLaw_prob
  inferInstanceAs (IsProbabilityMeasure (unitLaw.prod unitLaw))

theorem strongValue_bounds (u : ℝ × ℝ) : (5 ≤ (strongValue 0 u).1 0 ∧ 4 ≤ (strongValue 0 u).1 1) ∧
    ((1 ≤ (strongValue 1 u).1 0 ∧ (strongValue 1 u).1 0 ≤ 2) ∧
      0 ≤ (strongValue 1 u).1 1 ∧ (strongValue 1 u).1 1 ≤ 1) := by
  have h1 := unitClamp_mem u.1
  have h2 := unitClamp_mem u.2
  change (5 ≤ 5 + unitClamp u.1 ∧ 4 ≤ 4 + unitClamp u.2) ∧
    ((1 ≤ 1 + unitClamp u.1 ∧ 1 + unitClamp u.1 ≤ 2) ∧
      0 ≤ 0 + unitClamp u.2 ∧ 0 + unitClamp u.2 ≤ 1)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-! ### Equilibria -/

theorem strong_sweep (x : Fin 2 → ℝ × ℝ) :
    (playAt strongValue x (0 + 1)).1 0 < (playAt strongValue x 0).1 1 := by
  have h1 := (strongValue_bounds (x 0)).1.2
  have h2 := (strongValue_bounds (x 1)).2.1.2
  change (strongValue 1 (x 1)).1 0 < (strongValue 0 (x 0)).1 1
  linarith

/-- The payoffs in the uniform-price auction if both bid truthfully. -/
theorem strong_uniform_payoff (x : Fin 2 → ℝ × ℝ) :
    (uniformPrice (Fin 2) 2).payoff (fun j => (playAt strongValue x j).1) 0
        (totalValue (strongValue 0 (x 0)).1) =
      (strongValue 0 (x 0)).1 0 + (strongValue 0 (x 0)).1 1 - 2 * (strongValue 1 (x 1)).1 0 ∧
    (uniformPrice (Fin 2) 2).payoff (fun j => (playAt strongValue x j).1) 1
        (totalValue (strongValue 1 (x 1)).1) = 0 := by
  obtain ⟨hu, hp⟩ := sweep_units (playAt strongValue x) 0 (strong_sweep x)
  constructor
  · rw [MultiunitFormat.payoff_eq_of_units _ fun S hS => (hu S hS).1, (totalValue_two _).2.2]
    change _ - ((2 : ℕ) : ℝ) * clearingPrice _ = _
    rw [hp, Nat.cast_ofNat]
    rfl
  · have hu1 : ∀ S, IsWinning (fun j => (playAt strongValue x j).1) S → units S 1 = 0 :=
      fun S hS => (hu S hS).2
    rw [MultiunitFormat.payoff_eq_of_units _ hu1, (totalValue_two _).1,
      (pay_zero _ _).2.1, sub_zero]

/-- Truthful bidding is an ex post equilibrium of the uniform-price auction in this example. -/
theorem strong_uniform_equilibrium (S : SignalStructure fun _ : Fin 2 => ℝ × ℝ) :
    ((ofFormat (uniformPrice (Fin 2) 2)).game S strongValue).IsExPost strongValue := by
  rw [ofFormat_game]
  have hbid : Measurable fun (x : Fin 2 → ℝ × ℝ) j => (strongValue j (x j)).1 :=
    measurable_pi_iff.2 fun j =>
      measurable_subtype_coe.comp ((measurable_strongValue j).comp (measurable_pi_apply j))
  have h0 : ∀ x : Fin 2 → ℝ × ℝ, 0 ≤ (strongValue 0 (x 0)).1 0 + (strongValue 0 (x 0)).1 1 -
      2 * (strongValue 1 (x 1)).1 0 := fun x => by
    have h1 := (strongValue_bounds (x 0)).1
    have h2 := (strongValue_bounds (x 1)).2.1.2
    linarith [h1.1, h1.2]
  refine noRegret_isExPost (C := fun i t => (strongValue i t).1 0 + (strongValue i t).1 1)
    (fun i x a => ?_) (fun i => ?_) (fun i x => ?_) fun i x => ?_
  · have hdev := fun M h0 h1 h2 => uniform_deviation_le (M := M)
      (Function.update (playAt strongValue x) i a) i (strongValue i (x i)).1 h0 h1 h2
    rw [Function.update_of_ne (rival_ne i).1] at hdev
    have h1 := strongValue_bounds (x 0)
    have h2 := strongValue_bounds (x 1)
    revert i a
    refine Fin.forall_fin_two.2 ⟨fun a hdev => ?_, fun a hdev => ?_⟩
    · refine le_of_le_of_eq (hdev _ (h0 x) ?_ le_rfl) (strong_uniform_payoff x).1.symm
      change _ - (strongValue 1 (x 1)).1 1 ≤ _
      linarith [h1.1.2, h2.2.1.2, h2.2.2.1]
    · refine le_of_le_of_eq (hdev _ le_rfl ?_ ?_) (strong_uniform_payoff x).2.symm
      · change (strongValue 1 (x 1)).1 0 - (strongValue 0 (x 0)).1 1 ≤ 0
        linarith [h1.1.2, h2.2.1.2]
      · change (strongValue 1 (x 1)).1 0 + (strongValue 1 (x 1)).1 1 -
          2 * (strongValue 0 (x 0)).1 0 ≤ 0
        linarith [h1.1.1, h2.2.1.2, h2.2.2.2]
  · exact uniformPrice_isMeasurable.payoff i hbid fun n =>
      (measurable_totalValue n).comp ((measurable_pi_apply i).comp hbid)
  · revert i
    exact Fin.forall_fin_two.2 ⟨(h0 x).trans_eq (strong_uniform_payoff x).1.symm,
      (strong_uniform_payoff x).2.ge⟩
  · have h1 := (strongValue_bounds (x 1)).2
    revert i
    refine Fin.forall_fin_two.2 ⟨(strong_uniform_payoff x).1.trans_le ?_,
      (strong_uniform_payoff x).2.trans_le ?_⟩
    · linarith [h1.1.1]
    · linarith [h1.1.1, h1.2.1]

/-- Truthful bidding is an equilibrium, in dominant strategies, of the Vickrey auction. -/
theorem strong_vickrey_equilibrium (S : SignalStructure fun _ : Fin 2 => ℝ × ℝ) :
    ((ofFormat (vickrey (Fin 2) 2)).game S strongValue).IsDominantEq strongValue ∧
      ((ofFormat (vickrey (Fin 2) 2)).game S strongValue).IsExPost strongValue := by
  rw [ofFormat_game]
  exact ⟨proposition_13_1 _ _, proposition_13_1_exPost _ _ measurable_strongValue⟩

/-- The weak bidder bids less than `2`, almost surely. -/
theorem weak_lt_two : ∀ᵐ x ∂(Measure.pi fun _ : Fin 2 => pairLaw), (strongBid 1 (x 1)).1 0 < 2 := by
  have := unitLaw_prob
  have := pairLaw_prob
  have h1 : ∀ᵐ u ∂pairLaw, u.1 < 1 :=
    Measure.quasiMeasurePreserving_fst.ae ((unitLaw_ae 0).mono fun u hu => hu.1.2)
  refine (measurePreserving_eval (fun _ : Fin 2 => pairLaw) 1).quasiMeasurePreserving.ae
    (p := fun u => (strongBid 1 u).1 0 < 2) (h1.mono fun u hu => ?_)
  change 1 + unitClamp u.1 < 2
  have h2 : unitClamp u.1 < 1 := max_lt one_pos ((min_le_left _ _).trans_lt hu)
  linarith

/-- In the discriminatory auction it is an equilibrium that the strong bidder bids `2` for each unit
and the weak bidder bids his values, for all types and against all bid vectors. A strong bidder who
wants to win the second unit, with a value of at least `4` for it, bids `2`, and because bids are
decreasing he then has to bid at least `2` for the first unit, too. -/
theorem strong_discriminatory_equilibrium :
    haveI := pairLaw_prob
    ((ofFormat (discriminatory (Fin 2) 2)).game (SignalStructure.indep fun _ => pairLaw)
      strongValue).IsBNE strongBid := by
  have := unitLaw_prob
  have := pairLaw_prob
  rw [ofFormat_game]
  refine Fin.forall_fin_two.2 ⟨fun t a => ?_, fun t a => ?_⟩
  · -- the strong bidder
    set x₀ := (strongValue 0 t).1 0 with hx₀
    set x₁ := (strongValue 0 t).1 1 with hx₁
    obtain ⟨h5, h4⟩ := (strongValue_bounds t).1
    have hown : ((discriminatory (Fin 2) 2).privateGame (SignalStructure.indep fun _ => pairLaw)
        strongValue).interim strongBid 0 t (strongBid 0 t) = x₀ + x₁ - 4 := by
      rw [interim_eq_integral discriminatory_isMeasurable _ measurable_strongValue
        measurable_strongBid]
      have h1 : ∀ᵐ x ∂(Measure.pi fun _ : Fin 2 => pairLaw), (discriminatory (Fin 2) 2).payoff
          (bidsWith (playAt strongBid x) 0 (strongBid 0 t)) 0 (totalValue (strongValue 0 t).1) =
            x₀ + x₁ - 4 := by
        filter_upwards [weak_lt_two] with x hx
        have h2 := sweep_units (Function.update (playAt strongBid x) 0 (strongBid 0 t)) 0 hx
        have h3 : ∀ S, IsWinning (bidsWith (playAt strongBid x) 0 (strongBid 0 t)) S →
            units S 0 = 2 := fun S hS => (h2.1 S hS).1
        rw [MultiunitFormat.payoff_eq_of_units _ h3, (totalValue_two _).2.2]
        change x₀ + x₁ - totalValue (bidsWith (playAt strongBid x) 0 (strongBid 0 t) 0) 2 = _
        rw [bidsWith_self, (totalValue_two _).2.2]
        change x₀ + x₁ - (2 + 2) = _
        norm_num
      rw [integral_congr_ae h1, integral_const, probReal_univ, one_smul]
    rw [hown]
    refine (discriminatory_interim_le _ measurable_strongValue measurable_strongBid 0 t a).trans ?_
    rw [Fin.sum_univ_two]
    have ha : a.1 1 ≤ a.1 0 := a.2.1 (by decide)
    have ha1 := a.2.2 1
    have hq0 : (Measure.pi fun _ : Fin 2 => pairLaw).real
        {x | rivalBid strongBid 0 (Fin.rev 0) x ≤ a.1 0} ≤ 1 := measureReal_le_one
    have hq1 : (Measure.pi fun _ : Fin 2 => pairLaw).real
        {x | rivalBid strongBid 0 (Fin.rev 1) x ≤ a.1 1} ≤ 1 := measureReal_le_one
    have hq2 : a.1 1 < 2 → (Measure.pi fun _ : Fin 2 => pairLaw).real
        {x | rivalBid strongBid 0 (Fin.rev 1) x ≤ a.1 1} ≤ max (a.1 1 - 1) 0 := fun hlt => by
      have h1 : {x : Fin 2 → ℝ × ℝ | rivalBid strongBid 0 (Fin.rev 1) x ≤ a.1 1} ⊆
          (fun x : Fin 2 → ℝ × ℝ => (x 1).1) ⁻¹' Set.Iic (max (a.1 1 - 1) 0) := fun x hx => by
        have h2 : (strongBid 1 (x 1)).1 0 ≤ a.1 1 :=
          (competing_two (fun j => strongBid j (x j)) 0 _).symm.trans_le hx
        have h3 : 1 + unitClamp (x 1).1 ≤ a.1 1 := h2
        exact (le_of_unitClamp_le (by linarith) (by linarith : unitClamp (x 1).1 ≤ a.1 1 - 1)).trans
          (le_max_left _ _)
      have hmp : MeasurePreserving (fun x : Fin 2 → ℝ × ℝ => (x 1).1)
          (Measure.pi fun _ => pairLaw) unitLaw :=
        measurePreserving_fst.comp (measurePreserving_eval (fun _ : Fin 2 => pairLaw) 1)
      refine (measureReal_mono h1).trans_eq ?_
      rw [measureReal_def, hmp.measure_preimage measurableSet_Iic.nullMeasurableSet]
      exact unitLaw_Iic ⟨le_max_right _ _, max_le (by linarith) zero_le_one⟩
    have hq1' : 0 ≤ (Measure.pi fun _ : Fin 2 => pairLaw).real
        {x | rivalBid strongBid 0 (Fin.rev 1) x ≤ a.1 1} := measureReal_nonneg
    set q₀ := (Measure.pi fun _ : Fin 2 => pairLaw).real
      {x | rivalBid strongBid 0 (Fin.rev 0) x ≤ a.1 0}
    set q₁ := (Measure.pi fun _ : Fin 2 => pairLaw).real
      {x | rivalBid strongBid 0 (Fin.rev 1) x ≤ a.1 1}
    have h1 : q₀ * max (x₀ - a.1 0) 0 ≤ max (x₀ - a.1 1) 0 :=
      (mul_le_of_le_one_left (le_max_right _ _) hq0).trans
        (max_le_max (by linarith) le_rfl)
    change q₀ * max (x₀ - a.1 0) 0 + q₁ * max (x₁ - a.1 1) 0 ≤ _
    rcases lt_or_ge (a.1 1) 2 with h | h
    · have h2 := hq2 h
      rw [max_eq_left (by linarith : 0 ≤ x₀ - a.1 1)] at h1
      rw [max_eq_left (by linarith : 0 ≤ x₁ - a.1 1)]
      rcases le_or_gt (a.1 1) 1 with h3 | h3
      · rw [max_eq_right (by linarith)] at h2
        rw [le_antisymm h2 hq1', zero_mul]
        linarith
      · rw [max_eq_left (by linarith)] at h2
        have h4 := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ x₁ - a.1 1)
        nlinarith [mul_nonneg (by linarith : 0 ≤ 2 - a.1 1) (by linarith : 0 ≤ x₁ - 2 - a.1 1)]
    · have h2 : q₁ * max (x₁ - a.1 1) 0 ≤ max (x₁ - a.1 1) 0 :=
        mul_le_of_le_one_left (le_max_right _ _) hq1
      have h3 : max (x₀ - a.1 1) 0 ≤ x₀ - 2 := max_le (by linarith) (by linarith)
      have h4 : max (x₁ - a.1 1) 0 ≤ x₁ - 2 := max_le (by linarith) (by linarith)
      linarith
  · -- the weak bidder
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (strongValue_bounds t).2
    rw [interim_eq_integral discriminatory_isMeasurable _ measurable_strongValue
      measurable_strongBid, interim_eq_integral discriminatory_isMeasurable _ measurable_strongValue
        measurable_strongBid]
    refine (integral_nonpos fun x => ?_).trans (integral_nonneg fun x => ?_)
    · change (discriminatory (Fin 2) 2).payoff (bidsWith (playAt strongBid x) 1 a) 1
        (totalValue (strongValue 1 t).1) ≤ 0
      rw [discriminatory_payoff_eq]
      refine tieAverage_le fun S hS => Finset.sum_nonpos fun k _ => ?_
      split_ifs with hk
      · have h5 := hS.competing_le (bidsWith_antitone (playAt strongBid x) 1 a) hk
        have h6 : competing (bidsWith (playAt strongBid x) 1 a) 1 (Fin.rev k) = 2 :=
          (competing_bidsWith strongBid 1 a x _).trans
            (competing_two (fun j => strongBid j (x j)) 1 _)
        rw [h6] at h5
        have h7 : (strongValue 1 t).1 k ≤ 2 := ((strongValue 1 t).2.1 (Fin.zero_le k)).trans h2
        change (strongValue 1 t).1 k - bidsWith (playAt strongBid x) 1 a 1 k ≤ 0
        linarith
      · exact le_rfl
    · change 0 ≤ (discriminatory (Fin 2) 2).payoff
        (bidsWith (playAt strongBid x) 1 (strongBid 1 t)) 1 (totalValue (strongValue 1 t).1)
      rw [discriminatory_payoff_eq]
      refine le_tieAverage fun S _ => Finset.sum_nonneg fun k _ => ?_
      rw [bidsWith_self]
      change 0 ≤ if _ then (strongValue 1 t).1 k - (strongValue 1 t).1 k else 0
      rw [sub_self, ite_self]

/-! ### Revenues -/

theorem pairLaw_mean : Integrable (fun u : ℝ × ℝ => unitClamp u.1) pairLaw ∧
    Integrable (fun u : ℝ × ℝ => unitClamp u.2) pairLaw ∧
      ∫ u, unitClamp u.1 ∂pairLaw = 1 / 2 ∧ ∫ u, unitClamp u.2 ∂pairLaw = 1 / 2 := by
  have := unitLaw_prob
  have := pairLaw_prob
  have hb : ∀ {f : ℝ × ℝ → ℝ}, Measurable f → Integrable (fun u => unitClamp (f u)) pairLaw :=
    fun {f} hf => Integrable.of_bound (measurable_unitClamp.comp hf).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_of_nonneg (unitClamp_mem _).1]
        exact (unitClamp_mem _).2)
  have hm : ∫ u, unitClamp u ∂unitLaw = 1 / 2 := by
    rw [unitLaw_integral, intervalIntegral.integral_congr (g := fun u => u) fun u hu => by
      rw [Set.uIcc_of_le zero_le_one] at hu
      exact unitClamp_of_mem hu.1 hu.2, integral_id]
    norm_num
  have hs := measurable_unitClamp.aestronglyMeasurable (μ := unitLaw)
  refine ⟨hb measurable_fst, hb measurable_snd, ?_, ?_⟩
  · have h1 : MeasurePreserving Prod.fst pairLaw unitLaw := measurePreserving_fst
    rw [← hm, ← h1.map_eq, integral_map h1.measurable.aemeasurable (by rwa [h1.map_eq])]
  · have h1 : MeasurePreserving Prod.snd pairLaw unitLaw := measurePreserving_snd
    rw [← hm, ← h1.map_eq, integral_map h1.measurable.aemeasurable (by rwa [h1.map_eq])]

/-- **p. 206** (Krishna), "one or the other auction may be superior": here the expected revenues are
`4` in the discriminatory auction, `3` in the uniform-price auction and `2` in the Vickrey
auction. -/
theorem strong_revenue :
    expRevenue (ofFormat (discriminatory (Fin 2) 2)) (fun _ => pairLaw) strongBid = 4 ∧
      expRevenue (ofFormat (uniformPrice (Fin 2) 2)) (fun _ => pairLaw) strongValue = 3 ∧
        expRevenue (ofFormat (vickrey (Fin 2) 2)) (fun _ => pairLaw) strongValue = 2 := by
  have := pairLaw_prob
  obtain ⟨i1, i2, m1, m2⟩ := pairLaw_mean
  have hev : ∀ g : ℝ × ℝ → ℝ, Integrable g pairLaw →
      ∫ x : Fin 2 → ℝ × ℝ, g (x 1) ∂(Measure.pi fun _ => pairLaw) = ∫ u, g u ∂pairLaw :=
    fun g hg => by
      have h1 := measurePreserving_eval (fun _ : Fin 2 => pairLaw) 1
      have h2 := integral_map (f := g) h1.measurable.aemeasurable
        (by rw [h1.map_eq]; exact hg.aestronglyMeasurable)
      rw [h1.map_eq] at h2
      exact h2.symm
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ∀ᵐ x ∂(Measure.pi fun _ : Fin 2 => pairLaw), ∑ i,
        (ofFormat (discriminatory (Fin 2) 2)).pay (playAt strongBid x) i = 4 := by
      filter_upwards [weak_lt_two] with x hx
      rw [(sweep_revenue (playAt strongBid x) 0 hx).1]
      change (2 : ℝ) + 2 = 4
      norm_num
    rw [expRevenue, integral_congr_ae h1, integral_const, probReal_univ, one_smul]
  · have h1 : ∀ x : Fin 2 → ℝ × ℝ, ∑ i, (ofFormat (uniformPrice (Fin 2) 2)).pay
        (playAt strongValue x) i = 2 * (1 + unitClamp (x 1).1) := fun x =>
      (sweep_revenue (playAt strongValue x) 0 (strong_sweep x)).2.1
    rw [expRevenue, integral_congr_ae (Filter.Eventually.of_forall h1),
      hev (fun u => 2 * (1 + unitClamp u.1)) (((integrable_const _).add i1).const_mul 2),
      integral_const_mul, integral_add (integrable_const _) i1, integral_const, probReal_univ,
      one_smul, m1]
    norm_num
  · have h1 : ∀ x : Fin 2 → ℝ × ℝ, ∑ i, (ofFormat (vickrey (Fin 2) 2)).pay
        (playAt strongValue x) i = (1 + unitClamp (x 1).1) + (0 + unitClamp (x 1).2) := fun x =>
      (sweep_revenue (playAt strongValue x) 0 (strong_sweep x)).2.2
    have i3 : Integrable (fun u : ℝ × ℝ => 1 + unitClamp u.1) pairLaw :=
      (integrable_const _).add i1
    have i4 : Integrable (fun u : ℝ × ℝ => 0 + unitClamp u.2) pairLaw :=
      (integrable_const _).add i2
    rw [expRevenue, integral_congr_ae (Filter.Eventually.of_forall h1),
      hev (fun u => (1 + unitClamp u.1) + (0 + unitClamp u.2)) (i3.add i4),
      integral_add i3 i4, integral_add (integrable_const _) i1,
      integral_add (integrable_const _) i2,
      integral_const, integral_const, probReal_univ, one_smul, one_smul, m1, m2]
    norm_num

end Krishna.MultiunitRevenue
