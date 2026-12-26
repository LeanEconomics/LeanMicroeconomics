/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMechanismDesign.OptimalSymmetric

/-!
# Properties of the optimal mechanism

Krishna, *Auction Theory*, §5.2.3 (pp. 71-73).

* `claim_5_no_sale`, `claim_5_retention`: the seller keeps the object if every value is below the
  buyer's own reserve price `r_i* = ψ_i⁻¹(0)`; this has positive probability.
* `claim_5_misallocation`: with asymmetric buyers the object may go to the buyer with the lower
  value, with positive probability.
* `claim_5_discrimination`: the mechanism discriminates in favour of a disadvantaged buyer.
* `claim_5_surplus`: a buyer has a positive payoff iff his value exceeds `r_i*`; the statement that
  all buyers with positive values have some surplus is too strong
  (`positive_surplus_printed_false`). `claim_5_informational_rent`: the informational rent.
* `proposition_5_3_printed_false`: the display of the allocation rule in Proposition 5.3 leaves out
  that the object is kept when the virtual valuations are negative. The efficient rule satisfies the
  display as printed, but is not optimal.
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-- Every interval of possible values has positive probability. -/
theorem law_Ioo_pos (D : ValueDist) {a b : ℝ} (hab : a < b) (ha : a ∈ closedSupport D.ω)
    (hb : b ∈ closedSupport D.ω) : 0 < D.law (Set.Ioo a b) := by
  have := D.isProbabilityMeasure_law
  set c := (a + b) / 2 with hc
  have hac : a < c := by linarith
  have hcb : c < b := by linarith
  have h1 : D.F a < D.F c := D.F_strictMonoOn ha
    ⟨ha.1.trans hac.le, (EReal.coe_le_coe_iff.2 hcb.le).trans hb.2⟩ hac
  have h2 : 0 < D.law (Set.Ioc a c) := by
    refine (ENNReal.toReal_pos_iff.1 ?_).1
    rw [← measureReal_def, D.law_real_Ioc hac.le]
    linarith
  exact h2.trans_le (measure_mono fun t ht => ⟨ht.1, ht.2.trans_lt hcb⟩)

variable {ι : Type*} [Fintype ι]

/-- A box of possible values has positive probability. -/
theorem prior_box_pos (D : ι → ValueDist) {a b : ι → ℝ} (hab : ∀ i, a i < b i)
    (ha : ∀ i, a i ∈ closedSupport (D i).ω) (hb : ∀ i, b i ∈ closedSupport (D i).ω) :
    0 < (Env.ofDists D).prior (Set.univ.pi fun i => Set.Ioo (a i) (b i)) := by
  have := (Env.ofDists D).prob
  rw [Env.prior, Measure.pi_pi]
  exact pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ =>
    (law_Ioo_pos (D i) (hab i) (ha i) (hb i)).ne')

variable {D : ι → ValueDist} {Q : (ι → ℝ) → ι → ℝ}

omit [Fintype ι] in
theorem posSupport_of_box (hD : ∀ i, Integrable (fun x => x) (D i).law) {x : ι → ℝ}
    (hx : x ∈ Set.univ.pi fun i => Set.Ioo 0 (reservePrice (D i))) (i : ι) :
    x i ∈ posSupport (D i).ω :=
  ⟨(hx i trivial).1, (EReal.coe_lt_coe_iff.2 (hx i trivial).2).le.trans
    (reservePrice_spec (D i) (hD i)).1.2.le⟩

/-! ### Two sources of inefficiency -/

/-- **p. 72** (Krishna): if every value is below the buyer's reserve price `r_i* = ψ_i⁻¹(0)`, the
seller keeps the object; if some value exceeds the reserve price, the object is sold. -/
theorem claim_5_no_sale (hD : ∀ i, Integrable (fun x => x) (D i).law) (hR : ∀ i, Regular (D i))
    (hQ : IsOptimalAllocation D Q) {x : ι → ℝ} (hx : ∀ i, x i ∈ posSupport (D i).ω) :
    ((∀ i, x i < reservePrice (D i)) → ∀ i, Q x i = 0) ∧
      ((∃ i, reservePrice (D i) < x i) → ∑ i, Q x i = 1) := by
  refine ⟨fun h i => ?_, fun ⟨i, hi⟩ => hQ.sold x hx ⟨i, ?_⟩⟩
  · by_contra hne
    have h0 := (hQ.feasible _ (isProfile_of_posSupport hx)).1 i
    have h1 := (hQ.win x hx i (lt_of_le_of_ne h0 (Ne.symm hne))).1
    exact absurd ((virtualValue_nonneg_iff (hD i) (hR i) (hx i)).1 h1) (not_le.2 (h i))
  · have hr := reservePrice_spec (D i) (hD i)
    rw [← hr.2]
    exact (hR i).strictMonoOn (openSupport_subset_posSupport _ hr.1) (hx i) hi

/-- **p. 71** (Krishna), the first source of inefficiency: with positive probability the seller
retains the object although all buyers have positive values and his own value is `0`. -/
theorem claim_5_retention (hD : ∀ i, Integrable (fun x => x) (D i).law)
    (hR : ∀ i, Regular (D i)) (hQ : IsOptimalAllocation D Q) :
    0 < (Env.ofDists D).prior {x | (∀ i, 0 < x i) ∧ ∀ i, Q x i = 0} := by
  have hr := fun i => (reservePrice_spec (D i) (hD i)).1
  refine (prior_box_pos D (a := fun _ => 0) (b := fun i => reservePrice (D i))
    (fun i => (hr i).1) (fun i => ofDists_zero_mem i)
    fun i => openSupport_subset_closedSupport _ (hr i)).trans_le (measure_mono fun x hx => ?_)
  exact ⟨fun i => (hx i trivial).1,
    (claim_5_no_sale hD hR hQ (posSupport_of_box hD hx)).1 fun i => (hx i trivial).2⟩

theorem uniformDist_integrable {w : ℝ} (hw : 0 < w) :
    Integrable (fun x => x) (ValueDist.uniformDist w hw).law :=
  ValueDist.integrable_id_of_finite _ (by rw [ValueDist.uniformDist_ω]; exact EReal.coe_lt_top _)

theorem uniformDist_mem_posSupport {w : ℝ} (hw : 0 < w) {x : ℝ} :
    x ∈ posSupport (ValueDist.uniformDist w hw).ω ↔ x ∈ Set.Ioc 0 w := by
  rw [ValueDist.uniformDist_ω]
  exact and_congr_right fun _ => EReal.coe_le_coe_iff

theorem uniformDist_mem_closedSupport {w : ℝ} (hw : 0 < w) {x : ℝ} :
    x ∈ closedSupport (ValueDist.uniformDist w hw).ω ↔ x ∈ Set.Icc 0 w := by
  rw [ValueDist.uniformDist_ω, closedSupport_coe]

/-- **p. 71** (Krishna), the second source of inefficiency: with asymmetric buyers the object need
not go to the buyer with the highest value. If the values are uniform on `[0, 2]` and `[0, 1]`,
buyer 2 gets the object with positive probability although buyer 1 has a higher value. -/
theorem claim_5_misallocation :
    ∃ D : Fin 2 → ValueDist, (∀ i, Integrable (fun x => x) (D i).law) ∧ (∀ i, Regular (D i)) ∧
      ∀ Q, IsOptimalAllocation D Q →
        0 < (Env.ofDists D).prior {x | x 1 < x 0 ∧ Q x 1 = 1} := by
  let D : Fin 2 → ValueDist :=
    ![ValueDist.uniformDist 2 two_pos, ValueDist.uniformDist 1 one_pos]
  refine ⟨D, fun i => ?_, fun i => ?_, fun Q hQ => ?_⟩
  · fin_cases i
    · exact uniformDist_integrable two_pos
    · exact uniformDist_integrable one_pos
  · fin_cases i
    · exact uniformDist_regular two_pos
    · exact uniformDist_regular one_pos
  · have hbox := prior_box_pos D (a := ![4 / 5, 3 / 5]) (b := ![9 / 10, 7 / 10])
      (fun i => by fin_cases i <;> norm_num)
      (fun i => by
        fin_cases i
        · exact (uniformDist_mem_closedSupport two_pos).2 (by norm_num)
        · exact (uniformDist_mem_closedSupport one_pos).2 (by norm_num))
      (fun i => by
        fin_cases i
        · exact (uniformDist_mem_closedSupport two_pos).2 (by norm_num)
        · exact (uniformDist_mem_closedSupport one_pos).2 (by norm_num))
    refine hbox.trans_le (measure_mono fun x hx => ?_)
    have h0 : 4 / 5 < x 0 ∧ x 0 < 9 / 10 := hx 0 trivial
    have h1 : 3 / 5 < x 1 ∧ x 1 < 7 / 10 := hx 1 trivial
    have m0 : x 0 ∈ Set.Ioc (0 : ℝ) 2 := ⟨by linarith [h0.1], by linarith [h0.2]⟩
    have m1 : x 1 ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have v0 : virtualValue (D 0) (x 0) = 2 * x 0 - 2 := uniformDist_virtualValue two_pos m0
    have v1 : virtualValue (D 1) (x 1) = 2 * x 1 - 1 := uniformDist_virtualValue one_pos m1
    refine ⟨by linarith [h0.1, h1.2], hQ.eq_one (fun i => ?_) ?_ fun j hj => ?_⟩
    · fin_cases i
      · exact (uniformDist_mem_posSupport two_pos).2 m0
      · exact (uniformDist_mem_posSupport one_pos).2 m1
    · rw [v1]; linarith [h1.1]
    · have : j = 0 := by omega
      subst this
      rw [v0, v1]; linarith [h0.2, h1.1]

/-! ### Discrimination -/

/-- **p. 72** (Krishna): suppose that buyers `i` and `j` have values in the same interval and
`λ_i ≤ λ_j`, so that buyer `j` is disadvantaged. Then buyer `i` never gets the object when buyer
`j` has the higher value: buyer `j` wins at least whenever a comparison of the two values says so.
At equal values below `ω` with `λ_i < λ_j`, buyer `i` does not get the object. -/
theorem claim_5_discrimination (hR : ∀ i, Regular (D i)) (hQ : IsOptimalAllocation D Q) {i j : ι}
    (hω : (D i).ω = (D j).ω) (h : (D i).HazardRateDominates (D j)) {x : ι → ℝ}
    (hx : ∀ i, x i ∈ posSupport (D i).ω) :
    (x i < x j → Q x i = 0) ∧
      (x i = x j → (x i : EReal) < (D i).ω →
        (D i).hazardRate (x i) < (D j).hazardRate (x i) → Q x i = 0) := by
  have key : virtualValue (D i) (x i) < virtualValue (D j) (x j) → Q x i = 0 := fun hlt => by
    by_contra hne
    have h0 := (hQ.feasible _ (isProfile_of_posSupport hx)).1 i
    exact absurd ((hQ.win x hx i (lt_of_le_of_ne h0 (Ne.symm hne))).2 j) (not_le.2 hlt)
  refine ⟨fun hlt => key ?_, fun heq hlt hhr => key ?_⟩
  · have hio : x i ∈ openSupport (D i).ω :=
      ⟨(hx i).1, (EReal.coe_lt_coe_iff.2 hlt).trans_le (hω ▸ (hx j).2)⟩
    exact ((claim_5_disadvantaged hω h).2 _ hio).trans_lt
      ((hR j).strictMonoOn (hω ▸ hx i) (hx j) hlt)
  · rw [← heq, virtualValue_eq_hazardRate, virtualValue_eq_hazardRate]
    have := one_div_lt_one_div_of_lt ((D i).hazardRate_pos ⟨(hx i).1, hlt⟩) hhr
    linarith

/-! ### The buyers' surplus -/

variable [DecidableEq ι]

/-- **p. 72** (Krishna), corrected: in the optimal mechanism a buyer with the value `x` has a
positive expected payoff if `x > r_i* = ψ_i⁻¹(0)`, and the payoff `0` if `x ≤ r_i*`. -/
theorem claim_5_surplus {K : DirectMechanism ι} (hD : ∀ i, Integrable (fun x => x) (D i).law)
    (hR : ∀ i, Regular (D i)) (hK : IsMyerson D K) {i : ι} {x : ℝ}
    (hx : x ∈ closedSupport (D i).ω) :
    (reservePrice (D i) < x → 0 < K.payoff (Env.ofDists D) i x) ∧
      (x ≤ reservePrice (D i) → K.payoff (Env.ofDists D) i x = 0) := by
  have := (Env.ofDists D).isProbabilityMeasure_prior
  obtain ⟨⟨hadm, -⟩, -, hm⟩ := proposition_5_3 hD hR hK
  have hr := fun i => (reservePrice_spec (D i) (hD i)).1
  have hU0 : K.payoff (Env.ofDists D) i 0 = 0 := by
    rw [DirectMechanism.payoff_eq hadm.regular (ofDists_zero_mem i), hm i]; ring
  refine ⟨fun hlt => ?_, fun hle => ?_⟩
  · set c := (reservePrice (D i) + x) / 2 with hc
    have hrc : reservePrice (D i) < c := by linarith
    have hcx : c < x := by linarith
    have hc0 : 0 < c := (hr i).1.trans hrc
    have hcm : c ∈ posSupport (D i).ω := ⟨hc0, (EReal.coe_le_coe_iff.2 hcx.le).trans hx.2⟩
    have hcX : c ∈ (Env.ofDists D).X i := (mem_posSupport_iff.1 hcm).1
    have hvc : 0 < virtualValue (D i) c := by
      rw [← (reservePrice_spec (D i) (hD i)).2]
      exact (hR i).strictMonoOn (openSupport_subset_posSupport _ (hr i)) hcm hrc
    have hq : 0 < K.q (Env.ofDists D) i c := by
      set S : Set (ι → ℝ) := Set.univ.pi fun j => Set.Ioo 0 (reservePrice (D j)) with hS
      have hSm : MeasurableSet S := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
      have hSpos : 0 < (Env.ofDists D).prior S := prior_box_pos D (fun i => (hr i).1)
        (fun i => ofDists_zero_mem i) fun i => openSupport_subset_closedSupport _ (hr i)
      have h1 : (Env.ofDists D).prior.real S ≤ K.q (Env.ofDists D) i c := by
        rw [← integral_indicator_one hSm]
        refine integral_mono_ae ((integrable_const (1 : ℝ)).indicator hSm)
          (hadm.regular.allocInt i c hcX) ?_
        filter_upwards [(Env.ofDists D).ae_isProfile_update hcX] with y hy
        by_cases hyS : y ∈ S
        · have hpos := posSupport_of_box hD hyS
          have h2 := hK.alloc.eq_one (posSupport_update hpos hcm) (i := i) (by simpa using hvc)
            fun j hj => by
              rw [Function.update_of_ne hj, Function.update_self]
              refine lt_of_lt_of_le ?_ hvc.le
              by_contra hn
              exact absurd ((virtualValue_nonneg_iff (hD j) (hR j) (hpos j)).1 (not_lt.1 hn))
                (not_le.2 (hyS j trivial).2)
          simp [hyS, h2]
        · rw [Set.indicator_of_notMem hyS]
          exact (hadm.feasible _ hy).1 i
      exact (ENNReal.toReal_pos hSpos.ne' (measure_ne_top _ _)).trans_le h1
    have h5 := (DirectMechanism.equation_5_5 hadm.regular).1 hadm.ic i c hcX x hx
    have h6 := hadm.ir i c hcX
    have := mul_pos hq (sub_pos.2 hcx)
    linarith
  · refine (DirectMechanism.equation_5_7 hadm.regular hadm.ic hx).trans ?_
    change K.payoff (Env.ofDists D) i 0 + ∫ t in (0 : ℝ)..x, K.q (Env.ofDists D) i t = 0
    rw [hU0, zero_add, intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    have htp : t ∈ posSupport (D i).ω :=
      ⟨ht.1, (EReal.coe_le_coe_iff.2 ht.2.le).trans hx.2⟩
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_posSupport D] with y hy
    change K.Q _ i = 0
    by_contra hne
    have hpos := posSupport_update hy htp
    have h0 := (hK.alloc.feasible _ (isProfile_of_posSupport hpos)).1 i
    have h1 := (hK.alloc.win _ hpos i (lt_of_le_of_ne h0 (Ne.symm hne))).1
    rw [Function.update_self] at h1
    exact absurd ((virtualValue_nonneg_iff (hD i) (hR i) htp).1 h1)
      (not_le.2 (ht.2.trans_le hle))

/-- **p. 72** (Krishna), as printed, is false: it is not true that all buyers with positive values
have a positive surplus. In every regular problem the values below `r_i*` have the payoff `0`. -/
theorem positive_surplus_printed_false {K : DirectMechanism ι}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) (hR : ∀ i, Regular (D i)) (hK : IsMyerson D K)
    (i : ι) : ∃ x ∈ openSupport (D i).ω, K.payoff (Env.ofDists D) i x = 0 := by
  have hr := (reservePrice_spec (D i) (hD i)).1
  exact ⟨_, hr, (claim_5_surplus hD hR hK (openSupport_subset_closedSupport _ hr)).2 le_rfl⟩

/-- **pp. 72-73** (Krishna): the surplus of a buyer with a positive value is the expectation of
`x_i - y_i(X_{-i})` on the event that he gets the object, the informational rent. -/
theorem claim_5_informational_rent {K : DirectMechanism ι} (hK : IsMyerson D K) {i : ι} {x : ℝ}
    (hx : x ∈ posSupport (D i).ω) :
    K.payoff (Env.ofDists D) i x =
      ∫ y, K.Q (Function.update y i x) i * (x - threshold D y i) ∂(Env.ofDists D).prior := by
  refine integral_congr_ae ?_
  filter_upwards [ae_posSupport D] with y hy
  have h := hK.pay _ (posSupport_update hy hx) i
  rw [threshold, winSet_update] at h
  rw [h, threshold]
  ring

/-! ### The display in Proposition 5.3 -/

/-- A mechanism that always sells the object is not optimal. -/
theorem always_sell_not_optimal [Nonempty ι] {K : DirectMechanism ι}
    (hD : ∀ i, Integrable (fun x => x) (D i).law) (hR : ∀ i, Regular (D i))
    (hK : ∀ x, (Env.ofDists D).IsProfile x → ∑ i, K.Q x i = 1) : ¬ IsOptimal D K := by
  intro h
  have h1 := ((isOptimal_iff hD hR h.admissible).1 h).2
  have hr := fun i => (reservePrice_spec (D i) (hD i)).1
  have hpos := prior_box_pos D (a := fun _ => 0) (b := fun i => reservePrice (D i))
    (fun i => (hr i).1) (fun i => ofDists_zero_mem i)
    fun i => openSupport_subset_closedSupport _ (hr i)
  refine hpos.ne' (measure_mono_null (fun x hx => ?_) (ae_iff.1 h1))
  have hxp := posSupport_of_box hD hx
  have hneg : ∀ i, virtualValue (D i) (x i) < 0 := fun i => by
    by_contra hn
    exact absurd ((virtualValue_nonneg_iff (hD i) (hR i) (hxp i)).1 (not_lt.1 hn))
      (not_le.2 (hx i trivial).2)
  have hf := h.admissible.feasible x (isProfile_of_posSupport hxp)
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((hK x (isProfile_of_posSupport hxp)).trans_ne one_ne_zero)
  have hlt : ∑ i, virtualValue (D i) (x i) * K.Q x i < 0 :=
    Finset.sum_neg' (fun j _ => mul_nonpos_of_nonpos_of_nonneg (hneg j).le (hf.1 j))
      ⟨i, Finset.mem_univ i, mul_neg_of_neg_of_pos (hneg i)
        (lt_of_le_of_ne (hf.1 i) (Ne.symm hi))⟩
  exact fun h2 => absurd (maxVirtual_nonneg D x) (not_le.2 (h2 ▸ hlt))

/-- **Proposition 5.3** (Krishna, p. 70): the display of the allocation rule, as printed, does not
determine an optimal mechanism. It does not say what happens when the highest virtual valuation is
negative. For two buyers with uniform values on `[0, 1]` the rule that always sells to the buyer
with the higher value satisfies both lines of the display, but no mechanism with this rule is
optimal. The text below (5.13) and (5.14) are correct: the seller keeps the object. -/
theorem proposition_5_3_printed_false :
    ∃ D : Fin 2 → ValueDist, (∀ i, Integrable (fun x => x) (D i).law) ∧ (∀ i, Regular (D i)) ∧
      ∃ Q : (Fin 2 → ℝ) → Fin 2 → ℝ, (∀ i, Measurable fun x => Q x i) ∧
        (∀ x, (Env.ofDists D).IsProfile x → Q x ∈ saleAlloc (Fin 2)) ∧
        (∀ x, (∀ i, x i ∈ posSupport (D i).ω) → ∀ i,
          ((∀ j, j ≠ i → virtualValue (D j) (x j) < virtualValue (D i) (x i)) →
            0 ≤ virtualValue (D i) (x i) → Q x i = 1) ∧
          ((∃ j, j ≠ i ∧ virtualValue (D i) (x i) < virtualValue (D j) (x j)) → Q x i = 0)) ∧
        ∀ K : DirectMechanism (Fin 2), K.Q = Q → ¬ IsOptimal D K := by
  have hR := uniformDist_regular one_pos
  refine ⟨fun _ => ValueDist.uniformDist 1 one_pos, fun _ => uniformDist_integrable _,
    fun _ => hR, fun x i => winProb 0 x i, fun i => measurable_winProb 0 i,
    fun x _ => winProb_mem_saleAlloc 0 x, fun x hx i => ⟨fun h _ => ?_, fun ⟨j, _, h⟩ => ?_⟩,
    fun K hK => always_sell_not_optimal (fun _ => uniformDist_integrable _) (fun _ => hR)
      fun x hx => ?_⟩
  · exact winProb_of_forall_lt (hx i).1.le fun j hj =>
      (hR.strictMonoOn.lt_iff_lt (hx j) (hx i)).1 (h j hj)
  · exact winProb_of_lt ((hR.strictMonoOn.lt_iff_lt (hx i) (hx j)).1 h)
  · rw [hK]
    exact sum_winProb ⟨0, (hx 0).1⟩

end Krishna.MechanismDesign
